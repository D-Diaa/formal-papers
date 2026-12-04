/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/-!
# The Mulmuley–Vazirani–Vazirani Isolation Lemma

This module formalizes set weights, minimum-weight uniqueness, the threshold characterization of
ambiguous elements under single-coordinate weight restrictions, and the **Mulmuley–Vazirani–Vazirani
Isolation Lemma** (1987) under standard Lean axioms.

Given a finite ground type `ι` and a nonempty finite family `ℱ : Finset (Finset ι)` of subsets of
`ι`, assigning each `x : ι` an independent uniformly random integer weight in `{1, ..., M}`
(`M > 0`) guarantees that `ℱ` has a unique minimum-weight set with probability at least
`1 - Fintype.card ι / M`, independently of `ℱ.card`.

## Main definitions

- `PaperLib.IsolationLemma.setWeight`: total `ℕ`-weight `∑ x ∈ S, w x` of a finite subset `S`.
- `PaperLib.IsolationLemma.IsMinWeight`: predicate that `S ∈ ℱ` minimizes `setWeight w` over `ℱ`.
- `PaperLib.IsolationLemma.HasUniqueMinWeight`: predicate that `ℱ` has a unique minimum-weight
  member under `w`.
- `PaperLib.IsolationLemma.IsAmbiguous`: predicate that `x : ι` belongs to one minimum-weight set
  of `ℱ` and does not belong to another.
- `PaperLib.IsolationLemma.extendWeight`: extension of complementary weights on `{y : ι // y ≠ x}`
  by assigning weight `v` to `x`.
- `PaperLib.IsolationLemma.uniformWeightPMF`: uniform probability mass function on `Finset.Icc 1 M`
  for `0 < M`.

## Main results

- `PaperLib.IsolationLemma.hasUniqueMinWeight_iff_existsUnique`: equivalence between
  `HasUniqueMinWeight w ℱ` and `∃! S, IsMinWeight w ℱ S`.
- `PaperLib.IsolationLemma.exists_isAmbiguous_of_not_hasUniqueMinWeight`,
  `PaperLib.IsolationLemma.not_hasUniqueMinWeight_iff_exists_isAmbiguous`: non-uniqueness of the
  minimum-weight set in a nonempty family is equivalent to the existence of an ambiguous element.
- `PaperLib.IsolationLemma.isAmbiguous_extendWeight_iff`,
  `PaperLib.IsolationLemma.isAmbiguous_extendWeight_iff_eq_threshold`,
  `PaperLib.IsolationLemma.card_filter_Icc_isAmbiguous_le_one`: threshold characterization and
  uniqueness of the ambiguous weight value `v ∈ Finset.Icc 1 M` for fixed complementary weights.
- `PaperLib.IsolationLemma.card_not_hasUniqueMinWeight_mul_le`: exact `ℕ` counting bound
  `M * #{w : ι → Finset.Icc 1 M | ¬ HasUniqueMinWeight (fun x ↦ (w x).val) ℱ} ≤ |ι| * M ^ |ι|`.
- `PaperLib.IsolationLemma.one_sub_le_dens_hasUniqueMinWeight`,
  `PaperLib.IsolationLemma.isolation_lemma_dens`: `Finset.dens` bounds in `ℚ≥0` and `ℝ`.
- `PaperLib.IsolationLemma.isolation_lemma_pmf_uniform`,
  `PaperLib.IsolationLemma.isolation_lemma_pmf_pi`,
  `PaperLib.IsolationLemma.isolation_lemma_pmf_pi_uniformOfFintype`,
  `PaperLib.IsolationLemma.isolation_lemma_fin`,
  `PaperLib.IsolationLemma.isolation_lemma_fin_dens`,
  `PaperLib.IsolationLemma.isolation_lemma_fin_uniformOfFintype`: uniform `PMF`, independent
  product `PMF.pi`, and `Fin n` specializations.

## References

* K. Mulmuley, U. V. Vazirani, and V. V. Vazirani, *Matching is as easy as matrix inversion*,
  Combinatorica **7** (1987), 105–113, `DOI: 10.1007/BF02579206`.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, `DOI: 10.1017/CBO9780511804090`, `ISBN: 978-0-521-42426-4`.
* M. Mitzenmacher and E. Upfal, *Probability and Computing*, Cambridge University Press, 2005,
  `DOI: 10.1017/cbo9780511813603`.
* S. Jukna, *Extremal Combinatorics*, 2nd ed., Springer, 2011,
  `DOI: 10.1007/978-3-642-17364-6`.
-/

public section

namespace PaperLib.IsolationLemma

open Finset
open scoped BigOperators ENNReal

/-! ### 1. Set Weights and Minimum-Weight Uniqueness -/

section SetWeights

variable {ι : Type*}

/-- The total weight `∑ x ∈ S, w x` of a finite subset `S : Finset ι` under `w : ι → ℕ`. -/
@[expose] def setWeight (w : ι → ℕ) (S : Finset ι) : ℕ :=
  ∑ x ∈ S, w x

/-- Definitional unfolding of `PaperLib.IsolationLemma.setWeight`. -/
lemma setWeight_def (w : ι → ℕ) (S : Finset ι) :
    setWeight w S = ∑ x ∈ S, w x :=
  rfl

/-- The empty subset has weight `0`. -/
@[simp, grind =]
theorem setWeight_empty (w : ι → ℕ) : setWeight w ∅ = 0 := by
  simp [setWeight_def]

/-- A singleton `{x}` has weight `w x`. -/
@[simp, grind =]
theorem setWeight_singleton (w : ι → ℕ) (x : ι) : setWeight w {x} = w x := by
  simp [setWeight_def]

/-- Inserting a fresh element `x ∉ S` adds `w x` to `setWeight w S`. -/
@[simp, grind =]
theorem setWeight_insert [DecidableEq ι] (w : ι → ℕ) {x : ι} {S : Finset ι} (hx : x ∉ S) :
    setWeight w (insert x S) = w x + setWeight w S := by
  rw [setWeight_def, sum_insert hx, setWeight_def]

/-- Erasing `x ∈ S` and adding `w x` recovers `setWeight w S`. -/
theorem setWeight_erase_add [DecidableEq ι] (w : ι → ℕ) {x : ι} {S : Finset ι} (hx : x ∈ S) :
    setWeight w (S.erase x) + w x = setWeight w S := by
  rw [setWeight_def, setWeight_def, sum_erase_add _ _ hx]

/-- Erasing `x ∈ S` subtracts `w x` from `setWeight w S`. -/
@[simp, grind =]
theorem setWeight_erase [DecidableEq ι] (w : ι → ℕ) {x : ι} {S : Finset ι} (hx : x ∈ S) :
    setWeight w (S.erase x) = setWeight w S - w x :=
  eq_tsub_of_add_eq (setWeight_erase_add w hx)

/-- Removing a singleton `{x}` from `S` (with `x ∈ S`) and adding `w x` recovers `setWeight w S`. -/
theorem setWeight_sdiff_singleton_add [DecidableEq ι] (w : ι → ℕ) {x : ι} {S : Finset ι}
    (hx : x ∈ S) : setWeight w (S \ {x}) + w x = setWeight w S := by
  rw [sdiff_singleton_eq_erase]
  exact setWeight_erase_add w hx

/-- Removing a singleton `{x}` from `S` (with `x ∈ S`) subtracts `w x` from `setWeight w S`. -/
@[grind =]
theorem setWeight_sdiff_singleton [DecidableEq ι] (w : ι → ℕ) {x : ι} {S : Finset ι}
    (hx : x ∈ S) : setWeight w (S \ {x}) = setWeight w S - w x := by
  rw [sdiff_singleton_eq_erase]
  exact setWeight_erase w hx

/-- Set weight is additive over disjoint unions. -/
theorem setWeight_union_disjoint [DecidableEq ι] (w : ι → ℕ) {S T : Finset ι}
    (hST : Disjoint S T) : setWeight w (S ∪ T) = setWeight w S + setWeight w T := by
  rw [setWeight_def, sum_union hST, setWeight_def, setWeight_def]

/-- Set weight is monotone under inclusion for nonnegative (`ℕ`) weights. -/
@[gcongr]
theorem setWeight_mono (w : ι → ℕ) {S T : Finset ι} (hST : S ⊆ T) :
    setWeight w S ≤ setWeight w T :=
  sum_le_sum_of_subset hST

/-- Weight functions agreeing on `S` give `S` the same weight. -/
theorem setWeight_congr {w w' : ι → ℕ} {S : Finset ι} (hw : ∀ x ∈ S, w x = w' x) :
    setWeight w S = setWeight w' S :=
  sum_congr rfl hw

/-- Updating `w` at `x ∉ S` leaves `setWeight w S` unchanged. -/
theorem setWeight_update_of_notMem [DecidableEq ι] (w : ι → ℕ) {x : ι} (v : ℕ) {S : Finset ι}
    (hx : x ∉ S) : setWeight (Function.update w x v) S = setWeight w S :=
  setWeight_congr fun _y hy ↦ Function.update_of_ne (ne_of_mem_of_not_mem hy hx) _ _

/-- Updating `w` at `x ∈ S` replaces `w x` by `v` in `setWeight w S`. -/
theorem setWeight_update_of_mem [DecidableEq ι] (w : ι → ℕ) {x : ι} (v : ℕ) {S : Finset ι}
    (hx : x ∈ S) : setWeight (Function.update w x v) S = v + setWeight w (S.erase x) := by
  rw [← setWeight_erase_add (Function.update w x v) hx, Function.update_self,
    setWeight_update_of_notMem w v (notMem_erase x S), add_comm]

/-- A subset `S` has minimum weight in `ℱ` under `w` if `S ∈ ℱ` and `setWeight w S ≤ setWeight w T`
for every `T ∈ ℱ`. -/
@[expose] def IsMinWeight (w : ι → ℕ) (ℱ : Finset (Finset ι)) (S : Finset ι) : Prop :=
  S ∈ ℱ ∧ ∀ T ∈ ℱ, setWeight w S ≤ setWeight w T

/-- Definitional unfolding of `PaperLib.IsolationLemma.IsMinWeight`. -/
lemma isMinWeight_def (w : ι → ℕ) (ℱ : Finset (Finset ι)) (S : Finset ι) :
    IsMinWeight w ℱ S = (S ∈ ℱ ∧ ∀ T ∈ ℱ, setWeight w S ≤ setWeight w T) :=
  rfl

/-- Logical characterization of `PaperLib.IsolationLemma.IsMinWeight`. -/
@[grind =]
theorem isMinWeight_iff {w : ι → ℕ} {ℱ : Finset (Finset ι)} {S : Finset ι} :
    IsMinWeight w ℱ S ↔ S ∈ ℱ ∧ ∀ T ∈ ℱ, setWeight w S ≤ setWeight w T :=
  Iff.rfl

instance instDecidableIsMinWeight [DecidableEq ι] (w : ι → ℕ) (ℱ : Finset (Finset ι))
    (S : Finset ι) : Decidable (IsMinWeight w ℱ S) :=
  inferInstanceAs (Decidable (S ∈ ℱ ∧ ∀ T ∈ ℱ, setWeight w S ≤ setWeight w T))

/-- Every nonempty finite set family has at least one minimum-weight member. -/
theorem exists_isMinWeight_of_nonempty (w : ι → ℕ) {ℱ : Finset (Finset ι)} (hℱ : ℱ.Nonempty) :
    ∃ S, IsMinWeight w ℱ S :=
  exists_min_image ℱ (setWeight w) hℱ

/-- Any two minimum-weight members of `ℱ` under `w` have equal weight. -/
theorem isMinWeight_eq_weight {w : ι → ℕ} {ℱ : Finset (Finset ι)} {S T : Finset ι}
    (hS : IsMinWeight w ℱ S) (hT : IsMinWeight w ℱ T) :
    setWeight w S = setWeight w T :=
  le_antisymm (hS.2 T hT.1) (hT.2 S hS.1)

/-- The family `ℱ` has a unique minimum-weight member under `w` if the subfamily of minimum-weight
members has cardinality `1`. -/
@[expose] def HasUniqueMinWeight (w : ι → ℕ) (ℱ : Finset (Finset ι)) : Prop :=
  (ℱ.filter fun S ↦ ∀ T ∈ ℱ, setWeight w S ≤ setWeight w T).card = 1

/-- Definitional unfolding of `PaperLib.IsolationLemma.HasUniqueMinWeight`. -/
lemma hasUniqueMinWeight_def (w : ι → ℕ) (ℱ : Finset (Finset ι)) :
    HasUniqueMinWeight w ℱ =
      ((ℱ.filter fun S ↦ ∀ T ∈ ℱ, setWeight w S ≤ setWeight w T).card = 1) :=
  rfl

instance instDecidableHasUniqueMinWeight (w : ι → ℕ) (ℱ : Finset (Finset ι)) :
    Decidable (HasUniqueMinWeight w ℱ) :=
  inferInstanceAs (Decidable ((ℱ.filter fun S ↦ ∀ T ∈ ℱ, setWeight w S ≤ setWeight w T).card = 1))

/-- `HasUniqueMinWeight w ℱ` holds if and only if there exists a unique `S` satisfying
`IsMinWeight w ℱ S`. -/
theorem hasUniqueMinWeight_iff_existsUnique (w : ι → ℕ) (ℱ : Finset (Finset ι)) :
    HasUniqueMinWeight w ℱ ↔ ∃! S, IsMinWeight w ℱ S := by
  rw [hasUniqueMinWeight_def, card_eq_one]
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S, ?_, fun T hT ↦ ?_⟩
    · have hmem : S ∈ ℱ.filter fun U ↦ ∀ V ∈ ℱ, setWeight w U ≤ setWeight w V := by
        rw [hS]; exact mem_singleton_self S
      exact mem_filter.mp hmem
    · have hmem : T ∈ ℱ.filter fun U ↦ ∀ V ∈ ℱ, setWeight w U ≤ setWeight w V :=
        mem_filter.mpr hT
      rw [hS, mem_singleton] at hmem
      exact hmem
  · rintro ⟨S, hS, huniq⟩
    refine ⟨S, eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr hS, fun T hT ↦ ?_⟩⟩
    exact huniq T (mem_filter.mp hT)

/-- Every singleton family `{S}` has a unique minimum-weight member. -/
theorem hasUniqueMinWeight_singleton (w : ι → ℕ) (S : Finset ι) :
    HasUniqueMinWeight w {S} := by
  classical
  rw [hasUniqueMinWeight_iff_existsUnique]
  refine ⟨S, ⟨mem_singleton_self S, ?_⟩, fun T hT ↦ mem_singleton.mp hT.1⟩
  intro T hT
  rw [mem_singleton.mp hT]

end SetWeights

/-! ### 2. Ambiguous Elements and Weight-Restriction Threshold Characterization -/

section AmbiguityAndThreshold

variable {ι : Type*}

/-- An element `x : ι` is *ambiguous* for `(ℱ, w)` if `ℱ` contains two minimum-weight sets `A`
and `B` under `w` with `x ∈ A` and `x ∉ B`. -/
@[expose] def IsAmbiguous (w : ι → ℕ) (ℱ : Finset (Finset ι)) (x : ι) : Prop :=
  ∃ A ∈ ℱ, ∃ B ∈ ℱ, IsMinWeight w ℱ A ∧ IsMinWeight w ℱ B ∧ x ∈ A ∧ x ∉ B

/-- Definitional unfolding of `PaperLib.IsolationLemma.IsAmbiguous`. -/
lemma isAmbiguous_def (w : ι → ℕ) (ℱ : Finset (Finset ι)) (x : ι) :
    IsAmbiguous w ℱ x =
      (∃ A ∈ ℱ, ∃ B ∈ ℱ, IsMinWeight w ℱ A ∧ IsMinWeight w ℱ B ∧ x ∈ A ∧ x ∉ B) :=
  rfl

/-- Logical characterization of `PaperLib.IsolationLemma.IsAmbiguous`. -/
@[grind =]
theorem isAmbiguous_iff {w : ι → ℕ} {ℱ : Finset (Finset ι)} {x : ι} :
    IsAmbiguous w ℱ x ↔
      ∃ A ∈ ℱ, ∃ B ∈ ℱ, IsMinWeight w ℱ A ∧ IsMinWeight w ℱ B ∧ x ∈ A ∧ x ∉ B :=
  Iff.rfl

instance instDecidableIsAmbiguous [DecidableEq ι] (w : ι → ℕ) (ℱ : Finset (Finset ι))
    (x : ι) : Decidable (IsAmbiguous w ℱ x) :=
  inferInstanceAs
    (Decidable (∃ A ∈ ℱ, ∃ B ∈ ℱ, IsMinWeight w ℱ A ∧ IsMinWeight w ℱ B ∧ x ∈ A ∧ x ∉ B))

/-- If a nonempty family `ℱ` does not have a unique minimum-weight set under `w`, then some
element `x : ι` is ambiguous for `(ℱ, w)`. -/
theorem exists_isAmbiguous_of_not_hasUniqueMinWeight (w : ι → ℕ) {ℱ : Finset (Finset ι)}
    (hℱ : ℱ.Nonempty) (h : ¬ HasUniqueMinWeight w ℱ) :
    ∃ x : ι, IsAmbiguous w ℱ x := by
  classical
  let ℳ := ℱ.filter fun S ↦ ∀ T ∈ ℱ, setWeight w S ≤ setWeight w T
  obtain ⟨S₀, hS₀⟩ := exists_isMinWeight_of_nonempty w hℱ
  have hℳ_ne : ℳ.Nonempty := ⟨S₀, mem_filter.mpr hS₀⟩
  have hℳ_gt : 1 < ℳ.card :=
    lt_of_le_of_ne (card_pos.mpr hℳ_ne) (Ne.symm (by simpa [HasUniqueMinWeight, ℳ] using h))
  obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp hℳ_gt
  rw [mem_filter] at hA hB
  have hex : ∃ x : ι, (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
    by_contra! hcontra
    apply hAB
    ext x
    have h1 := (hcontra x).1
    have h2 := (hcontra x).2
    tauto
  rcases hex with ⟨x, ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩⟩
  · exact ⟨x, A, hA.1, B, hB.1, hA, hB, hxA, hxB⟩
  · exact ⟨x, B, hB.1, A, hA.1, hB, hA, hxB, hxA⟩

/-- For a nonempty family `ℱ`, failure to have a unique minimum-weight set is equivalent to the
existence of an ambiguous element. -/
theorem not_hasUniqueMinWeight_iff_exists_isAmbiguous (w : ι → ℕ) {ℱ : Finset (Finset ι)}
    (hℱ : ℱ.Nonempty) :
    ¬ HasUniqueMinWeight w ℱ ↔ ∃ x : ι, IsAmbiguous w ℱ x := by
  constructor
  · exact exists_isAmbiguous_of_not_hasUniqueMinWeight w hℱ
  · rintro ⟨x, A, _, B, _, hA, hB, hxA, hxB⟩ huniq
    rw [hasUniqueMinWeight_iff_existsUnique] at huniq
    obtain ⟨S, _, hS⟩ := huniq
    have hAB : A = B := (hS A hA).trans (hS B hB).symm
    subst hAB
    exact hxB hxA

/-- Combine a weight `v : ℕ` at `x : ι` with a complementary weight assignment
`w₀ : {y : ι // y ≠ x} → ℕ` into a full weight function `ι → ℕ`. -/
@[expose] def extendWeight [DecidableEq ι] (x : ι) (v : ℕ)
    (w₀ : {y : ι // y ≠ x} → ℕ) (y : ι) : ℕ :=
  if h : y = x then v else w₀ ⟨y, h⟩

/-- Definitional unfolding of `PaperLib.IsolationLemma.extendWeight`. -/
lemma extendWeight_def [DecidableEq ι] (x : ι) (v : ℕ) (w₀ : {y : ι // y ≠ x} → ℕ) (y : ι) :
    extendWeight x v w₀ y = if h : y = x then v else w₀ ⟨y, h⟩ :=
  rfl

/-- Evaluating `extendWeight x v w₀` at `x` returns `v`. -/
@[simp, grind =]
theorem extendWeight_self [DecidableEq ι] (x : ι) (v : ℕ) (w₀ : {y : ι // y ≠ x} → ℕ) :
    extendWeight x v w₀ x = v := by
  simp [extendWeight]

/-- Evaluating `extendWeight x v w₀` at `y ≠ x` returns `w₀ ⟨y, h⟩`. -/
@[simp, grind =]
theorem extendWeight_ne [DecidableEq ι] {x y : ι} (h : y ≠ x) (v : ℕ)
    (w₀ : {z : ι // z ≠ x} → ℕ) :
    extendWeight x v w₀ y = w₀ ⟨y, h⟩ := by
  simp [extendWeight, h]

/-- On a subset `S` with `x ∉ S`, `setWeight (extendWeight x v w₀) S` is independent of `v` and
equals `setWeight (extendWeight x 0 w₀) S`. -/
theorem setWeight_extendWeight_of_notMem [DecidableEq ι] (x : ι) (v : ℕ)
    (w₀ : {y : ι // y ≠ x} → ℕ) {S : Finset ι} (hx : x ∉ S) :
    setWeight (extendWeight x v w₀) S = setWeight (extendWeight x 0 w₀) S := by
  refine setWeight_congr fun y hy ↦ ?_
  have hyx : y ≠ x := ne_of_mem_of_not_mem hy hx
  simp [hyx]

/-- On a subset `S` with `x ∈ S`, `setWeight (extendWeight x v w₀) S` splits as
`v + setWeight (extendWeight x 0 w₀) (S.erase x)`. -/
theorem setWeight_extendWeight_of_mem [DecidableEq ι] (x : ι) (v : ℕ)
    (w₀ : {y : ι // y ≠ x} → ℕ) {S : Finset ι} (hx : x ∈ S) :
    setWeight (extendWeight x v w₀) S = v + setWeight (extendWeight x 0 w₀) (S.erase x) := by
  rw [← setWeight_erase_add (extendWeight x v w₀) hx, extendWeight_self,
    setWeight_extendWeight_of_notMem x v w₀ (notMem_erase x S), add_comm]

/-- Threshold characterization of ambiguity at `x`: for fixed complementary weights `w₀`, `x` is
ambiguous under `extendWeight x v w₀` if and only if there exist `A, B ∈ ℱ` with `x ∈ A`,
`x ∉ B`, minimizing `setWeight (extendWeight x 0 w₀) (·.erase x)` on `ℱ_in` and
`setWeight (extendWeight x 0 w₀)` on `ℱ_out` respectively, such that
`v + setWeight (extendWeight x 0 w₀) (A.erase x) = setWeight (extendWeight x 0 w₀) B`. -/
theorem isAmbiguous_extendWeight_iff [DecidableEq ι] (x : ι) (v : ℕ)
    (w₀ : {y : ι // y ≠ x} → ℕ) (ℱ : Finset (Finset ι)) :
    IsAmbiguous (extendWeight x v w₀) ℱ x ↔
      ∃ A ∈ ℱ, ∃ B ∈ ℱ, x ∈ A ∧ x ∉ B ∧
        (∀ A' ∈ ℱ, x ∈ A' →
          setWeight (extendWeight x 0 w₀) (A.erase x) ≤
            setWeight (extendWeight x 0 w₀) (A'.erase x)) ∧
        (∀ B' ∈ ℱ, x ∉ B' →
          setWeight (extendWeight x 0 w₀) B ≤ setWeight (extendWeight x 0 w₀) B') ∧
        v + setWeight (extendWeight x 0 w₀) (A.erase x) = setWeight (extendWeight x 0 w₀) B := by
  constructor
  · rintro ⟨A, hA, B, hB, hAmin, hBmin, hxA, hxB⟩
    refine ⟨A, hA, B, hB, hxA, hxB, ?_, ?_, ?_⟩
    · intro A' hA' hxA'
      have hle := hAmin.2 A' hA'
      rw [setWeight_extendWeight_of_mem x v w₀ hxA,
        setWeight_extendWeight_of_mem x v w₀ hxA'] at hle
      exact Nat.le_of_add_le_add_left hle
    · intro B' hB' hxB'
      have hle := hBmin.2 B' hB'
      rwa [setWeight_extendWeight_of_notMem x v w₀ hxB,
        setWeight_extendWeight_of_notMem x v w₀ hxB'] at hle
    · have heq := isMinWeight_eq_weight hAmin hBmin
      rwa [setWeight_extendWeight_of_mem x v w₀ hxA,
        setWeight_extendWeight_of_notMem x v w₀ hxB] at heq
  · rintro ⟨A, hA, B, hB, hxA, hxB, hminA, hminB, hbal⟩
    refine ⟨A, hA, B, hB, ⟨hA, fun T hT ↦ ?_⟩, ⟨hB, fun T hT ↦ ?_⟩, hxA, hxB⟩
    · rw [setWeight_extendWeight_of_mem x v w₀ hxA]
      by_cases hxT : x ∈ T
      · rw [setWeight_extendWeight_of_mem x v w₀ hxT]
        exact Nat.add_le_add_left (hminA T hT hxT) v
      · rw [setWeight_extendWeight_of_notMem x v w₀ hxT, hbal]
        exact hminB T hT hxT
    · rw [setWeight_extendWeight_of_notMem x v w₀ hxB]
      by_cases hxT : x ∈ T
      · rw [setWeight_extendWeight_of_mem x v w₀ hxT, ← hbal]
        exact Nat.add_le_add_left (hminA T hT hxT) v
      · rw [setWeight_extendWeight_of_notMem x v w₀ hxT]
        exact hminB T hT hxT

/-- Exact threshold equation for ambiguity when both `{A ∈ ℱ | x ∈ A}` and `{B ∈ ℱ | x ∉ B}` are
nonempty: `x` is ambiguous under `extendWeight x v w₀` if and only if
`v + m₁ = m₀`, where `m₁` is the minimum of `setWeight (extendWeight x 0 w₀) (A.erase x)` over
`x ∈ A ∈ ℱ` and `m₀` is the minimum of `setWeight (extendWeight x 0 w₀) B` over `x ∉ B ∈ ℱ`. -/
theorem isAmbiguous_extendWeight_iff_eq_threshold [DecidableEq ι] (x : ι) (v : ℕ)
    (w₀ : {y : ι // y ≠ x} → ℕ) (ℱ : Finset (Finset ι))
    (hin : (ℱ.filter (x ∈ ·)).Nonempty) (hout : (ℱ.filter (x ∉ ·)).Nonempty) :
    IsAmbiguous (extendWeight x v w₀) ℱ x ↔
      v + (ℱ.filter (x ∈ ·)).inf' hin (fun A ↦ setWeight (extendWeight x 0 w₀) (A.erase x)) =
        (ℱ.filter (x ∉ ·)).inf' hout (fun B ↦ setWeight (extendWeight x 0 w₀) B) := by
  let w0 := extendWeight x 0 w₀
  let m₁ := (ℱ.filter (x ∈ ·)).inf' hin fun A ↦ setWeight w0 (A.erase x)
  let m₀ := (ℱ.filter (x ∉ ·)).inf' hout fun B ↦ setWeight w0 B
  rw [isAmbiguous_extendWeight_iff]
  constructor
  · rintro ⟨A, hA, B, hB, hxA, hxB, hminA, hminB, hbal⟩
    have hA_eq : setWeight w0 (A.erase x) = m₁ := by
      refine le_antisymm ?_
        (inf'_le (fun S ↦ setWeight w0 (S.erase x)) (mem_filter.mpr ⟨hA, hxA⟩))
      exact (le_inf'_iff hin _).mpr fun A' hA' ↦
        hminA A' (mem_filter.mp hA').1 (mem_filter.mp hA').2
    have hB_eq : setWeight w0 B = m₀ := by
      refine le_antisymm ?_ (inf'_le (fun S ↦ setWeight w0 S) (mem_filter.mpr ⟨hB, hxB⟩))
      exact (le_inf'_iff hout _).mpr fun B' hB' ↦
        hminB B' (mem_filter.mp hB').1 (mem_filter.mp hB').2
    simpa [w0, m₁, m₀, hA_eq, hB_eq] using hbal
  · intro heq
    obtain ⟨A, hA_mem, hA_val⟩ :=
      exists_mem_eq_inf' hin (fun A ↦ setWeight w0 (A.erase x))
    obtain ⟨B, hB_mem, hB_val⟩ :=
      exists_mem_eq_inf' hout (fun B ↦ setWeight w0 B)
    rw [mem_filter] at hA_mem hB_mem
    refine ⟨A, hA_mem.1, B, hB_mem.1, hA_mem.2, hB_mem.2, ?_, ?_, ?_⟩
    · intro A' hA' hxA'
      change setWeight w0 (A.erase x) ≤ setWeight w0 (A'.erase x)
      rw [← hA_val]
      exact inf'_le _ (mem_filter.mpr ⟨hA', hxA'⟩)
    · intro B' hB' hxB'
      change setWeight w0 B ≤ setWeight w0 B'
      rw [← hB_val]
      exact inf'_le _ (mem_filter.mpr ⟨hB', hxB'⟩)
    · change v + setWeight w0 (A.erase x) = setWeight w0 B
      rw [← hA_val, ← hB_val]
      exact heq

/-- For fixed complementary weights `w₀`, at most one value `v : ℕ` makes `x` ambiguous. -/
theorem eq_of_isAmbiguous_extendWeight [DecidableEq ι] {x : ι} {v₁ v₂ : ℕ}
    {w₀ : {y : ι // y ≠ x} → ℕ} {ℱ : Finset (Finset ι)}
    (h₁ : IsAmbiguous (extendWeight x v₁ w₀) ℱ x)
    (h₂ : IsAmbiguous (extendWeight x v₂ w₀) ℱ x) :
    v₁ = v₂ := by
  rw [isAmbiguous_extendWeight_iff] at h₁ h₂
  rcases h₁ with ⟨A₁, hA₁, B₁, hB₁, hxA₁, hxB₁, hminA₁, hminB₁, hbal₁⟩
  rcases h₂ with ⟨A₂, hA₂, B₂, hB₂, hxA₂, hxB₂, hminA₂, hminB₂, hbal₂⟩
  have hAeq :
      setWeight (extendWeight x 0 w₀) (A₁.erase x) =
        setWeight (extendWeight x 0 w₀) (A₂.erase x) :=
    le_antisymm (hminA₁ A₂ hA₂ hxA₂) (hminA₂ A₁ hA₁ hxA₁)
  have hBeq : setWeight (extendWeight x 0 w₀) B₁ = setWeight (extendWeight x 0 w₀) B₂ :=
    le_antisymm (hminB₁ B₂ hB₂ hxB₂) (hminB₂ B₁ hB₁ hxB₁)
  omega

/-- If two weight functions `w₁, w₂` agree everywhere except possibly at `x`, and `x` is ambiguous
for both `(ℱ, w₁)` and `(ℱ, w₂)`, then `w₁ x = w₂ x`. -/
theorem eq_of_isAmbiguous_of_agree_ne {w₁ w₂ : ι → ℕ} {ℱ : Finset (Finset ι)}
    {x : ι} (hw : ∀ y, y ≠ x → w₁ y = w₂ y) (h₁ : IsAmbiguous w₁ ℱ x)
    (h₂ : IsAmbiguous w₂ ℱ x) :
    w₁ x = w₂ x := by
  classical
  let w₀ : {y : ι // y ≠ x} → ℕ := fun y ↦ w₁ y.val
  have hw₁ : w₁ = extendWeight x (w₁ x) w₀ := by
    funext y
    by_cases hy : y = x
    · subst hy; simp [extendWeight_self]
    · simp [extendWeight_ne hy, w₀]
  have hw₂ : w₂ = extendWeight x (w₂ x) w₀ := by
    funext y
    by_cases hy : y = x
    · subst hy; simp [extendWeight_self]
    · simp [extendWeight_ne hy, w₀, hw y hy]
  rw [hw₁] at h₁
  rw [hw₂] at h₂
  exact eq_of_isAmbiguous_extendWeight h₁ h₂

/-- For fixed complementary weights `w₀`, at most one element of any finite set `S : Finset ℕ`
makes `x` ambiguous. -/
theorem card_filter_isAmbiguous_le_one [DecidableEq ι] (S : Finset ℕ) (x : ι)
    (w₀ : {y : ι // y ≠ x} → ℕ) (ℱ : Finset (Finset ι)) :
    (S.filter fun v ↦ IsAmbiguous (extendWeight x v w₀) ℱ x).card ≤ 1 := by
  refine card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
  rw [mem_filter] at hv₁ hv₂
  exact eq_of_isAmbiguous_extendWeight hv₁.2 hv₂.2

/-- For fixed complementary weights `w₀`, at most one weight value `v ∈ Finset.Icc 1 M` makes `x`
ambiguous. -/
theorem card_filter_Icc_isAmbiguous_le_one [DecidableEq ι] (M : ℕ) (x : ι)
    (w₀ : {y : ι // y ≠ x} → ℕ) (ℱ : Finset (Finset ι)) :
    ((Finset.Icc 1 M).filter fun v ↦ IsAmbiguous (extendWeight x v w₀) ℱ x).card ≤ 1 :=
  card_filter_isAmbiguous_le_one (Finset.Icc 1 M) x w₀ ℱ

end AmbiguityAndThreshold

/-! ### 3. The Mulmuley–Vazirani–Vazirani Isolation Lemma -/

section IsolationLemma

private lemma card_icc_one (M : ℕ) : (Finset.Icc 1 M).card = M := by
  simp [Nat.card_Icc]

private lemma card_fintype_icc_one (M : ℕ) : Fintype.card (Finset.Icc 1 M) = M := by
  rw [Fintype.card_coe, card_icc_one]

private lemma card_fun_icc_one {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) :
    Fintype.card (ι → Finset.Icc 1 M) = M ^ Fintype.card ι := by
  rw [Fintype.card_fun, card_fintype_icc_one]

/-- For each element `x : ι`, at most a `1 / M` fraction of weight assignments
`w : ι → Finset.Icc 1 M` make `x` ambiguous for `ℱ`. -/
theorem card_filter_isAmbiguous_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ)
    (ℱ : Finset (Finset ι)) (x : ι) :
    M * (Finset.univ.filter fun w : ι → Finset.Icc 1 M ↦
        IsAmbiguous (fun y ↦ (w y).val) ℱ x).card ≤
      M ^ Fintype.card ι := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · let split := Equiv.piSplitAt x (fun _ : ι ↦ Finset.Icc 1 M)
    let ambSet := Finset.univ.filter fun w : ι → Finset.Icc 1 M ↦
      IsAmbiguous (fun y ↦ (w y).val) ℱ x
    let pairSet := Finset.univ.filter
      fun p : Finset.Icc 1 M × ({y : ι // y ≠ x} → Finset.Icc 1 M) ↦
        IsAmbiguous (extendWeight x p.fst.val (fun y ↦ (p.snd y).val)) ℱ x
    have heq_pred : ∀ w : ι → Finset.Icc 1 M,
        IsAmbiguous (fun y ↦ (w y).val) ℱ x ↔
          IsAmbiguous (extendWeight x ((split w).fst.val) (fun y ↦ ((split w).snd y).val)) ℱ x := by
      intro w
      have hfun : (fun y ↦ (w y).val) =
          extendWeight x ((split w).fst.val) (fun y ↦ ((split w).snd y).val) := by
        funext y
        by_cases hy : y = x
        · subst hy; simp [split, Equiv.piSplitAt, extendWeight_self]
        · simp [split, Equiv.piSplitAt, extendWeight_ne hy]
      rw [hfun]
    have hcard_eq : ambSet.card = pairSet.card := by
      refine Finset.card_equiv split fun w ↦ ?_
      simp [ambSet, pairSet, heq_pred]
    have hpair_le :
        pairSet.card ≤ Fintype.card ({y : ι // y ≠ x} → Finset.Icc 1 M) := by
      have hsub : pairSet ⊆
          (Finset.univ : Finset ({y : ι // y ≠ x} → Finset.Icc 1 M)).biUnion fun w₀ ↦
            (Finset.univ.filter fun v : Finset.Icc 1 M ↦
              IsAmbiguous (extendWeight x v.val (fun y ↦ (w₀ y).val)) ℱ x).map
              ⟨fun v ↦ (v, w₀), fun a b hab ↦ (Prod.ext_iff.mp hab).1⟩ := by
        intro p hp
        rw [mem_filter] at hp
        refine mem_biUnion.mpr ⟨p.snd, mem_univ _, mem_map.mpr ⟨p.fst, ?_, rfl⟩⟩
        exact mem_filter.mpr ⟨mem_univ _, hp.2⟩
      calc pairSet.card
          ≤ ∑ w₀ : {y : ι // y ≠ x} → Finset.Icc 1 M,
              ((Finset.univ.filter fun v : Finset.Icc 1 M ↦
                IsAmbiguous (extendWeight x v.val (fun y ↦ (w₀ y).val)) ℱ x).map
                ⟨fun v ↦ (v, w₀), fun a b hab ↦ (Prod.ext_iff.mp hab).1⟩).card :=
            (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _w₀ : {y : ι // y ≠ x} → Finset.Icc 1 M, 1 := by
            refine sum_le_sum fun w₀ _ ↦ ?_
            rw [card_map]
            refine card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
            rw [mem_filter] at hv₁ hv₂
            exact Subtype.ext (eq_of_isAmbiguous_extendWeight hv₁.2 hv₂.2)
        _ = Fintype.card ({y : ι // y ≠ x} → Finset.Icc 1 M) := by simp
    have hcard_other :
        M * Fintype.card ({y : ι // y ≠ x} → Finset.Icc 1 M) = M ^ Fintype.card ι := by
      rw [← card_fun_icc_one M, Fintype.card_congr split, Fintype.card_prod,
        card_fintype_icc_one]
    calc M * ambSet.card
        = M * pairSet.card := by rw [hcard_eq]
      _ ≤ M * Fintype.card ({y : ι // y ≠ x} → Finset.Icc 1 M) := Nat.mul_le_mul_left M hpair_le
      _ = M ^ Fintype.card ι := hcard_other

/-- **Mulmuley–Vazirani–Vazirani Isolation Lemma (exact `ℕ` counting bound)**:
for any finite ground type `ι`, bound `M : ℕ`, and nonempty family `ℱ : Finset (Finset ι)`,
at most `(|ι| / M)` of the `M ^ |ι|` weight assignments `w : ι → Finset.Icc 1 M` fail to have a
unique minimum-weight set in `ℱ`. -/
theorem card_not_hasUniqueMinWeight_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ)
    {ℱ : Finset (Finset ι)} (hℱ : ℱ.Nonempty) :
    M * (Finset.univ.filter fun w : ι → Finset.Icc 1 M ↦
        ¬ HasUniqueMinWeight (fun x ↦ (w x).val) ℱ).card ≤
      Fintype.card ι * M ^ Fintype.card ι := by
  have hsub :
      (Finset.univ.filter fun w : ι → Finset.Icc 1 M ↦
        ¬ HasUniqueMinWeight (fun x ↦ (w x).val) ℱ) ⊆
      Finset.univ.biUnion fun x : ι ↦
        Finset.univ.filter fun w : ι → Finset.Icc 1 M ↦ IsAmbiguous (fun y ↦ (w y).val) ℱ x := by
    intro w hw
    rw [mem_filter] at hw
    obtain ⟨x, hx⟩ := exists_isAmbiguous_of_not_hasUniqueMinWeight (fun y ↦ (w y).val) hℱ hw.2
    exact mem_biUnion.mpr ⟨x, mem_univ x, mem_filter.mpr ⟨mem_univ w, hx⟩⟩
  calc M * (Finset.univ.filter fun w : ι → Finset.Icc 1 M ↦
        ¬ HasUniqueMinWeight (fun x ↦ (w x).val) ℱ).card
      ≤ M * ∑ x : ι, (Finset.univ.filter fun w : ι → Finset.Icc 1 M ↦
          IsAmbiguous (fun y ↦ (w y).val) ℱ x).card :=
        Nat.mul_le_mul_left M ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ x : ι, M * (Finset.univ.filter fun w : ι → Finset.Icc 1 M ↦
          IsAmbiguous (fun y ↦ (w y).val) ℱ x).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _x : ι, M ^ Fintype.card ι :=
        sum_le_sum fun x _ ↦ card_filter_isAmbiguous_mul_le M ℱ x
    _ = Fintype.card ι * M ^ Fintype.card ι := by simp

/-- Failure density upper bound in `ℚ≥0`: at most `|ι| / M` of weight functions
`w : ι → Finset.Icc 1 M` fail to isolate a unique minimum-weight set in `ℱ`. -/
theorem dens_not_hasUniqueMinWeight_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ)
    (hM : 0 < M) {ℱ : Finset (Finset ι)} (hℱ : ℱ.Nonempty) :
    (Finset.univ.filter fun w : ι → Finset.Icc 1 M ↦
        ¬ HasUniqueMinWeight (fun x ↦ (w x).val) ℱ).dens ≤
      (Fintype.card ι : ℚ≥0) / M := by
  have hcard_pos : 0 < Fintype.card (ι → Finset.Icc 1 M) := by
    rw [card_fun_icc_one (ι := ι) M]
    exact pow_pos hM _
  rw [Finset.dens_eq_card_div_card,
    div_le_div_iff₀ (by exact_mod_cast hcard_pos) (by exact_mod_cast hM)]
  have hnat := card_not_hasUniqueMinWeight_mul_le M hℱ
  rw [← card_fun_icc_one M] at hnat
  exact_mod_cast (by simpa [Nat.mul_comm] using hnat)

/-- **Mulmuley–Vazirani–Vazirani Isolation Lemma (`ℚ≥0` density form)**:
the density of weight assignments `w : ι → Finset.Icc 1 M` yielding a unique minimum-weight set
in `ℱ` is at least `1 - |ι| / M`. -/
theorem one_sub_le_dens_hasUniqueMinWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ)
    (hM : 0 < M) {ℱ : Finset (Finset ι)} (hℱ : ℱ.Nonempty) :
    1 - (Fintype.card ι : ℚ≥0) / M ≤
      (Finset.univ.filter fun w : ι → Finset.Icc 1 M ↦
        HasUniqueMinWeight (fun x ↦ (w x).val) ℱ).dens := by
  have hsplit := Finset.dens_filter_add_dens_filter_not_eq_dens
    (s := (Finset.univ : Finset (ι → Finset.Icc 1 M)))
    (fun w ↦ HasUniqueMinWeight (fun x ↦ (w x).val) ℱ)
  have hne : Nonempty (ι → Finset.Icc 1 M) := ⟨fun _ ↦ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩⟩
  rw [@Finset.dens_univ _ _ hne] at hsplit
  rw [tsub_le_iff_right, ← hsplit]
  exact add_le_add_right (dens_not_hasUniqueMinWeight_le M hM hℱ) _

/-- **Mulmuley–Vazirani–Vazirani Isolation Lemma (`ℝ` density form)**:
for `0 < M` and nonempty `ℱ : Finset (Finset ι)`, the density of isolating weight functions
`w : ι → Finset.Icc 1 M` is at least `1 - (Fintype.card ι : ℝ) / M`. -/
theorem isolation_lemma_dens {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) (hM : 0 < M)
    {ℱ : Finset (Finset ι)} (hℱ : ℱ.Nonempty) :
    1 - (Fintype.card ι : ℝ) / M ≤
      (Finset.univ.filter fun w : ι → Finset.Icc 1 M ↦
        HasUniqueMinWeight (fun x ↦ (w x).val) ℱ).dens := by
  have hq :
      ((Finset.univ.filter fun w : ι → Finset.Icc 1 M ↦
        ¬ HasUniqueMinWeight (fun x ↦ (w x).val) ℱ).dens : ℝ) ≤
        (Fintype.card ι : ℝ) / M := by
    simpa using (NNRat.cast_le (K := ℝ)).mpr (dens_not_hasUniqueMinWeight_le M hM hℱ)
  have hsplit := Finset.dens_filter_add_dens_filter_not_eq_dens
    (s := (Finset.univ : Finset (ι → Finset.Icc 1 M)))
    (fun w ↦ HasUniqueMinWeight (fun x ↦ (w x).val) ℱ)
  have hne : Nonempty (ι → Finset.Icc 1 M) := ⟨fun _ ↦ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩⟩
  rw [@Finset.dens_univ _ _ hne] at hsplit
  have hsplitR :
      ((Finset.univ.filter fun w : ι → Finset.Icc 1 M ↦
          HasUniqueMinWeight (fun x ↦ (w x).val) ℱ).dens : ℝ) +
        ((Finset.univ.filter fun w : ι → Finset.Icc 1 M ↦
          ¬ HasUniqueMinWeight (fun x ↦ (w x).val) ℱ).dens : ℝ) = 1 := by
    exact_mod_cast hsplit
  linarith

/-! ### 4. Uniform `PMF`, Independent Product `PMF.pi`, and `Fin n` Forms -/

/-- The uniform probability mass function on `Finset.Icc 1 M` when `0 < M`. -/
@[expose] noncomputable def uniformWeightPMF (M : ℕ) (hM : 0 < M) : PMF (Finset.Icc 1 M) :=
  Cslib.Probability.PMF.uniformOfFinset Finset.univ
    ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩, Finset.mem_univ _⟩

/-- Definitional unfolding of `PaperLib.IsolationLemma.uniformWeightPMF`. -/
lemma uniformWeightPMF_def (M : ℕ) (hM : 0 < M) :
    uniformWeightPMF M hM =
      Cslib.Probability.PMF.uniformOfFinset Finset.univ
        ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩, Finset.mem_univ _⟩ :=
  rfl

/-- Every element of `Finset.Icc 1 M` has mass `(M : ℝ≥0∞)⁻¹` under `uniformWeightPMF M hM`. -/
@[simp, grind =]
theorem uniformWeightPMF_apply (M : ℕ) (hM : 0 < M) (v : Finset.Icc 1 M) :
    uniformWeightPMF M hM v = (M : ℝ≥0∞)⁻¹ := by
  simp [uniformWeightPMF_def]

/-- When `[Nonempty (Finset.Icc 1 M)]` is available, `uniformWeightPMF M hM` equals
`Cslib.Probability.PMF.uniformOfFintype (Finset.Icc 1 M)`. -/
theorem uniformWeightPMF_eq_uniformOfFintype (M : ℕ) (hM : 0 < M) [Nonempty (Finset.Icc 1 M)] :
    uniformWeightPMF M hM = Cslib.Probability.PMF.uniformOfFintype (Finset.Icc 1 M) := by
  ext v
  simp [uniformWeightPMF_apply]

/-- The independent product `PMF.pi` of uniform weights on `Finset.Icc 1 M` equals the uniform
distribution on `ι → Finset.Icc 1 M`. -/
theorem pi_uniformOfFintype_Icc_eq (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ)
    [Nonempty (Finset.Icc 1 M)] :
    Cslib.Probability.PMF.pi (fun _ : ι ↦ Cslib.Probability.PMF.uniformOfFintype (Finset.Icc 1 M)) =
      Cslib.Probability.PMF.uniformOfFintype (ι → Finset.Icc 1 M) :=
  Cslib.Probability.PMF.pi_uniformOfFintype

/-- The independent product `PMF.pi` of `uniformWeightPMF M hM` over `ι` equals the uniform
distribution on `ι → Finset.Icc 1 M`. -/
theorem pi_uniformWeightPMF_eq_uniformOfFintype (ι : Type*) [Fintype ι] [DecidableEq ι]
    (M : ℕ) (hM : 0 < M) [Nonempty (Finset.Icc 1 M)] :
    Cslib.Probability.PMF.pi (fun _ : ι ↦ uniformWeightPMF M hM) =
      Cslib.Probability.PMF.uniformOfFintype (ι → Finset.Icc 1 M) := by
  simp only [uniformWeightPMF_eq_uniformOfFintype M hM, pi_uniformOfFintype_Icc_eq]

private lemma toOuterMeasure_uniformOfFintype_filter_eq_dens {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {x | P x}).toReal =
      (Finset.univ.filter P).dens := by
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Finset.dens_eq_card_div_card]
  simp

/-- **Mulmuley–Vazirani–Vazirani Isolation Lemma (`PMF.uniformOfFintype` form)**:
under the uniform distribution on `ι → Finset.Icc 1 M`, a nonempty family `ℱ : Finset (Finset ι)`
has a unique minimum-weight set with probability at least `1 - (Fintype.card ι : ℝ) / M`. -/
theorem isolation_lemma_pmf_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    [Nonempty (Finset.Icc 1 M)] {ℱ : Finset (Finset ι)} (hℱ : ℱ.Nonempty) :
    1 - (Fintype.card ι : ℝ) / M ≤
      ((Cslib.Probability.PMF.uniformOfFintype (ι → Finset.Icc 1 M)).toOuterMeasure
        {w | HasUniqueMinWeight (fun x ↦ (w x).val) ℱ}).toReal := by
  have hM : 0 < M :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Finset.nonempty_Icc.mp (Finset.nonempty_coe_sort.mp inferInstance))
  rw [toOuterMeasure_uniformOfFintype_filter_eq_dens]
  exact isolation_lemma_dens M hM hℱ

/-- **Mulmuley–Vazirani–Vazirani Isolation Lemma (`PMF.pi` of `uniformWeightPMF` form)**:
drawing independent uniform weights `w x ∈ Finset.Icc 1 M` via `PMF.pi` yields a unique
minimum-weight set in `ℱ` with probability at least `1 - (Fintype.card ι : ℝ) / M`. -/
theorem isolation_lemma_pmf_pi {ι : Type*} [Fintype ι] (M : ℕ) (hM : 0 < M)
    {ℱ : Finset (Finset ι)} (hℱ : ℱ.Nonempty) :
    1 - (Fintype.card ι : ℝ) / M ≤
      ((Cslib.Probability.PMF.pi (fun _ : ι ↦ uniformWeightPMF M hM)).toOuterMeasure
        {w | HasUniqueMinWeight (fun x ↦ (w x).val) ℱ}).toReal := by
  classical
  have : Nonempty (Finset.Icc 1 M) := ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩⟩
  rw [pi_uniformWeightPMF_eq_uniformOfFintype ι M hM]
  exact isolation_lemma_pmf_uniform hℱ

/-- **Mulmuley–Vazirani–Vazirani Isolation Lemma (`PMF.pi` of `uniformOfFintype` form)**:
independent uniform coordinate draws via `PMF.pi (fun _ : ι ↦ uniformOfFintype (Finset.Icc 1 M))`
isolate a unique minimum-weight set in `ℱ` with probability at least
`1 - (Fintype.card ι : ℝ) / M`. -/
theorem isolation_lemma_pmf_pi_uniformOfFintype {ι : Type*} [Fintype ι] {M : ℕ}
    [Nonempty (Finset.Icc 1 M)] {ℱ : Finset (Finset ι)} (hℱ : ℱ.Nonempty) :
    1 - (Fintype.card ι : ℝ) / M ≤
      ((Cslib.Probability.PMF.pi
          (fun _ : ι ↦ Cslib.Probability.PMF.uniformOfFintype (Finset.Icc 1 M))).toOuterMeasure
        {w | HasUniqueMinWeight (fun x ↦ (w x).val) ℱ}).toReal := by
  classical
  rw [pi_uniformOfFintype_Icc_eq]
  exact isolation_lemma_pmf_uniform hℱ

/-- **`Fin n` specialization of the Isolation Lemma (independent `PMF.pi` form)**:
for `n M : ℕ` (`0 < M`) and nonempty `ℱ : Finset (Finset (Fin n))`, independent uniform weights
`w : Fin n → Finset.Icc 1 M` isolate a unique minimum-weight set with probability at least
`1 - (n : ℝ) / M`. -/
theorem isolation_lemma_fin (n M : ℕ) (hM : 0 < M) {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.Nonempty) :
    1 - (n : ℝ) / M ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin n ↦ uniformWeightPMF M hM)).toOuterMeasure
        {w | HasUniqueMinWeight (fun x ↦ (w x).val) ℱ}).toReal := by
  simpa [Fintype.card_fin] using isolation_lemma_pmf_pi M hM hℱ

/-- **`Fin n` specialization of the Isolation Lemma (`Finset.dens` form)**:
for `n M : ℕ` (`0 < M`) and nonempty `ℱ : Finset (Finset (Fin n))`, the density of isolating
weight assignments `w : Fin n → Finset.Icc 1 M` is at least `1 - (n : ℝ) / M`. -/
theorem isolation_lemma_fin_dens (n M : ℕ) (hM : 0 < M) {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.Nonempty) :
    1 - (n : ℝ) / M ≤
      (Finset.univ.filter fun w : Fin n → Finset.Icc 1 M ↦
        HasUniqueMinWeight (fun x ↦ (w x).val) ℱ).dens := by
  simpa [Fintype.card_fin] using isolation_lemma_dens M hM hℱ

/-- **`Fin n` specialization of the Isolation Lemma (`PMF.uniformOfFintype` form)**:
for `n M : ℕ` with `[Nonempty (Finset.Icc 1 M)]` and nonempty `ℱ : Finset (Finset (Fin n))`,
uniform weights `w : Fin n → Finset.Icc 1 M` isolate a unique minimum-weight set with probability
at least `1 - (n : ℝ) / M`. -/
theorem isolation_lemma_fin_uniformOfFintype (n M : ℕ) [Nonempty (Finset.Icc 1 M)]
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty) :
    1 - (n : ℝ) / M ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Finset.Icc 1 M)).toOuterMeasure
        {w | HasUniqueMinWeight (fun x ↦ (w x).val) ℱ}).toReal := by
  simpa [Fintype.card_fin] using isolation_lemma_pmf_uniform (M := M) hℱ

end IsolationLemma

/-! ### 5. Non-Degenerate Witnesses -/

section Witnesses

/- Concrete positive witness: on `Fin 2` with `M = 3` and `ℱ = {{0}, {1}, {0, 1}}`, `(1, 2)`
isolates `{0}`, `(1, 1)` fails to isolate, exactly `6` of the `9` weight assignments isolate a
unique minimum-weight set, and the isolation probability is `2 / 3 ≥ 1 / 3 = 1 - 2 / 3`. -/
example :
    let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}
    let wGood : Fin 2 → ℕ := ![1, 2]
    let wBad : Fin 2 → ℕ := ![1, 1]
    ℱ.Nonempty ∧
      HasUniqueMinWeight wGood ℱ ∧
      ¬ HasUniqueMinWeight wBad ℱ ∧
      (Finset.univ.filter fun w : Fin 2 → Finset.Icc 1 3 ↦
        HasUniqueMinWeight (fun x ↦ (w x).val) ℱ).card = 6 ∧
      (1 : ℝ) / 3 ≤
        ((Cslib.Probability.PMF.pi (fun _ : Fin 2 ↦ uniformWeightPMF 3 (by decide))).toOuterMeasure
          {w | HasUniqueMinWeight (fun x ↦ (w x).val) ℱ}).toReal := by
  let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}
  let wGood : Fin 2 → ℕ := ![1, 2]
  let wBad : Fin 2 → ℕ := ![1, 1]
  have hℱ : ℱ.Nonempty := ⟨{0}, by simp [ℱ]⟩
  have hGood : HasUniqueMinWeight wGood ℱ := by
    rw [hasUniqueMinWeight_iff_existsUnique]
    refine ⟨{0}, ⟨by simp [ℱ], fun T hT ↦ ?_⟩, fun T hT ↦ ?_⟩
    · simp only [ℱ, mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl | rfl <;> decide
    · have hmem : T ∈ ℱ := hT.1
      simp only [ℱ, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · rfl
      · have hle := hT.2 {0} (by simp [ℱ])
        exfalso; revert hle; decide
      · have hle := hT.2 {0} (by simp [ℱ])
        exfalso; revert hle; decide
  have hBad : ¬ HasUniqueMinWeight wBad ℱ := by
    rw [not_hasUniqueMinWeight_iff_exists_isAmbiguous wBad hℱ]
    refine ⟨0, {0}, by simp [ℱ], {1}, by simp [ℱ], ?_, ?_, by simp, by decide⟩
    · refine ⟨by simp [ℱ], fun T hT ↦ ?_⟩
      simp only [ℱ, mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl | rfl <;> decide
    · refine ⟨by simp [ℱ], fun T hT ↦ ?_⟩
      simp only [ℱ, mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl | rfl <;> decide
  have hCard :
      (Finset.univ.filter fun w : Fin 2 → Finset.Icc 1 3 ↦
        HasUniqueMinWeight (fun x ↦ (w x).val) ℱ).card = 6 := by
    have hiff : ∀ w : Fin 2 → Finset.Icc 1 3,
        HasUniqueMinWeight (fun x ↦ (w x).val) ℱ ↔ (w 0).val ≠ (w 1).val := by
      intro w
      have h0pos : 0 < (w 0).val := (Finset.mem_Icc.mp (w 0).property).1
      have h1pos : 0 < (w 1).val := (Finset.mem_Icc.mp (w 1).property).1
      have hw01 : setWeight (fun x ↦ (w x).val) {0, 1} = (w 0).val + (w 1).val := by
        rw [setWeight_def, Finset.sum_pair (by decide)]
      rw [hasUniqueMinWeight_iff_existsUnique]
      constructor
      · intro ⟨S, hS, huniq⟩ hEq
        have hmin0 : IsMinWeight (fun x ↦ (w x).val) ℱ {0} := by
          refine ⟨by simp [ℱ], fun T hT ↦ ?_⟩
          simp only [ℱ, mem_insert, mem_singleton] at hT
          rcases hT with rfl | rfl | rfl
          · exact le_rfl
          · simp [setWeight_singleton, hEq]
          · rw [setWeight_singleton, hw01]; omega
        have hmin1 : IsMinWeight (fun x ↦ (w x).val) ℱ {1} := by
          refine ⟨by simp [ℱ], fun T hT ↦ ?_⟩
          simp only [ℱ, mem_insert, mem_singleton] at hT
          rcases hT with rfl | rfl | rfl
          · simp [setWeight_singleton, hEq]
          · exact le_rfl
          · rw [setWeight_singleton, hw01]; omega
        have h01 : ({0} : Finset (Fin 2)) = {1} :=
          (huniq {0} hmin0).trans (huniq {1} hmin1).symm
        exact absurd h01 (by decide)
      · intro hne
        rcases Nat.lt_trichotomy (w 0).val (w 1).val with hlt | heq | hgt
        · refine ⟨{0}, ⟨by simp [ℱ], fun T hT ↦ ?_⟩, fun T hT ↦ ?_⟩
          · simp only [ℱ, mem_insert, mem_singleton] at hT
            rcases hT with rfl | rfl | rfl
            · exact le_rfl
            · simpa [setWeight_singleton] using hlt.le
            · rw [setWeight_singleton, hw01]; omega
          · have hmem := hT.1
            simp only [ℱ, mem_insert, mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl
            · rfl
            · have hle := hT.2 {0} (by simp [ℱ])
              simp only [setWeight_singleton] at hle; omega
            · have hle := hT.2 {0} (by simp [ℱ])
              rw [setWeight_singleton, hw01] at hle; omega
        · exact absurd heq hne
        · refine ⟨{1}, ⟨by simp [ℱ], fun T hT ↦ ?_⟩, fun T hT ↦ ?_⟩
          · simp only [ℱ, mem_insert, mem_singleton] at hT
            rcases hT with rfl | rfl | rfl
            · simpa [setWeight_singleton] using hgt.le
            · exact le_rfl
            · rw [setWeight_singleton, hw01]; omega
          · have hmem := hT.1
            simp only [ℱ, mem_insert, mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl
            · have hle := hT.2 {1} (by simp [ℱ])
              simp only [setWeight_singleton] at hle; omega
            · rfl
            · have hle := hT.2 {1} (by simp [ℱ])
              rw [setWeight_singleton, hw01] at hle; omega
    let e : (Fin 2 → Finset.Icc 1 3) ≃ Finset.Icc 1 3 × Finset.Icc 1 3 :=
      { toFun := fun w ↦ (w 0, w 1)
        invFun := fun p i ↦ if i = 0 then p.1 else p.2
        left_inv := fun w ↦ by funext i; fin_cases i <;> rfl
        right_inv := fun p ↦ by ext <;> rfl }
    have hcard_prod :
        (Finset.univ.filter fun w : Fin 2 → Finset.Icc 1 3 ↦
          HasUniqueMinWeight (fun x ↦ (w x).val) ℱ).card =
        (Finset.univ.filter fun p : Finset.Icc 1 3 × Finset.Icc 1 3 ↦
          p.1.val ≠ p.2.val).card := by
      refine Finset.card_equiv e fun w ↦ ?_
      simp [e, hiff w]
    rw [hcard_prod]
    decide
  have hProb :
      (1 : ℝ) / 3 ≤
        ((Cslib.Probability.PMF.pi (fun _ : Fin 2 ↦ uniformWeightPMF 3 (by decide))).toOuterMeasure
          {w | HasUniqueMinWeight (fun x ↦ (w x).val) ℱ}).toReal := by
    have h := isolation_lemma_fin 2 3 (by decide) hℱ
    norm_num at h ⊢
    exact h
  exact ⟨hℱ, hGood, hBad, hCard, hProb⟩

/- Boundary witness: on `Fin 2` with `M = 1` and `ℱ = {{0}, {1}}`, the sole weight assignment
assigns weight `1` to both `{0}` and `{1}`, so the isolation probability is `0 ≥ 1 - 2 / 1 = -1`. -/
example :
    let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}}
    ℱ.Nonempty ∧
      ((Cslib.Probability.PMF.pi (fun _ : Fin 2 ↦ uniformWeightPMF 1 (by decide))).toOuterMeasure
        {w | HasUniqueMinWeight (fun x ↦ (w x).val) ℱ}).toReal = 0 ∧
      1 - (2 : ℝ) / 1 ≤
        ((Cslib.Probability.PMF.pi (fun _ : Fin 2 ↦ uniformWeightPMF 1 (by decide))).toOuterMeasure
          {w | HasUniqueMinWeight (fun x ↦ (w x).val) ℱ}).toReal := by
  let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}}
  have hℱ : ℱ.Nonempty := ⟨{0}, by simp [ℱ]⟩
  have hZero :
      ((Cslib.Probability.PMF.pi (fun _ : Fin 2 ↦ uniformWeightPMF 1 (by decide))).toOuterMeasure
        {w | HasUniqueMinWeight (fun x ↦ (w x).val) ℱ}).toReal = 0 := by
    have hnone : ∀ w : Fin 2 → Finset.Icc 1 1, ¬ HasUniqueMinWeight (fun x ↦ (w x).val) ℱ := by
      intro w
      rw [not_hasUniqueMinWeight_iff_exists_isAmbiguous _ hℱ]
      have h0 : (w 0).val = 1 := by
        have hp := Finset.mem_Icc.mp (w 0).property
        omega
      have h1 : (w 1).val = 1 := by
        have hp := Finset.mem_Icc.mp (w 1).property
        omega
      refine ⟨0, {0}, by simp [ℱ], {1}, by simp [ℱ], ⟨by simp [ℱ], ?_⟩, ⟨by simp [ℱ], ?_⟩,
        by simp, by decide⟩
      · intro T hT
        simp only [ℱ, mem_insert, mem_singleton] at hT
        rcases hT with rfl | rfl <;> simp [setWeight_singleton, h0, h1]
      · intro T hT
        simp only [ℱ, mem_insert, mem_singleton] at hT
        rcases hT with rfl | rfl <;> simp [setWeight_singleton, h0, h1]
    have hempty :
        {w : Fin 2 → Finset.Icc 1 1 | HasUniqueMinWeight (fun x ↦ (w x).val) ℱ} = ∅ := by
      ext w
      simp [hnone w]
    simp [hempty]
  exact ⟨hℱ, hZero, by linarith⟩

end Witnesses

end PaperLib.IsolationLemma
