/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Disjointed

import Mathlib.Order.Lattice.Nat

/-!
# First-Appearance Birth Levels and Disjointification of Set Sequences

Given a sequence of sets `S : ℕ → Set α`, every element `x` of the countable union `⋃ k, S k`
possesses a unique earliest index at which it enters the sequence. Stratifying `⋃ k, S k` by this
first-appearance stage decomposes the union into the pairwise disjoint layers
`{x | PaperLib.Set.IsBornAt S n x} = disjointed S n` while preserving all finite partial unions
`⋃ n ≤ N, S n`.

This module defines the pointwise first-appearance predicate `PaperLib.Set.IsBornAt` and the
totalized first-appearance function `PaperLib.Set.birthIndex` (taking value `0` outside
`⋃ k, S k`), establishes their preimage invariance, non-degeneracy on nontrivial types, existence,
minimality, uniqueness, exact value characterizations, and antitonicity under termwise subset
inclusion, and identifies the birth-level strata with `disjointed`, all proved under standard Lean
axioms.

## Main definitions

- `PaperLib.Set.IsBornAt`: predicate stating that `x` first appears in a set sequence
  `S : ℕ → Set α` at index `n`.
- `PaperLib.Set.birthIndex`: least index `k : ℕ` with `x ∈ S k` when `x ∈ ⋃ k, S k`, and `0`
  otherwise.

## Main results

- `PaperLib.Set.IsBornAt.eq_of_isBornAt`, `PaperLib.Set.isBornAt_birthIndex`,
  `PaperLib.Set.isBornAt_birthIndex_of_mem_iUnion`, `PaperLib.Set.birthIndex_le`,
  `PaperLib.Set.notMem_of_lt_birthIndex`, `PaperLib.Set.IsBornAt.birthIndex_eq`,
  `PaperLib.Set.existsUnique_isBornAt_iff_mem_iUnion`: uniqueness, existence, and minimality of the
  birth level.
- `PaperLib.Set.isBornAt_iff_mem_iUnion_and_birthIndex_eq`,
  `PaperLib.Set.birthIndex_eq_iff_of_ne_zero`, `PaperLib.Set.birthIndex_eq_zero_iff`,
  `PaperLib.Set.birthIndex_le_birthIndex_of_subset`, `PaperLib.Set.exists_subset_birthIndex_lt`:
  exact value characterizations, antitonicity, and sharpness witness for the union-membership guard
  of `PaperLib.Set.birthIndex`.
- `PaperLib.Set.setOf_isBornAt_eq_disjointed`, `PaperLib.Set.isBornAt_succ_iff_of_monotone`,
  `PaperLib.Set.pairwiseDisjoint_setOf_isBornAt`, `PaperLib.Set.biUnion_le_setOf_isBornAt`,
  `PaperLib.Set.iUnion_setOf_isBornAt`,
  `PaperLib.Set.eq_setOf_isBornAt_of_pairwiseDisjoint_biUnion_le`: identification with
  `disjointed`, layer decompositions of finite and countable unions, and uniqueness of the
  disjointification sequence.

## References

* [P. R. Halmos, *Measure Theory*][halmos1950measure] (1950), Springer-Verlag New York,
  doi:10.1007/978-1-4684-9440-2, ISBN 978-1-4684-9440-2.
* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press,
  ISBN 978-0-12-238440-0.

## Tags

set sequence, birth index, disjointed, stratification, first appearance
-/

public section

namespace PaperLib.Set

open _root_.Set (eq_empty_of_forall_notMem notMem_empty mem_iUnion mem_iUnion₂ empty_subset
  eq_empty_iff_forall_notMem mem_ofPred_eq mem_sdiff mem_inter_iff mem_iInter mem_compl_iff
  iSup_eq_iUnion)

section Defs

variable {α : Type*}

/-- An element `x : α` is born at level `n` in a sequence of sets `S : ℕ → Set α` if `x ∈ S n` and
`x ∉ S m` for every `m < n`. -/
def IsBornAt (S : ℕ → Set α) (n : ℕ) (x : α) : Prop :=
  x ∈ S n ∧ ∀ m < n, x ∉ S m

/-- Logical characterization of `PaperLib.Set.IsBornAt` by membership at `n` and non-membership
below `n`. -/
lemma isBornAt_iff (S : ℕ → Set α) (n : ℕ) (x : α) :
    IsBornAt S n x ↔ x ∈ S n ∧ ∀ m < n, x ∉ S m := by
  rfl

/-- An element born at level `n` in `S` belongs to `S n`. -/
lemma IsBornAt.mem {S : ℕ → Set α} {n : ℕ} {x : α} (h : IsBornAt S n x) : x ∈ S n :=
  h.1

/-- An element born at level `n` in `S` lies outside `S m` for every `m < n`. -/
lemma IsBornAt.notMem_of_lt {S : ℕ → Set α} {n m : ℕ} {x : α} (h : IsBornAt S n x) (hm : m < n) :
    x ∉ S m :=
  h.2 m hm

/-- An element born at some level `n` in `S` belongs to the countable union `⋃ k, S k`. -/
lemma IsBornAt.mem_iUnion {S : ℕ → Set α} {n : ℕ} {x : α} (h : IsBornAt S n x) :
    x ∈ ⋃ k, S k :=
  _root_.Set.mem_iUnion.mpr ⟨n, h.mem⟩

/-- No element is born at any level `n` in the constant sequence of empty sets. -/
@[simp]
lemma not_isBornAt_empty (n : ℕ) (x : α) : ¬ IsBornAt (fun _ ↦ (∅ : Set α)) n x :=
  fun h ↦ notMem_empty x h.mem

/-- The first-appearance birth index of `x` in `S : ℕ → Set α`, equal to the least `k : ℕ` with
`x ∈ S k` when `x ∈ ⋃ k, S k` and `0` when `x ∉ ⋃ k, S k`. -/
noncomputable def birthIndex (S : ℕ → Set α) (x : α) : ℕ :=
  sInf {k : ℕ | x ∈ S k}

/-- If `x ∉ S k` for every `k : ℕ`, then `PaperLib.Set.birthIndex S x = 0`. -/
lemma birthIndex_eq_zero_of_forall_notMem {S : ℕ → Set α} {x : α} (h : ∀ k : ℕ, x ∉ S k) :
    birthIndex S x = 0 := by
  have hs : {k : ℕ | x ∈ S k} = ∅ := eq_empty_of_forall_notMem h
  change sInf {k : ℕ | x ∈ S k} = 0
  rw [hs, Nat.sInf_empty]

/-- For the constant sequence of empty sets, `PaperLib.Set.birthIndex` vanishes identically. -/
@[simp]
lemma birthIndex_empty (x : α) : birthIndex (fun _ ↦ (∅ : Set α)) x = 0 :=
  birthIndex_eq_zero_of_forall_notMem fun _ ↦ notMem_empty x

end Defs

section Preimage

variable {α β : Type*}

/-- Preimage invariance of `PaperLib.Set.IsBornAt` along any map `f : β → α`. -/
@[simp]
lemma isBornAt_preimage_iff (S : ℕ → Set α) (f : β → α) (n : ℕ) (y : β) :
    IsBornAt (fun k ↦ f ⁻¹' S k) n y ↔ IsBornAt S n (f y) := by
  rfl

/-- Preimage invariance of `PaperLib.Set.birthIndex` along any map `f : β → α`. -/
@[simp]
lemma birthIndex_preimage (S : ℕ → Set α) (f : β → α) (y : β) :
    birthIndex (fun k ↦ f ⁻¹' S k) y = birthIndex S (f y) := by
  rfl

end Preimage

section NontrivialWitnesses

/-- On any nontrivial type `α`, there exist a set sequence `S`, a nonzero level `n ≠ 0`, and an
element `x : α` such that `PaperLib.Set.IsBornAt S n x` holds. -/
lemma exists_isBornAt_of_nontrivial (α : Type*) [Nontrivial α] :
    ∃ (S : ℕ → Set α) (n : ℕ) (x : α), n ≠ 0 ∧ IsBornAt S n x := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨fun k ↦ if k = 0 then {a} else {b}, 1, b, one_ne_zero, (isBornAt_iff _ _ _).mpr ⟨rfl, ?_⟩⟩
  intro m hm
  obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
  exact hab.symm

/-- On any nontrivial type `α`, there exist a set sequence `S`, a level `n`, and an element
`x ∈ ⋃ k, S k` such that `PaperLib.Set.IsBornAt S n x` fails. -/
lemma exists_not_isBornAt_of_nontrivial (α : Type*) [Nontrivial α] :
    ∃ (S : ℕ → Set α) (n : ℕ) (x : α), x ∈ (⋃ k, S k) ∧ ¬ IsBornAt S n x := by
  obtain ⟨a, _⟩ := exists_pair_ne α
  exact ⟨fun _ ↦ {a}, 1, a, mem_iUnion.mpr ⟨0, rfl⟩,
    fun h ↦ h.notMem_of_lt Nat.zero_lt_one rfl⟩

end NontrivialWitnesses

section UniquenessAndCharacterization

variable {α : Type*}

/-- At most one index `n : ℕ` can satisfy `PaperLib.Set.IsBornAt S n x`. -/
lemma IsBornAt.eq_of_isBornAt {S : ℕ → Set α} {n m : ℕ} {x : α}
    (hn : IsBornAt S n x) (hm : IsBornAt S m x) : n = m := by
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · exact (hm.notMem_of_lt hlt hn.mem).elim
  · rfl
  · exact (hn.notMem_of_lt hgt hm.mem).elim

/-- Whenever `x ∈ S n`, `x` is born at level `PaperLib.Set.birthIndex S x`. -/
lemma isBornAt_birthIndex {S : ℕ → Set α} {n : ℕ} {x : α} (h : x ∈ S n) :
    IsBornAt S (birthIndex S x) x := by
  rw [isBornAt_iff]
  exact ⟨Nat.sInf_mem (s := {k | x ∈ S k}) ⟨n, h⟩,
    fun _ hm ↦ Nat.notMem_of_lt_sInf (s := {k | x ∈ S k}) hm⟩

/-- Whenever `x ∈ ⋃ k, S k`, `x` is born at level `PaperLib.Set.birthIndex S x`. -/
lemma isBornAt_birthIndex_of_mem_iUnion {S : ℕ → Set α} {x : α} (h : x ∈ ⋃ k, S k) :
    IsBornAt S (birthIndex S x) x :=
  let ⟨_, hn⟩ := mem_iUnion.mp h
  isBornAt_birthIndex hn

/-- Whenever `x ∈ S n`, `PaperLib.Set.birthIndex S x ≤ n`. -/
lemma birthIndex_le {S : ℕ → Set α} {n : ℕ} {x : α} (h : x ∈ S n) :
    birthIndex S x ≤ n :=
  Nat.sInf_le (s := {k | x ∈ S k}) h

/-- Whenever `x ∈ S 0`, `PaperLib.Set.birthIndex S x = 0`. -/
lemma birthIndex_eq_zero_of_mem {S : ℕ → Set α} {x : α} (h : x ∈ S 0) :
    birthIndex S x = 0 :=
  Nat.eq_zero_of_le_zero (birthIndex_le h)

/-- Unconditionally, if `m < PaperLib.Set.birthIndex S x`, then `x ∉ S m`. -/
lemma notMem_of_lt_birthIndex {S : ℕ → Set α} {m : ℕ} {x : α} (hm : m < birthIndex S x) :
    x ∉ S m :=
  Nat.notMem_of_lt_sInf (s := {k | x ∈ S k}) hm

/-- If `x` is born at level `n` in `S`, then `PaperLib.Set.birthIndex S x = n`. -/
lemma IsBornAt.birthIndex_eq {S : ℕ → Set α} {n : ℕ} {x : α} (h : IsBornAt S n x) :
    birthIndex S x = n :=
  (isBornAt_birthIndex h.mem).eq_of_isBornAt h

/-- Whenever `x ∈ S n`, there exists `m ≤ n` at which `x` is born in `S`. -/
lemma exists_isBornAt_of_mem {S : ℕ → Set α} {n : ℕ} {x : α} (h : x ∈ S n) :
    ∃ m ≤ n, IsBornAt S m x :=
  ⟨birthIndex S x, birthIndex_le h, isBornAt_birthIndex h⟩

/-- Whenever `x ∈ S n`, there exists a unique index `m : ℕ` at which `x` is born in `S`. -/
lemma existsUnique_isBornAt_of_mem {S : ℕ → Set α} {n : ℕ} {x : α} (h : x ∈ S n) :
    ∃! m, IsBornAt S m x :=
  ⟨birthIndex S x, isBornAt_birthIndex h, fun _ hm ↦ hm.eq_of_isBornAt (isBornAt_birthIndex h)⟩

/-- There exists a unique index `m : ℕ` at which `x` is born in `S` if and only if
`x ∈ ⋃ k, S k`. -/
lemma existsUnique_isBornAt_iff_mem_iUnion {S : ℕ → Set α} {x : α} :
    (∃! m, IsBornAt S m x) ↔ x ∈ ⋃ k, S k :=
  ⟨fun ⟨_, hm, _⟩ ↦ hm.mem_iUnion,
    fun h ↦ let ⟨_, hn⟩ := mem_iUnion.mp h; existsUnique_isBornAt_of_mem hn⟩

/-- An element `x` is born at level `n` in `S` if and only if `x ∈ ⋃ k, S k` and
`PaperLib.Set.birthIndex S x = n`. -/
lemma isBornAt_iff_mem_iUnion_and_birthIndex_eq {S : ℕ → Set α} {n : ℕ} {x : α} :
    IsBornAt S n x ↔ x ∈ ⋃ k, S k ∧ birthIndex S x = n :=
  ⟨fun h ↦ ⟨h.mem_iUnion, h.birthIndex_eq⟩,
    fun ⟨hx, hbi⟩ ↦ hbi ▸ isBornAt_birthIndex_of_mem_iUnion hx⟩

/-- For any nonzero level `n ≠ 0`, `PaperLib.Set.birthIndex S x = n` holds if and only if `x` is
born at level `n` in `S`. -/
lemma birthIndex_eq_iff_of_ne_zero {S : ℕ → Set α} {n : ℕ} {x : α} (hn : n ≠ 0) :
    birthIndex S x = n ↔ IsBornAt S n x := by
  refine ⟨fun hbi ↦ ?_, IsBornAt.birthIndex_eq⟩
  have hpos : 0 < sInf {k : ℕ | x ∈ S k} := by
    change 0 < birthIndex S x
    rw [hbi]
    exact Nat.pos_of_ne_zero hn
  obtain ⟨_, hk⟩ := Nat.nonempty_of_pos_sInf hpos
  exact hbi ▸ isBornAt_birthIndex hk

/-- The birth index `PaperLib.Set.birthIndex S x` equals `0` if and only if either `x ∈ S 0` or
`x ∉ S k` for every `k : ℕ`. -/
lemma birthIndex_eq_zero_iff {S : ℕ → Set α} {x : α} :
    birthIndex S x = 0 ↔ x ∈ S 0 ∨ ∀ k, x ∉ S k := by
  change sInf {k : ℕ | x ∈ S k} = 0 ↔ x ∈ S 0 ∨ ∀ k, x ∉ S k
  rw [Nat.sInf_eq_zero, eq_empty_iff_forall_notMem]
  rfl

/-- Antitonicity of `PaperLib.Set.birthIndex` under termwise inclusion for elements of `⋃ k, S k`:
if `S k ⊆ T k` for all `k` and `x ∈ ⋃ k, S k`, then
`PaperLib.Set.birthIndex T x ≤ PaperLib.Set.birthIndex S x`. -/
lemma birthIndex_le_birthIndex_of_subset {S T : ℕ → Set α} {x : α}
    (hST : ∀ k, S k ⊆ T k) (hx : x ∈ ⋃ k, S k) :
    birthIndex T x ≤ birthIndex S x :=
  birthIndex_le (hST _ (isBornAt_birthIndex_of_mem_iUnion hx).mem)

/-- Sharpness counterexample showing that union membership `x ∈ ⋃ k, S k` cannot be omitted in
`PaperLib.Set.birthIndex_le_birthIndex_of_subset`: for `S k = ∅` and
`T k = if k = 0 then ∅ else {x}`, we have `S k ⊆ T k` for all `k` yet
`PaperLib.Set.birthIndex S x = 0 < 1 = PaperLib.Set.birthIndex T x`. -/
lemma exists_subset_birthIndex_lt (x : α) :
    ∃ S T : ℕ → Set α, (∀ k, S k ⊆ T k) ∧ birthIndex S x < birthIndex T x := by
  refine ⟨fun _ ↦ ∅, fun k ↦ if k = 0 then ∅ else {x}, fun _ ↦ empty_subset _, ?_⟩
  have h1 : IsBornAt (fun k ↦ if k = 0 then (∅ : Set α) else {x}) 1 x := by
    refine (isBornAt_iff _ _ _).mpr ⟨by simp, fun m hm ↦ ?_⟩
    obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
    simp
  rw [birthIndex_empty, h1.birthIndex_eq]
  exact Nat.zero_lt_one

end UniquenessAndCharacterization

section Disjointed

variable {α : Type*}

/-- The `n`-th first-appearance layer `{x | PaperLib.Set.IsBornAt S n x}` coincides with
`disjointed S n`. -/
lemma setOf_isBornAt_eq_disjointed (S : ℕ → Set α) (n : ℕ) :
    {x | IsBornAt S n x} = disjointed S n := by
  ext x
  simp only [mem_ofPred_eq, isBornAt_iff, disjointed_eq_inter_compl, mem_inter_iff, mem_iInter,
    mem_compl_iff]

/-- The `n`-th first-appearance layer equals the set difference `S n \ ⋃ m < n, S m`. -/
lemma setOf_isBornAt_eq_sdiff_biUnion (S : ℕ → Set α) (n : ℕ) :
    {x | IsBornAt S n x} = S n \ ⋃ m < n, S m := by
  ext x
  simp only [mem_ofPred_eq, isBornAt_iff, mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and]

/-- The `n`-th first-appearance layer equals `S n ∩ ⋂ m < n, (S m)ᶜ`. -/
lemma setOf_isBornAt_eq_inter_biInter_compl (S : ℕ → Set α) (n : ℕ) :
    {x | IsBornAt S n x} = S n ∩ ⋂ m < n, (S m)ᶜ := by
  rw [setOf_isBornAt_eq_disjointed, disjointed_eq_inter_compl]

/-- An element `x` is born at level `n` in `S` if and only if `x ∈ disjointed S n`. -/
lemma isBornAt_iff_mem_disjointed {S : ℕ → Set α} {n : ℕ} {x : α} :
    IsBornAt S n x ↔ x ∈ disjointed S n := by
  rw [← setOf_isBornAt_eq_disjointed, mem_ofPred_eq]

/-- An element `x` is born at level `0` in `S` if and only if `x ∈ S 0`. -/
@[simp]
lemma isBornAt_zero_iff {S : ℕ → Set α} {x : α} :
    IsBornAt S 0 x ↔ x ∈ S 0 :=
  ⟨fun h ↦ h.mem, fun h ↦ (isBornAt_iff _ _ _).mpr ⟨h, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩⟩

/-- The `0`-th first-appearance layer `{x | PaperLib.Set.IsBornAt S 0 x}` equals `S 0`. -/
lemma setOf_isBornAt_zero (S : ℕ → Set α) :
    {x | IsBornAt S 0 x} = S 0 := by
  ext x
  exact isBornAt_zero_iff

/-- For a monotone sequence of sets `S`, `x` is born at level `n + 1` if and only if
`x ∈ S (n + 1)` and `x ∉ S n`. -/
lemma isBornAt_succ_iff_of_monotone {S : ℕ → Set α} {n : ℕ} {x : α} (hS : Monotone S) :
    IsBornAt S (n + 1) x ↔ x ∈ S (n + 1) ∧ x ∉ S n :=
  ⟨fun h ↦ ⟨h.mem, h.notMem_of_lt (Nat.lt_succ_self n)⟩,
    fun ⟨hmem, hnot⟩ ↦ (isBornAt_iff _ _ _).mpr
      ⟨hmem, fun _ hm hmS ↦ hnot (hS (Nat.lt_succ_iff.mp hm) hmS)⟩⟩

/-- For a monotone sequence of sets `S`, the `(n + 1)`-st first-appearance layer equals
`S (n + 1) \ S n`. -/
lemma setOf_isBornAt_succ_of_monotone {S : ℕ → Set α} (hS : Monotone S) (n : ℕ) :
    {x | IsBornAt S (n + 1) x} = S (n + 1) \ S n := by
  ext x
  exact isBornAt_succ_iff_of_monotone hS

/-- The sequence of first-appearance layers `n ↦ {x | PaperLib.Set.IsBornAt S n x}` is pairwise
disjoint. -/
lemma pairwiseDisjoint_setOf_isBornAt (S : ℕ → Set α) :
    Pairwise (Function.onFun Disjoint fun n ↦ {x | IsBornAt S n x}) := by
  simpa only [setOf_isBornAt_eq_disjointed] using disjoint_disjointed S

/-- For every `N : ℕ`, the union of the first-appearance layers up to `N` equals `⋃ n ≤ N, S n`. -/
lemma biUnion_le_setOf_isBornAt (S : ℕ → Set α) (N : ℕ) :
    (⋃ n ≤ N, {x | IsBornAt S n x}) = ⋃ n ≤ N, S n := by
  simpa only [setOf_isBornAt_eq_disjointed, Finset.mem_Iic, partialSups_eq_biSup,
    iSup_eq_iUnion] using biUnion_Iic_disjointed S N

/-- The union of all first-appearance layers `{x | PaperLib.Set.IsBornAt S n x}` equals
`⋃ n, S n`. -/
lemma iUnion_setOf_isBornAt (S : ℕ → Set α) :
    (⋃ n, {x | IsBornAt S n x}) = ⋃ n, S n := by
  simpa only [setOf_isBornAt_eq_disjointed] using iUnion_disjointed

/-- Uniqueness of the disjointification sequence: any pairwise disjoint sequence `D : ℕ → Set α`
whose finite partial unions agree with those of `S` coincides termwise with the first-appearance
layers `{x | PaperLib.Set.IsBornAt S n x}`. -/
lemma eq_setOf_isBornAt_of_pairwiseDisjoint_biUnion_le {S D : ℕ → Set α}
    (hD : Pairwise (Function.onFun Disjoint D))
    (hU : ∀ N, (⋃ n ≤ N, D n) = ⋃ n ≤ N, S n) (n : ℕ) :
    D n = {x | IsBornAt S n x} := by
  have hsups : partialSups D = partialSups S :=
    OrderHom.ext _ _ (funext fun N ↦ by
      simpa only [partialSups_eq_biSup, iSup_eq_iUnion] using hU N)
  rw [setOf_isBornAt_eq_disjointed]
  exact congrFun (disjointed_unique' hD hsups) n

end Disjointed

end PaperLib.Set
