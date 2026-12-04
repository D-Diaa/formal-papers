/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.WellQuasiOrder.Higman
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

import PaperLib.Order.WellQuasiOrder.MultisetDickson
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.PWO
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.TFAE

/-!
# Well-Quasi-Orders, Five-Way Characterization, Dickson's Lemma, and Higman's Lemma

This module develops the theory of well-quasi-orders (WQOs), unifying the classical
characterizations and closure theorems of Dickson, Higman, and Nash-Williams:

## Main definitions

- `PaperLib.Order.WellFounded.IsWellQuasiOrder`: transparent abbreviation of Mathlib's
  `WellQuasiOrdered (· ≤ ·)`, with bridges to `WellQuasiOrderedLE` and `Order.IsGoodSeq`.
- `PaperLib.Order.WellFounded.SubwordEmbed`: scattered dominated subword embedding relation on
  `List α`, abbreviating `Order.DominatedSubword` and bridged to `List.SublistForall₂` and
  `List.Sublist`.

## Main results

- `PaperLib.Order.WellFounded.isWQO_five_way_tfae` and pairwise equivalences
  (`isWQO_iff_everySeq_monotoneSubseq`, `isWQO_iff_wellFounded_noInfiniteAntichain`,
  `isWQO_iff_wellFoundedLT_noInfiniteAntichain`, `isWQO_iff_upperSet_finiteBasis`,
  `isWQO_iff_upperSet_eq_iUnion_Ici`, `isWQO_iff_upperSet_acc`, `isWQO_iff_upperSet_dcc`,
  `isWQO_iff_lowerSet_dcc`): five-way characterization of well-quasi-orders on preorders and dual
  descending-chain formulations.
- `PaperLib.Order.WellFounded.isWQO_union`, `PaperLib.Order.WellFounded.isWQO_finset_biUnion`,
  `PaperLib.Order.WellFounded.isWQO_sum`, `PaperLib.Order.WellFounded.isWQO_sigma`,
  `PaperLib.Order.WellFounded.isWQO_image_of_monotone`,
  `PaperLib.Order.WellFounded.isWQO_of_orderEmbedding`,
  `PaperLib.Order.WellFounded.isWQO_iff_of_orderIso`: closure under finite unions, disjoint sums,
  monotone surjections, order embeddings, and order isomorphisms.
- `PaperLib.Order.WellFounded.isWQO_prod`,
  `PaperLib.Order.WellFounded.dicksonLemma_prod_pi_isWQO`,
  `PaperLib.Order.WellFounded.dicksonLemma_fin_fun_isWQO`,
  `PaperLib.Order.WellFounded.dicksonLemma_pi_isWQO`,
  `PaperLib.Order.WellFounded.dicksonLemma_fin_pow_nat`,
  `PaperLib.Order.WellFounded.dicksonLemma_finsupp_nat`,
  `PaperLib.Order.WellFounded.dickson_monomialIdeal_fg`,
  `PaperLib.Order.WellFounded.dickson_monomialIdeal_fg_unique`: Dickson's lemma on finite
  products and exponent vectors, and finite minimal monomial bases for monomial ideals in
  `MvPolynomial (Fin k) R`.
- `PaperLib.Order.WellFounded.nashWilliams_minimalBadSeq`,
  `PaperLib.Order.WellFounded.higmanLemma_subwordEmbed_wqo`,
  `PaperLib.Order.WellFounded.higmanLemma_listSubword_isWQO`,
  `PaperLib.Order.WellFounded.higmanLemma_listSublist_isWQO`: Nash-Williams minimal bad sequence
  lemma and Higman's lemma for arbitrary well-quasi-ordered relations and finite alphabets.
- `PaperLib.Order.WellFounded.isWQO_nat`, `PaperLib.Order.WellFounded.isWQO_finTwo_nat`,
  `PaperLib.Order.WellFounded.isWQO_listSubword_nat`,
  `PaperLib.Order.WellFounded.not_isWQO_orderDual_nat`,
  `PaperLib.Order.WellFounded.not_isWQO_multiset_nat`,
  `PaperLib.Order.WellFounded.multiset_nat_wellFounded_not_isWQO`: concrete WQO instances and
  sharpness counterexamples separating well-foundedness from the WQO property.

## References

* L. E. Dickson, *Finiteness of the odd perfect and primitive abundant numbers with n distinct
  prime factors*, Amer. J. Math. **35** (1913), 413--422.
* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley]
  (2002), 2nd ed., Cambridge University Press, doi:10.1017/CBO9780511809088, ISBN 0-521-78451-4,
  MR1902334.
* [G. Higman, *Ordering by Divisibility in Abstract Algebras*][Higman52] (1952), Proc. London Math.
  Soc. (3) **2**, 326--336, doi:10.1112/plms/s3-2.1.326.
* [C. St. J. A. Nash-Williams, *On well-quasi-ordering finite trees*][Nash-Williams63] (1963),
  Math. Proc. Cambridge Philos. Soc. **59**, 833--835, doi:10.1017/S0305004100003844.
* [D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*][coxlittleoshea1997]
  (1997), 2nd ed., Springer, Ch. 2, §4, ISBN 978-0-387-94680-1.

## Tags

well-quasi-order, Dickson's lemma, Higman's lemma, Nash-Williams minimal bad sequence,
monomial ideal
-/

public section

open Order

namespace PaperLib.Order.WellFounded

/-! ### Section 1: The well-quasi-order predicate -/

/-- A type `α` equipped with a binary relation `≤` is a well-quasi-order (WQO) if every infinite
sequence `f : ℕ → α` contains a good pair `m < n` with `f m ≤ f n`, defined transparently as
Mathlib's `WellQuasiOrdered (· ≤ ·)`. -/
abbrev IsWellQuasiOrder (α : Type*) [LE α] : Prop :=
  WellQuasiOrdered (· ≤ · : α → α → Prop)

/-- Definitional unfolding of `PaperLib.Order.WellFounded.IsWellQuasiOrder`. -/
theorem isWellQuasiOrder_def (α : Type*) [LE α] :
    IsWellQuasiOrder α = ∀ f : ℕ → α, ∃ m n : ℕ, m < n ∧ f m ≤ f n := rfl

/-- Characterization of `PaperLib.Order.WellFounded.IsWellQuasiOrder` by good pairs in every
infinite sequence. -/
theorem isWellQuasiOrder_iff {α : Type*} [LE α] :
    IsWellQuasiOrder α ↔ ∀ f : ℕ → α, ∃ m n : ℕ, m < n ∧ f m ≤ f n := Iff.rfl

/-- `IsWellQuasiOrder α` is equivalent to Mathlib's `WellQuasiOrderedLE α`. -/
theorem isWellQuasiOrder_iff_wellQuasiOrderedLE {α : Type*} [LE α] :
    IsWellQuasiOrder α ↔ WellQuasiOrderedLE α :=
  ⟨fun h ↦ ⟨h⟩, fun h ↦ h.wqo⟩

/-- `IsWellQuasiOrder α` is equivalent to every infinite sequence being a good sequence. -/
theorem isWellQuasiOrder_iff_forall_isGoodSeq {α : Type*} [LE α] :
    IsWellQuasiOrder α ↔ ∀ f : ℕ → α, IsGoodSeq f := by
  simp only [isWellQuasiOrder_iff, isGoodSeq_iff]

/-- Every finite preorder is a well-quasi-order. -/
theorem isWellQuasiOrder_of_finite {α : Type*} [Preorder α] [Finite α] :
    IsWellQuasiOrder α :=
  isWellQuasiOrder_iff_wellQuasiOrderedLE.mpr Finite.to_wellQuasiOrderedLE

/-- Every well-ordered linear order is a well-quasi-order. -/
theorem isWellQuasiOrder_of_wellFoundedLT {α : Type*} [LinearOrder α] [WellFoundedLT α] :
    IsWellQuasiOrder α :=
  isWellQuasiOrder_iff_wellQuasiOrderedLE.mpr inferInstance

/-! ### Section 2: Five-way textbook equivalence on preorders -/

/-- A preorder is a WQO if and only if every infinite sequence admits a monotone subsequence. -/
theorem isWQO_iff_everySeq_monotoneSubseq {α : Type*} [Preorder α] :
    IsWellQuasiOrder α ↔ ∀ f : ℕ → α, ∃ g : ℕ ↪o ℕ, Monotone (f ∘ g) := by
  rw [isWellQuasiOrder_iff_wellQuasiOrderedLE, ← Set.isPWO_univ_iff,
    Set.isPWO_iff_exists_monotone_subseq]
  exact ⟨fun h f ↦ h f (fun _ ↦ Set.mem_univ _), fun h f _ ↦ h f⟩

/-- A preorder is a WQO if and only if its strict order is well-founded and every antichain is
finite. -/
theorem isWQO_iff_wellFounded_noInfiniteAntichain {α : Type*} [Preorder α] :
    IsWellQuasiOrder α ↔
      WellFounded (· < · : α → α → Prop) ∧
        ∀ A : Set α, IsAntichain (· ≤ ·) A → A.Finite := by
  rw [isWellQuasiOrder_iff_wellQuasiOrderedLE, wellQuasiOrderedLE_iff]

/-- Variant of `isWQO_iff_wellFounded_noInfiniteAntichain` using `WellFoundedLT`. -/
theorem isWQO_iff_wellFoundedLT_noInfiniteAntichain {α : Type*} [Preorder α] :
    IsWellQuasiOrder α ↔ WellFoundedLT α ∧ ∀ A : Set α, IsAntichain (· ≤ ·) A → A.Finite := by
  rw [isWellQuasiOrder_iff_wellQuasiOrderedLE, wellQuasiOrderedLE_iff]

/-- Helper constructing a bad sequence inside an upper set with no finite basis. -/
private theorem exists_badSeq_of_no_finiteBasis {α : Type*} [Preorder α] {U : Set α}
    (hno : ∀ B : Finset α, (B : Set α) ⊆ U → ∃ x ∈ U, ∀ b ∈ B, ¬ b ≤ x) :
    ∃ f : ℕ → α, (∀ n, f n ∈ U) ∧ ∀ m n : ℕ, m < n → ¬ f m ≤ f n := by
  classical
  have step : ∀ (n : ℕ) (prev : ∀ k < n, {x : α // x ∈ U}),
      {x : α // x ∈ U ∧ ∀ k (hk : k < n), ¬ (prev k hk).val ≤ x} := by
    intro n prev
    let B : Finset α := (Finset.range n).attach.image fun i ↦
      (prev i.val (Finset.mem_range.mp i.property)).val
    have hBU : (B : Set α) ⊆ U := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact (prev i.val (Finset.mem_range.mp i.property)).property
    have hex := hno B hBU
    refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, ?_⟩
    intro k hk
    apply (Classical.choose_spec hex).2
    rw [Finset.mem_image]
    exact ⟨⟨k, Finset.mem_range.mpr hk⟩, Finset.mem_attach _ _, rfl⟩
  let g : ℕ → {x : α // x ∈ U} := fun n ↦
    Nat.strongRecOn (motive := fun _ ↦ {x : α // x ∈ U}) n
      (fun m prev ↦ ⟨(step m prev).val, (step m prev).property.1⟩)
  have hg_bad : ∀ n, ∀ k < n, ¬ (g k).val ≤ (g n).val := by
    intro n k hk
    have hgn : g n = ⟨(step n (fun i _ ↦ g i)).val, (step n (fun i _ ↦ g i)).property.1⟩ := by
      dsimp [g]
      rw [Nat.strongRecOn_eq]
    rw [hgn]
    exact (step n (fun i _ ↦ g i)).property.2 k hk
  exact ⟨fun n ↦ (g n).val, fun n ↦ (g n).property, fun m n hmn ↦ hg_bad n m hmn⟩

/-- A preorder is a WQO if and only if every upward-closed subset admits a finite generating
basis. -/
theorem isWQO_iff_upperSet_finiteBasis {α : Type*} [Preorder α] :
    IsWellQuasiOrder α ↔
      ∀ U : Set α, IsUpperSet U → ∃ B : Finset α, (B : Set α) ⊆ U ∧ ∀ x ∈ U, ∃ b ∈ B, b ≤ x := by
  constructor
  · -- Step 1: A failure of finite generation builds an infinite bad sequence.
    intro hα U _
    by_contra hno
    push Not at hno
    rcases exists_badSeq_of_no_finiteBasis hno with ⟨f, _, hbad⟩
    rcases hα f with ⟨m, n, hmn, hle⟩
    exact hbad m n hmn hle
  · -- Step 2: Cover the upward closure of the sequence by a finite basis `B` and surpass its
    -- indices.
    intro hbasis f
    let U : Set α := ⋃ k : ℕ, Set.Ici (f k)
    have hU : IsUpperSet U := by
      intro x y hxy hx
      rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩
      exact Set.mem_iUnion.mpr ⟨k, le_trans hk hxy⟩
    rcases hbasis U hU with ⟨B, hBU, hBcov⟩
    have hpick : ∀ b : B, ∃ k : ℕ, f k ≤ b.val := fun b ↦
      Set.mem_iUnion.mp (hBU b.property)
    let idx : B → ℕ := fun b ↦ Classical.choose (hpick b)
    have hidx : ∀ b : B, f (idx b) ≤ b.val := fun b ↦ Classical.choose_spec (hpick b)
    let N : ℕ := B.attach.sup idx
    have hmem : f (N + 1) ∈ U := Set.mem_iUnion.mpr ⟨N + 1, le_rfl⟩
    rcases hBcov (f (N + 1)) hmem with ⟨b, hbB, hble⟩
    let b' : B := ⟨b, hbB⟩
    have hleN : idx b' ≤ N := Finset.le_sup (f := idx) (Finset.mem_attach B b')
    exact ⟨idx b', N + 1, Nat.lt_succ_of_le hleN, le_trans (hidx b') hble⟩

/-- Equivalent form of `isWQO_iff_upperSet_finiteBasis` expressing every upward-closed subset as a
finite union of principal upper sets `Set.Ici b`. -/
theorem isWQO_iff_upperSet_eq_iUnion_Ici {α : Type*} [Preorder α] :
    IsWellQuasiOrder α ↔
      ∀ U : Set α, IsUpperSet U → ∃ B : Finset α, U = ⋃ b ∈ B, Set.Ici b := by
  rw [isWQO_iff_upperSet_finiteBasis]
  constructor
  · intro h U hU
    rcases h U hU with ⟨B, hBU, hBcov⟩
    refine ⟨B, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      rcases hBcov x hx with ⟨b, hb, hbx⟩
      exact Set.mem_iUnion₂.mpr ⟨b, hb, hbx⟩
    · intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨b, hb, hbx⟩
      exact hU hbx (hBU hb)
  · intro h U hU
    rcases h U hU with ⟨B, rfl⟩
    refine ⟨B, ?_, ?_⟩
    · intro b hb
      exact Set.mem_iUnion₂.mpr ⟨b, hb, le_rfl⟩
    · intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨b, hb, hbx⟩
      exact ⟨b, hb, hbx⟩

/-- A preorder is a WQO if and only if every ascending chain of upward-closed subsets stabilizes
(ascending chain condition on upward-closed subsets). -/
theorem isWQO_iff_upperSet_acc {α : Type*} [Preorder α] :
    IsWellQuasiOrder α ↔
      ∀ U : ℕ → Set α, (∀ n, IsUpperSet (U n)) → Monotone U →
        ∃ N : ℕ, ∀ n ≥ N, U n = U N := by
  constructor
  · -- Step 1: Take a finite basis of the union `⋃ n, U n` and stabilize past all basis indices.
    intro hα U hU hmono
    let W : Set α := ⋃ n : ℕ, U n
    have hW : IsUpperSet W := by
      intro x y hxy hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      exact Set.mem_iUnion.mpr ⟨n, hU n hxy hn⟩
    rcases (isWQO_iff_upperSet_finiteBasis.mp hα) W hW with ⟨B, hBW, hBcov⟩
    have hpick : ∀ b : B, ∃ k : ℕ, b.val ∈ U k := fun b ↦ Set.mem_iUnion.mp (hBW b.property)
    let idx : B → ℕ := fun b ↦ Classical.choose (hpick b)
    have hidx : ∀ b : B, b.val ∈ U (idx b) := fun b ↦ Classical.choose_spec (hpick b)
    let N : ℕ := B.attach.sup idx
    refine ⟨N, fun n hn ↦ Set.Subset.antisymm ?_ (hmono hn)⟩
    intro x hx
    rcases hBcov x (Set.mem_iUnion.mpr ⟨n, hx⟩) with ⟨b, hbB, hbx⟩
    let b' : B := ⟨b, hbB⟩
    have hbN : b ∈ U N := hmono (Finset.le_sup (f := idx) (Finset.mem_attach B b')) (hidx b')
    exact hU N hbx hbN
  · -- Step 2: Stabilize the prefix upward closures `⋃ k < n, Ici (f k)` to extract a good pair.
    intro hacc f
    let U : ℕ → Set α := fun n ↦ ⋃ k : ℕ, ⋃ (_ : k < n), Set.Ici (f k)
    have hU : ∀ n, IsUpperSet (U n) := by
      intro n x y hxy hx
      rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩
      rcases Set.mem_iUnion.mp hk with ⟨hkn, hfkx⟩
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkn, le_trans hfkx hxy⟩⟩
    have hmono : Monotone U := by
      intro m n hmn x hx
      rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩
      rcases Set.mem_iUnion.mp hk with ⟨hkm, hfkx⟩
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨lt_of_lt_of_le hkm hmn, hfkx⟩⟩
    rcases hacc U hU hmono with ⟨N, hN⟩
    have hmem : f N ∈ U (N + 1) :=
      Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨Nat.lt_succ_self N, le_rfl⟩⟩
    rw [hN (N + 1) (Nat.le_succ N)] at hmem
    rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
    rcases Set.mem_iUnion.mp hk with ⟨hkN, hfkN⟩
    exact ⟨k, N, hkN, hfkN⟩

/-- Dual form of `isWQO_iff_upperSet_acc`: a preorder is a WQO if and only if `UpperSet α`
(ordered by reverse inclusion in Mathlib) satisfies the descending chain condition. -/
theorem isWQO_iff_upperSet_dcc {α : Type*} [Preorder α] :
    IsWellQuasiOrder α ↔ WellFounded (· < · : UpperSet α → UpperSet α → Prop) := by
  rw [isWQO_iff_upperSet_acc]
  constructor
  · intro hacc
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun f ↦ ?_⟩
    have hstep : ∀ n, (f.1 n : Set α) ⊆ (f.1 (n + 1) : Set α) := fun n ↦
      (f.2 n).le
    have hmono : Monotone (fun n ↦ (f.1 n : Set α)) := monotone_nat_of_le_succ hstep
    rcases hacc (fun n ↦ (f.1 n : Set α)) (fun n ↦ (f.1 n).upper') hmono with ⟨N, hN⟩
    have hlt : f.1 (N + 1) < f.1 N := f.2 N
    have heq : f.1 (N + 1) = f.1 N := SetLike.coe_injective (hN (N + 1) (Nat.le_succ N))
    exact lt_irrefl _ (heq ▸ hlt)
  · intro hwf U hU hmono
    rw [wellFounded_iff_isEmpty_descending_chain] at hwf
    by_contra hnot
    push Not at hnot
    have hstep : ∀ n : ℕ, ∃ m > n, U n ⊂ U m := by
      intro n
      rcases hnot n with ⟨m, hnm, hne⟩
      have hssub : U n ⊂ U m := ssubset_iff_subset_ne.mpr ⟨hmono hnm, hne.symm⟩
      have hlt : n < m := lt_of_le_of_ne hnm (fun h ↦ hne (congrArg U h.symm))
      exact ⟨m, hlt, hssub⟩
    let idx : ℕ → ℕ := Nat.rec 0 (fun _ k ↦ Classical.choose (hstep k))
    have hidx_ssub : ∀ n, U (idx n) ⊂ U (idx (n + 1)) := fun n ↦
      (Classical.choose_spec (hstep (idx n))).2
    let f : ℕ → UpperSet α := fun n ↦ ⟨U (idx n), hU (idx n)⟩
    have hf : ∀ n : ℕ, f (n + 1) < f n := fun n ↦
      UpperSet.coe_ssubset_coe.mp (hidx_ssub n)
    exact hwf.false ⟨f, hf⟩

/-- Dual form of `isWQO_iff_upperSet_acc` for downward-closed subsets: a preorder is a WQO if and
only if every descending chain of lower sets stabilizes. -/
theorem isWQO_iff_lowerSet_dcc {α : Type*} [Preorder α] :
    IsWellQuasiOrder α ↔
      ∀ L : ℕ → Set α, (∀ n, IsLowerSet (L n)) → Antitone L →
        ∃ N : ℕ, ∀ n ≥ N, L n = L N := by
  rw [isWQO_iff_upperSet_acc]
  constructor
  · intro hacc L hL hanti
    have hU : ∀ n, IsUpperSet (L n)ᶜ := fun n ↦ (hL n).compl
    have hmono : Monotone (fun n ↦ (L n)ᶜ) := fun _ _ h ↦ Set.compl_subset_compl.mpr (hanti h)
    rcases hacc (fun n ↦ (L n)ᶜ) hU hmono with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ compl_injective (hN n hn)⟩
  · intro hdcc U hU hmono
    have hL : ∀ n, IsLowerSet (U n)ᶜ := fun n ↦ (hU n).compl
    have hanti : Antitone (fun n ↦ (U n)ᶜ) := fun _ _ h ↦ Set.compl_subset_compl.mpr (hmono h)
    rcases hdcc (fun n ↦ (U n)ᶜ) hL hanti with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ compl_injective (hN n hn)⟩

/-- Five-way textbook equivalence characterizing well-quasi-orders on a preorder. -/
theorem isWQO_five_way_tfae {α : Type*} [Preorder α] :
    List.TFAE [
      IsWellQuasiOrder α,
      ∀ f : ℕ → α, ∃ g : ℕ ↪o ℕ, Monotone (f ∘ g),
      WellFounded (· < · : α → α → Prop) ∧ ∀ A : Set α, IsAntichain (· ≤ ·) A → A.Finite,
      ∀ U : Set α, IsUpperSet U → ∃ B : Finset α, (B : Set α) ⊆ U ∧ ∀ x ∈ U, ∃ b ∈ B, b ≤ x,
      ∀ U : ℕ → Set α, (∀ n, IsUpperSet (U n)) → Monotone U → ∃ N : ℕ, ∀ n ≥ N, U n = U N
    ] := by
  tfae_have 1 ↔ 2 := isWQO_iff_everySeq_monotoneSubseq
  tfae_have 1 ↔ 3 := isWQO_iff_wellFounded_noInfiniteAntichain
  tfae_have 1 ↔ 4 := isWQO_iff_upperSet_finiteBasis
  tfae_have 1 ↔ 5 := isWQO_iff_upperSet_acc
  tfae_finish

/-! ### Section 3: Closure properties, Dickson's lemma, and monomial ideals -/

/-- Helper bridging `IsWellQuasiOrder` on a subtype to `Set.PartiallyWellOrderedOn`. -/
private theorem isWQO_subtype_iff_pwo {α : Type*} [LE α] (s : Set α) :
    IsWellQuasiOrder s ↔ s.PartiallyWellOrderedOn (· ≤ ·) := by
  rw [isWellQuasiOrder_iff, Set.partiallyWellOrderedOn_iff_exists_lt]
  exact ⟨fun h f hf ↦ h (fun n ↦ ⟨f n, hf n⟩), fun h f ↦ h (fun n ↦ (f n).val) (fun n ↦ (f n).2)⟩

/-- The union of two WQO subsets is a WQO subset. -/
theorem isWQO_union {α : Type*} [LE α] {s t : Set α}
    (hs : IsWellQuasiOrder s) (ht : IsWellQuasiOrder t) :
    IsWellQuasiOrder ↥(s ∪ t) := by
  rw [isWQO_subtype_iff_pwo] at hs ht ⊢
  exact hs.union ht

/-- A finite indexed union of WQO subsets is a WQO subset. -/
theorem isWQO_finset_biUnion {ι α : Type*} [LE α] (I : Finset ι) {s : ι → Set α}
    (hs : ∀ i ∈ I, IsWellQuasiOrder (s i)) :
    IsWellQuasiOrder ↥(⋃ i ∈ I, s i) := by
  rw [isWQO_subtype_iff_pwo, Finset.partiallyWellOrderedOn_bUnion]
  intro i hi
  exact (isWQO_subtype_iff_pwo (s i)).mp (hs i hi)

/-- Disjoint union (`Sum`) of two WQOs is a WQO. -/
theorem isWQO_sum {α β : Type*} [LE α] [LE β]
    (hα : IsWellQuasiOrder α) (hβ : IsWellQuasiOrder β) :
    IsWellQuasiOrder (α ⊕ β) := by
  have : WellQuasiOrderedLE α := isWellQuasiOrder_iff_wellQuasiOrderedLE.mp hα
  have : WellQuasiOrderedLE β := isWellQuasiOrder_iff_wellQuasiOrderedLE.mp hβ
  exact isWellQuasiOrder_iff_wellQuasiOrderedLE.mpr inferInstance

/-- Finite disjoint union (`Sigma`) of WQOs is a WQO. -/
theorem isWQO_sigma {ι : Type*} [Finite ι] {α : ι → Type*} [∀ i, LE (α i)]
    (hα : ∀ i, IsWellQuasiOrder (α i)) :
    IsWellQuasiOrder (Σ i, α i) := by
  have : ∀ i, WellQuasiOrderedLE (α i) := fun i ↦
    isWellQuasiOrder_iff_wellQuasiOrderedLE.mp (hα i)
  exact isWellQuasiOrder_iff_wellQuasiOrderedLE.mpr inferInstance

/-- Surjective monotone images preserve well-quasi-orders. -/
theorem isWQO_image_of_monotone {α β : Type*} [Preorder α] [Preorder β] {f : α → β}
    (hf : Monotone f) (hsurj : Function.Surjective f) (hα : IsWellQuasiOrder α) :
    IsWellQuasiOrder β := by
  have : WellQuasiOrderedLE α := isWellQuasiOrder_iff_wellQuasiOrderedLE.mp hα
  exact isWellQuasiOrder_iff_wellQuasiOrderedLE.mpr
    (hf.wellQuasiOrderedLE_of_wellQuasiOrderedLE_of_surjective hsurj)

/-- Well-quasi-orders pull back along order embeddings. -/
theorem isWQO_of_orderEmbedding {α β : Type*} [Preorder α] [Preorder β] (e : α ↪o β)
    (hβ : IsWellQuasiOrder β) : IsWellQuasiOrder α := by
  have : WellQuasiOrderedLE β := isWellQuasiOrder_iff_wellQuasiOrderedLE.mp hβ
  exact isWellQuasiOrder_iff_wellQuasiOrderedLE.mpr e.wellQuasiOrderedLE

/-- Order isomorphisms preserve and reflect well-quasi-orders. -/
theorem isWQO_iff_of_orderIso {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) :
    IsWellQuasiOrder α ↔ IsWellQuasiOrder β :=
  e.wellQuasiOrdered_iff

/-- Binary product of two preordered WQOs is a WQO. -/
theorem isWQO_prod {α β : Type*} [Preorder α] [Preorder β]
    (hα : IsWellQuasiOrder α) (hβ : IsWellQuasiOrder β) :
    IsWellQuasiOrder (α × β) := by
  have : WellQuasiOrderedLE α := isWellQuasiOrder_iff_wellQuasiOrderedLE.mp hα
  have : WellQuasiOrderedLE β := isWellQuasiOrder_iff_wellQuasiOrderedLE.mp hβ
  exact isWellQuasiOrder_iff_wellQuasiOrderedLE.mpr inferInstance

/-- Dickson's lemma for finite dependent products indexed by `Fin k`. -/
theorem dicksonLemma_prod_pi_isWQO {k : ℕ} {α : Fin k → Type*} [∀ i, Preorder (α i)]
    (hα : ∀ i, IsWellQuasiOrder (α i)) :
    IsWellQuasiOrder (∀ i, α i) := by
  have : ∀ i, WellQuasiOrderedLE (α i) := fun i ↦
    isWellQuasiOrder_iff_wellQuasiOrderedLE.mp (hα i)
  exact isWellQuasiOrder_iff_wellQuasiOrderedLE.mpr inferInstance

/-- Dickson's lemma for fixed-arity tuples `Fin k → α`. -/
theorem dicksonLemma_fin_fun_isWQO {k : ℕ} {α : Type*} [Preorder α]
    (hα : IsWellQuasiOrder α) :
    IsWellQuasiOrder (Fin k → α) :=
  dicksonLemma_prod_pi_isWQO (fun _ ↦ hα)

/-- Dickson's lemma for arbitrary finite index types `ι`. -/
theorem dicksonLemma_pi_isWQO {ι : Type*} [Finite ι] {α : ι → Type*} [∀ i, Preorder (α i)]
    (hα : ∀ i, IsWellQuasiOrder (α i)) :
    IsWellQuasiOrder (∀ i, α i) := by
  have : ∀ i, WellQuasiOrderedLE (α i) := fun i ↦
    isWellQuasiOrder_iff_wellQuasiOrderedLE.mp (hα i)
  exact isWellQuasiOrder_iff_wellQuasiOrderedLE.mpr inferInstance

/-- Classical Dickson's lemma on `ℕ ^ k`. -/
theorem dicksonLemma_fin_pow_nat (k : ℕ) : IsWellQuasiOrder (Fin k → ℕ) :=
  dicksonLemma_fin_fun_isWQO isWellQuasiOrder_of_wellFoundedLT

/-- Classical Dickson's lemma on finitely supported exponent vectors `Fin k →₀ ℕ`. -/
theorem dicksonLemma_finsupp_nat (k : ℕ) : IsWellQuasiOrder (Fin k →₀ ℕ) :=
  isWellQuasiOrder_iff_wellQuasiOrderedLE.mpr inferInstance

/-- Dickson's lemma applied to monomial ideals in `k` variables: every monomial ideal in
`MvPolynomial (Fin k) R` is finitely generated and equals the ideal spanned by the finite
antichain `MvPolynomial.minimalMonomialExponents I` of its minimal monomial exponents. -/
theorem dickson_monomialIdeal_fg {k : ℕ} {R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial (Fin k) R)} (hI : MvPolynomial.IsMonomialIdeal I) :
    I.FG ∧ ∃ B : Finset (Fin k →₀ ℕ),
      (B : Set (Fin k →₀ ℕ)) = MvPolynomial.minimalMonomialExponents I ∧
      IsAntichain (· ≤ ·) (B : Set (Fin k →₀ ℕ)) ∧
      I = Ideal.span ((fun α : Fin k →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        (B : Set (Fin k →₀ ℕ))) := by
  classical
  have hfg : I.FG :=
    ⟨(MvPolynomial.minimalMonomialFinset I).image
        (fun α : Fin k →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)), by
      rw [Finset.coe_image]
      exact hI.eq_span_minimalMonomialFinset.symm⟩
  refine ⟨hfg, MvPolynomial.minimalMonomialFinset I, MvPolynomial.coe_minimalMonomialFinset I, ?_,
    hI.eq_span_minimalMonomialFinset⟩
  rw [MvPolynomial.coe_minimalMonomialFinset]
  exact MvPolynomial.isAntichain_minimalMonomialExponents I

/-- Over a nontrivial commutative semiring `R`, the finite antichain `B` of monomial exponents
spanning a monomial ideal `I` in `MvPolynomial (Fin k) R` is unique (`∃! B`). -/
theorem dickson_monomialIdeal_fg_unique {k : ℕ} {R : Type*} [CommSemiring R] [Nontrivial R]
    {I : Ideal (MvPolynomial (Fin k) R)} (hI : MvPolynomial.IsMonomialIdeal I) :
    I.FG ∧ ∃! B : Finset (Fin k →₀ ℕ),
      IsAntichain (· ≤ ·) (B : Set (Fin k →₀ ℕ)) ∧
      I = Ideal.span ((fun α : Fin k →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        (B : Set (Fin k →₀ ℕ))) := by
  obtain ⟨hfg, B, hBeq, hBanti, hBspan⟩ := dickson_monomialIdeal_fg hI
  refine ⟨hfg, B, ⟨hBanti, hBspan⟩, fun B' ⟨hB'anti, hB'span⟩ ↦ Finset.coe_injective ?_⟩
  exact ((hI.eq_minimalMonomialExponents_iff).mpr ⟨hB'anti, hB'span⟩).trans hBeq.symm

/-! ### Section 4: Higman's lemma via Nash-Williams minimal bad sequences -/

/-- The scattered subword-embedding relation on finite words `List α` induced by a binary relation
`r : α → α → Prop`, coinciding transparently with `Order.DominatedSubword r`. -/
abbrev SubwordEmbed {α : Type*} (r : α → α → Prop) : List α → List α → Prop :=
  DominatedSubword r

/-- Explicit disjunctive unfolding of `PaperLib.Order.WellFounded.SubwordEmbed`. -/
theorem subwordEmbed_def {α : Type*} (r : α → α → Prop) (u v : List α) :
    SubwordEmbed r u v ↔
      (u = [] ∧ v = []) ∨
      (∃ (b : α) (v' : List α), v = b :: v' ∧ SubwordEmbed r u v') ∨
      (∃ (a b : α) (u' v' : List α),
        u = a :: u' ∧ v = b :: v' ∧ r a b ∧ SubwordEmbed r u' v') :=
  dominatedSubword_def r u v

/-- Equivalence between `SubwordEmbed` and Mathlib's `List.SublistForall₂`. -/
theorem subwordEmbed_iff_sublistForall₂ {α : Type*} {r : α → α → Prop} {u v : List α} :
    SubwordEmbed r u v ↔ List.SublistForall₂ r u v :=
  dominatedSubword_iff_sublistForall₂

/-- At equality, `SubwordEmbed` coincides with `List.Sublist`. -/
theorem subwordEmbed_eq_iff_sublist {α : Type*} {u v : List α} :
    SubwordEmbed (· = ·) u v ↔ List.Sublist u v :=
  dominatedSubword_eq_iff_sublist

/-- Nash-Williams's minimal bad sequence lemma: whenever a binary relation `r` admits a bad
sequence, for any rank function `rk : α → ℕ` there exists a bad sequence `g` whose `n`-th term
minimizes `rk` among all bad sequences agreeing with `g` on indices `< n`. -/
theorem nashWilliams_minimalBadSeq {α : Type*} (r : α → α → Prop) (rk : α → ℕ)
    (hbad : ∃ f : ℕ → α, ∀ m n : ℕ, m < n → ¬ r (f m) (f n)) :
    ∃ g : ℕ → α,
      (∀ m n : ℕ, m < n → ¬ r (g m) (g n)) ∧
      ∀ (n : ℕ) (h : ℕ → α), (∀ m < n, h m = g m) →
        (∀ m k : ℕ, m < k → ¬ r (h m) (h k)) → rk (g n) ≤ rk (h n) := by
  have hbad' : ∃ f : ℕ → α, IsBadSeq r f := by
    rcases hbad with ⟨f, hf⟩
    exact ⟨f, fun _ _ hmn ↦ hf _ _ hmn⟩
  obtain ⟨g, hgbad, hgmin⟩ := exists_minimal_measure_isBadSeq rk hbad'
  refine ⟨g, fun m n hmn ↦ hgbad hmn, fun n h hagree hhbad ↦ ?_⟩
  by_contra hlt
  have hlt' : rk (h n) < rk (g n) := Nat.lt_of_not_ge hlt
  exact hgmin n h hagree hlt' (fun _ _ hmk ↦ hhbad _ _ hmk)

/-- Higman's lemma for arbitrary well-quasi-ordered relations, proved directly via Nash-Williams's
minimal bad sequence argument on word length. -/
theorem higmanLemma_subwordEmbed_wqo {α : Type*} {r : α → α → Prop} (hr : WellQuasiOrdered r) :
    WellQuasiOrdered (SubwordEmbed r) := by
  -- Step 1: Assume a bad sequence exists and pick a length-minimal bad sequence `g`.
  by_contra hnot
  have hbad : ∃ f : ℕ → List α, ∀ m n : ℕ, m < n → ¬ SubwordEmbed r (f m) (f n) := by
    by_contra hall
    push Not at hall
    exact hnot hall
  obtain ⟨g, hgbad, hgmin⟩ := nashWilliams_minimalBadSeq (SubwordEmbed r) List.length hbad
  -- Step 2: Every `g n` is nonempty; split off heads `a n` and extract an `r`-increasing `φ`.
  have hne : ∀ n, g n ≠ [] := by
    intro n hnil
    have hgood : SubwordEmbed r (g n) (g (n + 1)) := by
      rw [hnil]
      exact dominatedSubword_nil_left r (g (n + 1))
    exact hgbad n (n + 1) (Nat.lt_succ_self n) hgood
  let a : ℕ → α := fun n ↦ (g n).head (hne n)
  let t : ℕ → List α := fun n ↦ (g n).tail
  have hcons : ∀ n, a n :: t n = g n := fun n ↦ List.cons_head_tail (hne n)
  obtain ⟨φ, hφ_rel⟩ := hr.exists_strictMono_subseq a
  have ht_bad : ∀ i j : ℕ, i < j → ¬ SubwordEmbed r (t (φ i)) (t (φ j)) := by
    intro i j hij hsub
    have hgood : SubwordEmbed r (g (φ i)) (g (φ j)) := by
      rw [← hcons (φ i), ← hcons (φ j)]
      exact DominatedSubword.cons₂ (hφ_rel hij) hsub
    exact hgbad (φ i) (φ j) (φ.strictMono hij) hgood
  -- Step 3: Splice `g` below `φ 0` with `t ∘ φ` from `φ 0` onward, contradicting minimality.
  let h : ℕ → List α := fun k ↦ if k < φ 0 then g k else t (φ (k - φ 0))
  have hagree : ∀ m < φ 0, h m = g m := fun m hm ↦
    ite_eq_left_iff.mpr (fun hnot ↦ absurd hm hnot)
  have hhbad : ∀ m k : ℕ, m < k → ¬ SubwordEmbed r (h m) (h k) := by
    intro m k hmk
    by_cases hk : k < φ 0
    · have hm : m < φ 0 := lt_trans hmk hk
      simpa only [h, hm, hk, ↓reduceIte] using hgbad m k hmk
    · by_cases hm : m < φ 0
      · simp only [h, hm, hk, ↓reduceIte]
        intro hsub
        have hgood : SubwordEmbed r (g m) (g (φ (k - φ 0))) := by
          rw [← hcons (φ (k - φ 0))]
          exact DominatedSubword.cons_right (a (φ (k - φ 0))) hsub
        have hm_lt : m < φ (k - φ 0) :=
          lt_of_lt_of_le hm (φ.strictMono.monotone (Nat.zero_le _))
        exact hgbad m (φ (k - φ 0)) hm_lt hgood
      · simp only [h, hm, hk, ↓reduceIte]
        have hlt_sub : m - φ 0 < k - φ 0 := by omega
        exact ht_bad (m - φ 0) (k - φ 0) hlt_sub
  have hle : (g (φ 0)).length ≤ (h (φ 0)).length := hgmin (φ 0) h hagree hhbad
  have hh0 : h (φ 0) = t (φ 0) := by
    simp only [h, lt_irrefl, ↓reduceIte, Nat.sub_self]
  rw [hh0, ← hcons (φ 0), List.length_cons] at hle
  omega

/-- Higman's lemma: if `α` is a WQO under `≤`, then `SubwordEmbed (· ≤ ·)` is well-quasi-ordered
on `List α`. -/
theorem higmanLemma_listSubword_isWQO {α : Type*} [LE α] (hα : IsWellQuasiOrder α) :
    WellQuasiOrdered (SubwordEmbed (· ≤ · : α → α → Prop)) :=
  higmanLemma_subwordEmbed_wqo hα

/-- Finite-alphabet Higman's lemma for the scattered sublist relation `List.Sublist`. -/
theorem higmanLemma_listSublist_isWQO {α : Type*} [Finite α] :
    WellQuasiOrdered (List.Sublist : List α → List α → Prop) := by
  intro f
  obtain ⟨m, n, hmn, hsub⟩ :=
    higmanLemma_subwordEmbed_wqo (Finite.wellQuasiOrdered (· = · : α → α → Prop)) f
  exact ⟨m, n, hmn, subwordEmbed_eq_iff_sublist.mp hsub⟩

/-! ### Section 5: Concrete instances and counterexamples -/

/-- The natural numbers `ℕ` form a well-quasi-order under `≤`. -/
theorem isWQO_nat : IsWellQuasiOrder ℕ :=
  isWellQuasiOrder_of_wellFoundedLT

/-- The product `Fin 2 → ℕ` is a well-quasi-order by Dickson's lemma. -/
theorem isWQO_finTwo_nat : IsWellQuasiOrder (Fin 2 → ℕ) :=
  dicksonLemma_fin_pow_nat 2

/-- Finite words `List ℕ` over `ℕ` are well-quasi-ordered under `SubwordEmbed (· ≤ ·)`. -/
theorem isWQO_listSubword_nat :
    WellQuasiOrdered (SubwordEmbed (· ≤ · : ℕ → ℕ → Prop)) :=
  higmanLemma_listSubword_isWQO isWQO_nat

-- Concrete positive and negative subword-embedding examples on `List ℕ`.
example : SubwordEmbed (· ≤ · : ℕ → ℕ → Prop) [1, 3] [0, 2, 5] :=
  DominatedSubword.cons_right 0
    (DominatedSubword.cons₂ (by omega)
      (DominatedSubword.cons₂ (by omega) DominatedSubword.nil))

example : ¬ SubwordEmbed (· ≤ · : ℕ → ℕ → Prop) [4, 1] [2, 5] := by
  simp only [dominatedSubword_cons_cons_iff, dominatedSubword_nil_right_iff, and_true,
    List.cons_ne_nil, or_false, and_false]
  decide

/-- The order dual `ℕᵒᵈ` has no infinite antichains (it is linearly ordered) yet is not a
well-quasi-order because `<` is not well-founded. -/
theorem not_isWQO_orderDual_nat : ¬ IsWellQuasiOrder ℕᵒᵈ := by
  rw [isWellQuasiOrder_iff_wellQuasiOrderedLE]
  exact not_wellQuasiOrderedLE_orderDual_nat

/-- The multiset order `Multiset ℕ` is well-founded under `<` yet fails to be a well-quasi-order
because the singletons `{n}` form an infinite antichain. -/
theorem not_isWQO_multiset_nat : ¬ IsWellQuasiOrder (Multiset ℕ) := by
  rw [isWellQuasiOrder_iff_wellQuasiOrderedLE]
  exact Multiset.not_wellQuasiOrderedLE_nat

/-- Separation of well-foundedness and well-quasi-ordering on `Multiset ℕ`. -/
theorem multiset_nat_wellFounded_not_isWQO :
    WellFounded (· < · : Multiset ℕ → Multiset ℕ → Prop) ∧
      ¬ IsWellQuasiOrder (Multiset ℕ) :=
  ⟨Multiset.strictSubmultiset_wellFounded ℕ, not_isWQO_multiset_nat⟩

end PaperLib.Order.WellFounded
