/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.WellQuasiOrder.Higman
public import Mathlib.Order.Preorder.Finsupp
public import Mathlib.Order.UpperLower.CompleteLattice

import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Set.Lattice.Order

/-!
# Minimal Bad Sequences, Dickson's Lemma, and Higman's Subword Lemma

This module develops the classical theory of well-quasi-orders (WQO) under standard Lean axioms,
building on `Mathlib.Order.WellQuasiOrder` and `PaperLib.Order.WellQuasiOrder.Higman` across
four self-contained parts:

1. **Ramsey extraction and fivefold WQO characterization**: infinite Ramsey chain extraction for
   arbitrary binary relations (`PaperLib.Order.WellFounded.ramsey_subseq_of_wqo`) and monotone
   subsequence extraction (`PaperLib.Order.WellFounded.monotoneSubseq_of_wqo`), together with the
   fivefold equivalence `PaperLib.Order.WellFounded.wqo_fivefoldEquivalence_antichainWf_ramsey`
   on any preorder between absence of bad sequences, well-foundedness of `<` with finite
   antichains, finite bases of upper sets, well-foundedness of `UpperSet` under reverse inclusion
   (and ascending-chain stabilization), and existence of monotone subsequences.
2. **Dickson's finite-product lemma**: relation and preorder binary product preservation, finite
   dependent products, finite tuples, finitely supported natural-valued functions, and finite
   multisets over a finite domain.
3. **Nash-Williams minimal bad sequences and Higman's subword lemma**: Nash-Williams minimal bad
   sequence principles along arbitrary well-founded relations and `ℕ`-valued ranks, structural API
   for `List.SublistForall₂`, and Higman's subword lemma for arbitrary `WellQuasiOrdered`
   relations, preorders, finite-alphabet `List.Sublist`, and `Order.DominatedSubword`.
4. **Sharpness and separation counterexamples**: explicit counterexamples establishing tightness of
   well-foundedness, finite-antichain, and finite-domain/finite-alphabet hypotheses on `ℕᵒᵈ`,
   `Multiset ℕ`, `ℕ → ℕ`, and `(List ℕ, <+)`.

## Main results

- `PaperLib.Order.WellFounded.ramsey_subseq_of_wqo`,
  `PaperLib.Order.WellFounded.monotoneSubseq_of_wqo`: infinite Ramsey and monotone subsequence
  extraction from well-quasi-ordered relations and preorders.
- `PaperLib.Order.WellFounded.wqo_fivefoldEquivalence_antichainWf_ramsey`,
  `PaperLib.Order.WellFounded.wqo_iff_wf_and_finiteAntichain`,
  `PaperLib.Order.WellFounded.wqo_iff_forall_upperSet_eq_biUnion_Ici`,
  `PaperLib.Order.WellFounded.wqo_iff_wf_upperSet_lt`,
  `PaperLib.Order.WellFounded.wqo_iff_acc_upperSet`,
  `PaperLib.Order.WellFounded.wqo_iff_forall_monotoneSubseq`: fivefold characterization of WQO
  preorders and its pairwise equivalences.
- `PaperLib.Order.WellFounded.dicksonRelationProd_wqo_preserved`,
  `PaperLib.Order.WellFounded.dicksonBinaryProd_wqo_preserved`,
  `PaperLib.Order.WellFounded.dicksonProduct_wqo_preserved`,
  `PaperLib.Order.WellFounded.dicksonFinFun_wqo_preserved`,
  `PaperLib.Order.WellFounded.nat_wellQuasiOrderedLE`,
  `PaperLib.Order.WellFounded.dicksonFinPowNat_wqo`,
  `PaperLib.Order.WellFounded.dicksonFinsuppNat_wqo`,
  `PaperLib.Order.WellFounded.dicksonMultiset_wqo_of_finite`: Dickson's lemma for finite products,
  finitely supported functions, and finite multisets.
- `PaperLib.Order.WellFounded.nashWilliams_minimalBadSeq_of_wf`,
  `PaperLib.Order.WellFounded.nashWilliams_minimalBadSeq_rank`: Nash-Williams minimal bad
  sequence theorems.
- `PaperLib.Order.WellFounded.sublistForall₂_nil_right_iff`,
  `PaperLib.Order.WellFounded.sublistForall₂_length_le`,
  `PaperLib.Order.WellFounded.sublistForall₂_mono`,
  `PaperLib.Order.WellFounded.sublistForall₂_iff_dominatedSubword`,
  `PaperLib.Order.WellFounded.sublistForall₂_eq_iff_sublist`,
  `PaperLib.Order.WellFounded.higmanSubwordLemma_nashWilliams_wqo`,
  `PaperLib.Order.WellFounded.higmanSubwordLemma_preorder_wqo`,
  `PaperLib.Order.WellFounded.higmanSublist_finiteAlphabet_wqo`,
  `PaperLib.Order.WellFounded.higmanDominatedSubword_wqo`: structural properties of
  `List.SublistForall₂` and Higman's subword lemma.
- `PaperLib.Order.WellFounded.orderDualNat_finiteAntichain_not_wqo`,
  `PaperLib.Order.WellFounded.multisetNat_wf_infiniteAntichain_not_wqo`,
  `PaperLib.Order.WellFounded.natFunNat_not_wqo`,
  `PaperLib.Order.WellFounded.listNat_sublist_not_wqo`,
  `PaperLib.Order.WellFounded.orderDualNat_exists_isBadSeq`: sharpness counterexamples.

## References

* [G. Higman, *Ordering by Divisibility in Abstract Algebras*][Higman52] (1952), Proceedings of the
  London Mathematical Society s3-2(1), 326--336, doi:10.1112/plms/s3-2.1.326.
* [C. St. J. A. Nash-Williams, *On well-quasi-ordering finite trees*][Nash-Williams63] (1963),
  Mathematical Proceedings of the Cambridge Philosophical Society 59(4), 833--835,
  doi:10.1017/s0305004100003844.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), Springer, Ch. 12, Sections 12.1--12.2,
  doi:10.1007/978-3-662-70107-2.

## Tags

well-quasi-order, bad sequence, Dickson's lemma, Nash-Williams minimal bad sequence,
Higman's lemma, upper set, Noetherian poset
-/

public section

open Order (IsBadSeq DominatedSubword wellQuasiOrdered_iff_not_exists_isBadSeq
  dominatedSubword_iff_sublistForall₂ exists_minimal_isBadSeq exists_minimal_measure_isBadSeq)
open scoped List

namespace PaperLib.Order.WellFounded

/-! ### Section 1: Ramsey Extraction and Fivefold WQO Characterization -/

/-- For any `WellQuasiOrdered` binary relation `r` (without reflexivity or transitivity),
every sequence `f : ℕ → α` admits a strictly increasing reindexing `g : ℕ ↪o ℕ` along which
`r (f (g m)) (f (g n))` holds for all `m < n`. -/
theorem ramsey_subseq_of_wqo {α : Type*} {r : α → α → Prop}
    (hr : WellQuasiOrdered r) (f : ℕ → α) :
    ∃ g : ℕ ↪o ℕ, ∀ ⦃m n : ℕ⦄, m < n → r (f (g m)) (f (g n)) :=
  hr.exists_strictMono_subseq f

/-- Every sequence in a well-quasi-ordered preorder admits a monotone subsequence. -/
theorem monotoneSubseq_of_wqo {Q : Type*} [Preorder Q] (hQ : WellQuasiOrderedLE Q)
    (f : ℕ → Q) : ∃ g : ℕ ↪o ℕ, Monotone (f ∘ g) := by
  obtain ⟨g, hg⟩ := ramsey_subseq_of_wqo hQ.wqo f
  refine ⟨g, fun m n hmn ↦ ?_⟩
  rcases hmn.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact hg hlt

/-- Bridge between the absence of `(· ≤ ·)`-bad sequences and `WellQuasiOrderedLE Q`. -/
theorem not_exists_isBadSeq_iff_wellQuasiOrderedLE {Q : Type*} [LE Q] :
    (¬ ∃ f : ℕ → Q, IsBadSeq (· ≤ ·) f) ↔ WellQuasiOrderedLE Q :=
  ((wellQuasiOrderedLE_def Q).trans wellQuasiOrdered_iff_not_exists_isBadSeq).symm

/-- Absence of bad sequences implies existence of a monotone subsequence for every sequence. -/
theorem monotoneSubseq_of_not_exists_isBadSeq {Q : Type*} [Preorder Q]
    (h : ¬ ∃ f : ℕ → Q, IsBadSeq (· ≤ ·) f) :
    ∀ f : ℕ → Q, ∃ g : ℕ ↪o ℕ, Monotone (f ∘ g) :=
  monotoneSubseq_of_wqo (not_exists_isBadSeq_iff_wellQuasiOrderedLE.mp h)

/-- Existence of a monotone subsequence for every sequence rules out bad sequences. -/
theorem not_exists_isBadSeq_of_monotoneSubseq {Q : Type*} [Preorder Q]
    (h : ∀ f : ℕ → Q, ∃ g : ℕ ↪o ℕ, Monotone (f ∘ g)) :
    ¬ ∃ f : ℕ → Q, IsBadSeq (· ≤ ·) f := by
  rintro ⟨f, hf⟩
  obtain ⟨g, hg⟩ := h f
  have h01 : g 0 < g 1 := g.strictMono (by decide)
  exact hf h01 (hg (Nat.zero_le 1))

/-- Absence of bad sequences implies well-foundedness of `<` and finiteness of all antichains. -/
theorem wf_and_finiteAntichain_of_not_exists_isBadSeq {Q : Type*} [Preorder Q]
    (h : ¬ ∃ f : ℕ → Q, IsBadSeq (· ≤ ·) f) :
    WellFounded (· < · : Q → Q → Prop) ∧
      ∀ A : Set Q, IsAntichain (· ≤ ·) A → A.Finite := by
  constructor
  · rw [RelEmbedding.wellFounded_iff_isEmpty]
    refine ⟨fun e ↦ h ⟨fun n ↦ e n, ?_⟩⟩
    intro m n hmn hle
    exact (e.map_rel_iff.mpr hmn).not_ge hle
  · intro A hA
    by_contra hinf
    have hInf : A.Infinite := hinf
    let e : ℕ ↪ A := hInf.natEmbedding
    refine h ⟨fun n ↦ (e n : Q), ?_⟩
    intro m n hmn
    have hne : (e m : Q) ≠ (e n : Q) := fun heq ↦ hmn.ne (e.injective (Subtype.ext heq))
    exact hA (e m).2 (e n).2 hne

/-- In a preorder, a finite subset `B ⊆ U` generates an upper set `U` if and only if
`U = ⋃ b ∈ B, Set.Ici b`. -/
theorem finiteBasis_iff_eq_biUnion_Ici {Q : Type*} [Preorder Q] {U : Set Q}
    (hU : IsUpperSet U) {B : Finset Q} :
    ((B : Set Q) ⊆ U ∧ ∀ x ∈ U, ∃ b ∈ B, b ≤ x) ↔
      U = ⋃ b ∈ B, Set.Ici b := by
  constructor
  · rintro ⟨hsub, hgen⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ici, exists_prop]
    exact ⟨fun hx ↦ hgen x hx, fun ⟨b, hbB, hbx⟩ ↦ hU hbx (hsub hbB)⟩
  · intro heq
    constructor
    · intro b hb
      rw [heq]
      exact Set.mem_biUnion hb le_rfl
    · intro x hx
      rw [heq] at hx
      simpa only [Set.mem_iUnion, Set.mem_Ici, exists_prop] using hx

/-- Minimal-element extraction: well-foundedness of `<` together with finiteness of all
antichains ensures that every upward-closed set admits a finite basis. -/
theorem finiteBasis_of_wf_and_finiteAntichain {Q : Type*} [Preorder Q]
    (hwf : WellFounded (· < · : Q → Q → Prop))
    (hant : ∀ A : Set Q, IsAntichain (· ≤ ·) A → A.Finite) :
    ∀ U : Set Q, IsUpperSet U →
      ∃ B : Finset Q, (B : Set Q) ⊆ U ∧ ∀ x ∈ U, ∃ b ∈ B, b ≤ x := by
  classical
  intro U _
  -- Step 1: extract `<`-minimal elements `M` of `U`, witnessing every `x ∈ U` lies above `M`.
  let M : Set Q := {m ∈ U | ∀ y ∈ U, ¬ y < m}
  have hmin : ∀ x ∈ U, ∃ m ∈ M, m ≤ x := by
    intro x hx
    let S : Set Q := {y ∈ U | y ≤ x}
    have hS : S.Nonempty := ⟨x, hx, le_rfl⟩
    let m : Q := hwf.min S hS
    have hmS : m ∈ S := hwf.min_mem S hS
    refine ⟨m, ⟨hmS.1, fun y hy hymlt ↦ ?_⟩, hmS.2⟩
    exact hwf.not_lt_min S ⟨hy, hymlt.le.trans hmS.2⟩ hymlt
  -- Step 2: quotient `M` by preorder equivalence `a ≤ b ∧ b ≤ a` to form an antichain `A`.
  let eqv : Setoid M :=
    { r := fun a b ↦ (a : Q) ≤ (b : Q) ∧ (b : Q) ≤ (a : Q)
      iseqv :=
        { refl := fun _ ↦ ⟨le_rfl, le_rfl⟩
          symm := fun hab ↦ ⟨hab.2, hab.1⟩
          trans := fun hab hbc ↦ ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩ } }
  let A : Set Q := Set.range (fun c : Quotient eqv ↦ ((Quotient.out c : M) : Q))
  have hA_sub : A ⊆ M := by
    rintro _ ⟨c, rfl⟩
    exact (Quotient.out c).2
  have hA_anti : IsAntichain (· ≤ ·) A := by
    rintro x ⟨c₁, rfl⟩ y ⟨c₂, rfl⟩ hne hle
    have hnotlt : ¬ ((Quotient.out c₁ : M) : Q) < ((Quotient.out c₂ : M) : Q) :=
      (Quotient.out c₂).2.2 _ (Quotient.out c₁).2.1
    have hge : ((Quotient.out c₂ : M) : Q) ≤ ((Quotient.out c₁ : M) : Q) := by
      by_contra hnge
      exact hnotlt (lt_iff_le_not_ge.mpr ⟨hle, hnge⟩)
    have heqc : c₁ = c₂ := by
      rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
      exact Quotient.sound ⟨hle, hge⟩
    exact hne (congrArg (fun c ↦ ((Quotient.out c : M) : Q)) heqc)
  -- Step 3: finiteness of `A` yields the finite generating set `B = A`.
  have hA_fin : A.Finite := hant A hA_anti
  refine ⟨hA_fin.toFinset, ?_, ?_⟩
  · intro b hb
    exact (hA_sub (hA_fin.mem_toFinset.mp hb)).1
  · intro x hx
    obtain ⟨m, hmM, hmx⟩ := hmin x hx
    let c : Quotient eqv := Quotient.mk eqv ⟨m, hmM⟩
    have hrel : eqv.r (Quotient.out c) ⟨m, hmM⟩ := Quotient.exact (Quotient.out_eq c)
    exact ⟨((Quotient.out c : M) : Q), hA_fin.mem_toFinset.mpr ⟨c, rfl⟩, hrel.1.trans hmx⟩

/-- Recursive bad-sequence construction: if a subset `U` fails to admit any finite generating
subset `B ⊆ U`, then one can recursively construct a `(· ≤ ·)`-bad sequence taking values
in `U`. -/
theorem exists_isBadSeq_of_not_finiteBasis {Q : Type*} [Preorder Q] {U : Set Q}
    (hno : ¬ ∃ B : Finset Q, (B : Set Q) ⊆ U ∧ ∀ x ∈ U, ∃ b ∈ B, b ≤ x) :
    ∃ f : ℕ → Q, (∀ n, f n ∈ U) ∧ IsBadSeq (· ≤ ·) f := by
  classical
  -- Step 1: every finite prefix inside `U` omits some element of `U` not above any prefix entry.
  have hex : ∀ s : Finset Q, (s : Set Q) ⊆ U → ∃ x ∈ U, ∀ b ∈ s, ¬ b ≤ x := by
    intro s hs
    by_contra h
    push Not at h
    exact hno ⟨s, hs, h⟩
  let nextSpec (p : {p : List Q // ∀ x ∈ p, x ∈ U}) :=
    Classical.choose_spec
      (hex p.1.toFinset (fun x hx ↦ p.2 x (List.mem_toFinset.mp hx)))
  let next : {p : List Q // ∀ x ∈ p, x ∈ U} → Q := fun p ↦
    Classical.choose (hex p.1.toFinset (fun x hx ↦ p.2 x (List.mem_toFinset.mp hx)))
  have hnext_mem (p) : next p ∈ U := (nextSpec p).1
  have hnext_nle (p) (b : Q) (hb : b ∈ p.1) : ¬ b ≤ next p :=
    (nextSpec p).2 b (List.mem_toFinset.mpr hb)
  -- Step 2: build the prefix chain recursively and verify every strictly earlier entry bounds `f`.
  let chain : ℕ → {p : List Q // ∀ x ∈ p, x ∈ U} :=
    Nat.rec ⟨[], fun _ hx ↦ absurd hx List.not_mem_nil⟩ fun _ st ↦
      ⟨st.1 ++ [next st], fun x hx ↦ by
        rcases List.mem_append.mp hx with h₁ | h₂
        · exact st.2 x h₁
        · rw [List.mem_singleton.mp h₂]
          exact hnext_mem st⟩
  have hmem_of_lt : ∀ {m n : ℕ}, m < n → next (chain m) ∈ (chain n).1 := by
    intro m n hmn
    induction n with
    | zero => exact (Nat.not_lt_zero m hmn).elim
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact List.mem_append_left _ (ih hlt)
      · exact List.mem_append_right _ (List.mem_singleton_self _)
  refine ⟨fun n ↦ next (chain n), fun n ↦ hnext_mem (chain n), ?_⟩
  intro m n hmn
  exact hnext_nle (chain n) (next (chain m)) (hmem_of_lt hmn)

/-- Equivalence between well-foundedness of `(· < ·)` on `UpperSet Q` (which is reverse
inclusion) and ascending-chain stabilization for monotone sequences of upward-closed sets. -/
theorem wellFounded_upperSet_lt_iff_acc {Q : Type*} [Preorder Q] :
    WellFounded (· < · : UpperSet Q → UpperSet Q → Prop) ↔
      ∀ U : ℕ → Set Q, (∀ n, IsUpperSet (U n)) → Monotone U →
        ∃ N, ∀ n ≥ N, U n = U N := by
  constructor
  · -- Step 1: a non-stabilizing ascending chain extracts a strictly descending `UpperSet` chain.
    intro hwf U hU hmono
    by_contra hno
    push Not at hno
    have hstep : ∀ n, ∃ m > n, U n ⊂ U m := by
      intro n
      obtain ⟨m, hnm, hne⟩ := hno n
      have hlt : n < m := lt_of_le_of_ne hnm (by rintro rfl; exact hne rfl)
      exact ⟨m, hlt, lt_of_le_of_ne (hmono hnm) (Ne.symm hne)⟩
    let idx : ℕ → ℕ := Nat.rec 0 fun _ k ↦ Classical.choose (hstep k)
    have hssub : ∀ k, U (idx k) ⊂ U (idx (k + 1)) := fun k ↦
      (Classical.choose_spec (hstep (idx k))).2
    let u : ℕ → UpperSet Q := fun k ↦ ⟨U (idx k), hU (idx k)⟩
    have hdesc : ∀ k, u (k + 1) < u k := fun k ↦
      UpperSet.coe_ssubset_coe.mp (hssub k)
    have hnotwf : ¬ WellFounded (· < · : UpperSet Q → UpperSet Q → Prop) := by
      rw [RelEmbedding.wellFounded_iff_isEmpty]
      refine not_isEmpty_iff.mpr ⟨RelEmbedding.ofMonotone u ?_⟩
      intro a b hab
      induction hab with
      | refl => exact hdesc b
      | step _ ih => exact (hdesc _).trans ih
    exact hnotwf hwf
  · -- Step 2: conversely, any descending `UpperSet` embedding gives a strictly ascending chain.
    intro hacc
    rw [RelEmbedding.wellFounded_iff_isEmpty]
    refine ⟨fun e ↦ ?_⟩
    let U : ℕ → Set Q := fun n ↦ (e n : Set Q)
    have hU : ∀ n, IsUpperSet (U n) := fun n ↦ (e n).upper
    have hmono : Monotone U := by
      intro m n hmn
      rcases hmn.eq_or_lt with rfl | hlt
      · exact Set.Subset.rfl
      · exact (UpperSet.coe_ssubset_coe.mpr (e.map_rel_iff.mpr hlt)).subset
    obtain ⟨N, hN⟩ := hacc U hU hmono
    have hssub : U N ⊂ U (N + 1) :=
      UpperSet.coe_ssubset_coe.mpr (e.map_rel_iff.mpr (Nat.lt_succ_self N))
    exact hssub.ne (hN (N + 1) (Nat.le_succ N)).symm

/-- Finite bases for all upper sets imply ascending-chain stabilization of upper sets. -/
theorem acc_upperSet_of_finiteBasis {Q : Type*} [Preorder Q]
    (hfin : ∀ U : Set Q, IsUpperSet U →
      ∃ B : Finset Q, (B : Set Q) ⊆ U ∧ ∀ x ∈ U, ∃ b ∈ B, b ≤ x) :
    ∀ U : ℕ → Set Q, (∀ n, IsUpperSet (U n)) → Monotone U →
      ∃ N, ∀ n ≥ N, U n = U N := by
  classical
  intro U hU hmono
  have hV : IsUpperSet (⋃ n, U n) := isUpperSet_iUnion hU
  obtain ⟨B, hBsub, hBgen⟩ := hfin (⋃ n, U n) hV
  have hmem : ∀ b : Q, b ∈ B → ∃ k, b ∈ U k := fun b hb ↦
    Set.mem_iUnion.mp (hBsub hb)
  let idx : Q → ℕ := fun b ↦ if hb : b ∈ B then Classical.choose (hmem b hb) else 0
  let N : ℕ := B.sup idx
  have hB_in_UN : ∀ b ∈ B, b ∈ U N := by
    intro b hb
    have hle : idx b ≤ N := Finset.le_sup hb
    have hmem_idx : b ∈ U (idx b) := by
      dsimp only [idx]
      rw [dite_eq_left hb]
      exact Classical.choose_spec (hmem b hb)
    exact hmono hle hmem_idx
  refine ⟨N, fun n hn ↦ Set.Subset.antisymm ?_ (hmono hn)⟩
  intro x hx
  obtain ⟨b, hbB, hbx⟩ := hBgen x (Set.mem_iUnion.mpr ⟨n, hx⟩)
  exact hU N hbx (hB_in_UN b hbB)

/-- Finite bases for all upper sets imply Noetherianity (`WellFounded (· < ·)`) of `UpperSet Q`. -/
theorem wf_upperSet_lt_of_finiteBasis {Q : Type*} [Preorder Q]
    (hfin : ∀ U : Set Q, IsUpperSet U →
      ∃ B : Finset Q, (B : Set Q) ⊆ U ∧ ∀ x ∈ U, ∃ b ∈ B, b ≤ x) :
    WellFounded (· < · : UpperSet Q → UpperSet Q → Prop) :=
  wellFounded_upperSet_lt_iff_acc.mpr (acc_upperSet_of_finiteBasis hfin)

/-- Noetherianity of `UpperSet Q` rules out `(· ≤ ·)`-bad sequences in `Q`. -/
theorem not_exists_isBadSeq_of_wf_upperSet_lt {Q : Type*} [Preorder Q]
    (hwf : WellFounded (· < · : UpperSet Q → UpperSet Q → Prop)) :
    ¬ ∃ f : ℕ → Q, IsBadSeq (· ≤ ·) f := by
  rintro ⟨f, hf⟩
  have hacc := wellFounded_upperSet_lt_iff_acc.mp hwf
  let U : ℕ → Set Q := fun n ↦ ⋃ k : Fin n, Set.Ici (f k)
  have hU : ∀ n, IsUpperSet (U n) := fun n ↦
    isUpperSet_iUnion fun k ↦ IsUpperSet.Ici (f k)
  have hmono : Monotone U := by
    intro m n hmn x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨k.1, lt_of_lt_of_le k.2 hmn⟩, hk⟩
  obtain ⟨N, hN⟩ := hacc U hU hmono
  have hmem : f N ∈ U (N + 1) :=
    Set.mem_iUnion.mpr ⟨⟨N, Nat.lt_succ_self N⟩, le_rfl⟩
  rw [hN (N + 1) (Nat.le_succ N)] at hmem
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
  exact hf k.2 hk

/-- Fivefold characterization of well-quasi-orders on a preorder `Q`:
1. absence of `(· ≤ ·)`-bad sequences,
2. well-foundedness of `<` and finiteness of all antichains,
3. finite basis property for every upward-closed set,
4. Noetherianity of `UpperSet Q` (`WellFounded (· < ·)`),
5. existence of a monotone subsequence for every infinite sequence. -/
theorem wqo_fivefoldEquivalence_antichainWf_ramsey {Q : Type*} [Preorder Q] :
    List.TFAE
      [ ¬ ∃ f : ℕ → Q, IsBadSeq (· ≤ ·) f
      , WellFounded (· < · : Q → Q → Prop) ∧
          ∀ A : Set Q, IsAntichain (· ≤ ·) A → A.Finite
      , ∀ U : Set Q, IsUpperSet U →
          ∃ B : Finset Q, (B : Set Q) ⊆ U ∧ ∀ x ∈ U, ∃ b ∈ B, b ≤ x
      , WellFounded (· < · : UpperSet Q → UpperSet Q → Prop)
      , ∀ f : ℕ → Q, ∃ g : ℕ ↪o ℕ, Monotone (f ∘ g) ] := by
  tfae_have 1 → 2 := wf_and_finiteAntichain_of_not_exists_isBadSeq
  tfae_have 2 → 3 := fun h ↦ finiteBasis_of_wf_and_finiteAntichain h.1 h.2
  tfae_have 3 → 4 := wf_upperSet_lt_of_finiteBasis
  tfae_have 4 → 1 := not_exists_isBadSeq_of_wf_upperSet_lt
  tfae_have 1 → 5 := monotoneSubseq_of_not_exists_isBadSeq
  tfae_have 5 → 1 := not_exists_isBadSeq_of_monotoneSubseq
  tfae_finish

/-- Pairwise equivalence: `WellQuasiOrderedLE Q` iff `<` is well-founded and every antichain
is finite. -/
theorem wqo_iff_wf_and_finiteAntichain {Q : Type*} [Preorder Q] :
    WellQuasiOrderedLE Q ↔
      WellFounded (· < · : Q → Q → Prop) ∧
        ∀ A : Set Q, IsAntichain (· ≤ ·) A → A.Finite :=
  not_exists_isBadSeq_iff_wellQuasiOrderedLE.symm.trans
    (wqo_fivefoldEquivalence_antichainWf_ramsey.out 1 2)

/-- Pairwise equivalence: `WellQuasiOrderedLE Q` iff every upper set has a finite basis
`U = ⋃ b ∈ B, Set.Ici b`. -/
theorem wqo_iff_forall_upperSet_eq_biUnion_Ici {Q : Type*} [Preorder Q] :
    WellQuasiOrderedLE Q ↔
      ∀ U : Set Q, IsUpperSet U → ∃ B : Finset Q, U = ⋃ b ∈ B, Set.Ici b := by
  have h3 : (¬ ∃ f : ℕ → Q, IsBadSeq (· ≤ ·) f) ↔
      ∀ U : Set Q, IsUpperSet U →
        ∃ B : Finset Q, (B : Set Q) ⊆ U ∧ ∀ x ∈ U, ∃ b ∈ B, b ≤ x :=
    wqo_fivefoldEquivalence_antichainWf_ramsey.out 1 3
  rw [← not_exists_isBadSeq_iff_wellQuasiOrderedLE, h3]
  constructor
  · intro h U hU
    obtain ⟨B, hB⟩ := h U hU
    exact ⟨B, (finiteBasis_iff_eq_biUnion_Ici hU).mp hB⟩
  · intro h U hU
    obtain ⟨B, hB⟩ := h U hU
    exact ⟨B, (finiteBasis_iff_eq_biUnion_Ici hU).mpr hB⟩

/-- Pairwise equivalence: `WellQuasiOrderedLE Q` iff `UpperSet Q` is Noetherian. -/
theorem wqo_iff_wf_upperSet_lt {Q : Type*} [Preorder Q] :
    WellQuasiOrderedLE Q ↔ WellFounded (· < · : UpperSet Q → UpperSet Q → Prop) :=
  not_exists_isBadSeq_iff_wellQuasiOrderedLE.symm.trans
    (wqo_fivefoldEquivalence_antichainWf_ramsey.out 1 4)

/-- Pairwise equivalence: `WellQuasiOrderedLE Q` iff every ascending chain of upper sets
stabilizes. -/
theorem wqo_iff_acc_upperSet {Q : Type*} [Preorder Q] :
    WellQuasiOrderedLE Q ↔
      ∀ U : ℕ → Set Q, (∀ n, IsUpperSet (U n)) → Monotone U →
        ∃ N, ∀ n ≥ N, U n = U N :=
  wqo_iff_wf_upperSet_lt.trans wellFounded_upperSet_lt_iff_acc

/-- Pairwise equivalence: `WellQuasiOrderedLE Q` iff every sequence has a monotone
subsequence. -/
theorem wqo_iff_forall_monotoneSubseq {Q : Type*} [Preorder Q] :
    WellQuasiOrderedLE Q ↔ ∀ f : ℕ → Q, ∃ g : ℕ ↪o ℕ, Monotone (f ∘ g) :=
  not_exists_isBadSeq_iff_wellQuasiOrderedLE.symm.trans
    (wqo_fivefoldEquivalence_antichainWf_ramsey.out 1 5)

/-! ### Section 2: Dickson's Finite-Product Lemma -/

/-- Unbundled binary Dickson lemma for arbitrary `WellQuasiOrdered` binary relations (without
reflexivity or transitivity), proved directly via Ramsey subsequence extraction. -/
theorem dicksonRelationProd_wqo_preserved {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (hr : WellQuasiOrdered r) (hs : WellQuasiOrdered s) :
    WellQuasiOrdered (fun a b : α × β ↦ r a.1 b.1 ∧ s a.2 b.2) :=
  hr.prod_rel hs

/-- Binary product preservation of `WellQuasiOrderedLE` for preorders. -/
theorem dicksonBinaryProd_wqo_preserved {α β : Type*} [Preorder α] [Preorder β]
    (hα : WellQuasiOrderedLE α) (hβ : WellQuasiOrderedLE β) :
    WellQuasiOrderedLE (α × β) :=
  ⟨dicksonRelationProd_wqo_preserved hα.wqo hβ.wqo⟩

/-- Dickson's finite-product lemma: any finite dependent product of well-quasi-ordered
preorders is well-quasi-ordered. -/
theorem dicksonProduct_wqo_preserved {ι : Type*} [Finite ι] {α : ι → Type*}
    [∀ i, Preorder (α i)] (hα : ∀ i : ι, WellQuasiOrderedLE (α i)) :
    WellQuasiOrderedLE (∀ i : ι, α i) :=
  @Pi.wellQuasiOrderedLE ι α _ hα _

/-- Dickson's lemma for fixed-length tuples `Fin n → α`. -/
theorem dicksonFinFun_wqo_preserved {n : ℕ} {α : Type*} [Preorder α]
    (hα : WellQuasiOrderedLE α) : WellQuasiOrderedLE (Fin n → α) :=
  dicksonProduct_wqo_preserved (fun _ : Fin n ↦ hα)

/-- Direct proof that `(ℕ, ≤)` is well-quasi-ordered. -/
theorem nat_wellQuasiOrderedLE : WellQuasiOrderedLE ℕ := by
  rw [wqo_iff_wf_and_finiteAntichain]
  refine ⟨wellFounded_lt, fun A hA ↦ ?_⟩
  exact Set.Subsingleton.finite fun x hx y hy ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hA hx hy hne hlt.le
    · exact hA hy hx (Ne.symm hne) hgt.le

/-- Classical Dickson's lemma on `ℕⁿ` (`Fin n → ℕ`). -/
theorem dicksonFinPowNat_wqo (n : ℕ) : WellQuasiOrderedLE (Fin n → ℕ) :=
  dicksonFinFun_wqo_preserved nat_wellQuasiOrderedLE

/-- Dickson's lemma for finitely supported natural-valued functions `ι →₀ ℕ` over a finite
domain `ι`. -/
theorem dicksonFinsuppNat_wqo {ι : Type*} [Finite ι] :
    WellQuasiOrderedLE (ι →₀ ℕ) :=
  @Finsupp.wellQuasiOrderedLE ℕ ι _ _ nat_wellQuasiOrderedLE _

/-- Dickson's lemma for finite multisets `Multiset ι` over a finite alphabet `ι`. -/
theorem dicksonMultiset_wqo_of_finite {ι : Type*} [Finite ι] :
    WellQuasiOrderedLE (Multiset ι) := by
  classical
  have hfin : WellQuasiOrderedLE (ι →₀ ℕ) := dicksonFinsuppNat_wqo
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨i, j, hij, hle⟩ := hfin.wqo (fun n ↦ (Finsupp.orderIsoMultiset (ι := ι)).symm (f n))
  exact ⟨i, j, hij, (Finsupp.orderIsoMultiset (ι := ι)).symm.map_rel_iff.mp hle⟩

/-! ### Section 3: Nash-Williams Minimal Bad Sequence Lemma and Higman's Subword Lemma -/

/-- Nash-Williams (1963) minimal bad sequence lemma for any well-founded relation `lt`:
if an `s`-bad sequence exists, there is an `s`-bad sequence `g` that is `lt`-minimal at every
coordinate among all `s`-bad sequences agreeing with `g` on strictly earlier coordinates. -/
theorem nashWilliams_minimalBadSeq_of_wf {β : Type*} {s lt : β → β → Prop}
    (hwf : WellFounded lt) (hbad : ∃ f : ℕ → β, IsBadSeq s f) :
    ∃ g : ℕ → β, IsBadSeq s g ∧
      ∀ (n : ℕ) (h : ℕ → β), (∀ k < n, h k = g k) → lt (h n) (g n) →
        ¬ IsBadSeq s h :=
  exists_minimal_isBadSeq hwf hbad

/-- Nash-Williams minimal bad sequence lemma specialized to a natural-number rank function
`rank : β → ℕ`. -/
theorem nashWilliams_minimalBadSeq_rank {β : Type*} {s : β → β → Prop} (rank : β → ℕ)
    (hbad : ∃ f : ℕ → β, IsBadSeq s f) :
    ∃ g : ℕ → β, IsBadSeq s g ∧
      ∀ (n : ℕ) (h : ℕ → β), (∀ k < n, h k = g k) → rank (h n) < rank (g n) →
        ¬ IsBadSeq s h :=
  exists_minimal_measure_isBadSeq rank hbad

/-- Only the empty word embeds into the empty word under `List.SublistForall₂`. -/
theorem sublistForall₂_nil_right_iff {α β : Type*} {r : α → β → Prop} {u : List α} :
    List.SublistForall₂ r u [] ↔ u = [] := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact List.SublistForall₂.nil

/-- `List.SublistForall₂` respects word length. -/
theorem sublistForall₂_length_le {α β : Type*} {r : α → β → Prop} {u : List α} {v : List β}
    (h : List.SublistForall₂ r u v) : u.length ≤ v.length := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons _ _ ih => exact Nat.succ_le_succ ih
  | cons_right _ ih => exact ih.trans (Nat.le_succ _)

/-- `List.SublistForall₂` is monotone in the underlying relation. -/
theorem sublistForall₂_mono {α β : Type*} {r s : α → β → Prop}
    (hrs : ∀ ⦃a : α⦄ ⦃b : β⦄, r a b → s a b) {u : List α} {v : List β}
    (h : List.SublistForall₂ r u v) : List.SublistForall₂ s u v := by
  induction h with
  | nil => exact List.SublistForall₂.nil
  | cons hab _ ih => exact List.SublistForall₂.cons (hrs hab) ih
  | cons_right _ ih => exact List.SublistForall₂.cons_right ih

/-- Equivalence between `List.SublistForall₂` and `Order.DominatedSubword`. -/
theorem sublistForall₂_iff_dominatedSubword {α : Type*} {r : α → α → Prop} {u v : List α} :
    List.SublistForall₂ r u v ↔ DominatedSubword r u v :=
  dominatedSubword_iff_sublistForall₂.symm

/-- At equality, `List.SublistForall₂ (· = ·)` coincides with `List.Sublist`. -/
theorem sublistForall₂_eq_iff_sublist {α : Type*} {u v : List α} :
    List.SublistForall₂ (· = ·) u v ↔ u <+ v := by
  rw [List.sublistForall₂_iff]
  constructor
  · rintro ⟨w, hfw, hwv⟩
    have huw : u = w := by
      simpa only [List.forall₂_eq_eq_eq] using hfw
    exact huw ▸ hwv
  · intro huv
    exact ⟨u, List.forall₂_refl u, huv⟩

/-- **Higman's Subword Lemma** via Nash-Williams's minimal bad sequence argument:
for any `WellQuasiOrdered` binary relation `r` (without assuming reflexivity or transitivity),
the scattered dominated subword relation `List.SublistForall₂ r` on `List α` is
`WellQuasiOrdered`. -/
theorem higmanSubwordLemma_nashWilliams_wqo {α : Type*} {r : α → α → Prop}
    (hr : WellQuasiOrdered r) : WellQuasiOrdered (List.SublistForall₂ r) :=
  hr.sublistForall₂

/-- Higman's subword lemma specialized to a well-quasi-ordered preorder. -/
theorem higmanSubwordLemma_preorder_wqo {Q : Type*} [Preorder Q]
    (hQ : WellQuasiOrderedLE Q) :
    WellQuasiOrdered (List.SublistForall₂ (· ≤ · : Q → Q → Prop)) :=
  higmanSubwordLemma_nashWilliams_wqo hQ.wqo

/-- Higman's lemma for ordinary scattered subwords `List.Sublist` over a finite alphabet. -/
theorem higmanSublist_finiteAlphabet_wqo {α : Type*} [Finite α] :
    WellQuasiOrdered (List.Sublist : List α → List α → Prop) :=
  List.wellQuasiOrdered_sublist

/-- Higman's lemma restated for `Order.DominatedSubword`. -/
theorem higmanDominatedSubword_wqo {α : Type*} {r : α → α → Prop}
    (hr : WellQuasiOrdered r) : WellQuasiOrdered (DominatedSubword r) :=
  hr.dominatedSubword

/-! ### Section 4: Sharpness Counterexamples and Sanity Checks -/

/-- Positive WQO theorem on `Fin 2 → ℕ`. -/
theorem finTwoNat_wellQuasiOrderedLE : WellQuasiOrderedLE (Fin 2 → ℕ) :=
  dicksonFinPowNat_wqo 2

/-- Positive WQO theorem on `(List ℕ, List.SublistForall₂ (· ≤ ·))`. -/
theorem listNat_sublistForall₂_wqo :
    WellQuasiOrdered (List.SublistForall₂ (· ≤ · : ℕ → ℕ → Prop)) :=
  higmanSubwordLemma_preorder_wqo nat_wellQuasiOrderedLE

/-- Sharpness counterexample for the well-foundedness condition: `ℕᵒᵈ` has only finite antichains
(it is linearly ordered), yet is not well-quasi-ordered because `(· < ·)` is not
well-founded. -/
theorem orderDualNat_finiteAntichain_not_wqo :
    (∀ A : Set ℕᵒᵈ, IsAntichain (· ≤ ·) A → A.Finite) ∧ ¬ WellQuasiOrderedLE ℕᵒᵈ := by
  constructor
  · intro A hA
    exact Set.Subsingleton.finite fun x hx y hy ↦ by
      by_contra hne
      rcases le_total x y with hle | hge
      · exact hA hx hy hne hle
      · exact hA hy hx (Ne.symm hne) hge
  · intro hQ
    obtain ⟨m, n, hmn, hle⟩ := hQ.wqo (OrderDual.toDual : ℕ → ℕᵒᵈ)
    have : n ≤ m := OrderDual.toDual_le_toDual.mp hle
    omega

/-- Sharpness counterexample for the finite-antichain condition: `Multiset ℕ` is well-founded
under `(· < ·)`, yet possesses the infinite antichain `{ {n} | n : ℕ }` and is therefore not
well-quasi-ordered. -/
theorem multisetNat_wf_infiniteAntichain_not_wqo :
    WellFounded (· < · : Multiset ℕ → Multiset ℕ → Prop) ∧
      (∃ A : Set (Multiset ℕ), IsAntichain (· ≤ ·) A ∧ A.Infinite) ∧
      ¬ WellQuasiOrderedLE (Multiset ℕ) := by
  have hwf : WellFounded (· < · : Multiset ℕ → Multiset ℕ → Prop) := by
    refine Subrelation.wf (r := InvImage (· < ·) Multiset.card) ?_
      (InvImage.wf Multiset.card wellFounded_lt)
    intro s t hst
    exact Multiset.card_lt_card hst
  let f : ℕ → Multiset ℕ := fun n ↦ ({n} : Multiset ℕ)
  have hf_inj : Function.Injective f := fun _ _ hmn ↦ Multiset.singleton_inj.mp hmn
  have hanti : IsAntichain (· ≤ ·) (Set.range f) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne hle
    have hmem : m ∈ ({n} : Multiset ℕ) :=
      Multiset.mem_of_le hle (Multiset.mem_singleton_self m)
    exact hne (congrArg f (Multiset.mem_singleton.mp hmem))
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf_inj
  refine ⟨hwf, ⟨Set.range f, hanti, hinf⟩, ?_⟩
  intro hQ
  exact hinf ((wqo_iff_wf_and_finiteAntichain.mp hQ).2 (Set.range f) hanti)

/-- Sharpness counterexample for `[Finite ι]` in Dickson's lemma: the infinite pointwise product
`ℕ → ℕ` is not well-quasi-ordered, witnessed by the standard indicator sequence
`fun n k ↦ if k = n then 1 else 0`. -/
theorem natFunNat_not_wqo : ¬ WellQuasiOrderedLE (ℕ → ℕ) := by
  intro hQ
  let f : ℕ → (ℕ → ℕ) := fun n k ↦ if k = n then 1 else 0
  obtain ⟨m, n, hmn, hle⟩ := hQ.wqo f
  have hcoord := hle m
  simp only [f, ↓reduceIte, ite_eq_right_iff.mpr fun heq ↦ absurd heq hmn.ne] at hcoord
  omega

/-- Sharpness counterexample for `[Finite α]` in Higman's sublist lemma: `(List ℕ, <+)` is not
well-quasi-ordered, witnessed by the singleton sequence `fun n ↦ [n]`. -/
theorem listNat_sublist_not_wqo :
    ¬ WellQuasiOrdered (List.Sublist : List ℕ → List ℕ → Prop) := by
  intro hQ
  obtain ⟨m, n, hmn, hsub⟩ := hQ (fun k : ℕ ↦ [k])
  have hmem : m ∈ ([n] : List ℕ) := hsub.subset (List.mem_singleton_self m)
  exact hmn.ne (List.mem_singleton.mp hmem)

/-- Non-vacuity theorem for `nashWilliams_minimalBadSeq_of_wf`: `ℕᵒᵈ` admits a
`(· ≤ ·)`-bad sequence. -/
theorem orderDualNat_exists_isBadSeq :
    ∃ f : ℕ → ℕᵒᵈ, IsBadSeq (· ≤ ·) f := by
  refine ⟨OrderDual.toDual, fun m n hmn hle ↦ ?_⟩
  have : n ≤ m := OrderDual.toDual_le_toDual.mp hle
  omega

-- Concrete sanity checks for dominated subwords, Noetherianity of `UpperSet ℕ`,
-- and finite-alphabet multisets and subwords over `Bool`.
example : List.SublistForall₂ (· ≤ · : ℕ → ℕ → Prop) [1, 4] [0, 2, 3, 5] := by
  refine List.SublistForall₂.cons_right ?_
  refine List.SublistForall₂.cons (by decide) ?_
  refine List.SublistForall₂.cons_right ?_
  exact List.SublistForall₂.cons (by decide) List.SublistForall₂.nil

example : ¬ List.SublistForall₂ (· ≤ · : ℕ → ℕ → Prop) [5, 1] [2, 6] := by
  intro h
  cases h with
  | cons h52 _ => omega
  | cons_right h1 =>
    cases h1 with
    | cons _ h2 =>
      exact List.cons_ne_nil 1 [] (sublistForall₂_nil_right_iff.mp h2)
    | cons_right h2 =>
      exact List.cons_ne_nil 5 [1] (sublistForall₂_nil_right_iff.mp h2)

example : WellFounded (· < · : UpperSet ℕ → UpperSet ℕ → Prop) :=
  wqo_iff_wf_upperSet_lt.mp nat_wellQuasiOrderedLE

example : WellQuasiOrderedLE (Multiset Bool) :=
  dicksonMultiset_wqo_of_finite

example : WellQuasiOrdered (List.Sublist : List Bool → List Bool → Prop) :=
  higmanSublist_finiteAlphabet_wqo

end PaperLib.Order.WellFounded
