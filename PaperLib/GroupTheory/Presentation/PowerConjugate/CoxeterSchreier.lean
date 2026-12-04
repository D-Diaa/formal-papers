/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Presentation.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.Presentation.Coxeter
public import TauCeti.GroupTheory.Presentation.Schreier.IndexTwo

import TauCeti.GroupTheory.Perm.Coxeter
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Off-Diagonal Coxeter Relators and Index-Two Schreier Presentations

This module constructs index-two Reidemeister--Schreier presentations for the parity kernels and
commutator subgroups of Coxeter presentations augmented by arbitrary even-length structured
relators, building on `TauCeti.GroupTheory.Presentation.Coxeter` and
`TauCeti.GroupTheory.Presentation.Schreier.IndexTwo`. All results are proved unconditionally under
standard Lean axioms.

1. **Off-diagonal Coxeter relators and index-two Schreier parity/commutator presentations**:
   removing the `n` diagonal square relators from `TauCeti.coxeterRelators` yields the
   `n.choose 2`-element list `PaperLib.GroupTheory.Presentation.coxeterOffDiagRelators`, supplying
   a canonical `TauCeti.IsSchreierIndexTwoSource` for `coxeterRelators M ++ extra` whenever
   `extra` consists of even-length relators, with surjective parity map, index-two parity kernel
   presentation `PaperLib.GroupTheory.Presentation.presentationKerParityHomCoxeterAppend`
   (`PaperLib.GroupTheory.Presentation.mulEquivKerParityHomCoxeterAppend`), commutator presentation
   `PaperLib.GroupTheory.Presentation.mulEquivCommutatorCoxeterAppend`, and abelianization
   `≃* Multiplicative (ZMod 2)` under odd-edge connectedness.
2. **Alternating group `A₃`**: the `A₂` Coxeter index-two Schreier presentation of
   `alternatingGroup (Fin 3)`
   (`PaperLib.GroupTheory.Presentation.coxeterATwoSchreierEquivAlternatingThree`).

## Main definitions

* `PaperLib.GroupTheory.Presentation.coxeterOffDiagRelatorsOfList`,
  `PaperLib.GroupTheory.Presentation.coxeterOffDiagRelators`,
  `PaperLib.GroupTheory.Presentation.coxeterSchreierSourceWords`: off-diagonal Coxeter relator
  lists and compiled signed Schreier source words.
* `PaperLib.GroupTheory.Presentation.mulEquivKerParityHomCoxeterAppend`,
  `PaperLib.GroupTheory.Presentation.presentationKerParityHomCoxeterAppend`: index-two
  Reidemeister--Schreier isomorphism and bundled `Group.Presentation` for the parity kernel.
* `PaperLib.GroupTheory.Presentation.abelianizationCoxeterAppendEquivZModTwo`,
  `PaperLib.GroupTheory.Presentation.mulEquivCommutatorCoxeterAppend`,
  `PaperLib.GroupTheory.Presentation.mulEquivCommutatorCoxeter`: abelianization isomorphism to
  `Multiplicative (ZMod 2)` and commutator presentations under odd-edge connectivity.
* `PaperLib.GroupTheory.Presentation.finTwoNeZeroEquivFinOne`,
  `PaperLib.GroupTheory.Presentation.coxeterATwoSchreierEquivAlternatingThree`: `A₂` Coxeter
  index-two Schreier isomorphism onto `alternatingGroup (Fin 3)`.

## Main results

* `PaperLib.GroupTheory.Presentation.length_coxeterOffDiagRelatorsOfList`,
  `PaperLib.GroupTheory.Presentation.mem_coxeterOffDiagRelatorsOfList_iff`,
  `PaperLib.GroupTheory.Presentation.length_coxeterOffDiagRelators`,
  `PaperLib.GroupTheory.Presentation.mem_coxeterOffDiagRelators_iff`,
  `PaperLib.GroupTheory.Presentation.coxeterRelator_mem_coxeterOffDiagRelators`,
  `PaperLib.GroupTheory.Presentation.mem_coxeterSchreierSourceWords_iff`,
  `PaperLib.GroupTheory.Presentation.toWord_mem_coxeterSchreierSourceWords`: length and membership
  API for off-diagonal Coxeter relators and source words.
* `PaperLib.GroupTheory.Presentation.isSchreierIndexTwoSource_coxeterRelators_append`,
  `PaperLib.GroupTheory.Presentation.isSchreierIndexTwoSource_coxeterRelators`,
  `PaperLib.GroupTheory.Presentation.parityHom_surjective_coxeterRelators_append`,
  `PaperLib.GroupTheory.Presentation.index_ker_parityHom_coxeterRelators_append`: index-two
  Schreier source verification, parity surjectivity, and kernel index `2`.
* `PaperLib.GroupTheory.Presentation.abelianization_of_eq_of_odd_coxeter`,
  `PaperLib.GroupTheory.Presentation.abelianization_of_eq_of_reflTransGen_odd_coxeter`,
  `PaperLib.GroupTheory.Presentation.abelianization_of_eq_of_odd_coxeter_pure`,
  `PaperLib.GroupTheory.Presentation.abelianization_of_eq_of_reflTransGen_odd_coxeter_pure`,
  `PaperLib.GroupTheory.Presentation.commutator_eq_ker_parityHom_coxeterRelators_append`:
  generator identification in the abelianization and equality of commutator and parity kernel.
* `PaperLib.GroupTheory.Presentation.coe_coxeterATwoSchreierEquivAlternatingThree_of`,
  `PaperLib.GroupTheory.Presentation.nontrivial_coxeterATwoSchreier`: generator evaluation and
  nontriviality of the `A₂` Coxeter--Schreier presentation of `A₃`.

## References

* [A. Björner and F. Brenti, *Combinatorics of Coxeter groups*][bjorner2005] (2005), Graduate Texts
  in Mathematics 231, Springer, New York, Sections 1.1 and 1.5--1.6, ISBN 3-540-44238-3,
  MR2133266.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory* (1977), Springer-Verlag, Ch. II, §4,
  ISBN 3-540-07642-5.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced
  Mathematics 29, Cambridge University Press, Cambridge, 1990, Chapter 5.
* W. Magnus, A. Karrass, and D. Solitar, *Combinatorial Group Theory: Presentations of Groups in
  Terms of Generators and Relations*, 2nd rev. ed., Dover, New York, 1976, §2.3.
* D. L. Johnson, *Presentations of Groups*, 2nd ed., London Mathematical Society Student Texts 15,
  Cambridge University Press, Cambridge, 1997, Chapter 9.

## Tags

Coxeter group, Reidemeister-Schreier method, index-two subgroup, commutator subgroup, group
presentation
-/

public section

namespace PaperLib.GroupTheory.Presentation

open TauCeti

/-! ### 1. Off-Diagonal Coxeter Relators and Index-Two Schreier Commutator Presentations -/

section CoxeterSchreierIndexTwo

/-- Off-diagonal Coxeter relators drawn from a list of nodes `l`: one canonically ordered relator
`coxeterRelator M s(i, j).inf s(i, j).sup` for each 2-element sublist `[i, j]` of `l`. When `l` is
duplicate-free (`l.Nodup`), this omits the diagonal involution relators. -/
def coxeterOffDiagRelatorsOfList {B : Type*} [LinearOrder B] (M : CoxeterMatrix B) :
    List B → List (Relator B)
  | [] => []
  | i :: l =>
      (l.map fun j ↦ coxeterRelator M s(i, j).inf s(i, j).sup) ++
        coxeterOffDiagRelatorsOfList M l

/-- On the empty node list, `coxeterOffDiagRelatorsOfList` returns `[]`. -/
@[simp, grind =]
theorem coxeterOffDiagRelatorsOfList_nil {B : Type*} [LinearOrder B] (M : CoxeterMatrix B) :
    coxeterOffDiagRelatorsOfList M [] = [] := by
  rw [coxeterOffDiagRelatorsOfList]

/-- On a nonempty node list `i :: l`, `coxeterOffDiagRelatorsOfList` prepends the off-diagonal
relators pairing `i` with elements of `l` before recursing on `l`. -/
@[simp, grind =]
theorem coxeterOffDiagRelatorsOfList_cons {B : Type*} [LinearOrder B] (M : CoxeterMatrix B)
    (i : B) (l : List B) :
    coxeterOffDiagRelatorsOfList M (i :: l) =
      (l.map fun j ↦ coxeterRelator M s(i, j).inf s(i, j).sup) ++
        coxeterOffDiagRelatorsOfList M l := by
  rw [coxeterOffDiagRelatorsOfList]

/-- A list of length `n` yields `n.choose 2` off-diagonal Coxeter relators. -/
@[simp, grind =]
theorem length_coxeterOffDiagRelatorsOfList {B : Type*} [LinearOrder B] (M : CoxeterMatrix B)
    (l : List B) :
    (coxeterOffDiagRelatorsOfList M l).length = l.length.choose 2 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [coxeterOffDiagRelatorsOfList_cons, List.length_append, List.length_map, ih,
      List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Membership in `coxeterOffDiagRelatorsOfList` in terms of 2-element sublists `[i, j]`. -/
theorem mem_coxeterOffDiagRelatorsOfList_iff {B : Type*} [LinearOrder B] {M : CoxeterMatrix B}
    {l : List B} {t : Relator B} :
    t ∈ coxeterOffDiagRelatorsOfList M l ↔
      ∃ i j : B, List.Sublist [i, j] l ∧ t = coxeterRelator M s(i, j).inf s(i, j).sup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [coxeterOffDiagRelatorsOfList_cons, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨i, j, hij, rfl⟩)
      · exact ⟨a, j, List.Sublist.cons_cons a (List.singleton_sublist.mpr hj), rfl⟩
      · exact ⟨i, j, List.Sublist.cons a hij, rfl⟩
    · rintro ⟨i, j, hij, rfl⟩
      rcases List.sublist_cons_iff.mp hij with hsub | ⟨l₁, hcons, hsub⟩
      · exact Or.inr ⟨i, j, hsub, rfl⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
        exact Or.inl ⟨j, List.singleton_sublist.mp hsub, rfl⟩

/-- The `n.choose 2` off-diagonal Coxeter relators of a matrix indexed by `Fin n`, in increasing
node order `i < j`. -/
def coxeterOffDiagRelators {n : ℕ} (M : CoxeterMatrix (Fin n)) : List (Relator (Fin n)) :=
  coxeterOffDiagRelatorsOfList M (List.finRange n)

/-- Unfolding lemma for `coxeterOffDiagRelators`. -/
theorem coxeterOffDiagRelators_def {n : ℕ} (M : CoxeterMatrix (Fin n)) :
    coxeterOffDiagRelators M = coxeterOffDiagRelatorsOfList M (List.finRange n) := by
  rw [coxeterOffDiagRelators]

/-- A Coxeter matrix on `Fin n` has `n.choose 2` off-diagonal relators. -/
@[simp, grind =]
theorem length_coxeterOffDiagRelators {n : ℕ} (M : CoxeterMatrix (Fin n)) :
    (coxeterOffDiagRelators M).length = n.choose 2 := by
  rw [coxeterOffDiagRelators_def, length_coxeterOffDiagRelatorsOfList, List.length_finRange]

private lemma pair_sublist_finRange_iff {n : ℕ} {i j : Fin n} :
    List.Sublist [i, j] (List.finRange n) ↔ i < j := by
  constructor
  · intro hsub
    have hpw := (List.pairwise_lt_finRange n).sublist hsub
    exact (List.pairwise_cons.mp hpw).1 j (List.mem_singleton_self j)
  · induction n with
    | zero => exact i.elim0
    | succ n ih =>
      rw [List.finRange_succ]
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · refine Fin.cases (fun h ↦ (lt_irrefl 0 h).elim) (fun j' _ ↦ ?_) j
        exact List.Sublist.cons_cons 0 (List.singleton_sublist.mpr
          (List.mem_map_of_mem (List.mem_finRange j')))
      · refine Fin.cases (fun h ↦ (Nat.not_lt_zero _ (Fin.lt_def.mp h)).elim) (fun j' hij ↦ ?_) j
        exact List.Sublist.cons 0 ((ih (Fin.succ_lt_succ_iff.mp hij)).map Fin.succ)

/-- Membership in `coxeterOffDiagRelators M` holds if and only if the relator has the form
`coxeterRelator M i j` with `i < j`. -/
theorem mem_coxeterOffDiagRelators_iff {n : ℕ} {M : CoxeterMatrix (Fin n)}
    {t : Relator (Fin n)} :
    t ∈ coxeterOffDiagRelators M ↔
      ∃ i j : Fin n, i < j ∧ t = coxeterRelator M i j := by
  rw [coxeterOffDiagRelators_def, mem_coxeterOffDiagRelatorsOfList_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j, hsub, rfl⟩
    have hij := pair_sublist_finRange_iff.mp hsub
    rw [Sym2.inf_mk, Sym2.sup_mk, inf_of_le_left hij.le, sup_of_le_right hij.le]
    exact ⟨i, j, hij, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨i, j, pair_sublist_finRange_iff.mpr hij, by
      rw [Sym2.inf_mk, Sym2.sup_mk, inf_of_le_left hij.le, sup_of_le_right hij.le]⟩

/-- Every strictly increasing pair `i < j` contributes `coxeterRelator M i j` to
`coxeterOffDiagRelators M`. -/
theorem coxeterRelator_mem_coxeterOffDiagRelators {n : ℕ} (M : CoxeterMatrix (Fin n))
    {i j : Fin n} (hij : i < j) :
    coxeterRelator M i j ∈ coxeterOffDiagRelators M :=
  mem_coxeterOffDiagRelators_iff.mpr ⟨i, j, hij, rfl⟩

/-- The set of compiled signed source words for index-two Reidemeister--Schreier rewriting of
`coxeterRelators M ++ extra`: the compiled words of `coxeterOffDiagRelators M ++ extra`. -/
def coxeterSchreierSourceWords {n : ℕ} (M : CoxeterMatrix (Fin n))
    (extra : List (Relator (Fin n))) : Set (PresentationWord (Fin n)) :=
  Relator.toWord '' {t | t ∈ coxeterOffDiagRelators M ++ extra}

/-- Unfolding lemma for `coxeterSchreierSourceWords`. -/
theorem coxeterSchreierSourceWords_def {n : ℕ} (M : CoxeterMatrix (Fin n))
    (extra : List (Relator (Fin n))) :
    coxeterSchreierSourceWords M extra =
      Relator.toWord '' {t | t ∈ coxeterOffDiagRelators M ++ extra} := by
  rw [coxeterSchreierSourceWords]

/-- Membership characterization for `coxeterSchreierSourceWords`. -/
theorem mem_coxeterSchreierSourceWords_iff {n : ℕ} {M : CoxeterMatrix (Fin n)}
    {extra : List (Relator (Fin n))} {w : PresentationWord (Fin n)} :
    w ∈ coxeterSchreierSourceWords M extra ↔
      ∃ t ∈ coxeterOffDiagRelators M ++ extra, t.toWord = w := by
  simp [coxeterSchreierSourceWords_def]

/-- Every relator in `coxeterOffDiagRelators M ++ extra` compiles to a word in
`coxeterSchreierSourceWords M extra`. -/
theorem toWord_mem_coxeterSchreierSourceWords {n : ℕ} (M : CoxeterMatrix (Fin n))
    {extra : List (Relator (Fin n))} {t : Relator (Fin n)}
    (ht : t ∈ coxeterOffDiagRelators M ++ extra) :
    t.toWord ∈ coxeterSchreierSourceWords M extra :=
  mem_coxeterSchreierSourceWords_iff.mpr ⟨t, ht, rfl⟩

/-- **Coxeter presentations with even-length extra relators satisfy `IsSchreierIndexTwoSource`.**
The diagonal relators of `coxeterRelators M` supply the involution squares, while
`coxeterOffDiagRelators M ++ extra` supplies the even-length source words. -/
theorem isSchreierIndexTwoSource_coxeterRelators_append {n : ℕ} (M : CoxeterMatrix (Fin n))
    (extra : List (Relator (Fin n))) (hextra : ∀ t ∈ extra, Even t.length) :
    IsSchreierIndexTwoSource
      (Relator.relatorSet (coxeterRelators M ++ extra))
      (coxeterSchreierSourceWords M extra) where
  of_mul_of := of_mul_of_self_coxeterRelators_append M extra
  even_length := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := mem_coxeterSchreierSourceWords_iff.mp hw
    rcases List.mem_append.mp ht with hcox | hex
    · obtain ⟨i, j, -, rfl⟩ := mem_coxeterOffDiagRelators_iff.mp hcox
      rw [length_toWord_coxeterRelator]; exact even_two_mul (M i j)
    · rw [Relator.length_toWord]; exact hextra t hex
  mk_mk_eq_one := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := mem_coxeterSchreierSourceWords_iff.mp hw
    rw [Relator.toWord_toFreeGroup]
    apply PresentedGroup.one_of_mem
    rw [Relator.mem_relatorSet]
    rcases List.mem_append.mp ht with hcox | hex
    · obtain ⟨i, j, hij, rfl⟩ := mem_coxeterOffDiagRelators_iff.mp hcox
      refine ⟨coxeterRelator M i j, List.mem_append_left _ ?_, rfl⟩
      rw [mem_coxeterRelators_iff]
      exact ⟨i, j, by
        rw [Sym2.inf_mk, Sym2.sup_mk, inf_of_le_left hij.le, sup_of_le_right hij.le]⟩
    · exact ⟨t, List.mem_append_right _ hex, rfl⟩
  eq_mk_or_eq_of_mul_of := by
    intro r hr
    rw [Relator.mem_relatorSet] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    rcases List.mem_append.mp ht with hcox | hex
    · obtain ⟨i, j, rfl⟩ := mem_coxeterRelators_iff.mp hcox
      rcases eq_or_ne i j with rfl | hne
      · right
        refine ⟨i, ?_⟩
        rw [Sym2.inf_mk, Sym2.sup_mk, inf_of_le_left le_rfl, sup_of_le_right le_rfl,
          toFreeGroup_coxeterRelator, CoxeterMatrix.relation, M.diagonal i, pow_one]
      · left
        have hlt : s(i, j).inf < s(i, j).sup := by
          rcases lt_or_gt_of_ne hne with h | h
          · rwa [Sym2.inf_mk, Sym2.sup_mk, inf_of_le_left h.le, sup_of_le_right h.le]
          · rwa [Sym2.eq_swap, Sym2.inf_mk, Sym2.sup_mk, inf_of_le_left h.le,
              sup_of_le_right h.le]
        have hmem_off : coxeterRelator M s(i, j).inf s(i, j).sup ∈ coxeterOffDiagRelators M :=
          coxeterRelator_mem_coxeterOffDiagRelators M hlt
        exact ⟨(coxeterRelator M s(i, j).inf s(i, j).sup).toWord,
          toWord_mem_coxeterSchreierSourceWords M (List.mem_append_left _ hmem_off),
          Relator.toWord_toFreeGroup _⟩
    · exact Or.inl ⟨t.toWord,
        toWord_mem_coxeterSchreierSourceWords M (List.mem_append_right _ hex),
        Relator.toWord_toFreeGroup t⟩

/-- Any pure Coxeter presentation `coxeterRelators M` satisfies `IsSchreierIndexTwoSource` with
source words `coxeterSchreierSourceWords M []`. -/
theorem isSchreierIndexTwoSource_coxeterRelators {n : ℕ} (M : CoxeterMatrix (Fin n)) :
    IsSchreierIndexTwoSource
      (Relator.relatorSet (coxeterRelators M))
      (coxeterSchreierSourceWords M []) := by
  simpa only [List.append_nil] using
    isSchreierIndexTwoSource_coxeterRelators_append M [] (by simp)

/-- Given any generator `a : Fin n`, the length-parity homomorphism on
`PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))` is surjective onto
`Multiplicative (ZMod 2)`. -/
theorem parityHom_surjective_coxeterRelators_append {n : ℕ} (M : CoxeterMatrix (Fin n))
    (extra : List (Relator (Fin n))) (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) :
    Function.Surjective
      (isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).parityHom := by
  intro y
  obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective y
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨PresentedGroup.of a,
      (isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).parityHom_of a⟩

/-- Given any generator `a : Fin n`, the kernel of the length-parity homomorphism on
`PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))` has index `2`. -/
theorem index_ker_parityHom_coxeterRelators_append {n : ℕ} (M : CoxeterMatrix (Fin n))
    (extra : List (Relator (Fin n))) (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) :
    (isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).parityHom.ker.index = 2 := by
  let h := isSchreierIndexTwoSource_coxeterRelators_append M extra hextra
  let e := QuotientGroup.quotientKerEquivOfSurjective h.parityHom
    (parityHom_surjective_coxeterRelators_append M extra hextra a)
  rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd]
  exact Nat.card_zmod 2

/-- **Index-two Reidemeister--Schreier presentation of the parity kernel of a Coxeter presentation
with even-length extra relators.** -/
noncomputable def mulEquivKerParityHomCoxeterAppend {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β) :
    PresentedGroup (schreierRelators a e (coxeterSchreierSourceWords M extra)) ≃*
      ↥(isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).parityHom.ker :=
  (isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).mulEquivKerParityHom a e

/-- Unfolding lemma for `mulEquivKerParityHomCoxeterAppend`. -/
theorem mulEquivKerParityHomCoxeterAppend_def {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β) :
    mulEquivKerParityHomCoxeterAppend M extra hextra a e =
      (isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).mulEquivKerParityHom
        a e := by
  rw [mulEquivKerParityHomCoxeterAppend]

/-- Coercing the image of `mulEquivKerParityHomCoxeterAppend` to the ambient Coxeter presentation
recovers `IsSchreierIndexTwoSource.toPresentedGroup`. -/
@[grind =]
theorem coe_mulEquivKerParityHomCoxeterAppend_apply {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β)
    (g : PresentedGroup (schreierRelators a e (coxeterSchreierSourceWords M extra))) :
    (mulEquivKerParityHomCoxeterAppend M extra hextra a e g :
        PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))) =
      (isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).toPresentedGroup a e g :=
  IsSchreierIndexTwoSource.coe_mulEquivKerParityHom_apply _ a e g

/-- `mulEquivKerParityHomCoxeterAppend` maps each Schreier generator `PresentedGroup.of y` to
`PresentedGroup.of a * PresentedGroup.of (e.symm y).1`. -/
@[simp, grind =]
theorem coe_mulEquivKerParityHomCoxeterAppend_of {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β)
    (y : β) :
    (mulEquivKerParityHomCoxeterAppend M extra hextra a e (PresentedGroup.of y) :
        PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))) =
      PresentedGroup.of a * PresentedGroup.of (e.symm y).1 := by
  rw [coe_mulEquivKerParityHomCoxeterAppend_apply, IsSchreierIndexTwoSource.toPresentedGroup_of]

/-- The inverse of `mulEquivKerParityHomCoxeterAppend` maps any even-parity word class to the class
of its rewritten Schreier word `schreierWord a e false w`. -/
@[simp, grind =]
theorem mulEquivKerParityHomCoxeterAppend_symm_apply_mk_mk {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β)
    (w : PresentationWord (Fin n))
    (hw : PresentedGroup.mk (Relator.relatorSet (coxeterRelators M ++ extra)) (FreeGroup.mk w) ∈
      (isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).parityHom.ker) :
    (mulEquivKerParityHomCoxeterAppend M extra hextra a e).symm
        ⟨PresentedGroup.mk (Relator.relatorSet (coxeterRelators M ++ extra)) (FreeGroup.mk w),
          hw⟩ =
      PresentedGroup.mk _ (FreeGroup.mk (schreierWord a e false w)) := by
  let h := isSchreierIndexTwoSource_coxeterRelators_append M extra hextra
  have heven : Even w.length := (h.mk_mk_mem_ker_parityHom_iff w).mp hw
  refine (mulEquivKerParityHomCoxeterAppend M extra hextra a e).toEquiv.symm_apply_eq.mpr
    (Subtype.ext ?_)
  exact (h.toPresentedGroup_mk_mk_schreierWord a e heven).symm.trans
    (coe_mulEquivKerParityHomCoxeterAppend_apply M extra hextra a e _).symm

/-- **Bundled index-two Reidemeister--Schreier `Group.Presentation` of the parity kernel of a
Coxeter presentation with even-length extra relators.** -/
@[expose]
noncomputable def presentationKerParityHomCoxeterAppend {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β) :
    _root_.Group.Presentation
      ↥(isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).parityHom.ker β :=
  (_root_.Group.Presentation.presentedGroup _).ofMulEquiv
    (mulEquivKerParityHomCoxeterAppend M extra hextra a e)

/-- Unfolding lemma for `presentationKerParityHomCoxeterAppend`. -/
theorem presentationKerParityHomCoxeterAppend_def {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β) :
    presentationKerParityHomCoxeterAppend M extra hextra a e =
      (_root_.Group.Presentation.presentedGroup _).ofMulEquiv
        (mulEquivKerParityHomCoxeterAppend M extra hextra a e) := by
  rw [presentationKerParityHomCoxeterAppend]

/-- The generator map of `presentationKerParityHomCoxeterAppend` is the composition of
`mulEquivKerParityHomCoxeterAppend` with `PresentedGroup.of`. -/
@[simp, grind =]
theorem presentationKerParityHomCoxeterAppend_val {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β) :
    (presentationKerParityHomCoxeterAppend M extra hextra a e).val =
      mulEquivKerParityHomCoxeterAppend M extra hextra a e ∘ PresentedGroup.of := by
  rw [presentationKerParityHomCoxeterAppend, _root_.Group.Presentation.ofMulEquiv_val,
    _root_.Group.Presentation.presentedGroup_val]

/-- Coercing the `y`-th generator of `presentationKerParityHomCoxeterAppend` to the ambient Coxeter
presentation yields `PresentedGroup.of a * PresentedGroup.of (e.symm y).1`. -/
@[grind =]
theorem coe_presentationKerParityHomCoxeterAppend_val_apply {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β) (y : β) :
    ((presentationKerParityHomCoxeterAppend M extra hextra a e).val y :
        PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))) =
      PresentedGroup.of a * PresentedGroup.of (e.symm y).1 := by
  simp only [presentationKerParityHomCoxeterAppend_val, Function.comp_apply,
    coe_mulEquivKerParityHomCoxeterAppend_of]

/-- The relator set of `presentationKerParityHomCoxeterAppend` is the Schreier relator set for
`coxeterSchreierSourceWords M extra`. -/
@[simp, grind =]
theorem presentationKerParityHomCoxeterAppend_rel {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β) :
    (presentationKerParityHomCoxeterAppend M extra hextra a e).rel =
      schreierRelators a e (coxeterSchreierSourceWords M extra) := by
  rw [presentationKerParityHomCoxeterAppend, _root_.Group.Presentation.ofMulEquiv_rel,
    _root_.Group.Presentation.presentedGroup_rel]

/-- The canonical isomorphism associated to `presentationKerParityHomCoxeterAppend` is
`mulEquivKerParityHomCoxeterAppend`. -/
@[simp, grind =]
theorem presentationKerParityHomCoxeterAppend_presentedGroupEquiv {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β) :
    (presentationKerParityHomCoxeterAppend M extra hextra a e).presentedGroupEquiv =
      mulEquivKerParityHomCoxeterAppend M extra hextra a e :=
  ((presentationKerParityHomCoxeterAppend M extra hextra a e).eq_presentedGroupEquiv_iff.mpr
    fun y ↦ by rw [presentationKerParityHomCoxeterAppend_val, Function.comp_apply]; rfl).symm

private lemma eq_of_sq_eq_one_of_mul_pow_eq_one_of_odd {A : Type*} [CommGroup A]
    {u v : A} {m : ℕ} (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
    (huv : (u * v) ^ m = 1) (hodd : Odd m) : u = v := by
  obtain ⟨k, hk⟩ := hodd
  simp only [mul_pow, hk, pow_add, pow_mul, pow_one, hu, hv, one_pow, one_mul] at huv
  have hvv : v * v = 1 := sq v ▸ hv
  exact mul_right_cancel (huv.trans hvv.symm)

/-- Two generators linked by an odd Coxeter matrix entry `Odd (M i j)` become equal in the
abelianization of `PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))`. -/
theorem abelianization_of_eq_of_odd_coxeter {n : ℕ} (M : CoxeterMatrix (Fin n))
    (extra : List (Relator (Fin n))) {i j : Fin n} (hodd : Odd (M i j)) :
    Group.Abelianization.of (PresentedGroup.of i :
        PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))) =
      Group.Abelianization.of (PresentedGroup.of j) := by
  have hu2 : (Group.Abelianization.of (PresentedGroup.of i :
      PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra)))) ^ 2 = 1 := by
    rw [sq, ← map_mul, of_mul_of_self_coxeterRelators_append, map_one]
  have hv2 : (Group.Abelianization.of (PresentedGroup.of j :
      PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra)))) ^ 2 = 1 := by
    rw [sq, ← map_mul, of_mul_of_self_coxeterRelators_append, map_one]
  have huv : (Group.Abelianization.of (PresentedGroup.of i :
        PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))) *
      Group.Abelianization.of (PresentedGroup.of j)) ^ M i j = 1 := by
    rw [← map_mul, ← map_pow, of_mul_of_pow_coxeterRelators_append, map_one]
  exact eq_of_sq_eq_one_of_mul_pow_eq_one_of_odd hu2 hv2 huv hodd

/-- Generators connected by a path of odd Coxeter entries agree in the abelianization of
`PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))`. -/
theorem abelianization_of_eq_of_reflTransGen_odd_coxeter {n : ℕ} (M : CoxeterMatrix (Fin n))
    (extra : List (Relator (Fin n))) {a x : Fin n}
    (hpath : Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x) :
    Group.Abelianization.of (PresentedGroup.of x :
        PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))) =
      Group.Abelianization.of (PresentedGroup.of a) := by
  induction hpath with
  | refl => rfl
  | tail _ hstep ih =>
    exact (abelianization_of_eq_of_odd_coxeter M extra hstep).symm.trans ih

/-- Two generators linked by an odd Coxeter matrix entry `Odd (M i j)` become equal in the
abelianization of `PresentedGroup (Relator.relatorSet (coxeterRelators M))`. -/
theorem abelianization_of_eq_of_odd_coxeter_pure {n : ℕ} (M : CoxeterMatrix (Fin n))
    {i j : Fin n} (hodd : Odd (M i j)) :
    Group.Abelianization.of (PresentedGroup.of i :
        PresentedGroup (Relator.relatorSet (coxeterRelators M))) =
      Group.Abelianization.of (PresentedGroup.of j) := by
  have h := abelianization_of_eq_of_odd_coxeter M [] hodd
  rwa [List.append_nil] at h

/-- Generators connected by a path of odd Coxeter entries agree in the abelianization of
`PresentedGroup (Relator.relatorSet (coxeterRelators M))`. -/
theorem abelianization_of_eq_of_reflTransGen_odd_coxeter_pure {n : ℕ}
    (M : CoxeterMatrix (Fin n)) {a x : Fin n}
    (hpath : Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x) :
    Group.Abelianization.of (PresentedGroup.of x :
        PresentedGroup (Relator.relatorSet (coxeterRelators M))) =
      Group.Abelianization.of (PresentedGroup.of a) := by
  have h := abelianization_of_eq_of_reflTransGen_odd_coxeter M [] hpath
  rwa [List.append_nil] at h

/-- When every node `x : Fin n` is connected to `a` by odd-labelled Coxeter edges and every
extra relator has even length, the commutator subgroup of
`PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))` equals the kernel of its
parity homomorphism. -/
theorem commutator_eq_ker_parityHom_coxeterRelators_append {n : ℕ} (M : CoxeterMatrix (Fin n))
    (extra : List (Relator (Fin n))) (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n)
    (hconn : ∀ x : Fin n, Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x) :
    commutator (PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))) =
      (isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).parityHom.ker :=
  (isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).commutator_eq_ker_parityHom a
    fun x ↦ abelianization_of_eq_of_reflTransGen_odd_coxeter M extra (hconn x)

/-- When every node `x : Fin n` is connected to `a` by odd-labelled Coxeter edges and every extra
relator has even length, the abelianization of
`PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))` is canonically isomorphic to
`Multiplicative (ZMod 2)` via the length-parity homomorphism. -/
def abelianizationCoxeterAppendEquivZModTwo {n : ℕ} (M : CoxeterMatrix (Fin n))
    (extra : List (Relator (Fin n))) (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n)
    (hconn : ∀ x : Fin n, Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x) :
    Group.Abelianization (PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))) ≃*
      Multiplicative (ZMod 2) :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift
      (isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).parityHom)
    { toFun := fun y ↦
        (Group.Abelianization.of
          (PresentedGroup.of a :
            PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra)))) ^
          (Multiplicative.toAdd y).val
      map_one' := by simp
      map_mul' := fun y₁ y₂ ↦ by
        have hua : (Group.Abelianization.of
            (PresentedGroup.of a :
              PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra)))) ^ 2 = 1 := by
          rw [sq, ← map_mul, of_mul_of_self_coxeterRelators_append, map_one]
        simp only [toAdd_mul, ZMod.val_add]
        rw [← pow_eq_pow_mod _ hua, pow_add] }
    (by
      apply Group.Abelianization.hom_ext
      refine PresentedGroup.ext fun x ↦ ?_
      simp only [MonoidHom.comp_apply, Group.Abelianization.lift_apply_of,
        IsSchreierIndexTwoSource.parityHom_of, MonoidHom.coe_mk, OneHom.coe_mk,
        toAdd_ofAdd, ZMod.val_one, pow_one, MonoidHom.id_apply]
      exact (abelianization_of_eq_of_reflTransGen_odd_coxeter M extra (hconn x)).symm)
    (MonoidHom.ext fun y ↦ by
      obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective y
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with rfl | rfl
      · rw [ofAdd_zero, map_one, map_one]
      · simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
          ZMod.val_one, pow_one, Group.Abelianization.lift_apply_of,
          IsSchreierIndexTwoSource.parityHom_of, MonoidHom.id_apply])

/-- Unfolding lemma expressing `abelianizationCoxeterAppendEquivZModTwo` as the abelianization
lift of the length-parity homomorphism. -/
theorem abelianizationCoxeterAppendEquivZModTwo_def {n : ℕ}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n)
    (hconn : ∀ x : Fin n, Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x) :
    (abelianizationCoxeterAppendEquivZModTwo M extra hextra a hconn).toMonoidHom =
      Group.Abelianization.lift
        (isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).parityHom := by
  rw [abelianizationCoxeterAppendEquivZModTwo]; rfl

/-- `abelianizationCoxeterAppendEquivZModTwo` evaluates on `Abelianization.of g` via the
length-parity homomorphism. -/
@[grind =]
theorem abelianizationCoxeterAppendEquivZModTwo_apply_of {n : ℕ}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n)
    (hconn : ∀ x : Fin n, Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x)
    (g : PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))) :
    abelianizationCoxeterAppendEquivZModTwo M extra hextra a hconn (Group.Abelianization.of g) =
      (isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).parityHom g := by
  rw [abelianizationCoxeterAppendEquivZModTwo, MonoidHom.toMulEquiv_apply,
    Group.Abelianization.lift_apply_of]

/-- `abelianizationCoxeterAppendEquivZModTwo` maps each Coxeter generator to the non-identity
element `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem abelianizationCoxeterAppendEquivZModTwo_of {n : ℕ}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n)
    (hconn : ∀ x : Fin n, Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x)
    (x : Fin n) :
    abelianizationCoxeterAppendEquivZModTwo M extra hextra a hconn
        (Group.Abelianization.of (PresentedGroup.of x)) =
      Multiplicative.ofAdd 1 := by
  rw [abelianizationCoxeterAppendEquivZModTwo_apply_of, IsSchreierIndexTwoSource.parityHom_of]

/-- The inverse of `abelianizationCoxeterAppendEquivZModTwo` sends `y` to the `(toAdd y).val`-th
power of the basepoint generator class `Abelianization.of (PresentedGroup.of a)`. -/
@[simp, grind =]
theorem abelianizationCoxeterAppendEquivZModTwo_symm_apply {n : ℕ}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n)
    (hconn : ∀ x : Fin n, Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x)
    (y : Multiplicative (ZMod 2)) :
    (abelianizationCoxeterAppendEquivZModTwo M extra hextra a hconn).symm y =
      Group.Abelianization.of (PresentedGroup.of a) ^ (Multiplicative.toAdd y).val := by
  rw [abelianizationCoxeterAppendEquivZModTwo]; rfl

/-- **Index-two Schreier presentation of the commutator subgroup of a Coxeter presentation with
even-length extra relators.** -/
noncomputable def mulEquivCommutatorCoxeterAppend {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β)
    (hconn : ∀ x : Fin n, Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x) :
    PresentedGroup (schreierRelators a e (coxeterSchreierSourceWords M extra)) ≃*
      ↥(commutator (PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra)))) :=
  (isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).mulEquivCommutator a e
    fun x ↦ abelianization_of_eq_of_reflTransGen_odd_coxeter M extra (hconn x)

/-- Unfolding lemma for `mulEquivCommutatorCoxeterAppend`. -/
theorem mulEquivCommutatorCoxeterAppend_def {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β)
    (hconn : ∀ x : Fin n, Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x) :
    mulEquivCommutatorCoxeterAppend M extra hextra a e hconn =
      (isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).mulEquivCommutator a e
        fun x ↦ abelianization_of_eq_of_reflTransGen_odd_coxeter M extra (hconn x) := by
  rw [mulEquivCommutatorCoxeterAppend]

/-- Coercing the image of `mulEquivCommutatorCoxeterAppend` to the ambient Coxeter presentation
recovers `IsSchreierIndexTwoSource.toPresentedGroup`. -/
@[grind =]
theorem coe_mulEquivCommutatorCoxeterAppend_apply {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β)
    (hconn : ∀ x : Fin n, Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x)
    (g : PresentedGroup (schreierRelators a e (coxeterSchreierSourceWords M extra))) :
    (mulEquivCommutatorCoxeterAppend M extra hextra a e hconn g :
        PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))) =
      (isSchreierIndexTwoSource_coxeterRelators_append M extra hextra).toPresentedGroup a e g :=
  IsSchreierIndexTwoSource.coe_mulEquivCommutator_apply _ a e _ g

/-- `mulEquivCommutatorCoxeterAppend` maps each Schreier generator `PresentedGroup.of y` to
`PresentedGroup.of a * PresentedGroup.of (e.symm y).1`. -/
@[simp, grind =]
theorem coe_mulEquivCommutatorCoxeterAppend_of {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β)
    (hconn : ∀ x : Fin n, Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x)
    (y : β) :
    (mulEquivCommutatorCoxeterAppend M extra hextra a e hconn (PresentedGroup.of y) :
        PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra))) =
      PresentedGroup.of a * PresentedGroup.of (e.symm y).1 := by
  rw [coe_mulEquivCommutatorCoxeterAppend_apply, IsSchreierIndexTwoSource.toPresentedGroup_of]

/-- The inverse of `mulEquivCommutatorCoxeterAppend` maps any commutator word class to the class
of its rewritten Schreier word `schreierWord a e false w`. -/
@[simp, grind =]
theorem mulEquivCommutatorCoxeterAppend_symm_apply_mk_mk {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (extra : List (Relator (Fin n)))
    (hextra : ∀ t ∈ extra, Even t.length) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β)
    (hconn : ∀ x : Fin n, Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x)
    (w : PresentationWord (Fin n))
    (hw : PresentedGroup.mk (Relator.relatorSet (coxeterRelators M ++ extra)) (FreeGroup.mk w) ∈
      commutator (PresentedGroup (Relator.relatorSet (coxeterRelators M ++ extra)))) :
    (mulEquivCommutatorCoxeterAppend M extra hextra a e hconn).symm
        ⟨PresentedGroup.mk (Relator.relatorSet (coxeterRelators M ++ extra)) (FreeGroup.mk w),
          hw⟩ =
      PresentedGroup.mk _ (FreeGroup.mk (schreierWord a e false w)) := by
  let h := isSchreierIndexTwoSource_coxeterRelators_append M extra hextra
  have hker :
      PresentedGroup.mk (Relator.relatorSet (coxeterRelators M ++ extra)) (FreeGroup.mk w) ∈
        h.parityHom.ker :=
    commutator_eq_ker_parityHom_coxeterRelators_append M extra hextra a hconn ▸ hw
  have heven : Even w.length := (h.mk_mk_mem_ker_parityHom_iff w).mp hker
  refine (mulEquivCommutatorCoxeterAppend M extra hextra a e hconn).toEquiv.symm_apply_eq.mpr
    (Subtype.ext ?_)
  exact (h.toPresentedGroup_mk_mk_schreierWord a e heven).symm.trans
    (coe_mulEquivCommutatorCoxeterAppend_apply M extra hextra a e hconn _).symm

/-- Specialization of `mulEquivCommutatorCoxeterAppend` to a pure Coxeter presentation
(`extra = []`). -/
noncomputable def mulEquivCommutatorCoxeter {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β)
    (hconn : ∀ x : Fin n, Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x) :
    PresentedGroup (schreierRelators a e (coxeterSchreierSourceWords M [])) ≃*
      ↥(commutator (PresentedGroup (Relator.relatorSet (coxeterRelators M)))) :=
  (isSchreierIndexTwoSource_coxeterRelators M).mulEquivCommutator a e
    fun x ↦ abelianization_of_eq_of_reflTransGen_odd_coxeter_pure M (hconn x)

/-- Unfolding lemma for `mulEquivCommutatorCoxeter`. -/
theorem mulEquivCommutatorCoxeter_def {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β)
    (hconn : ∀ x : Fin n, Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x) :
    mulEquivCommutatorCoxeter M a e hconn =
      (isSchreierIndexTwoSource_coxeterRelators M).mulEquivCommutator a e
        fun x ↦ abelianization_of_eq_of_reflTransGen_odd_coxeter_pure M (hconn x) := by
  rw [mulEquivCommutatorCoxeter]

/-- Coercing the image of `mulEquivCommutatorCoxeter` to the ambient pure Coxeter presentation
recovers `IsSchreierIndexTwoSource.toPresentedGroup`. -/
@[simp, grind =]
theorem coe_mulEquivCommutatorCoxeter_apply {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β)
    (hconn : ∀ x : Fin n, Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x)
    (g : PresentedGroup (schreierRelators a e (coxeterSchreierSourceWords M []))) :
    (mulEquivCommutatorCoxeter M a e hconn g :
        PresentedGroup (Relator.relatorSet (coxeterRelators M))) =
      (isSchreierIndexTwoSource_coxeterRelators M).toPresentedGroup a e g :=
  IsSchreierIndexTwoSource.coe_mulEquivCommutator_apply _ a e _ g

/-- `mulEquivCommutatorCoxeter` maps each Schreier generator `PresentedGroup.of y` to
`PresentedGroup.of a * PresentedGroup.of (e.symm y).1`. -/
@[grind =]
theorem coe_mulEquivCommutatorCoxeter_of {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β)
    (hconn : ∀ x : Fin n, Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x)
    (y : β) :
    (mulEquivCommutatorCoxeter M a e hconn (PresentedGroup.of y) :
        PresentedGroup (Relator.relatorSet (coxeterRelators M))) =
      PresentedGroup.of a * PresentedGroup.of (e.symm y).1 := by
  simp

/-- The inverse of `mulEquivCommutatorCoxeter` maps any commutator word class to the class of its
rewritten Schreier word `schreierWord a e false w`. -/
@[simp, grind =]
theorem mulEquivCommutatorCoxeter_symm_apply {n : ℕ} {β : Type*}
    (M : CoxeterMatrix (Fin n)) (a : Fin n) (e : {x : Fin n // x ≠ a} ≃ β)
    (hconn : ∀ x : Fin n, Relation.ReflTransGen (fun i j : Fin n ↦ Odd (M i j)) a x)
    (w : PresentationWord (Fin n))
    (hw : PresentedGroup.mk (Relator.relatorSet (coxeterRelators M)) (FreeGroup.mk w) ∈
      commutator (PresentedGroup (Relator.relatorSet (coxeterRelators M)))) :
    (mulEquivCommutatorCoxeter M a e hconn).symm
        ⟨PresentedGroup.mk (Relator.relatorSet (coxeterRelators M)) (FreeGroup.mk w), hw⟩ =
      PresentedGroup.mk _ (FreeGroup.mk (schreierWord a e false w)) := by
  let h := isSchreierIndexTwoSource_coxeterRelators M
  have hker :
      PresentedGroup.mk (Relator.relatorSet (coxeterRelators M)) (FreeGroup.mk w) ∈
        h.parityHom.ker :=
    h.commutator_eq_ker_parityHom a
      (fun x ↦ abelianization_of_eq_of_reflTransGen_odd_coxeter_pure M (hconn x)) ▸ hw
  have heven : Even w.length := (h.mk_mk_mem_ker_parityHom_iff w).mp hker
  refine (mulEquivCommutatorCoxeter M a e hconn).toEquiv.symm_apply_eq.mpr (Subtype.ext ?_)
  exact (h.toPresentedGroup_mk_mk_schreierWord a e heven).symm.trans
    (coe_mulEquivCommutatorCoxeter_apply M a e hconn _).symm

end CoxeterSchreierIndexTwo

/-! ### 2. Type-`A₂` Coxeter--Schreier Presentation of `A₃` -/

section CoxeterATwoAlternatingThree

/-- The unique bijection `{x : Fin 2 // x ≠ 0} ≃ Fin 1` sending `1` to `0`. -/
def finTwoNeZeroEquivFinOne : {x : Fin 2 // x ≠ 0} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨1, by decide⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    fin_cases x
    · exact (hx rfl).elim
    · rfl
  right_inv y := by fin_cases y; rfl

/-- `finTwoNeZeroEquivFinOne` sends every element of `{x : Fin 2 // x ≠ 0}` to `0 : Fin 1`. -/
@[simp, grind =]
theorem finTwoNeZeroEquivFinOne_apply (x : {x : Fin 2 // x ≠ 0}) :
    finTwoNeZeroEquivFinOne x = 0 := by
  rw [finTwoNeZeroEquivFinOne]; rfl

/-- The inverse of `finTwoNeZeroEquivFinOne` sends every element of `Fin 1` to `⟨1, _⟩`. -/
@[simp, grind =]
theorem finTwoNeZeroEquivFinOne_symm_apply (y : Fin 1) :
    finTwoNeZeroEquivFinOne.symm y = ⟨1, by decide⟩ := by
  rw [finTwoNeZeroEquivFinOne]; rfl

private lemma coxeterATwo_odd_conn (x : Fin 2) :
    Relation.ReflTransGen (fun i j : Fin 2 ↦ Odd ((CoxeterMatrix.A 2) i j)) 0 x := by
  have hodd01 : Odd ((CoxeterMatrix.A 2) 0 1) := by
    have h3 : (CoxeterMatrix.A 2) (0 : Fin 2) (1 : Fin 2) = 3 :=
      coxeterMatrixA_eq_three (Or.inl rfl)
    exact h3 ▸ ⟨1, rfl⟩
  fin_cases x
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single hodd01

private noncomputable def coxeterATwoPermEquiv :
    PresentedGroup (Relator.relatorSet (coxeterRelators (CoxeterMatrix.A 2))) ≃*
      Equiv.Perm (Fin 3) :=
  (mulEquivCoxeterGroup (CoxeterMatrix.A 2)).trans (permCoxeterSystem 3).mulEquiv.symm

/-- **Index-two Coxeter--Schreier presentation of `alternatingGroup (Fin 3)`.**
Applying `mulEquivCommutatorCoxeter` to the `A₂` Coxeter matrix `CoxeterMatrix.A 2` on `Fin 2`
identifies the index-two Schreier rewritten presentation on `Fin 1` with the alternating group
`A₃`. -/
noncomputable def coxeterATwoSchreierEquivAlternatingThree :
    PresentedGroup
      (schreierRelators (0 : Fin 2) finTwoNeZeroEquivFinOne
        (coxeterSchreierSourceWords (CoxeterMatrix.A 2) [])) ≃*
      alternatingGroup (Fin 3) :=
  (mulEquivCommutatorCoxeter (CoxeterMatrix.A 2) 0 finTwoNeZeroEquivFinOne
      coxeterATwo_odd_conn).trans
    (((coxeterATwoPermEquiv.subgroupMap _).trans
      (MulEquiv.subgroupCongr
        ((Subgroup.map_commutator ⊤ ⊤ coxeterATwoPermEquiv.toMonoidHom).trans
          (by rw [Subgroup.map_top_of_surjective _ coxeterATwoPermEquiv.surjective]; rfl)))).trans
      (MulEquiv.subgroupCongr TauCeti.commutator_perm_fin_three_eq_alternatingGroup))

/-- Evaluating `coxeterATwoSchreierEquivAlternatingThree` at the unique Schreier generator
`PresentedGroup.of y` produces the `3`-cycle `finRotate 3` in `Equiv.Perm (Fin 3)`. -/
@[simp, grind =]
theorem coe_coxeterATwoSchreierEquivAlternatingThree_of (y : Fin 1) :
    (coxeterATwoSchreierEquivAlternatingThree (PresentedGroup.of y) : Equiv.Perm (Fin 3)) =
      finRotate 3 := by
  change coxeterATwoPermEquiv
      ((mulEquivCommutatorCoxeter (CoxeterMatrix.A 2) 0 finTwoNeZeroEquivFinOne
          coxeterATwo_odd_conn (PresentedGroup.of y) :
          PresentedGroup (Relator.relatorSet (coxeterRelators (CoxeterMatrix.A 2))))) =
      finRotate 3
  rw [coe_mulEquivCommutatorCoxeter_of, finTwoNeZeroEquivFinOne_symm_apply, map_mul]
  simp only [coxeterATwoPermEquiv, MulEquiv.trans_apply, mulEquivCoxeterGroup_apply_of,
    CoxeterSystem.mulEquiv_symm_simple]
  have hword : (permCoxeterSystem 3).simple (0 : Fin 2) * (permCoxeterSystem 3).simple (1 : Fin 2) =
      (permCoxeterSystem 3).wordProd (List.finRange 2) := by
    rw [List.finRange_succ, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil]
    simp [CoxeterSystem.wordProd]
  rw [hword, permCoxeterSystem_wordProd_finRange]

/-- Both `alternatingGroup (Fin 3)` and the `A₂` Coxeter--Schreier presented group are
nontrivial. -/
theorem nontrivial_coxeterATwoSchreier :
    Nontrivial (alternatingGroup (Fin 3)) ∧
      Nontrivial
        (PresentedGroup
          (schreierRelators (0 : Fin 2) finTwoNeZeroEquivFinOne
            (coxeterSchreierSourceWords (CoxeterMatrix.A 2) []))) := by
  have hrot :
      coxeterATwoSchreierEquivAlternatingThree (PresentedGroup.of (0 : Fin 1)) ≠ 1 := by
    intro h
    have hperm :
        (coxeterATwoSchreierEquivAlternatingThree (PresentedGroup.of (0 : Fin 1)) :
            Equiv.Perm (Fin 3)) = 1 :=
      congrArg Subtype.val h
    rw [coe_coxeterATwoSchreierEquivAlternatingThree_of] at hperm
    exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hperm) (by decide)
  have hA3 : Nontrivial (alternatingGroup (Fin 3)) :=
    ⟨⟨coxeterATwoSchreierEquivAlternatingThree (PresentedGroup.of (0 : Fin 1)), 1, hrot⟩⟩
  exact ⟨hA3,
    (Equiv.nontrivial_congr coxeterATwoSchreierEquivAlternatingThree.toEquiv).mpr hA3⟩

end CoxeterATwoAlternatingThree

end PaperLib.GroupTheory.Presentation

end
