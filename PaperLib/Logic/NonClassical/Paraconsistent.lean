/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Closure

/-!
# Paraconsistent Consequence Operators and Logics of Formal Inconsistency

Abstract Tarskian consequence operators (modeled via `ClosureOperator (Set F)`), syntactical
consistency, inconsistency of premise sets, triviality, paraconsistency, gentle explosion,
Logics of Formal Inconsistency (LFIs), and the canonical minimal Hilbert-style LFI `mbC`, all
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Logic.IsInconsistentSet`: a formula set `Γ` is inconsistent with respect to `neg`
  when `∃ A, A ∈ Γ ∧ neg A ∈ Γ`.
- `PaperLib.Logic.IsConsistentLogic`, `PaperLib.Logic.IsNegationCompleteConsistent`: simple
  negation consistency (`¬ IsInconsistentSet neg (C ∅)`) and negation-complete consistency
  (`∀ A, A ∈ C ∅ ↔ neg A ∉ C ∅`) of a consequence operator `C : ClosureOperator (Set F)`.
- `PaperLib.Logic.Trivializes`, `PaperLib.Logic.IsTrivialLogic`: a premise set `Γ` trivializes
  `C` when `C Γ = Set.univ`, and `C` is trivial when `C ∅ = Set.univ`.
- `PaperLib.Logic.IsParaconsistent`, `PaperLib.Logic.IsExplosive`: existence of a non-trivializing
  inconsistent set versus explosion of every inconsistent deductive closure.
- `PaperLib.Logic.IsGentlyExplosive`, `PaperLib.Logic.IsLFI`: Gentle Principle of Explosion and
  Logics of Formal Inconsistency with primitive consistency operator `circ : F → F`.
- `PaperLib.Logic.LFIFormula`, `PaperLib.Logic.MbcDerivable`, `PaperLib.Logic.mbcConsequence`,
  `PaperLib.Logic.mbcWithCircConsequence`: syntax, Hilbert calculus, and Tarskian consequence
  operators for the minimal LFI `mbC` and its axiom extensions `{∘p | p ∈ S}`.

## Main results

- `PaperLib.Logic.isConsistentLogic_id`: the discrete rule-free consequence operator
  `ClosureOperator.id (Set F)` is negation-consistent.
- `PaperLib.Logic.Trivializes.isInconsistentSet_closure`,
  `PaperLib.Logic.IsParaconsistent.exists_inconsistent_closure_not_trivial`: over a nonempty
  language, triviality of `C Γ` implies inconsistency of `C Γ`, whereas the converse fails in
  every paraconsistent logic.
- `PaperLib.Logic.IsLFI.trivializes_triple`,
  `PaperLib.Logic.IsLFI.trivializes_union_triple`,
  `PaperLib.Logic.not_isLFI_of_not_trivializes_triple`: in any LFI over `(F, neg, circ)`, explicit
  contradiction triples `{A, neg A, circ A}` always trivialize `C`, so no LFI over the same
  `(neg, circ)` can avoid trivialization on `{A, neg A, circ A}`.
- `PaperLib.Logic.isLFI_mbcConsequence`,
  `PaperLib.Logic.exists_lfi_pair_trivializes_left_not_right`: `mbC` is an LFI over any nonempty
  atom type, and over a nontrivial atom type there exist two LFIs sharing `(neg, circ)` separated
  by `{p, ¬p}` when `∘p` is an axiom of the stronger logic rather than a premise.

## References

- A. Tarski, *Über einige fundamentale Begriffe der Metamathematik*, C. R. Soc. Sci. Lett.
  Varsovie Cl. III **23** (1930), 22–29.
- N. C. A. da Costa, *On the Theory of Inconsistent Formal Systems*, Anuário da Sociedade
  Brasileira de Matemática **2** (1958), no. 2, 16–19.
- W. A. Carnielli and J. Marcos, *A taxonomy of C-systems*, in *Paraconsistency: The Logical Way
  to the Inconsistent*, Lecture Notes in Pure and Applied Mathematics **228**, Marcel Dekker /
  CRC Press (2002), 1–94, ISBN 978-0-8247-0805-4.
- W. A. Carnielli, M. E. Coniglio, and J. Marcos, *Logics of Formal Inconsistency*, in *Handbook
  of Philosophical Logic*, 2nd ed., Vol. 14, Springer (2007), 1–93,
  doi:10.1007/978-1-4020-6324-4_1.

## Tags

paraconsistent logic, consequence operator, logic of formal inconsistency, gentle explosion, mbC
-/

public section

universe u

namespace PaperLib.Logic

section AbstractConsequence

variable {F : Type u}

/-- A set of formulas `Γ` is syntactically inconsistent with respect to negation `neg` if it
contains both `A` and `neg A` for some formula `A`. -/
@[expose] def IsInconsistentSet (neg : F → F) (Γ : Set F) : Prop :=
  ∃ A : F, A ∈ Γ ∧ neg A ∈ Γ

/-- Characterization of `IsInconsistentSet` via `{A, neg A} ⊆ Γ`. -/
theorem isInconsistentSet_iff_pair_subset (neg : F → F) (Γ : Set F) :
    IsInconsistentSet neg Γ ↔ ∃ A : F, ({A, neg A} : Set F) ⊆ Γ := by
  constructor
  · rintro ⟨A, hA, hnA⟩
    exact ⟨A, Set.pair_subset hA hnA⟩
  · rintro ⟨A, hsub⟩
    exact ⟨A, hsub (Set.mem_insert A _), hsub (Set.mem_insert_of_mem A rfl)⟩

/-- The empty set of formulas is never inconsistent. -/
@[simp]
theorem not_isInconsistentSet_empty (neg : F → F) :
    ¬ IsInconsistentSet neg (∅ : Set F) := by
  rintro ⟨_, h, _⟩
  exact h

/-- Monotonicity of inconsistency under set inclusion. -/
theorem IsInconsistentSet.mono {neg : F → F} {Γ Δ : Set F}
    (h : Γ ⊆ Δ) (hΓ : IsInconsistentSet neg Γ) : IsInconsistentSet neg Δ := by
  rcases hΓ with ⟨A, hA, hnA⟩
  exact ⟨A, h hA, h hnA⟩

/-- Every explicit contradiction pair `{A, neg A}` is an inconsistent set. -/
theorem isInconsistentSet_pair (neg : F → F) (A : F) :
    IsInconsistentSet neg ({A, neg A} : Set F) :=
  ⟨A, Set.mem_insert A _, Set.mem_insert_of_mem A rfl⟩

/-- Over a nonempty language `F`, the universal set `Set.univ` is inconsistent. -/
theorem isInconsistentSet_univ [Nonempty F] (neg : F → F) :
    IsInconsistentSet neg (Set.univ : Set F) :=
  let ⟨A⟩ := ‹Nonempty F›
  ⟨A, trivial, trivial⟩

/-- A Tarskian consequence operator `C : ClosureOperator (Set F)` is negation-consistent if its
theorem set `C ∅` contains no pair `A` and `neg A`. -/
@[expose] def IsConsistentLogic (C : ClosureOperator (Set F)) (neg : F → F) : Prop :=
  ¬ IsInconsistentSet neg (C ∅)

/-- Pointwise characterization of `IsConsistentLogic`. -/
theorem isConsistentLogic_iff (C : ClosureOperator (Set F)) (neg : F → F) :
    IsConsistentLogic C neg ↔ ∀ A : F, A ∈ C ∅ → neg A ∉ C ∅ := by
  unfold IsConsistentLogic IsInconsistentSet
  push Not
  rfl

/-- Stripping all axioms and inference rules (`ClosureOperator.id (Set F)`) yields a
negation-consistent consequence operator. -/
theorem isConsistentLogic_id (neg : F → F) :
    IsConsistentLogic (ClosureOperator.id (Set F)) neg := by
  simp [IsConsistentLogic]

/-- A consequence operator `C` is negation-complete and consistent if `A ∈ C ∅ ↔ neg A ∉ C ∅`
for every formula `A`. -/
@[expose] def IsNegationCompleteConsistent (C : ClosureOperator (Set F)) (neg : F → F) : Prop :=
  ∀ A : F, A ∈ C ∅ ↔ neg A ∉ C ∅

/-- Negation-complete consistency implies simple negation consistency. -/
theorem IsNegationCompleteConsistent.isConsistentLogic
    {C : ClosureOperator (Set F)} {neg : F → F}
    (h : IsNegationCompleteConsistent C neg) : IsConsistentLogic C neg := by
  rw [isConsistentLogic_iff]
  intro A hA
  exact (h A).mp hA

/-- Over a nonempty language, the rule-free operator `ClosureOperator.id (Set F)` is not
negation-complete because `C ∅ = ∅` derives neither `A` nor `neg A`. -/
theorem not_isNegationCompleteConsistent_id [Nonempty F] (neg : F → F) :
    ¬ IsNegationCompleteConsistent (ClosureOperator.id (Set F)) neg := by
  let ⟨A⟩ := ‹Nonempty F›
  intro h
  have hiff := h A
  simp at hiff

/-- A set of premises `Γ` trivializes `C` if the deductive closure `C Γ` equals the entire
language `Set.univ`. -/
@[expose] def Trivializes (C : ClosureOperator (Set F)) (Γ : Set F) : Prop :=
  C Γ = Set.univ

/-- Pointwise characterization of `Trivializes`: every formula `A : F` belongs to `C Γ`. -/
theorem trivializes_iff (C : ClosureOperator (Set F)) (Γ : Set F) :
    Trivializes C Γ ↔ ∀ A : F, A ∈ C Γ :=
  Set.eq_univ_iff_forall

/-- The entire language `Set.univ` trivializes every closure operator `C`. -/
@[simp]
theorem trivializes_univ (C : ClosureOperator (Set F)) :
    Trivializes C (Set.univ : Set F) :=
  Set.eq_univ_of_univ_subset (C.le_closure Set.univ)

/-- Monotonicity of `Trivializes` under premise-set inclusion. -/
theorem Trivializes.mono {C : ClosureOperator (Set F)} {Γ Δ : Set F}
    (h : Γ ⊆ Δ) (hΓ : Trivializes C Γ) : Trivializes C Δ :=
  Set.eq_univ_of_univ_subset (hΓ ▸ C.monotone h)

/-- Over a nonempty language, if `Γ` trivializes `C` then the deductive closure `C Γ` is
inconsistent with respect to any unary operator `neg`. -/
theorem Trivializes.isInconsistentSet_closure [Nonempty F]
    {C : ClosureOperator (Set F)} {Γ : Set F} (neg : F → F)
    (h : Trivializes C Γ) : IsInconsistentSet neg (C Γ) := by
  rw [h]
  exact isInconsistentSet_univ neg

/-- A logic `C` is trivial if the empty premise set trivializes `C` (`C ∅ = Set.univ`). -/
@[expose] def IsTrivialLogic (C : ClosureOperator (Set F)) : Prop :=
  Trivializes C ∅

/-- Pointwise characterization of `IsTrivialLogic`. -/
theorem isTrivialLogic_iff (C : ClosureOperator (Set F)) :
    IsTrivialLogic C ↔ ∀ A : F, A ∈ C ∅ :=
  trivializes_iff C ∅

/-- A consequence operator `C` is paraconsistent with respect to `neg` if there exists an
inconsistent set `Γ` that does not trivialize `C`. -/
@[expose] def IsParaconsistent (C : ClosureOperator (Set F)) (neg : F → F) : Prop :=
  ∃ Γ : Set F, IsInconsistentSet neg Γ ∧ ¬ Trivializes C Γ

/-- Characterization of `IsParaconsistent` via contradiction pairs `{A, neg A}`: `C` is
paraconsistent iff `B ∉ C {A, neg A}` for some formulas `A, B : F`. -/
theorem isParaconsistent_iff_exists_pair (C : ClosureOperator (Set F)) (neg : F → F) :
    IsParaconsistent C neg ↔ ∃ A B : F, B ∉ C ({A, neg A} : Set F) := by
  constructor
  · rintro ⟨Γ, ⟨A, hA, hnA⟩, hnt⟩
    rw [trivializes_iff] at hnt
    push Not at hnt
    rcases hnt with ⟨B, hB⟩
    exact ⟨A, B, fun hmem ↦ hB (C.monotone (Set.pair_subset hA hnA) hmem)⟩
  · rintro ⟨A, B, hB⟩
    refine ⟨{A, neg A}, isInconsistentSet_pair neg A, ?_⟩
    rw [trivializes_iff]
    intro hall
    exact hB (hall B)

/-- In any paraconsistent logic, there exists a premise set `Γ` whose deductive closure `C Γ` is
inconsistent yet not trivial. -/
theorem IsParaconsistent.exists_inconsistent_closure_not_trivial
    {C : ClosureOperator (Set F)} {neg : F → F} (h : IsParaconsistent C neg) :
    ∃ Γ : Set F, IsInconsistentSet neg (C Γ) ∧ ¬ Trivializes C Γ := by
  rcases h with ⟨Γ, hinc, hnt⟩
  exact ⟨Γ, hinc.mono (C.le_closure Γ), hnt⟩

/-- A consequence operator `C` is explosive (*ex contradictione sequitur quodlibet*) with respect
to `neg` if every inconsistent deductive closure `C Γ` is trivial. -/
@[expose] def IsExplosive (C : ClosureOperator (Set F)) (neg : F → F) : Prop :=
  ∀ Γ : Set F, IsInconsistentSet neg (C Γ) → Trivializes C Γ

/-- No explosive consequence operator is paraconsistent. -/
theorem not_isParaconsistent_of_isExplosive
    {C : ClosureOperator (Set F)} {neg : F → F} (h : IsExplosive C neg) :
    ¬ IsParaconsistent C neg := by
  intro hp
  rcases hp.exists_inconsistent_closure_not_trivial with ⟨Γ, hinc, hnt⟩
  exact hnt (h Γ hinc)

/-- Over a nonempty language, an explosive logic has `C Γ` inconsistent iff `Γ` trivializes `C`. -/
theorem isInconsistentSet_closure_iff_trivializes_of_isExplosive [Nonempty F]
    {C : ClosureOperator (Set F)} {neg : F → F} (h : IsExplosive C neg) (Γ : Set F) :
    IsInconsistentSet neg (C Γ) ↔ Trivializes C Γ :=
  ⟨h Γ, fun ht ↦ ht.isInconsistentSet_closure neg⟩

/-- Gentle Principle of Explosion with respect to negation `neg` and consistency operator `circ`:
whenever `A`, `neg A`, and `circ A` all belong to `C Γ`, `Γ` trivializes `C`. -/
@[expose] def IsGentlyExplosive (C : ClosureOperator (Set F)) (neg circ : F → F) : Prop :=
  ∀ (Γ : Set F) (A : F), A ∈ C Γ → neg A ∈ C Γ → circ A ∈ C Γ → Trivializes C Γ

/-- A Logic of Formal Inconsistency (LFI, Carnielli and Marcos 2002) over language `F` with
negation `neg` and consistency connective `circ`: `C` is paraconsistent, neither `{A, circ A}`
nor `{neg A, circ A}` universally trivializes `C`, and `C` satisfies the Gentle Principle of
Explosion. -/
structure IsLFI (C : ClosureOperator (Set F)) (neg circ : F → F) : Prop where
  /-- Paraconsistency with respect to `neg`. -/
  paraconsistent : IsParaconsistent C neg
  /-- Consistency assertions `{A, circ A}` do not universally trivialize `C`. -/
  consistent_pos_non_trivial :
    ∃ (Γ : Set F) (A : F), A ∈ Γ ∧ circ A ∈ Γ ∧ ¬ Trivializes C Γ
  /-- Negated consistency assertions `{neg A, circ A}` do not universally trivialize `C`. -/
  consistent_neg_non_trivial :
    ∃ (Γ : Set F) (A : F), neg A ∈ Γ ∧ circ A ∈ Γ ∧ ¬ Trivializes C Γ
  /-- Gentle Principle of Explosion for triples `A, neg A, circ A ∈ C Γ`. -/
  gently_explosive : IsGentlyExplosive C neg circ

/-- In any LFI, deriving `{A, neg A, circ A} ⊆ C Γ` forces `C Γ = Set.univ`. -/
theorem IsLFI.trivializes_of_subset_closure
    {C : ClosureOperator (Set F)} {neg circ : F → F} (h : IsLFI C neg circ)
    {Γ : Set F} {A : F} (hsub : ({A, neg A, circ A} : Set F) ⊆ C Γ) :
    Trivializes C Γ :=
  h.gently_explosive Γ A
    (hsub (Set.mem_insert A _))
    (hsub (Set.mem_insert_of_mem A (Set.mem_insert (neg A) _)))
    (hsub (Set.mem_insert_of_mem A (Set.mem_insert_of_mem (neg A) rfl)))

/-- Every explicit gently-explosive contradiction `{A, neg A, circ A}` trivializes any LFI `C`. -/
theorem IsLFI.trivializes_triple
    {C : ClosureOperator (Set F)} {neg circ : F → F} (h : IsLFI C neg circ) (A : F) :
    Trivializes C ({A, neg A, circ A} : Set F) :=
  h.trivializes_of_subset_closure (C.le_closure _)

/-- Adjoining `{B, neg B, circ B}` to any premise set `Γ` trivializes any LFI `C`. -/
theorem IsLFI.trivializes_union_triple
    {C : ClosureOperator (Set F)} {neg circ : F → F} (h : IsLFI C neg circ)
    (Γ : Set F) (B : F) :
    Trivializes C (Γ ∪ ({B, neg B, circ B} : Set F)) :=
  (h.trivializes_triple B).mono Set.subset_union_right

/-- Non-postponability of explicit `circ`-contradiction triviality across LFIs: if a consequence
operator `C'` fails to be trivialized by a premise set `Γ` containing `{A, neg A, circ A}`, then
`C'` cannot be an LFI with respect to `(neg, circ)`. -/
theorem not_isLFI_of_not_trivializes_triple
    {C' : ClosureOperator (Set F)} {neg circ : F → F} {Γ : Set F} {A : F}
    (hsub : ({A, neg A, circ A} : Set F) ⊆ Γ) (hnt : ¬ Trivializes C' Γ) :
    ¬ IsLFI C' neg circ :=
  fun hLFI ↦ hnt ((hLFI.trivializes_triple A).mono hsub)

end AbstractConsequence

/-! ### The Canonical Minimal Logic of Formal Inconsistency `mbC` -/

/-- Propositional formulas over `Atom` equipped with primitive negation `neg` and primitive
consistency operator `circ` (`∘`). -/
inductive LFIFormula (Atom : Type u) : Type u where
  /-- Propositional variable. -/
  | atom (p : Atom)
  /-- Conjunction `A ∧ B`. -/
  | and (A B : LFIFormula Atom)
  /-- Disjunction `A ∨ B`. -/
  | or (A B : LFIFormula Atom)
  /-- Implication `A → B`. -/
  | imp (A B : LFIFormula Atom)
  /-- Paraconsistent negation `¬A`. -/
  | neg (A : LFIFormula Atom)
  /-- Primitive consistency connective `∘A`. -/
  | circ (A : LFIFormula Atom)
  deriving DecidableEq

/-- Hilbert-style derivability for `mbC` extended by atomic consistency axioms `{∘p | p ∈ S}`
(with `S = ∅` giving pure `mbC` of Carnielli and Marcos 2002). -/
inductive MbcDerivable {Atom : Type u} (S : Set Atom) (Γ : Set (LFIFormula Atom)) :
    LFIFormula Atom → Prop where
  /-- Premise assumption `A ∈ Γ`. -/
  | hyp {A : LFIFormula Atom} (h : A ∈ Γ) : MbcDerivable S Γ A
  /-- Additional atomic consistency axiom `∘p` for `p ∈ S`. -/
  | circAx {p : Atom} (hp : p ∈ S) : MbcDerivable S Γ (.circ (.atom p))
  /-- Modus ponens: from `A → B` and `A`, infer `B`. -/
  | mp {A B : LFIFormula Atom} :
      MbcDerivable S Γ (.imp A B) → MbcDerivable S Γ A → MbcDerivable S Γ B
  /-- Positive implication axiom `A → (B → A)`. -/
  | axK (A B : LFIFormula Atom) : MbcDerivable S Γ (.imp A (.imp B A))
  /-- Positive distribution axiom `(A → (B → C)) → ((A → B) → (A → C))`. -/
  | axS (A B C : LFIFormula Atom) :
      MbcDerivable S Γ (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))
  /-- Left conjunction elimination `(A ∧ B) → A`. -/
  | andElimL (A B : LFIFormula Atom) : MbcDerivable S Γ (.imp (.and A B) A)
  /-- Right conjunction elimination `(A ∧ B) → B`. -/
  | andElimR (A B : LFIFormula Atom) : MbcDerivable S Γ (.imp (.and A B) B)
  /-- Conjunction introduction `A → (B → (A ∧ B))`. -/
  | andIntro (A B : LFIFormula Atom) : MbcDerivable S Γ (.imp A (.imp B (.and A B)))
  /-- Left disjunction introduction `A → (A ∨ B)`. -/
  | orIntroL (A B : LFIFormula Atom) : MbcDerivable S Γ (.imp A (.or A B))
  /-- Right disjunction introduction `B → (A ∨ B)`. -/
  | orIntroR (A B : LFIFormula Atom) : MbcDerivable S Γ (.imp B (.or A B))
  /-- Disjunction elimination `(A → C) → ((B → C) → ((A ∨ B) → C))`. -/
  | orElim (A B C : LFIFormula Atom) :
      MbcDerivable S Γ (.imp (.imp A C) (.imp (.imp B C) (.imp (.or A B) C)))
  /-- Peirce's law `((A → B) → A) → A`. -/
  | peirce (A B : LFIFormula Atom) :
      MbcDerivable S Γ (.imp (.imp (.imp A B) A) A)
  /-- Law of Excluded Middle `A ∨ ¬A`. -/
  | lem (A : LFIFormula Atom) : MbcDerivable S Γ (.or A (.neg A))
  /-- Gentle Principle of Explosion schema `∘A → (A → (¬A → B))` (`bc1`). -/
  | bc1 (A B : LFIFormula Atom) :
      MbcDerivable S Γ (.imp (.circ A) (.imp A (.imp (.neg A) B)))

private theorem MbcDerivable.cut {Atom : Type u} {S : Set Atom}
    {Γ Δ : Set (LFIFormula Atom)} (hsub : Γ ⊆ {B | MbcDerivable S Δ B})
    {A : LFIFormula Atom} (hd : MbcDerivable S Γ A) : MbcDerivable S Δ A := by
  induction hd with
  | hyp h => exact hsub h
  | circAx hp => exact .circAx hp
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axK A B => exact .axK A B
  | axS A B C => exact .axS A B C
  | andElimL A B => exact .andElimL A B
  | andElimR A B => exact .andElimR A B
  | andIntro A B => exact .andIntro A B
  | orIntroL A B => exact .orIntroL A B
  | orIntroR A B => exact .orIntroR A B
  | orElim A B C => exact .orElim A B C
  | peirce A B => exact .peirce A B
  | lem A => exact .lem A
  | bc1 A B => exact .bc1 A B

/-- Tarskian consequence operator of `mbC` extended by `{∘p | p ∈ S}`. -/
def mbcWithCircConsequence (Atom : Type u) (S : Set Atom) :
    ClosureOperator (Set (LFIFormula Atom)) :=
  ClosureOperator.mk₂
    (fun Γ ↦ {A | MbcDerivable S Γ A})
    (fun _ _ hA ↦ MbcDerivable.hyp hA)
    (fun _ _ hsub _ hd ↦ MbcDerivable.cut hsub hd)

/-- Membership in `mbcWithCircConsequence` is `MbcDerivable`. -/
@[simp]
theorem mem_mbcWithCircConsequence_iff {Atom : Type u} (S : Set Atom)
    (Γ : Set (LFIFormula Atom)) (A : LFIFormula Atom) :
    A ∈ mbcWithCircConsequence Atom S Γ ↔ MbcDerivable S Γ A :=
  Iff.rfl

/-- Tarskian consequence operator of the pure minimal Logic of Formal Inconsistency `mbC`
(`S = ∅`). -/
def mbcConsequence (Atom : Type u) : ClosureOperator (Set (LFIFormula Atom)) :=
  mbcWithCircConsequence Atom ∅

/-- Membership in `mbcConsequence` is `MbcDerivable ∅`. -/
@[simp]
theorem mem_mbcConsequence_iff {Atom : Type u}
    (Γ : Set (LFIFormula Atom)) (A : LFIFormula Atom) :
    A ∈ mbcConsequence Atom Γ ↔ MbcDerivable ∅ Γ A :=
  Iff.rfl

/-- Three-valued truth table (`0` = false, `1` = purely true, `2` = dialetheic) validating `mbC`. -/
private inductive MbcVal : Type where
  | f
  | t
  | b
  deriving DecidableEq

private def MbcVal.desig : MbcVal → Bool
  | .f => false
  | .t => true
  | .b => true

private def MbcVal.eval {Atom : Type u} (v : Atom → MbcVal) : LFIFormula Atom → MbcVal
  | .atom p => v p
  | .and A B => if (eval v A).desig && (eval v B).desig then .t else .f
  | .or A B => if (eval v A).desig || (eval v B).desig then .t else .f
  | .imp A B => if !(eval v A).desig || (eval v B).desig then .t else .f
  | .neg A =>
      match eval v A with
      | .f => .t
      | .t => .f
      | .b => .b
  | .circ A =>
      match eval v A with
      | .f => .t
      | .t => .t
      | .b => .f

private theorem MbcVal.desig_and {Atom : Type u} (v : Atom → MbcVal) (A B : LFIFormula Atom) :
    (MbcVal.eval v (.and A B)).desig =
      ((MbcVal.eval v A).desig && (MbcVal.eval v B).desig) := by
  simp only [MbcVal.eval]
  cases (MbcVal.eval v A).desig <;> cases (MbcVal.eval v B).desig <;> rfl

private theorem MbcVal.desig_or {Atom : Type u} (v : Atom → MbcVal) (A B : LFIFormula Atom) :
    (MbcVal.eval v (.or A B)).desig =
      ((MbcVal.eval v A).desig || (MbcVal.eval v B).desig) := by
  simp only [MbcVal.eval]
  cases (MbcVal.eval v A).desig <;> cases (MbcVal.eval v B).desig <;> rfl

private theorem MbcVal.desig_imp {Atom : Type u} (v : Atom → MbcVal) (A B : LFIFormula Atom) :
    (MbcVal.eval v (.imp A B)).desig =
      (!(MbcVal.eval v A).desig || (MbcVal.eval v B).desig) := by
  simp only [MbcVal.eval]
  cases (MbcVal.eval v A).desig <;> cases (MbcVal.eval v B).desig <;> rfl

private theorem MbcVal.sound {Atom : Type u} {S : Set Atom} {Γ : Set (LFIFormula Atom)}
    (v : Atom → MbcVal) (hS : ∀ p ∈ S, v p ≠ .b)
    (hΓ : ∀ B ∈ Γ, (MbcVal.eval v B).desig = true)
    {A : LFIFormula Atom} (hd : MbcDerivable S Γ A) :
    (MbcVal.eval v A).desig = true := by
  induction hd with
  | hyp h => exact hΓ _ h
  | @circAx p hp =>
      have hne := hS p hp
      cases hvp : v p <;> simp_all [MbcVal.eval, MbcVal.desig]
  | mp _ _ ih₁ ih₂ =>
      rw [MbcVal.desig_imp, ih₂] at ih₁
      simpa using ih₁
  | axK A B =>
      simp only [MbcVal.desig_imp]
      cases (MbcVal.eval v A).desig <;> cases (MbcVal.eval v B).desig <;> rfl
  | axS A B C =>
      simp only [MbcVal.desig_imp]
      cases (MbcVal.eval v A).desig <;> cases (MbcVal.eval v B).desig <;>
        cases (MbcVal.eval v C).desig <;> rfl
  | andElimL A B =>
      simp only [MbcVal.desig_imp, MbcVal.desig_and]
      cases (MbcVal.eval v A).desig <;> cases (MbcVal.eval v B).desig <;> rfl
  | andElimR A B =>
      simp only [MbcVal.desig_imp, MbcVal.desig_and]
      cases (MbcVal.eval v A).desig <;> cases (MbcVal.eval v B).desig <;> rfl
  | andIntro A B =>
      simp only [MbcVal.desig_imp, MbcVal.desig_and]
      cases (MbcVal.eval v A).desig <;> cases (MbcVal.eval v B).desig <;> rfl
  | orIntroL A B =>
      simp only [MbcVal.desig_imp, MbcVal.desig_or]
      cases (MbcVal.eval v A).desig <;> cases (MbcVal.eval v B).desig <;> rfl
  | orIntroR A B =>
      simp only [MbcVal.desig_imp, MbcVal.desig_or]
      cases (MbcVal.eval v A).desig <;> cases (MbcVal.eval v B).desig <;> rfl
  | orElim A B C =>
      simp only [MbcVal.desig_imp, MbcVal.desig_or]
      cases (MbcVal.eval v A).desig <;> cases (MbcVal.eval v B).desig <;>
        cases (MbcVal.eval v C).desig <;> rfl
  | peirce A B =>
      simp only [MbcVal.desig_imp]
      cases (MbcVal.eval v A).desig <;> cases (MbcVal.eval v B).desig <;> rfl
  | lem A =>
      rw [MbcVal.desig_or]
      simp only [MbcVal.eval]
      cases MbcVal.eval v A <;> rfl
  | bc1 A B =>
      simp only [MbcVal.desig_imp]
      rcases h : MbcVal.eval v A with _ | _ | _ <;>
        simp [MbcVal.eval, h, MbcVal.desig]

/-- Gentle explosion holds for `mbcWithCircConsequence Atom S` for any `S : Set Atom`. -/
theorem isGentlyExplosive_mbcWithCircConsequence (Atom : Type u) (S : Set Atom) :
    IsGentlyExplosive (mbcWithCircConsequence Atom S) LFIFormula.neg LFIFormula.circ := by
  intro Γ A hA hnA hcA
  rw [trivializes_iff]
  intro B
  exact .mp (.mp (.mp (.bc1 A B) hcA) hA) hnA

/-- Whenever there exists an atom `q ∉ S`, `mbcWithCircConsequence Atom S` is a Logic of Formal
Inconsistency. -/
theorem isLFI_mbcWithCircConsequence {Atom : Type u} {S : Set Atom} {q : Atom} (hq : q ∉ S) :
    IsLFI (mbcWithCircConsequence Atom S) LFIFormula.neg LFIFormula.circ where
  paraconsistent := by
    classical
    refine ⟨{.atom q, .neg (.atom q)}, isInconsistentSet_pair _ _, ?_⟩
    rw [trivializes_iff]
    intro hall
    let v : Atom → MbcVal := fun r ↦ if r = q then .b else .t
    have hsnd := MbcVal.sound v
      (fun p hp hvb ↦ by simp only [v] at hvb; split_ifs at hvb with heq; exact hq (heq ▸ hp))
      (fun B hB ↦ by
        rcases hB with rfl | rfl <;> simp [MbcVal.eval, MbcVal.desig, v])
      (hall (.circ (.atom q)))
    simp [MbcVal.eval, MbcVal.desig, v] at hsnd
  consistent_pos_non_trivial := by
    refine ⟨{.atom q, .circ (.atom q)}, .atom q, Set.mem_insert _ _,
      Set.mem_insert_of_mem _ rfl, ?_⟩
    rw [trivializes_iff]
    intro hall
    have hsnd := MbcVal.sound (fun _ ↦ .t) (fun _ _ h ↦ by nomatch h)
      (fun B hB ↦ by rcases hB with rfl | rfl <;> rfl)
      (hall (.neg (.atom q)))
    simp [MbcVal.eval, MbcVal.desig] at hsnd
  consistent_neg_non_trivial := by
    refine ⟨{.neg (.atom q), .circ (.atom q)}, .atom q, Set.mem_insert _ _,
      Set.mem_insert_of_mem _ rfl, ?_⟩
    rw [trivializes_iff]
    intro hall
    have hsnd := MbcVal.sound (fun _ ↦ .f) (fun _ _ h ↦ by nomatch h)
      (fun B hB ↦ by rcases hB with rfl | rfl <;> rfl)
      (hall (.atom q))
    simp [MbcVal.eval, MbcVal.desig] at hsnd
  gently_explosive := isGentlyExplosive_mbcWithCircConsequence Atom S

/-- Over any nonempty atom type, the minimal system `mbC` (`mbcConsequence Atom`) is a Logic of
Formal Inconsistency. -/
theorem isLFI_mbcConsequence (Atom : Type u) [Nonempty Atom] :
    IsLFI (mbcConsequence Atom) LFIFormula.neg LFIFormula.circ :=
  let ⟨q⟩ := ‹Nonempty Atom›
  isLFI_mbcWithCircConsequence (Set.notMem_empty q)

/-- Over a nontrivial atom type (`∃ p q : Atom, p ≠ q`), there exist two LFIs `C` and `C'` sharing
the same `(neg, circ)` operators and a premise set `Γ = {atom p, ¬(atom p)}` such that
`{atom p, ¬(atom p), ∘(atom p)} ⊆ C Γ` (`Γ` trivializes `C`), while `Γ` does not trivialize `C'`. -/
theorem exists_lfi_pair_trivializes_left_not_right (Atom : Type u) [Nontrivial Atom] :
    ∃ (C C' : ClosureOperator (Set (LFIFormula Atom))) (Γ : Set (LFIFormula Atom))
      (A : LFIFormula Atom),
      IsLFI C LFIFormula.neg LFIFormula.circ ∧
      IsLFI C' LFIFormula.neg LFIFormula.circ ∧
      ({A, .neg A, .circ A} : Set (LFIFormula Atom)) ⊆ C Γ ∧
      Trivializes C Γ ∧
      ¬ Trivializes C' Γ := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Atom
  have hq : q ∉ ({p} : Set Atom) := fun h ↦ hpq (Set.mem_singleton_iff.mp h).symm
  let C := mbcWithCircConsequence Atom {p}
  let C' := mbcConsequence Atom
  let Γ : Set (LFIFormula Atom) := {.atom p, .neg (.atom p)}
  have hLFI_C : IsLFI C LFIFormula.neg LFIFormula.circ := isLFI_mbcWithCircConsequence hq
  have hLFI_C' : IsLFI C' LFIFormula.neg LFIFormula.circ := isLFI_mbcConsequence Atom
  have hsub : ({.atom p, .neg (.atom p), .circ (.atom p)} : Set (LFIFormula Atom)) ⊆ C Γ := by
    intro B hB
    rcases hB with rfl | rfl | rfl
    · exact MbcDerivable.hyp (Set.mem_insert _ _)
    · exact MbcDerivable.hyp (Set.mem_insert_of_mem _ rfl)
    · exact MbcDerivable.circAx (Set.mem_singleton p)
  refine ⟨C, C', Γ, .atom p, hLFI_C, hLFI_C', hsub, hLFI_C.trivializes_of_subset_closure hsub, ?_⟩
  rw [trivializes_iff]
  intro hall
  have hsnd := MbcVal.sound (fun _ ↦ .b) (fun _ hp ↦ by nomatch hp)
    (fun B hB ↦ by rcases hB with rfl | rfl <;> rfl)
    (hall (.circ (.atom p)))
  simp [MbcVal.eval, MbcVal.desig] at hsnd

end PaperLib.Logic
