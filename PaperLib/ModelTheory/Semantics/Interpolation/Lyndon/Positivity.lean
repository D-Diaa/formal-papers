/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.ModelTheory.Graph
public import TauCeti.ModelTheory.Infinitary.Polarity
public import TauCeti.ModelTheory.Infinitary.Satisfiability

import PaperLib.ModelTheory.Semantics.Interpolation.Lyndon.Interpolation
import PaperLib.ModelTheory.Semantics.Interpolation.Lyndon.Monotonicity
import TauCeti.ModelTheory.ModelExistence.CountableModel

/-!
# Relational Positivity, Homomorphism Preservation, Strict Positivity, and Witnesses

This module characterizes relational positivity (`negativeRelationsIn = ∅`) and negativity
(`positiveRelationsIn = ∅`) both on fixed carriers and along bijective $L$-homomorphisms, defines
strict syntactic positivity (`PaperLib.FirstOrder.Language.BoundedFormulaInf.positiveSigned` and
`PaperLib.FirstOrder.Language.BoundedFormulaInf.IsPositive`) with preservation along surjective
$L$-homomorphisms, and provides concrete nontrivial positive, negative, and inequality-obstruction
witnesses over `FirstOrder.Language.graph`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.FirstOrder.Language.BoundedFormulaInf.positiveSigned`,
  `PaperLib.FirstOrder.Language.BoundedFormulaInf.IsPositive`: signed and strict syntactic
  positivity of infinitary formulas (forbidding negated equality as well as negated relation
  symbols).
- `PaperLib.FirstOrder.Language.graphLoopSentence`,
  `PaperLib.FirstOrder.Language.boolSelfLoopStructure`,
  `PaperLib.FirstOrder.Language.graphLooplessSentence`,
  `PaperLib.FirstOrder.Language.graphAtLeastThreeSentence`: nontrivial positive, negative, and
  inequality-obstruction witnesses over `FirstOrder.Language.graph`.

## Main results

Inside `PaperLib.FirstOrder.Language`:

- `Sentenceω.exists_equiv_negativeRelationsIn_eq_empty_iff`,
  `Sentenceω.exists_equiv_positiveRelationsIn_eq_empty_iff`,
  `BoundedFormulaInf.realize_of_bijective_hom_signed`,
  `SentenceInf.realize_of_bijective_hom_of_negativeRelationsIn_eq_empty`,
  `SentenceInf.realize_of_bijective_hom_of_positiveRelationsIn_eq_empty`,
  `Sentenceω.exists_equiv_negativeRelationsIn_eq_empty_iff_bijective_hom`,
  `Sentenceω.exists_equiv_positiveRelationsIn_eq_empty_iff_bijective_hom`:
  fixed-carrier and bijective-homomorphism characterizations of relational positivity and
  negativity.
- `BoundedFormulaInf.positiveSigned.realize_of_surjective_hom`,
  `BoundedFormulaInf.IsPositive.realize_of_surjective_hom`,
  `BoundedFormulaInf.IsPositive.realize_sentenceInf_of_surjective_hom`:
  preservation of strictly positive formulas and sentences along surjective $L$-homomorphisms.
- `not_exists_equiv_negativeRelationsIn_eq_empty_graphLooplessSentence`,
  `not_forall_surjective_hom_realize_graphAtLeastThreeSentence`:
  non-vacuity and polarity/equality obstruction witnesses over `FirstOrder.Language.graph`.

## References

- R. C. Lyndon, *An interpolation theorem in the predicate calculus* (1959), Pacific Journal of
  Mathematics 9(1), 129–142, `doi:10.2140/pjm.1959.9.129`.
- R. C. Lyndon, *Properties preserved under homomorphism* (1959), Pacific Journal of Mathematics
  9(1), 143–154, `doi:10.2140/pjm.1959.9.143`.
- H. J. Keisler, *Model Theory for Infinitary Logic* (1971), Studies in Logic and the Foundations
  of Mathematics 62, North-Holland, Amsterdam, ISBN `0-7204-2258-2`,
  `doi:10.1016/s0049-237x(08)x7034-x`.
- W. Hodges, *Model Theory* (1993), Cambridge University Press, ISBN `978-0-521-30442-9`,
  `doi:10.1017/cbo9780511551574`.
- D. Marker, *Lectures on Infinitary Model Theory* (2016), Cambridge University Press,
  `doi:10.1017/cbo9781316855560`.

## Tags

model theory, infinitary logic, Lyndon interpolation, positive formula, homomorphism preservation
-/

public section

universe u v uι uα w w'

open FirstOrder FirstOrder.Language
open FirstOrder.Language.BoundedFormulaInf

namespace PaperLib.FirstOrder.Language

/-! ### Relational positivity, bijective homomorphisms, and strict positivity -/

section HomomorphismPreservation

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα} {n : ℕ}

/-- **Fixed-carrier characterization of relational positivity (`negativeRelationsIn = ∅`).** -/
theorem Sentenceω.exists_equiv_negativeRelationsIn_eq_empty_iff (φ : L.Sentenceω) :
    (∃ θ : L.Sentenceω, θ.functionsIn ⊆ φ.functionsIn ∧
      θ.positiveRelationsIn ⊆ φ.positiveRelationsIn ∧
      θ.negativeRelationsIn = ∅ ∧ φ.Entails θ ∧ θ.Entails φ) ↔
    ∀ (M : Type (max u v)) [Nonempty M] (S S' : L.Structure M),
      (∀ {k} (f : L.Functions k),
        ∀ xs, @Structure.funMap L M S k f xs = @Structure.funMap L M S' k f xs) →
      (∀ {k} (R : L.Relations k),
        ∀ xs, @Structure.RelMap L M S k R xs → @Structure.RelMap L M S' k R xs) →
      @SentenceInf.Realize L ℕ φ M S → @SentenceInf.Realize L ℕ φ M S' := by
  simpa only [Set.univ_inter, Set.empty_inter, Set.subset_empty_iff, Set.mem_univ,
    Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, forall_true_left] using
    Sentenceω.exists_equiv_relationsInSigned_subset_inter_iff φ Set.univ Set.univ ∅

/-- **Fixed-carrier characterization of relational negativity (`positiveRelationsIn = ∅`).** -/
theorem Sentenceω.exists_equiv_positiveRelationsIn_eq_empty_iff (φ : L.Sentenceω) :
    (∃ θ : L.Sentenceω, θ.functionsIn ⊆ φ.functionsIn ∧
      θ.negativeRelationsIn ⊆ φ.negativeRelationsIn ∧
      θ.positiveRelationsIn = ∅ ∧ φ.Entails θ ∧ θ.Entails φ) ↔
    ∀ (M : Type (max u v)) [Nonempty M] (S S' : L.Structure M),
      (∀ {k} (f : L.Functions k),
        ∀ xs, @Structure.funMap L M S k f xs = @Structure.funMap L M S' k f xs) →
      (∀ {k} (R : L.Relations k),
        ∀ xs, @Structure.RelMap L M S' k R xs → @Structure.RelMap L M S k R xs) →
      @SentenceInf.Realize L ℕ φ M S → @SentenceInf.Realize L ℕ φ M S' := by
  have hiff := Sentenceω.exists_equiv_relationsInSigned_subset_inter_iff φ Set.univ ∅ Set.univ
  simp only [Set.univ_inter, Set.empty_inter, Set.subset_empty_iff, Set.mem_univ,
    Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, forall_true_left] at hiff
  exact (exists_congr fun _ ↦ by tauto).trans hiff

/-- **Signed preservation of relationally one-sided formulas along bijective**
**$L$-homomorphisms.** -/
theorem BoundedFormulaInf.realize_of_bijective_hom_signed
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (h : M →[L] N) (hh : Function.Bijective h) (s : Bool)
    (θ : L.BoundedFormulaInf ι α n) (hθ : θ.relationsInSigned (!s) = ∅)
    {v : α → M} {xs : Fin n → M} :
    if s then θ.Realize v xs → θ.Realize (h ∘ v) (h ∘ xs)
    else θ.Realize (h ∘ v) (h ∘ xs) → θ.Realize v xs := by
  induction θ generalizing s with
  | falsum => cases s <;> simp
  | equal =>
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, realize_equal, ← Sum.comp_elim,
      HomClass.realize_term, hh.1.eq_iff, imp_self]
  | rel R _ =>
    cases s with
    | true =>
      simp only [↓reduceIte, realize_rel, ← Sum.comp_elim, HomClass.realize_term]
      exact h.map_rel R _
    | false => simp at hθ
  | imp φ ψ ihφ ihψ =>
    rw [relationsInSigned_imp, Bool.not_not, Set.union_empty_iff] at hθ
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, realize_imp]
    · exact fun h' hφ ↦ ihψ false hθ.2 (h' (ihφ true (by simpa using hθ.1) hφ))
    · exact fun h' hφ ↦ ihψ true hθ.2 (h' (ihφ false (by simpa using hθ.1) hφ))
  | all _ ih =>
    rw [relationsInSigned_all] at hθ
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, realize_all]
    · exact fun h' y ↦ ih false hθ (by simpa only [Fin.comp_snoc] using h' (h y))
    · intro h' z; obtain ⟨y, rfl⟩ := hh.2 z; rw [← Fin.comp_snoc]; exact ih true hθ (h' y)
  | iSup _ ih =>
    rw [relationsInSigned_iSup, Set.iUnion_eq_empty] at hθ
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, realize_iSup] <;>
      exact fun ⟨i, hi⟩ ↦ ⟨i, ih i _ (hθ i) hi⟩
  | iInf _ ih =>
    rw [relationsInSigned_iInf, Set.iUnion_eq_empty] at hθ
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, realize_iInf] <;>
      exact fun h' i ↦ ih i _ (hθ i) (h' i)

/-- A sentence with `negativeRelationsIn = ∅` transfers forward along every bijective
$L$-homomorphism `h : M →[L] N`. -/
theorem SentenceInf.realize_of_bijective_hom_of_negativeRelationsIn_eq_empty
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (h : M →[L] N) (hh : Function.Bijective h)
    {θ : L.SentenceInf ι} (hθ : θ.negativeRelationsIn = ∅)
    (hM : θ.Realize M) : θ.Realize N := by
  rw [SentenceInf.realize_def, FormulaInf.realize_def] at hM ⊢
  simpa only [Subsingleton.elim (h ∘ (Empty.elim : Empty → M)) Empty.elim,
    Unique.eq_default (h ∘ (default : Fin 0 → M))] using
    BoundedFormulaInf.realize_of_bijective_hom_signed h hh true θ hθ hM

/-- A sentence with `positiveRelationsIn = ∅` reflects backward along every bijective
$L$-homomorphism `h : M →[L] N`. -/
theorem SentenceInf.realize_of_bijective_hom_of_positiveRelationsIn_eq_empty
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (h : M →[L] N) (hh : Function.Bijective h)
    {θ : L.SentenceInf ι} (hθ : θ.positiveRelationsIn = ∅)
    (hN : θ.Realize N) : θ.Realize M := by
  rw [SentenceInf.realize_def, FormulaInf.realize_def] at hN ⊢
  rw [← Subsingleton.elim (h ∘ (Empty.elim : Empty → M)) Empty.elim,
    ← Unique.eq_default (h ∘ (default : Fin 0 → M))] at hN
  exact BoundedFormulaInf.realize_of_bijective_hom_signed h hh false θ hθ hN

/-- **Bijective-homomorphism characterization of relational positivity.** -/
theorem Sentenceω.exists_equiv_negativeRelationsIn_eq_empty_iff_bijective_hom
    (φ : L.Sentenceω) :
    (∃ θ : L.Sentenceω, θ.functionsIn ⊆ φ.functionsIn ∧
      θ.positiveRelationsIn ⊆ φ.positiveRelationsIn ∧
      θ.negativeRelationsIn = ∅ ∧ φ.Entails θ ∧ θ.Entails φ) ↔
    ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
      (h : M →[L] N), Function.Bijective h →
      SentenceInf.Realize φ M → SentenceInf.Realize φ N := by
  refine ⟨fun ⟨θ, _, _, hN, hφθ, hθφ⟩ M N _ _ _ _ h hh hφM ↦
    hθφ.realize N (SentenceInf.realize_of_bijective_hom_of_negativeRelationsIn_eq_empty h hh hN
      (hφθ.realize M hφM)), fun hbij ↦ ?_⟩
  rw [exists_equiv_negativeRelationsIn_eq_empty_iff]
  exact fun M _ S S' hF hR hφS ↦
    @hbij M M S S' ‹_› ‹_›
      (@Language.Hom.mk L M M S S' id (fun f xs ↦ hF f xs) (fun R xs ↦ hR R xs))
      Function.bijective_id hφS

/-- **Bijective-homomorphism characterization of relational negativity.** -/
theorem Sentenceω.exists_equiv_positiveRelationsIn_eq_empty_iff_bijective_hom
    (φ : L.Sentenceω) :
    (∃ θ : L.Sentenceω, θ.functionsIn ⊆ φ.functionsIn ∧
      θ.negativeRelationsIn ⊆ φ.negativeRelationsIn ∧
      θ.positiveRelationsIn = ∅ ∧ φ.Entails θ ∧ θ.Entails φ) ↔
    ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
      (h : M →[L] N), Function.Bijective h →
      SentenceInf.Realize φ N → SentenceInf.Realize φ M := by
  refine ⟨fun ⟨θ, _, _, hP, hφθ, hθφ⟩ M N _ _ _ _ h hh hφN ↦
    hθφ.realize M (SentenceInf.realize_of_bijective_hom_of_positiveRelationsIn_eq_empty h hh hP
      (hφθ.realize N hφN)), fun hbij ↦ ?_⟩
  rw [exists_equiv_positiveRelationsIn_eq_empty_iff]
  exact fun M _ S S' hF hR hφS ↦
    @hbij M M S' S ‹_› ‹_›
      (@Language.Hom.mk L M M S' S id (fun f xs ↦ (hF f xs).symm) (fun R xs ↦ hR R xs))
      Function.bijective_id hφS

/-- **Signed strict positivity** of an infinitary formula: at `s = true`, both equality atoms and
relational atoms may occur only positively; at `s = false`, neither may occur positively. -/
def BoundedFormulaInf.positiveSigned : ∀ {n : ℕ}, Bool → L.BoundedFormulaInf ι α n → Prop
  | _, _, .falsum => True
  | _, s, .equal _ _ => s = true
  | _, s, .rel _ _ => s = true
  | _, s, .imp φ ψ => positiveSigned (!s) φ ∧ positiveSigned s ψ
  | _, s, .all φ => positiveSigned s φ
  | _, s, .iSup φs => ∀ i, positiveSigned s (φs i)
  | _, s, .iInf φs => ∀ i, positiveSigned s (φs i)

/-- **Strict syntactic positivity** of an infinitary formula: both relational atoms and equality
atoms occur only positively. -/
def BoundedFormulaInf.IsPositive (φ : L.BoundedFormulaInf ι α n) : Prop :=
  BoundedFormulaInf.positiveSigned true φ

/-- Unfolding equivalence for `BoundedFormulaInf.IsPositive`. -/
@[simp, grind =]
theorem BoundedFormulaInf.isPositive_iff {φ : L.BoundedFormulaInf ι α n} :
    BoundedFormulaInf.IsPositive φ ↔ BoundedFormulaInf.positiveSigned true φ := Iff.rfl

/-- `falsum` satisfies `positiveSigned s` at every polarity `s`. -/
@[simp, grind =]
theorem BoundedFormulaInf.positiveSigned_falsum (s : Bool) :
    BoundedFormulaInf.positiveSigned s (falsum : L.BoundedFormulaInf ι α n) ↔ True := Iff.rfl

/-- An equality atom satisfies `positiveSigned s` if and only if `s = true`. -/
@[simp, grind =]
theorem BoundedFormulaInf.positiveSigned_equal (s : Bool) (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    BoundedFormulaInf.positiveSigned s (equal t₁ t₂ : L.BoundedFormulaInf ι α n) ↔ s = true :=
  Iff.rfl

/-- A relation atom satisfies `positiveSigned s` if and only if `s = true`. -/
@[simp, grind =]
theorem BoundedFormulaInf.positiveSigned_rel (s : Bool) {k : ℕ} (R : L.Relations k)
    (ts : Fin k → L.Term (α ⊕ Fin n)) :
    BoundedFormulaInf.positiveSigned s (rel R ts : L.BoundedFormulaInf ι α n) ↔ s = true := Iff.rfl

/-- Polarity recursion for `positiveSigned` on implications. -/
@[simp, grind =]
theorem BoundedFormulaInf.positiveSigned_imp (s : Bool) (φ ψ : L.BoundedFormulaInf ι α n) :
    BoundedFormulaInf.positiveSigned s (φ.imp ψ) ↔
      BoundedFormulaInf.positiveSigned (!s) φ ∧ BoundedFormulaInf.positiveSigned s ψ := Iff.rfl

/-- Polarity recursion for `positiveSigned` on universal quantification. -/
@[simp, grind =]
theorem BoundedFormulaInf.positiveSigned_all (s : Bool) (φ : L.BoundedFormulaInf ι α (n + 1)) :
    BoundedFormulaInf.positiveSigned s φ.all ↔ BoundedFormulaInf.positiveSigned s φ := Iff.rfl

/-- Polarity recursion for `positiveSigned` on infinitary disjunctions. -/
@[simp, grind =]
theorem BoundedFormulaInf.positiveSigned_iSup (s : Bool) (φs : ι → L.BoundedFormulaInf ι α n) :
    BoundedFormulaInf.positiveSigned s (iSup φs) ↔
      ∀ i, BoundedFormulaInf.positiveSigned s (φs i) := Iff.rfl

/-- Polarity recursion for `positiveSigned` on infinitary conjunctions. -/
@[simp, grind =]
theorem BoundedFormulaInf.positiveSigned_iInf (s : Bool) (φs : ι → L.BoundedFormulaInf ι α n) :
    BoundedFormulaInf.positiveSigned s (iInf φs) ↔
      ∀ i, BoundedFormulaInf.positiveSigned s (φs i) := Iff.rfl

/-- Polarity recursion for `positiveSigned` on negation. -/
@[simp, grind =]
theorem BoundedFormulaInf.positiveSigned_not (s : Bool) (φ : L.BoundedFormulaInf ι α n) :
    BoundedFormulaInf.positiveSigned s φ.not ↔ BoundedFormulaInf.positiveSigned (!s) φ :=
  Iff.of_eq (and_true _)

/-- The constant formula `⊥` satisfies `positiveSigned s` at every polarity `s`. -/
@[simp]
theorem BoundedFormulaInf.positiveSigned_bot (s : Bool) :
    BoundedFormulaInf.positiveSigned s (⊥ : L.BoundedFormulaInf ι α n) := by simp [bot_def]

/-- The constant formula `⊤` satisfies `positiveSigned s` at every polarity `s`. -/
@[simp]
theorem BoundedFormulaInf.positiveSigned_top (s : Bool) :
    BoundedFormulaInf.positiveSigned s (⊤ : L.BoundedFormulaInf ι α n) := by simp [top_def]

/-- Polarity recursion for `positiveSigned` on binary conjunctions. -/
@[simp, grind =]
theorem BoundedFormulaInf.positiveSigned_inf (s : Bool) (φ ψ : L.BoundedFormulaInf ι α n) :
    BoundedFormulaInf.positiveSigned s (φ ⊓ ψ) ↔
      BoundedFormulaInf.positiveSigned s φ ∧ BoundedFormulaInf.positiveSigned s ψ := by
  simp [inf_def]

/-- Polarity recursion for `positiveSigned` on binary disjunctions. -/
@[simp, grind =]
theorem BoundedFormulaInf.positiveSigned_sup (s : Bool) (φ ψ : L.BoundedFormulaInf ι α n) :
    BoundedFormulaInf.positiveSigned s (φ ⊔ ψ) ↔
      BoundedFormulaInf.positiveSigned s φ ∧ BoundedFormulaInf.positiveSigned s ψ := by
  simp [sup_def]

/-- Polarity recursion for `positiveSigned` on existential quantification. -/
@[simp, grind =]
theorem BoundedFormulaInf.positiveSigned_ex (s : Bool) (φ : L.BoundedFormulaInf ι α (n + 1)) :
    BoundedFormulaInf.positiveSigned s φ.ex ↔ BoundedFormulaInf.positiveSigned s φ := by
  rw [show φ.ex = φ.not.all.not from rfl]; simp

/-- Polarity invariance of `positiveSigned` under universal closure `alls`. -/
@[simp, grind =]
theorem BoundedFormulaInf.positiveSigned_alls (s : Bool) (φ : L.BoundedFormulaInf ι α n) :
    BoundedFormulaInf.positiveSigned s φ.alls ↔ BoundedFormulaInf.positiveSigned s φ := by
  induction n with
  | zero => simp
  | succ _ ih => rw [alls_succ, ih, positiveSigned_all]

/-- Polarity invariance of `positiveSigned` under existential closure `exs`. -/
@[simp, grind =]
theorem BoundedFormulaInf.positiveSigned_exs (s : Bool) (φ : L.BoundedFormulaInf ι α n) :
    BoundedFormulaInf.positiveSigned s φ.exs ↔ BoundedFormulaInf.positiveSigned s φ := by
  induction n with
  | zero => simp
  | succ _ ih => rw [exs_succ, ih, positiveSigned_ex]

/-- Every formula satisfying `positiveSigned s` has no relation occurrences at `!s`. -/
theorem BoundedFormulaInf.positiveSigned.relationsInSigned_not_eq_empty {s : Bool}
    {φ : L.BoundedFormulaInf ι α n} (hφ : BoundedFormulaInf.positiveSigned s φ) :
    φ.relationsInSigned (!s) = ∅ := by
  induction φ generalizing s with
  | falsum => simp
  | equal => simp
  | rel => subst hφ; simp
  | imp _ _ ihφ ihψ =>
    simp only [relationsInSigned_imp, Bool.not_not, Set.union_empty_iff]
    exact ⟨by simpa using ihφ hφ.1, ihψ hφ.2⟩
  | all _ ih => simpa only [relationsInSigned_all] using ih hφ
  | iSup _ ih => simp [fun i ↦ ih i (hφ i)]
  | iInf _ ih => simp [fun i ↦ ih i (hφ i)]

/-- Every strictly positive formula has `negativeRelationsIn = ∅`. -/
theorem BoundedFormulaInf.IsPositive.negativeRelationsIn_eq_empty
    {φ : L.BoundedFormulaInf ι α n} (hφ : BoundedFormulaInf.IsPositive φ) :
    φ.negativeRelationsIn = ∅ :=
  hφ.relationsInSigned_not_eq_empty

/-- **Signed preservation of strictly positive/negative formulas along surjective
$L$-homomorphisms.** -/
theorem BoundedFormulaInf.positiveSigned.realize_of_surjective_hom
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (h : M →[L] N) (hh : Function.Surjective h) {s : Bool}
    {θ : L.BoundedFormulaInf ι α n} (hθ : BoundedFormulaInf.positiveSigned s θ)
    {v : α → M} {xs : Fin n → M} :
    if s then θ.Realize v xs → θ.Realize (h ∘ v) (h ∘ xs)
    else θ.Realize (h ∘ v) (h ∘ xs) → θ.Realize v xs := by
  induction θ generalizing s with
  | falsum => cases s <;> simp
  | equal =>
    subst hθ
    simp only [↓reduceIte, realize_equal, ← Sum.comp_elim, HomClass.realize_term]
    exact congrArg h
  | rel R _ =>
    subst hθ
    simp only [↓reduceIte, realize_rel, ← Sum.comp_elim, HomClass.realize_term]
    exact h.map_rel R _
  | imp _ _ ihφ ihψ =>
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
      realize_imp, positiveSigned_imp] at * <;>
      exact fun h' hφ ↦ ihψ hθ.2 (h' (ihφ hθ.1 hφ))
  | all _ ih =>
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, realize_all]
    · exact fun h' y ↦ ih hθ (by simpa only [Fin.comp_snoc] using h' (h y))
    · intro h' z; obtain ⟨y, rfl⟩ := hh z; rw [← Fin.comp_snoc]; exact ih hθ (h' y)
  | iSup _ ih =>
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, realize_iSup] <;>
      exact fun ⟨i, hi⟩ ↦ ⟨i, ih i (hθ i) hi⟩
  | iInf _ ih =>
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, realize_iInf] <;>
      exact fun h' i ↦ ih i (hθ i) (h' i)

/-- **Surjective-homomorphism preservation for strictly positive bounded formulas.** -/
theorem BoundedFormulaInf.IsPositive.realize_of_surjective_hom
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (h : M →[L] N) (hh : Function.Surjective h)
    {θ : L.BoundedFormulaInf ι α n} (hθ : BoundedFormulaInf.IsPositive θ)
    {v : α → M} {xs : Fin n → M}
    (hM : θ.Realize v xs) : θ.Realize (h ∘ v) (h ∘ xs) :=
  BoundedFormulaInf.positiveSigned.realize_of_surjective_hom h hh hθ hM

/-- **Surjective-homomorphism preservation for strictly positive sentences.** -/
theorem BoundedFormulaInf.IsPositive.realize_sentenceInf_of_surjective_hom
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (h : M →[L] N) (hh : Function.Surjective h)
    {θ : L.SentenceInf ι} (hθ : BoundedFormulaInf.IsPositive θ) (hM : θ.Realize M) :
    θ.Realize N := by
  rw [SentenceInf.realize_def, FormulaInf.realize_def] at hM ⊢
  simpa only [Subsingleton.elim (h ∘ (Empty.elim : Empty → M)) Empty.elim,
    Unique.eq_default (h ∘ (default : Fin 0 → M))] using hθ.realize_of_surjective_hom h hh hM

end HomomorphismPreservation

/-! ### Nontrivial positive, negative, and inequality-obstruction witnesses -/

section Witnesses

/-- The strictly positive sentence `∃ x, adj(x, x)` over `FirstOrder.Language.graph`. -/
def graphLoopSentence : Language.graph.Sentenceω :=
  (rel Language.adj (fun _ ↦ Term.var (Sum.inr (0 : Fin 1)))).ex

/-- Definitional equality for `graphLoopSentence`. -/
theorem graphLoopSentence_def : graphLoopSentence =
    (rel Language.adj (fun _ ↦ Term.var (Sum.inr (0 : Fin 1)))).ex := (rfl)

/-- `graphLoopSentence` is strictly positive (`BoundedFormulaInf.IsPositive`). -/
theorem isPositive_graphLoopSentence : BoundedFormulaInf.IsPositive graphLoopSentence := by
  simp [graphLoopSentence_def]

/-- `graphLoopSentence` has no negative relation occurrences. -/
@[simp]
theorem negativeRelationsIn_graphLoopSentence : graphLoopSentence.negativeRelationsIn = ∅ :=
  isPositive_graphLoopSentence.negativeRelationsIn_eq_empty

/-- The nontrivial `Language.graph`-structure on `Bool` with a single self-loop at `true`. -/
@[instance_reducible]
def boolSelfLoopStructure : Language.graph.Structure Bool where
  RelMap | .adj, xs => xs 0 = true ∧ xs 1 = true

/-- Definitional equality for `boolSelfLoopStructure`. -/
theorem boolSelfLoopStructure_def :
    boolSelfLoopStructure = { RelMap := fun | .adj, xs => xs 0 = true ∧ xs 1 = true } := (rfl)

/-- Adjacency characterization in `boolSelfLoopStructure`: `adj(xs 0, xs 1)` holds if and only if
both entries equal `true`. -/
@[simp, grind =]
theorem boolSelfLoopStructure_relMap_adj (xs : Fin 2 → Bool) :
    boolSelfLoopStructure.RelMap Language.adj xs ↔ xs 0 = true ∧ xs 1 = true := Iff.rfl

/-- `graphLoopSentence` holds on `(Bool, {(true, true)})` (`Nontrivial Bool`). -/
theorem realize_graphLoopSentence_boolSelfLoop :
    @SentenceInf.Realize _ ℕ graphLoopSentence Bool boolSelfLoopStructure := by
  let := boolSelfLoopStructure
  rw [graphLoopSentence_def, SentenceInf.realize_def, FormulaInf.realize_def, realize_ex]
  exact ⟨true, realize_rel.2 ⟨rfl, rfl⟩⟩

/-- `graphLoopSentence` fails on the empty graph `(Bool, ∅)` (`Nontrivial Bool`). -/
theorem not_realize_graphLoopSentence_bot :
    ¬ @SentenceInf.Realize _ ℕ graphLoopSentence Bool (SimpleGraph.structure ⊥) := by
  let := (⊥ : SimpleGraph Bool).structure
  rw [graphLoopSentence_def, SentenceInf.realize_def, FormulaInf.realize_def, realize_ex]
  rintro ⟨_, hx⟩; exact realize_rel.1 hx

/-- `graphLoopSentence` is preserved along every surjective `Language.graph`-homomorphism. -/
theorem realize_graphLoopSentence_of_surjective_hom {M : Type w} {N : Type w'}
    [Language.graph.Structure M] [Language.graph.Structure N]
    (h : M →[Language.graph] N) (hh : Function.Surjective h)
    (hM : SentenceInf.Realize graphLoopSentence M) :
    SentenceInf.Realize graphLoopSentence N :=
  isPositive_graphLoopSentence.realize_sentenceInf_of_surjective_hom h hh hM

/-- The relationally negative sentence `∀ x, ¬adj(x, x)` over `FirstOrder.Language.graph`. -/
def graphLooplessSentence : Language.graph.Sentenceω :=
  (rel Language.adj (fun _ ↦ Term.var (Sum.inr (0 : Fin 1)))).not.all

/-- Definitional equality for `graphLooplessSentence`. -/
theorem graphLooplessSentence_def : graphLooplessSentence =
    (rel Language.adj (fun _ ↦ Term.var (Sum.inr (0 : Fin 1)))).not.all := (rfl)

/-- `graphLooplessSentence` has no positive relation occurrences. -/
@[simp]
theorem positiveRelationsIn_graphLooplessSentence :
    graphLooplessSentence.positiveRelationsIn = ∅ := by simp [graphLooplessSentence_def]

/-- `graphLooplessSentence` (`∀ x, ¬adj(x, x)`) is not equivalent on nonempty structures to any
`θ : Language.graph.Sentenceω` with `θ.negativeRelationsIn = ∅`, witnessed on `Bool`. -/
theorem not_exists_equiv_negativeRelationsIn_eq_empty_graphLooplessSentence :
    ¬ ∃ θ : Language.graph.Sentenceω,
      θ.negativeRelationsIn = ∅ ∧
        graphLooplessSentence.Entails θ ∧ θ.Entails graphLooplessSentence := by
  rintro ⟨θ, hθneg, h₁, h₂⟩
  obtain ⟨χ, hF, hR, hφχ, hχθ⟩ := lyndon_interpolation_interpolation graphLooplessSentence θ h₁
  have hmono := (Sentenceω.exists_equiv_negativeRelationsIn_eq_empty_iff graphLooplessSentence).1
    ⟨χ, hF.trans Set.inter_subset_left, (hR true).trans Set.inter_subset_left,
      Set.subset_empty_iff.1 ((hR false).trans (hθneg ▸ Set.inter_subset_right)),
      hφχ, hχθ.trans h₂⟩
    Bool (SimpleGraph.structure ⊥) boolSelfLoopStructure (fun f ↦ isEmptyElim f)
    (fun R _ hR' ↦ by cases R; exact False.elim hR')
  have hbot : @SentenceInf.Realize _ ℕ graphLooplessSentence Bool (SimpleGraph.structure ⊥) := by
    let := (⊥ : SimpleGraph Bool).structure
    rw [graphLooplessSentence_def, SentenceInf.realize_def, FormulaInf.realize_def, realize_all]
    intro _; rw [realize_not, realize_rel]; exact id
  have hloop := hmono hbot
  let := boolSelfLoopStructure
  rw [graphLooplessSentence_def, SentenceInf.realize_def, FormulaInf.realize_def,
    realize_all] at hloop
  exact realize_not.1 (hloop true) (realize_rel.2 ⟨rfl, rfl⟩)

/-- The sentence `∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z` over `FirstOrder.Language.graph`. -/
def graphAtLeastThreeSentence : Language.graph.Sentenceω :=
  (((equal (Term.var (Sum.inr (0 : Fin 3))) (Term.var (Sum.inr (1 : Fin 3)))).not ⊓
    (equal (Term.var (Sum.inr (0 : Fin 3))) (Term.var (Sum.inr (2 : Fin 3)))).not) ⊓
    (equal (Term.var (Sum.inr (1 : Fin 3))) (Term.var (Sum.inr (2 : Fin 3)))).not).exs

/-- Definitional equality for `graphAtLeastThreeSentence`. -/
theorem graphAtLeastThreeSentence_def : graphAtLeastThreeSentence =
    (((equal (Term.var (Sum.inr (0 : Fin 3))) (Term.var (Sum.inr (1 : Fin 3)))).not ⊓
      (equal (Term.var (Sum.inr (0 : Fin 3))) (Term.var (Sum.inr (2 : Fin 3)))).not) ⊓
      (equal (Term.var (Sum.inr (1 : Fin 3))) (Term.var (Sum.inr (2 : Fin 3)))).not).exs := (rfl)

/-- `graphAtLeastThreeSentence` has `negativeRelationsIn = ∅` since equality is logical. -/
@[simp]
theorem negativeRelationsIn_graphAtLeastThreeSentence :
    graphAtLeastThreeSentence.negativeRelationsIn = ∅ := by
  simp [graphAtLeastThreeSentence_def]

/-- `graphAtLeastThreeSentence` is not strictly positive because it negates equality atoms. -/
theorem not_isPositive_graphAtLeastThreeSentence :
    ¬ BoundedFormulaInf.IsPositive graphAtLeastThreeSentence := by
  simp [graphAtLeastThreeSentence_def]

/-- `graphAtLeastThreeSentence` fails to transfer along a surjective `Language.graph`-homomorphism
`(Fin 3, ⊥) →[Language.graph] (Bool, ⊥)` between nontrivial structures. -/
theorem not_forall_surjective_hom_realize_graphAtLeastThreeSentence :
    ∃ (M N : Type) (S_M : Language.graph.Structure M) (S_N : Language.graph.Structure N),
      Nontrivial M ∧ Nontrivial N ∧
      ∃ h : @Language.Hom Language.graph M N S_M S_N,
        Function.Surjective h ∧
        @SentenceInf.Realize _ ℕ graphAtLeastThreeSentence M S_M ∧
        ¬ @SentenceInf.Realize _ ℕ graphAtLeastThreeSentence N S_N ∧
        ¬ ∃ θ : Language.graph.Sentenceω,
          BoundedFormulaInf.IsPositive θ ∧
            graphAtLeastThreeSentence.Entails θ ∧ θ.Entails graphAtLeastThreeSentence := by
  let S₃ : Language.graph.Structure (Fin 3) := (⊥ : SimpleGraph (Fin 3)).structure
  let S₂ : Language.graph.Structure Bool := (⊥ : SimpleGraph Bool).structure
  let h : @Language.Hom Language.graph (Fin 3) Bool S₃ S₂ :=
    @Language.Hom.mk Language.graph (Fin 3) Bool S₃ S₂ ![false, true, true]
      (fun f ↦ isEmptyElim f) (fun R _ hR ↦ by cases R; exact hR)
  have hsurj : Function.Surjective h := fun b ↦ Bool.casesOn b ⟨0, rfl⟩ ⟨1, rfl⟩
  have hM₃ : @SentenceInf.Realize _ ℕ graphAtLeastThreeSentence (Fin 3) S₃ := by
    let := S₃
    rw [graphAtLeastThreeSentence_def, SentenceInf.realize_def, FormulaInf.realize_def,
      realize_exs]
    refine ⟨![0, 1, 2], ?_⟩
    simp only [realize_inf, realize_not, realize_equal, Term.realize_var, Sum.elim_inr]; decide
  have hnM₂ : ¬ @SentenceInf.Realize _ ℕ graphAtLeastThreeSentence Bool S₂ := by
    let := S₂
    rw [graphAtLeastThreeSentence_def, SentenceInf.realize_def, FormulaInf.realize_def,
      realize_exs]
    rintro ⟨xs, hxs⟩
    simp only [realize_inf, realize_not, realize_equal, Term.realize_var, Sum.elim_inr] at hxs
    obtain ⟨⟨h01, h02⟩, h12⟩ := hxs
    revert h01 h02 h12
    cases xs 0 <;> cases xs 1 <;> cases xs 2 <;> decide
  refine ⟨Fin 3, Bool, S₃, S₂, inferInstance, inferInstance, h, hsurj, hM₃, hnM₂, ?_⟩
  rintro ⟨θ, hθpos, h₁, h₂⟩
  let := S₃; let := S₂
  exact hnM₂ (h₂.realize Bool
    (hθpos.realize_sentenceInf_of_surjective_hom h hsurj (h₁.realize (Fin 3) hM₃)))

end Witnesses

end PaperLib.FirstOrder.Language
