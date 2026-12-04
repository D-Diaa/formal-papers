/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.DescriptionLogic.Syntax
public import PaperLib.Logic.Modal.FirstOrderModal.Semantics

/-!
# Modal Description Logic $\mathsf{S5}_{\mathcal{ALC}^u}$: Semantics and $\mathsf{FOM}^1$ Bridge

This module develops constant-domain Kripke semantics, concept-inclusion validity, finite ontology
entailment and reduction, universe lifting, and the semantic bridge with one-variable first-order
modal logic $\mathsf{FOM}^1$ ($\mathsf{Q}^1\mathsf{S5}$) for $\mathsf{S5}_{\mathcal{ALC}^u}$ over
universe-polymorphic concept-name and role-name types `C R : Type u`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `ALCS.KripkeStructure`: constant-domain $\mathsf{S5}_{\mathcal{ALC}^u}$ Kripke structure
  $(W, \Delta, I)$ with nonempty worlds and objects.
* `ALCS.Concept.Satisfies`, `ALCS.Concept.extension`, `ALCS.Concept.SatisfiesSet`: Kripke truth
  relation $\mathfrak{M}, w, d \models C$, concept extension $C^{I(w)}$, and set satisfaction.
* `ALCS.KripkeStructure.comap`, `ALCS.KripkeStructure.ulift`: name-renaming pullback and universe
  lifting of Kripke structures.
* `ALCS.ConceptInclusion.SatisfiesWorld`, `ALCS.ConceptInclusion.ValidIn`,
  `ALCS.ConceptInclusion.Valid`: world-level satisfaction, universe-parametric validity, and
  canonical validity of general concept inclusions.
* `ALCS.OntologyEntails`: finite ontology (TBox) entailment $\mathcal{O} \models C \sqsubseteq D$.
* `ALCS.KripkeStructure.toS5Structure`, `ALCS.KripkeStructure.ofS5Structure`: forgetful and
  empty-role embeddings between $\mathsf{S5}_{\mathcal{ALC}^u}$ Kripke structures and
  $\mathsf{FOM}^1$ $\mathsf{S5}$-structures.

## Main results

* `ALCS.Concept.satisfies_congr_of_sigSet`, `ALCS.Concept.satisfies_mapNames`,
  `ALCS.Concept.satisfies_ulift_iff`: signature coincidence, functorial name-renaming agreement,
  and universe-lifting invariance of satisfaction.
* `ALCS.ConceptInclusion.satisfies_toConcept_iff`,
  `ALCS.ConceptInclusion.satisfiesWorld_ulift_iff`, `ALCS.ConceptInclusion.ValidIn.of_ulift`:
  internal concept reduction and downward universe monotonicity for validity.
* `ALCS.Ontology.satisfies_toConcept_iff`, `ALCS.ontologyEntails_iff_valid`,
  `ALCS.ontologyEntails_iff_valid_toConcept`, `ALCS.ontologyEntails_empty_iff_valid`: ontology
  internalization and reductions to concept validity.
* `ALCS.Concept.satisfies_ofFOM_iff`, `ALCS.Concept.satisfies_toFOM_iff`,
  `ALCS.ConceptInclusion.valid_top_ofFOM_iff_validS5`,
  `ALCS.ConceptInclusion.valid_ofFOM_iff_validS5_imp`: pointwise satisfaction equivalence and
  validity reductions between $\mathsf{S5}_{\mathcal{ALC}^u}$ and $\mathsf{Q}^1\mathsf{S5}$.
* `ALCS.exists_valid_and_not_valid`, `ALCS.exists_ontologyEntails_and_not_ontologyEntails`:
  positive and negative non-vacuity witnesses for validity and ontology entailment.

## References

* [W. Hodges, *A Shorter Model Theory*][Hodges97] (1997), Cambridge University Press, Ch. 1–2, ISBN
  978-0-521-58713-6.
* P. Blackburn, M. de Rijke, and Y. Venema, *Modal Logic*, Cambridge Tracts in Theoretical Computer
  Science **53**, Cambridge University Press (2001), Ch. 1–2 & Ch. 7.
* D. M. Gabbay, A. Kurucz, F. Wolter, and M. Zakharyaschev, *Many-Dimensional Modal Logics: Theory
  and Applications*, Studies in Logic and the Foundations of Mathematics **148**, Elsevier (2003),
  Ch. 14.
* F. Baader, D. Calvanese, D. L. McGuinness, D. Nardi, and P. F. Patel-Schneider (eds.), *The
  Description Logic Handbook*, Cambridge University Press (2003), Ch. 2.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Lecture Notes in Logic,
  Ch. 1–2, doi:10.1017/cbo9781139015417.

## Tags

description logic, modal description logic, Kripke semantics, ontology entailment, first-order
modal logic
-/

public section

universe v₁ v₂ u v w₁ w₂

namespace ALCS

section KripkeSemantics

/-- Constant-domain $\mathsf{S5}_{\mathcal{ALC}^u}$ Kripke structure $(W, \Delta, I)$ over
concept names `C : Type u` and role names `R : Type u`. -/
structure KripkeStructure (C R : Type u) : Type (max u (w₁ + 1) (w₂ + 1)) where
  /-- Set of possible worlds $W$. -/
  W : Type w₁
  /-- Constant object domain $\Delta$. -/
  D : Type w₂
  /-- Nonemptiness witness for $W$. -/
  [nonemptyW : Nonempty W]
  /-- Nonemptiness witness for $\Delta$. -/
  [nonemptyD : Nonempty D]
  /-- World-indexed unary concept interpretation $A^{I(w)} \subseteq \Delta$. -/
  interpC : W → C → Set D
  /-- World-indexed binary role interpretation $r^{I(w)} \subseteq \Delta \times \Delta$. -/
  interpR : W → R → SetRel D D

attribute [instance] KripkeStructure.nonemptyW KripkeStructure.nonemptyD

namespace Concept

variable {C R : Type u} {C' R' : Type v}

/-- Kripke truth relation $\mathfrak{M}, w, d \models C$. -/
def Satisfies (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W) (d : M.D) : Concept C R → Prop
  | .atom a => d ∈ M.interpC w a
  | .top => True
  | .and c₁ c₂ => c₁.Satisfies M w d ∧ c₂.Satisfies M w d
  | .neg c => ¬ c.Satisfies M w d
  | .existsRole r c => ∃ d' : M.D, (d, d') ∈ M.interpR w r ∧ c.Satisfies M w d'
  | .existsUniv c => ∃ d' : M.D, c.Satisfies M w d'
  | .dia c => ∃ w' : M.W, c.Satisfies M w' d

/-- Definitional expansion of `Concept.Satisfies`. -/
lemma satisfies_def (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W) (d : M.D) (c : Concept C R) :
    c.Satisfies M w d = match c with
      | .atom a => d ∈ M.interpC w a
      | .top => True
      | .and c₁ c₂ => c₁.Satisfies M w d ∧ c₂.Satisfies M w d
      | .neg c₁ => ¬ c₁.Satisfies M w d
      | .existsRole r c₁ => ∃ d' : M.D, (d, d') ∈ M.interpR w r ∧ c₁.Satisfies M w d'
      | .existsUniv c₁ => ∃ d' : M.D, c₁.Satisfies M w d'
      | .dia c₁ => ∃ w' : M.W, c₁.Satisfies M w' d := by
  cases c <;> rfl

/-- Satisfaction clause for `.atom a`. -/
@[simp, grind =] theorem satisfies_atom (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (a : C) : (atom a : Concept C R).Satisfies M w d ↔ d ∈ M.interpC w a := by rfl

/-- Satisfaction clause for `.top`. -/
@[simp, grind =] theorem satisfies_top (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) : (top : Concept C R).Satisfies M w d ↔ True := by rfl

/-- Satisfaction clause for `.and c₁ c₂`. -/
@[simp, grind =] theorem satisfies_and (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (c₁ c₂ : Concept C R) :
    (c₁.and c₂).Satisfies M w d ↔ c₁.Satisfies M w d ∧ c₂.Satisfies M w d := by rfl

/-- Satisfaction clause for `.neg c`. -/
@[simp, grind =] theorem satisfies_neg (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (c : Concept C R) : c.neg.Satisfies M w d ↔ ¬ c.Satisfies M w d := by rfl

/-- Satisfaction clause for `.existsRole r c`. -/
@[simp, grind =] theorem satisfies_existsRole (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (r : R) (c : Concept C R) : (existsRole r c).Satisfies M w d ↔
      ∃ d' : M.D, (d, d') ∈ M.interpR w r ∧ c.Satisfies M w d' := by rfl

/-- Satisfaction clause for `.existsUniv c`. -/
@[simp, grind =] theorem satisfies_existsUniv (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (c : Concept C R) :
    c.existsUniv.Satisfies M w d ↔ ∃ d' : M.D, c.Satisfies M w d' := by rfl

/-- Satisfaction clause for `.dia c`. -/
@[simp, grind =] theorem satisfies_dia (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (c : Concept C R) :
    c.dia.Satisfies M w d ↔ ∃ w' : M.W, c.Satisfies M w' d := by rfl

/-- Satisfaction clause for derived `bot`. -/
@[simp, grind =] theorem satisfies_bot (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) : (bot : Concept C R).Satisfies M w d ↔ False := by simp [bot_def]

/-- Satisfaction clause for derived `or`. -/
@[simp, grind =] theorem satisfies_or (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (c₁ c₂ : Concept C R) :
    (c₁.or c₂).Satisfies M w d ↔ c₁.Satisfies M w d ∨ c₂.Satisfies M w d := by
  simp only [or_def, satisfies_neg, satisfies_and]; tauto

/-- Satisfaction clause for derived `imp`. -/
@[simp, grind =] theorem satisfies_imp (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (c₁ c₂ : Concept C R) :
    (c₁.imp c₂).Satisfies M w d ↔ (c₁.Satisfies M w d → c₂.Satisfies M w d) := by
  simp only [imp_def, satisfies_neg, satisfies_and]; tauto

/-- Satisfaction clause for derived `iff`. -/
@[simp, grind =] theorem satisfies_iff (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (c₁ c₂ : Concept C R) :
    (c₁.iff c₂).Satisfies M w d ↔ (c₁.Satisfies M w d ↔ c₂.Satisfies M w d) := by
  simp only [iff_def, satisfies_and, satisfies_imp]; tauto

/-- Satisfaction clause for derived `forallRole`. -/
@[simp, grind =] theorem satisfies_forallRole (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (r : R) (c : Concept C R) : (forallRole r c).Satisfies M w d ↔
      ∀ d' : M.D, (d, d') ∈ M.interpR w r → c.Satisfies M w d' := by simp [forallRole_def]

/-- Satisfaction clause for derived `forallUniv`. -/
@[simp, grind =] theorem satisfies_forallUniv (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (c : Concept C R) :
    c.forallUniv.Satisfies M w d ↔ ∀ d' : M.D, c.Satisfies M w d' := by simp [forallUniv_def]

/-- Satisfaction clause for derived `box`. -/
@[simp, grind =] theorem satisfies_box (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (c : Concept C R) :
    c.box.Satisfies M w d ↔ ∀ w' : M.W, c.Satisfies M w' d := by simp [box_def]

/-- Satisfaction clause for `conjList`. -/
@[simp, grind =] theorem satisfies_conjList (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (l : List (Concept C R)) :
    (conjList l).Satisfies M w d ↔ ∀ c ∈ l, c.Satisfies M w d := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Satisfaction clause for `disjList`. -/
@[simp, grind =] theorem satisfies_disjList (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (l : List (Concept C R)) :
    (disjList l).Satisfies M w d ↔ ∃ c ∈ l, c.Satisfies M w d := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Satisfaction clause for `finsetConj`. -/
@[simp, grind =] theorem satisfies_finsetConj (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (S : Finset (Concept C R)) :
    (finsetConj S).Satisfies M w d ↔ ∀ c ∈ S, c.Satisfies M w d := by
  simp [finsetConj_eq_conjList, Finset.mem_toList]

/-- Satisfaction clause for `finsetDisj`. -/
@[simp, grind =] theorem satisfies_finsetDisj (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (S : Finset (Concept C R)) :
    (finsetDisj S).Satisfies M w d ↔ ∃ c ∈ S, c.Satisfies M w d := by
  simp [finsetDisj_eq_disjList, Finset.mem_toList]

/-- Single negation matches classical negation under Kripke satisfaction. -/
@[simp, grind =] theorem satisfies_singleNeg (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (c : Concept C R) : c.singleNeg.Satisfies M w d ↔ ¬ c.Satisfies M w d := by
  cases c <;> simp [singleNeg_def]

/-- Concept extension $C^{I(w)} \coloneqq \{d \in \Delta \mid \mathfrak{M}, w, d \models C\}$. -/
def extension (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W) (c : Concept C R) : Set M.D :=
  {d : M.D | c.Satisfies M w d}

/-- Definitional expansion of `Concept.extension`. -/
lemma extension_def (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W) (c : Concept C R) :
    c.extension M w = {d : M.D | c.Satisfies M w d} := by rfl

/-- Membership characterization for `Concept.extension`. -/
@[simp, grind =] theorem mem_extension_iff {M : KripkeStructure.{u, w₁, w₂} C R} {w : M.W}
    {c : Concept C R} {d : M.D} : d ∈ c.extension M w ↔ c.Satisfies M w d := by rfl

/-- Satisfaction of a set of concepts $\Gamma$ at `(w, d)`. -/
def SatisfiesSet (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W) (d : M.D)
    (Γ : Set (Concept C R)) : Prop := ∀ c ∈ Γ, c.Satisfies M w d

/-- Definitional expansion of `Concept.SatisfiesSet`. -/
lemma satisfiesSet_def (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W) (d : M.D)
    (Γ : Set (Concept C R)) : SatisfiesSet M w d Γ = ∀ c ∈ Γ, c.Satisfies M w d := by rfl

/-- Unfolding characterization of `Concept.SatisfiesSet`. -/
@[simp, grind =] theorem satisfiesSet_iff {M : KripkeStructure.{u, w₁, w₂} C R} {w : M.W}
    {d : M.D} {Γ : Set (Concept C R)} :
    SatisfiesSet M w d Γ ↔ ∀ c ∈ Γ, c.Satisfies M w d := by rfl

/-- Signature coincidence: satisfaction of `c` depends only on symbols in `c.sigSet`. -/
theorem satisfies_congr_of_sigSet {W : Type w₁} {D : Type w₂} [Nonempty W] [Nonempty D]
    {interpC₁ interpC₂ : W → C → Set D} {interpR₁ interpR₂ : W → R → SetRel D D}
    {c : Concept C R}
    (hC : ∀ a, Sum.inl a ∈ c.sigSet → ∀ w' d', d' ∈ interpC₁ w' a ↔ d' ∈ interpC₂ w' a)
    (hR : ∀ r, Sum.inr r ∈ c.sigSet →
      ∀ w' d₁ d₂, (d₁, d₂) ∈ interpR₁ w' r ↔ (d₁, d₂) ∈ interpR₂ w' r) (w : W) (d : D) :
    c.Satisfies ⟨W, D, interpC₁, interpR₁⟩ w d ↔
      c.Satisfies ⟨W, D, interpC₂, interpR₂⟩ w d := by
  induction c generalizing w d with
  | atom a => exact hC a (by simp) w d
  | top => simp
  | and _ _ ih₁ ih₂ =>
    simp only [satisfies_and]
    exact and_congr (ih₁ (fun a ha ↦ hC a (Or.inl ha)) (fun r hr ↦ hR r (Or.inl hr)) w d)
      (ih₂ (fun a ha ↦ hC a (Or.inr ha)) (fun r hr ↦ hR r (Or.inr hr)) w d)
  | neg _ ih => exact not_congr (ih hC hR w d)
  | existsRole r _ ih =>
    simp only [satisfies_existsRole]
    exact exists_congr fun d' ↦ and_congr (hR r (by simp) w d d')
      (ih (fun a ha ↦ hC a (Or.inr ha)) (fun r' hr' ↦ hR r' (Or.inr hr')) w d')
  | existsUniv _ ih => exact exists_congr fun d' ↦ ih hC hR w d'
  | dia _ ih => exact exists_congr fun w' ↦ ih hC hR w' d

end Concept

namespace KripkeStructure

/-- Pullback of a Kripke structure along concept-name and role-name maps `(fC, fR)`. -/
@[expose] def comap {C R : Type u} {C' R' : Type v} (fC : C → C') (fR : R → R')
    (M : KripkeStructure.{v, w₁, w₂} C' R') : KripkeStructure.{u, w₁, w₂} C R where
  W := M.W
  D := M.D
  nonemptyW := M.nonemptyW
  nonemptyD := M.nonemptyD
  interpC w a := M.interpC w (fC a)
  interpR w r := M.interpR w (fR r)

/-- Definitional expansion of `KripkeStructure.comap`. -/
lemma comap_def {C R : Type u} {C' R' : Type v} (fC : C → C') (fR : R → R')
    (M : KripkeStructure.{v, w₁, w₂} C' R') :
    M.comap fC fR = ⟨M.W, M.D, fun w a ↦ M.interpC w (fC a), fun w r ↦ M.interpR w (fR r)⟩ := by
  rfl

/-- Concept interpretation in `KripkeStructure.comap`. -/
@[simp] theorem comap_interpC {C R : Type u} {C' R' : Type v} (fC : C → C') (fR : R → R')
    (M : KripkeStructure.{v, w₁, w₂} C' R') (w : M.W) (a : C) :
    (M.comap fC fR).interpC w a = M.interpC w (fC a) := by rfl

/-- Role interpretation in `KripkeStructure.comap`. -/
@[simp] theorem comap_interpR {C R : Type u} {C' R' : Type v} (fC : C → C') (fR : R → R')
    (M : KripkeStructure.{v, w₁, w₂} C' R') (w : M.W) (r : R) :
    (M.comap fC fR).interpR w r = M.interpR w (fR r) := by rfl

end KripkeStructure

/-- Satisfaction of `c.mapNames fC fR` in `M` agrees with `c` in `M.comap fC fR`. -/
@[simp] theorem Concept.satisfies_mapNames {C R : Type u} {C' R' : Type v}
    (fC : C → C') (fR : R → R') (M : KripkeStructure.{v, w₁, w₂} C' R')
    (w : M.W) (d : M.D) (c : Concept C R) :
    (c.mapNames fC fR).Satisfies M w d ↔ c.Satisfies (M.comap fC fR) w d := by
  induction c generalizing w d with
  | atom a =>
    simp only [mapNames_atom, satisfies_atom]
    rfl
  | top =>
    simp only [mapNames_top, satisfies_top]
    rfl
  | and c₁ c₂ ih₁ ih₂ =>
    simp only [mapNames_and, satisfies_and]
    exact and_congr (ih₁ w d) (ih₂ w d)
  | neg c₁ ih =>
    simp only [mapNames_neg, satisfies_neg]
    exact not_congr (ih w d)
  | existsRole r _ ih =>
    simp only [mapNames_existsRole, satisfies_existsRole]
    exact exists_congr fun d' ↦ and_congr Iff.rfl (ih w d')
  | existsUniv _ ih =>
    simp only [mapNames_existsUniv, satisfies_existsUniv]
    exact exists_congr fun d' ↦ ih w d'
  | dia _ ih =>
    simp only [mapNames_dia, satisfies_dia]
    exact exists_congr fun w' ↦ ih w' d

end KripkeSemantics

section ValidityAndOntology

variable {C R : Type u}

namespace ConceptInclusion

/-- World-level satisfaction $\mathfrak{M}, w \models C \sqsubseteq D$. -/
def SatisfiesWorld (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (ci : ConceptInclusion C R) : Prop :=
  ∀ d : M.D, ci.lhs.Satisfies M w d → ci.rhs.Satisfies M w d

/-- Definitional expansion of `ConceptInclusion.SatisfiesWorld`. -/
lemma satisfiesWorld_def (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (ci : ConceptInclusion C R) :
    ci.SatisfiesWorld M w = ∀ d : M.D, ci.lhs.Satisfies M w d → ci.rhs.Satisfies M w d := by rfl

/-- Unfolding characterization of `ConceptInclusion.SatisfiesWorld`. -/
@[simp, grind =] theorem satisfiesWorld_iff {M : KripkeStructure.{u, w₁, w₂} C R} {w : M.W}
    {ci : ConceptInclusion C R} :
    ci.SatisfiesWorld M w ↔ ∀ d : M.D, ci.lhs.Satisfies M w d → ci.rhs.Satisfies M w d := by rfl

/-- Satisfaction of `ci.toConcept` at `(w, d)` coincides with `ci.SatisfiesWorld M w`. -/
@[simp, grind =] theorem satisfies_toConcept_iff (M : KripkeStructure.{u, w₁, w₂} C R)
    (w : M.W) (d : M.D) (ci : ConceptInclusion C R) :
    ci.toConcept.Satisfies M w d ↔ ci.SatisfiesWorld M w := by
  simp only [toConcept_def, Concept.satisfies_forallUniv, Concept.satisfies_or,
    Concept.satisfies_neg, satisfiesWorld_iff]
  exact forall_congr' fun _ ↦ by tauto

/-- Validity of `ci` across Kripke structures with worlds in `Type w₁` and domains in `Type w₂`.
-/
def ValidIn (ci : ConceptInclusion C R) : Prop :=
  ∀ (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W), ci.SatisfiesWorld M w

/-- Definitional expansion of `ConceptInclusion.ValidIn`. -/
lemma validIn_def (ci : ConceptInclusion C R) :
    ci.ValidIn.{u, w₁, w₂} =
      ∀ (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W), ci.SatisfiesWorld M w := by rfl

/-- Unfolding characterization of `ConceptInclusion.ValidIn`. -/
@[simp, grind =] theorem validIn_iff {ci : ConceptInclusion C R} :
    ci.ValidIn.{u, w₁, w₂} ↔
      ∀ (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W), ci.SatisfiesWorld M w := by rfl

/-- Canonical validity $\models C \sqsubseteq D$ across `Type u` Kripke structures. -/
def Valid (ci : ConceptInclusion C R) : Prop :=
  ∀ (M : KripkeStructure.{u, u, u} C R) (w : M.W), ci.SatisfiesWorld M w

/-- Definitional expansion of `ConceptInclusion.Valid`. -/
lemma valid_def (ci : ConceptInclusion C R) :
    ci.Valid = ∀ (M : KripkeStructure.{u, u, u} C R) (w : M.W), ci.SatisfiesWorld M w := by rfl

/-- Unfolding characterization of `ConceptInclusion.Valid`. -/
@[simp, grind =] theorem valid_iff {ci : ConceptInclusion C R} :
    ci.Valid ↔ ∀ (M : KripkeStructure.{u, u, u} C R) (w : M.W), ci.SatisfiesWorld M w := by rfl

/-- Reflexivity of concept inclusion validity. -/
theorem Valid.refl (c : Concept C R) : ({ lhs := c, rhs := c } : ConceptInclusion C R).Valid :=
  fun _ _ _ h ↦ h

/-- Transitivity of concept inclusion validity. -/
theorem Valid.trans {c d e : Concept C R}
    (h₁ : ({ lhs := c, rhs := d } : ConceptInclusion C R).Valid)
    (h₂ : ({ lhs := d, rhs := e } : ConceptInclusion C R).Valid) :
    ({ lhs := c, rhs := e } : ConceptInclusion C R).Valid :=
  fun M w x hx ↦ h₂ M w x (h₁ M w x hx)

/-- Validity of `⊤ ⊑ c` means `c` holds at every world and domain element. -/
theorem Valid.top_iff (c : Concept C R) :
    ({ lhs := .top, rhs := c } : ConceptInclusion C R).Valid ↔
      ∀ (M : KripkeStructure.{u, u, u} C R) (w : M.W) (d : M.D), c.Satisfies M w d := by
  simp [valid_iff, satisfiesWorld_iff]

end ConceptInclusion

namespace KripkeStructure

/-- Universe lifting of an $\mathsf{S5}_{\mathcal{ALC}^u}$ Kripke structure. -/
@[expose] def ulift (M : KripkeStructure.{u, w₁, w₂} C R) :
    KripkeStructure.{u, max w₁ v₁, max w₂ v₂} C R where
  W := ULift.{v₁, w₁} M.W
  D := ULift.{v₂, w₂} M.D
  nonemptyW := M.nonemptyW.elim fun w ↦ ⟨ULift.up w⟩
  nonemptyD := M.nonemptyD.elim fun d ↦ ⟨ULift.up d⟩
  interpC w a := {d | d.down ∈ M.interpC w.down a}
  interpR w r := {p | (p.1.down, p.2.down) ∈ M.interpR w.down r}

/-- Definitional expansion of `KripkeStructure.ulift`. -/
lemma ulift_def (M : KripkeStructure.{u, w₁, w₂} C R) :
    M.ulift.{v₁, v₂} =
      { W := ULift.{v₁, w₁} M.W, D := ULift.{v₂, w₂} M.D
        nonemptyW := M.nonemptyW.elim fun w ↦ ⟨ULift.up w⟩
        nonemptyD := M.nonemptyD.elim fun d ↦ ⟨ULift.up d⟩
        interpC := fun w a ↦ {d | d.down ∈ M.interpC w.down a}
        interpR := fun w r ↦ {p | (p.1.down, p.2.down) ∈ M.interpR w.down r} } := by rfl

/-- Concept interpretation membership in `KripkeStructure.ulift`. -/
@[simp, grind =] theorem mem_ulift_interpC (M : KripkeStructure.{u, w₁, w₂} C R)
    (w : (M.ulift.{v₁, v₂}).W) (a : C) (d : (M.ulift.{v₁, v₂}).D) :
    d ∈ (M.ulift.{v₁, v₂}).interpC w a ↔ d.down ∈ M.interpC w.down a := by rfl

/-- Role interpretation membership in `KripkeStructure.ulift`. -/
@[simp, grind =] theorem mem_ulift_interpR (M : KripkeStructure.{u, w₁, w₂} C R)
    (w : (M.ulift.{v₁, v₂}).W) (r : R) (d₁ d₂ : (M.ulift.{v₁, v₂}).D) :
    (d₁, d₂) ∈ (M.ulift.{v₁, v₂}).interpR w r ↔ (d₁.down, d₂.down) ∈ M.interpR w.down r := by rfl

end KripkeStructure

/-- Universe lifting preserves and reflects Kripke concept satisfaction. -/
@[simp] theorem Concept.satisfies_ulift_iff (M : KripkeStructure.{u, w₁, w₂} C R)
    (w : (M.ulift.{v₁, v₂}).W) (d : (M.ulift.{v₁, v₂}).D) (c : Concept C R) :
    c.Satisfies (M.ulift.{v₁, v₂}) w d ↔ c.Satisfies M w.down d.down := by
  induction c generalizing w d with
  | atom _ | top => simp
  | and _ _ ih₁ ih₂ => simp [ih₁ w d, ih₂ w d]
  | neg _ ih => simp [ih w d]
  | existsRole r _ ih =>
    simp only [satisfies_existsRole, KripkeStructure.mem_ulift_interpR]
    exact ⟨fun ⟨d', hr, hd'⟩ ↦ ⟨d'.down, hr, (ih w d').mp hd'⟩,
      fun ⟨d', hr, hd'⟩ ↦ ⟨ULift.up d', hr, (ih w (ULift.up d')).mpr hd'⟩⟩
  | existsUniv _ ih =>
    simp only [satisfies_existsUniv]
    exact ⟨fun ⟨d', hd'⟩ ↦ ⟨d'.down, (ih w d').mp hd'⟩,
      fun ⟨d', hd'⟩ ↦ ⟨ULift.up d', (ih w (ULift.up d')).mpr hd'⟩⟩
  | dia _ ih =>
    simp only [satisfies_dia]
    exact ⟨fun ⟨w', hw'⟩ ↦ ⟨w'.down, (ih w' d).mp hw'⟩,
      fun ⟨w', hw'⟩ ↦ ⟨ULift.up w', (ih (ULift.up w') d).mpr hw'⟩⟩

/-- Universe lifting preserves and reflects world satisfaction of a concept inclusion. -/
theorem ConceptInclusion.satisfiesWorld_ulift_iff
    (M : KripkeStructure.{u, w₁, w₂} C R) (w : (M.ulift.{v₁, v₂}).W)
    (ci : ConceptInclusion C R) :
    ci.SatisfiesWorld (M.ulift.{v₁, v₂}) w ↔ ci.SatisfiesWorld M w.down := by
  simp only [satisfiesWorld_iff, Concept.satisfies_ulift_iff]
  exact ⟨fun h d hd ↦ h (ULift.up d) hd, fun h d hd ↦ h d.down hd⟩

/-- Downward universe monotonicity for `ConceptInclusion.ValidIn` via `KripkeStructure.ulift`. -/
theorem ConceptInclusion.ValidIn.of_ulift {ci : ConceptInclusion C R}
    (h : ci.ValidIn.{u, max w₁ v₁, max w₂ v₂}) : ci.ValidIn.{u, w₁, w₂} :=
  fun M w ↦ (satisfiesWorld_ulift_iff M (ULift.up w) ci).mp (h (M.ulift.{v₁, v₂}) (ULift.up w))

/-- Ontology entailment $\mathcal{O} \models C \sqsubseteq D$. -/
def OntologyEntails (O : Ontology C R) (ci : ConceptInclusion C R) : Prop :=
  ∀ (M : KripkeStructure.{u, u, u} C R) (w : M.W),
    (∀ α ∈ O, α.SatisfiesWorld M w) → ci.SatisfiesWorld M w

/-- Definitional expansion of `OntologyEntails`. -/
lemma ontologyEntails_def (O : Ontology C R) (ci : ConceptInclusion C R) :
    OntologyEntails O ci = ∀ (M : KripkeStructure.{u, u, u} C R) (w : M.W),
      (∀ α ∈ O, α.SatisfiesWorld M w) → ci.SatisfiesWorld M w := by rfl

/-- Unfolding characterization of `OntologyEntails`. -/
@[simp, grind =] theorem ontologyEntails_iff {O : Ontology C R} {ci : ConceptInclusion C R} :
    OntologyEntails O ci ↔ ∀ (M : KripkeStructure.{u, u, u} C R) (w : M.W),
      (∀ α ∈ O, α.SatisfiesWorld M w) → ci.SatisfiesWorld M w := by rfl

/-- Satisfaction of `O.toConcept` at `(w, d)` holds iff every `α ∈ O` holds at `(M, w)`. -/
@[simp, grind =] theorem Ontology.satisfies_toConcept_iff
    (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W) (d : M.D) (O : Ontology C R) :
    O.toConcept.Satisfies M w d ↔ ∀ α ∈ O, α.SatisfiesWorld M w := by
  simp [Ontology.toConcept_def, Finset.mem_toList]

/-- Ontology reduction to concept validity:
$\mathcal{O} \models C \sqsubseteq D \iff \models \top \sqsubseteq
\bigsqcup_{C' \sqsubseteq D' \in \mathcal{O}} \exists U.(C' \sqcap \neg D') \sqcup
\forall U.(\neg C \sqcup D)$. -/
theorem ontologyEntails_iff_valid (O : Ontology C R) (ci : ConceptInclusion C R) :
    OntologyEntails O ci ↔
      ({ lhs := .top
         rhs := (Concept.disjList
           (O.toList.map fun α ↦ Concept.existsUniv (α.lhs.and α.rhs.neg))).or
           ci.toConcept } : ConceptInclusion C R).Valid := by
  simp only [ontologyEntails_iff, ConceptInclusion.valid_iff, ConceptInclusion.satisfiesWorld_iff,
    Concept.satisfies_top, forall_true_left, Concept.satisfies_or, Concept.satisfies_disjList,
    List.mem_map, Finset.mem_toList, ConceptInclusion.satisfies_toConcept_iff]
  constructor
  · intro h M w _
    by_cases hO : ∀ α ∈ O, α.SatisfiesWorld M w
    · exact Or.inr (h M w hO)
    · push Not at hO
      rcases hO with ⟨α, hα, hnot⟩
      simp only [ConceptInclusion.satisfiesWorld_iff] at hnot
      push Not at hnot
      rcases hnot with ⟨d', hl, hr⟩
      exact Or.inl ⟨_, ⟨α, hα, rfl⟩, d', hl, hr⟩
  · intro h M w hO
    rcases h M w (Classical.arbitrary M.D) with ⟨_, ⟨α, hα, rfl⟩, d', hl, hr⟩ | hci
    · exact False.elim (hr (hO α hα d' hl))
    · exact hci

/-- Internalized ontology entailment reduction:
$\mathcal{O} \models C \sqsubseteq D \iff
\models \mathcal{O}^c \sqsubseteq \forall U.(\neg C \sqcup D)$. -/
theorem ontologyEntails_iff_valid_toConcept (O : Ontology C R) (ci : ConceptInclusion C R) :
    OntologyEntails O ci ↔
      ({ lhs := O.toConcept, rhs := ci.toConcept } : ConceptInclusion C R).Valid := by
  simp only [ontologyEntails_iff, ConceptInclusion.valid_iff, ConceptInclusion.satisfiesWorld_iff,
    Ontology.satisfies_toConcept_iff, ConceptInclusion.satisfies_toConcept_iff]
  exact ⟨fun h M w _ hO ↦ h M w hO, fun h M w hO ↦ h M w (Classical.arbitrary M.D) hO⟩

/-- Entailment from the empty ontology coincides with concept-inclusion validity. -/
theorem ontologyEntails_empty_iff_valid (ci : ConceptInclusion C R) :
    OntologyEntails (∅ : Ontology C R) ci ↔ ci.Valid := by simp

end ValidityAndOntology

section FOMBridge

variable {C R : Type u}

/-- View an $\mathsf{S5}_{\mathcal{ALC}^u}$ Kripke structure as a $\mathsf{FOM}^1$
$\mathsf{S5}$-structure. -/
@[expose] def KripkeStructure.toS5Structure (M : KripkeStructure.{u, w₁, w₂} C R) :
    FirstOrderModal.S5Structure.{u, w₁, w₂} C where
  W := M.W
  D := M.D
  nonemptyW := M.nonemptyW
  nonemptyD := M.nonemptyD
  interp := M.interpC

/-- Definitional expansion of `KripkeStructure.toS5Structure`. -/
lemma KripkeStructure.toS5Structure_def (M : KripkeStructure.{u, w₁, w₂} C R) :
    M.toS5Structure = ⟨M.W, M.D, M.interpC⟩ := by rfl

/-- Predicate interpretation of `KripkeStructure.toS5Structure`. -/
@[simp] lemma KripkeStructure.toS5Structure_interp (M : KripkeStructure.{u, w₁, w₂} C R) :
    M.toS5Structure.interp = M.interpC := by rfl

/-- Expand a $\mathsf{FOM}^1$ $\mathsf{S5}$-structure into a Kripke structure with empty roles. -/
@[expose] def KripkeStructure.ofS5Structure
    (M : FirstOrderModal.S5Structure.{u, w₁, w₂} C) : KripkeStructure.{u, w₁, w₂} C R where
  W := M.W
  D := M.D
  nonemptyW := M.nonemptyW
  nonemptyD := M.nonemptyD
  interpC := M.interp
  interpR _ _ := ∅

/-- Definitional expansion of `KripkeStructure.ofS5Structure`. -/
lemma KripkeStructure.ofS5Structure_def (M : FirstOrderModal.S5Structure.{u, w₁, w₂} C) :
    (KripkeStructure.ofS5Structure M : KripkeStructure.{u, w₁, w₂} C R) =
      ⟨M.W, M.D, M.interp, fun _ _ ↦ ∅⟩ := by rfl

/-- Concept interpretation of `KripkeStructure.ofS5Structure`. -/
@[simp] lemma KripkeStructure.ofS5Structure_interpC
    (M : FirstOrderModal.S5Structure.{u, w₁, w₂} C) :
    (KripkeStructure.ofS5Structure M : KripkeStructure.{u, w₁, w₂} C R).interpC = M.interp := by
  rfl

/-- Role interpretation of `KripkeStructure.ofS5Structure`. -/
@[simp] lemma KripkeStructure.ofS5Structure_interpR
    (M : FirstOrderModal.S5Structure.{u, w₁, w₂} C) :
    (KripkeStructure.ofS5Structure M : KripkeStructure.{u, w₁, w₂} C R).interpR =
      fun _ _ ↦ ∅ := by
  rfl

/-- Applying `toS5Structure` to `ofS5Structure M` recovers `M`. -/
@[simp] theorem KripkeStructure.toS5Structure_ofS5Structure
    (M : FirstOrderModal.S5Structure.{u, w₁, w₂} C) :
    (KripkeStructure.ofS5Structure M : KripkeStructure.{u, w₁, w₂} C R).toS5Structure = M := by
  rfl

private lemma toS5Structure_satisfies_iff (M : KripkeStructure.{u, w₁, w₂} C R)
    (w : M.W) (d : M.D) (φ : FirstOrderModal.Formula C) :
    M.toS5Structure.Satisfies w d φ ↔ φ.Satisfies Set.univ M.interpC w d :=
  Iff.rfl

/-- Faithfulness of `Concept.ofFOM`. -/
@[simp] theorem Concept.satisfies_ofFOM_iff (M : KripkeStructure.{u, w₁, w₂} C R) (w : M.W)
    (d : M.D) (φ : FirstOrderModal.Formula C) :
    (Concept.ofFOM φ : Concept C R).Satisfies M w d ↔ M.toS5Structure.Satisfies w d φ := by
  induction φ generalizing w d with
  | atom p =>
    rw [toS5Structure_satisfies_iff, FirstOrderModal.Formula.satisfies_atom]
    rfl
  | top =>
    rw [toS5Structure_satisfies_iff, FirstOrderModal.Formula.satisfies_top]
    rfl
  | neg ψ ih =>
    rw [toS5Structure_satisfies_iff, FirstOrderModal.Formula.satisfies_neg]
    exact not_congr (ih w d)
  | and ψ χ ih₁ ih₂ =>
    rw [toS5Structure_satisfies_iff, FirstOrderModal.Formula.satisfies_and]
    exact and_congr (ih₁ w d) (ih₂ w d)
  | ex ψ ih =>
    simp only [Concept.ofFOM_ex, Concept.satisfies_existsUniv, toS5Structure_satisfies_iff,
      FirstOrderModal.Formula.satisfies_ex]
    exact exists_congr fun d' ↦ ih w d'
  | dia ψ ih =>
    simp only [Concept.ofFOM_dia, Concept.satisfies_dia, toS5Structure_satisfies_iff,
      FirstOrderModal.Formula.satisfies_dia]
    exact exists_congr fun w' ↦
      ⟨fun h ↦ ⟨Set.mem_univ _, (ih w' d).mp h⟩, fun ⟨_, h⟩ ↦ (ih w' d).mpr h⟩

/-- Faithfulness of `Concept.toFOM` on role-free concepts. -/
@[simp] theorem Concept.satisfies_toFOM_iff (M : KripkeStructure.{u, w₁, w₂} C PEmpty) (w : M.W)
    (d : M.D) (c : Concept C PEmpty) :
    c.Satisfies M w d ↔ M.toS5Structure.Satisfies w d c.toFOM := by
  conv_lhs => rw [← Concept.ofFOM_toFOM c]
  exact Concept.satisfies_ofFOM_iff M w d c.toFOM

/-- Validity of `⊤ ⊑ ofFOM φ` equals $\mathsf{Q}^1\mathsf{S5}$-validity. -/
theorem ConceptInclusion.valid_top_ofFOM_iff_validS5 (φ : FirstOrderModal.Formula C) :
    ({ lhs := .top, rhs := (Concept.ofFOM φ : Concept C R) } : ConceptInclusion C R).Valid ↔
      φ.ValidS5 := by
  simp only [valid_iff, satisfiesWorld_iff, Concept.satisfies_top, forall_true_left,
    Concept.satisfies_ofFOM_iff, FirstOrderModal.Formula.validS5_iff]
  exact ⟨fun h S w d ↦ h (KripkeStructure.ofS5Structure S) w d,
    fun h M w d ↦ h M.toS5Structure w d⟩

/-- Validity of `ofFOM φ ⊑ ofFOM ψ` equals $\mathsf{Q}^1\mathsf{S5}$-validity of `φ.imp ψ`. -/
theorem ConceptInclusion.valid_ofFOM_iff_validS5_imp (φ ψ : FirstOrderModal.Formula C) :
    ({ lhs := (Concept.ofFOM φ : Concept C R),
       rhs := (Concept.ofFOM ψ : Concept C R) } : ConceptInclusion C R).Valid ↔
      (φ.imp ψ).ValidS5 := by
  simp only [valid_iff, satisfiesWorld_iff, Concept.satisfies_ofFOM_iff,
    FirstOrderModal.Formula.validS5_iff]
  refine ⟨fun h S w d ↦ ?_, fun h M w d ↦ ?_⟩
  · simp only [FirstOrderModal.S5Structure.satisfies_iff, FirstOrderModal.Formula.satisfies_imp]
    exact h (KripkeStructure.ofS5Structure S) w d
  · have hm := h M.toS5Structure w d
    simp only [toS5Structure_satisfies_iff, FirstOrderModal.Formula.satisfies_imp] at hm
    exact hm

end FOMBridge

section Witnesses

/-- Non-vacuity witness: there exist both valid and invalid concept inclusions. -/
theorem exists_valid_and_not_valid (C R : Type u) :
    ∃ ci₁ ci₂ : ConceptInclusion C R, ci₁.Valid ∧ ¬ ci₂.Valid :=
  ⟨⟨.top, .top⟩, ⟨.top, .neg .top⟩, ConceptInclusion.Valid.refl .top, fun h ↦
    (h ⟨PUnit, PUnit, fun _ _ ↦ ∅, fun _ _ ↦ ∅⟩ PUnit.unit PUnit.unit trivial) trivial⟩

/-- Non-vacuity witness for `OntologyEntails`: nonempty entailment and non-entailment. -/
theorem exists_ontologyEntails_and_not_ontologyEntails :
    ∃ (O : Ontology ℕ ℕ) (ci₁ ci₂ : ConceptInclusion ℕ ℕ),
      OntologyEntails O ci₁ ∧ ¬ OntologyEntails O ci₂ := by
  let α : ConceptInclusion ℕ ℕ := ⟨.atom 0, .atom 1⟩
  refine ⟨{α}, α, ⟨.atom 1, .atom 0⟩, fun M w hO ↦ hO α (by simp), fun h ↦ ?_⟩
  let M : KripkeStructure.{0, 0, 0} ℕ ℕ :=
    ⟨PUnit, PUnit, fun _ a ↦ if a = 1 then Set.univ else ∅, fun _ _ ↦ ∅⟩
  have hO : ∀ β ∈ ({α} : Ontology ℕ ℕ), β.SatisfiesWorld M PUnit.unit := by
    intro β hβ
    rw [Finset.mem_singleton] at hβ
    subst hβ
    intro d hd
    simp [α, M] at hd
  have hfail := h M PUnit.unit hO PUnit.unit
  simp [M] at hfail

end Witnesses

end ALCS
