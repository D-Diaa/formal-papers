module

public import PaperLib.Logic.AnswerSet.Relational
public import PaperLib.Logic.AnswerSet.Normal
public import Mathlib.Data.Finset.Card

/-!
# Choice Rules and Cardinality Constraints in Answer Set Programming

This module extends normal Answer Set Programming (`PaperLib.Logic.AnswerSet.Normal`) over
relational atoms (`PaperLib.Logic.AnswerSet.Relational`) with ground choice rules carrying
lower and optional upper cardinality bounds, extended ASP programs pairing normal rules with choice
rules, the extended Gelfond--Lifschitz reduct, and extended stable model semantics.

## Main declarations

- `AnswerSet.ChoiceRule`: ground choice rules `(choices, lower, upper, posBody, negBody)`
  representing `lower { a₁ ; ... ; aₖ } upper ← posBody, not negBody`.
- `AnswerSet.ChoiceRule.chosenAtoms`, `AnswerSet.ChoiceRule.chosenFinset`,
  `AnswerSet.ChoiceRule.Satisfies`: classical and decidable cardinality satisfaction of choice
  rules.
- `AnswerSet.ExtendedProgram`: extended ASP programs `(normal, choice)` with constructors
  `ExtendedProgram.ofNormal`, `ExtendedProgram.union`, `ExtendedProgram.unionNormal`, modelhood
  `ExtendedProgram.IsModel`, reduct `ExtendedProgram.reduct`, stable models
  `ExtendedProgram.IsStableModel`, and answer-set collection `ExtendedProgram.answerSets`.
- `AnswerSet.ExtendedProgram.isStableModel_ofNormal_iff`,
  `AnswerSet.ExtendedProgram.IsStableModel.isModel`,
  `AnswerSet.ExtendedProgram.isStableModel_union_constraints_iff`,
  `AnswerSet.ExtendedProgram.IsStableModel.atom_support`: normal embedding, modelhood, constraint
  filtering, and atom support for extended stable models.
- `AnswerSet.exists_choice_exact_one_answerSets_example`,
  `AnswerSet.exists_choice_antichain_failure_example`,
  `AnswerSet.exists_choice_normal_and_constraint_example`,
  `AnswerSet.exists_choice_decidable_dedup_example`: choice-rule separation and multiplicity
  witnesses.
-/

@[expose] public section

namespace AnswerSet

open Normal
open PaperLib.RelModelTheory (RelSignature RelAtom)
open PaperLib.AnswerSet (Term Atom)

universe u v w

section ChoiceRules

/-- A ground choice rule `(choices, lower, upper, posBody, negBody)` representing
`lower { a₁ ; ... ; aₖ } upper ← posBody, not negBody`, where `upper = none` denotes an
unbounded upper cardinality (`∞`). -/
@[ext]
structure ChoiceRule (α : Type u) : Type u where
  /-- Finite list of candidate head atoms in the choice head. -/
  choices : List α
  /-- Lower cardinality bound on the selected choice atoms. -/
  lower : ℕ
  /-- Optional upper cardinality bound (`none` represents `∞`). -/
  upper : Option ℕ
  /-- Finite list of positive body atoms `B⁺(c)`. -/
  posBody : List α
  /-- Finite list of negative body atoms `B⁻(c)`. -/
  negBody : List α
  deriving DecidableEq

namespace ChoiceRule

/-- Predicate characterizing positive choice rules with empty negative body `B⁻(c) = []`. -/
def isPositive {α : Type u} (c : ChoiceRule α) : Prop :=
  c.negBody = []

/-- Definitional unfolding of `ChoiceRule.isPositive`. -/
lemma isPositive_def {α : Type u} (c : ChoiceRule α) :
    c.isPositive = (c.negBody = []) := rfl

/-- Characterization of `ChoiceRule.isPositive`. -/
@[simp, grind =]
lemma isPositive_iff {α : Type u} (c : ChoiceRule α) :
    c.isPositive ↔ c.negBody = [] := Iff.rfl

/-- Predicate characterizing choice facts with empty positive and negative bodies. -/
def isFact {α : Type u} (c : ChoiceRule α) : Prop :=
  c.posBody = [] ∧ c.negBody = []

/-- Definitional unfolding of `ChoiceRule.isFact`. -/
lemma isFact_def {α : Type u} (c : ChoiceRule α) :
    c.isFact = (c.posBody = [] ∧ c.negBody = []) := rfl

/-- Characterization of `ChoiceRule.isFact`. -/
@[simp, grind =]
lemma isFact_iff {α : Type u} (c : ChoiceRule α) :
    c.isFact ↔ c.posBody = [] ∧ c.negBody = [] := Iff.rfl

/-- Maps a function `f : α → β` componentwise across a choice rule, preserving bounds. -/
def map {α : Type u} {β : Type v} (f : α → β) (c : ChoiceRule α) : ChoiceRule β where
  choices := c.choices.map f
  lower := c.lower
  upper := c.upper
  posBody := c.posBody.map f
  negBody := c.negBody.map f

/-- Choice head list of `c.map f`. -/
@[simp, grind =]
lemma map_choices {α : Type u} {β : Type v} (f : α → β) (c : ChoiceRule α) :
    (c.map f).choices = c.choices.map f := rfl

/-- Lower bound of `c.map f`. -/
@[simp, grind =]
lemma map_lower {α : Type u} {β : Type v} (f : α → β) (c : ChoiceRule α) :
    (c.map f).lower = c.lower := rfl

/-- Upper bound of `c.map f`. -/
@[simp, grind =]
lemma map_upper {α : Type u} {β : Type v} (f : α → β) (c : ChoiceRule α) :
    (c.map f).upper = c.upper := rfl

/-- Positive body of `c.map f`. -/
@[simp, grind =]
lemma map_posBody {α : Type u} {β : Type v} (f : α → β) (c : ChoiceRule α) :
    (c.map f).posBody = c.posBody.map f := rfl

/-- Negative body of `c.map f`. -/
@[simp, grind =]
lemma map_negBody {α : Type u} {β : Type v} (f : α → β) (c : ChoiceRule α) :
    (c.map f).negBody = c.negBody.map f := rfl

/-- Mapping with `id` leaves a choice rule unchanged. -/
@[simp]
lemma map_id {α : Type u} (c : ChoiceRule α) : c.map id = c := by
  ext
  · simp
  · rfl
  · rfl
  · simp
  · simp

/-- Composition law for `ChoiceRule.map`. -/
lemma map_comp {α β γ : Type*} (g : β → γ) (f : α → β) (c : ChoiceRule α) :
    (c.map f).map g = c.map (g ∘ f) := by
  ext
  · simp
  · rfl
  · rfl
  · simp
  · simp

/-- Applies a ground substitution `θ : Var → Const` to a non-ground choice rule. -/
def subst {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (c : ChoiceRule (Atom Sig Var Const)) :
    ChoiceRule (RelAtom Sig Const) :=
  c.map (Atom.subst θ)

/-- Definitional unfolding of `ChoiceRule.subst`. -/
lemma subst_def {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (c : ChoiceRule (Atom Sig Var Const)) :
    c.subst θ = c.map (Atom.subst θ) := rfl

/-- Choice head list of `c.subst θ`. -/
@[simp, grind =]
lemma subst_choices {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (c : ChoiceRule (Atom Sig Var Const)) :
    (c.subst θ).choices = c.choices.map (Atom.subst θ) := rfl

/-- Lower bound of `c.subst θ`. -/
@[simp, grind =]
lemma subst_lower {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (c : ChoiceRule (Atom Sig Var Const)) :
    (c.subst θ).lower = c.lower := rfl

/-- Upper bound of `c.subst θ`. -/
@[simp, grind =]
lemma subst_upper {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (c : ChoiceRule (Atom Sig Var Const)) :
    (c.subst θ).upper = c.upper := rfl

/-- Positive body of `c.subst θ`. -/
@[simp, grind =]
lemma subst_posBody {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (c : ChoiceRule (Atom Sig Var Const)) :
    (c.subst θ).posBody = c.posBody.map (Atom.subst θ) := rfl

/-- Negative body of `c.subst θ`. -/
@[simp, grind =]
lemma subst_negBody {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (c : ChoiceRule (Atom Sig Var Const)) :
    (c.subst θ).negBody = c.negBody.map (Atom.subst θ) := rfl

/-- Total number of atom occurrences in a choice rule. -/
def litCount {α : Type u} (c : ChoiceRule α) : ℕ :=
  c.choices.length + c.posBody.length + c.negBody.length

/-- Definitional unfolding of `ChoiceRule.litCount`. -/
lemma litCount_def {α : Type u} (c : ChoiceRule α) :
    c.litCount = c.choices.length + c.posBody.length + c.negBody.length := rfl

/-- Mapping preserves choice-rule literal count. -/
@[simp, grind =]
lemma litCount_map {α : Type u} {β : Type v} (f : α → β) (c : ChoiceRule α) :
    (c.map f).litCount = c.litCount := by
  simp [litCount_def]

/-- Ground substitution preserves choice-rule literal count. -/
@[simp, grind =]
lemma litCount_subst {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (c : ChoiceRule (Atom Sig Var Const)) :
    (c.subst θ).litCount = c.litCount := by
  simp [subst_def]

/-- Classical finite set of head atoms of `c` belonging to interpretation `I`. -/
noncomputable def chosenAtoms {α : Type u} (c : ChoiceRule α) (I : Set α) : Finset α := by
  classical
  exact c.choices.toFinset.filter (· ∈ I)

/-- Membership characterization for `ChoiceRule.chosenAtoms`. -/
@[simp, grind =]
lemma mem_chosenAtoms_iff {α : Type u} (c : ChoiceRule α) (I : Set α) (a : α) :
    a ∈ c.chosenAtoms I ↔ a ∈ c.choices ∧ a ∈ I := by
  classical
  simp [chosenAtoms]

/-- Any finite set with the exact membership of `{a ∈ c.choices | a ∈ I}` equals `chosenAtoms`. -/
lemma chosenAtoms_eq_of_mem_iff {α : Type u} {c : ChoiceRule α} {I : Set α} {s : Finset α}
    (hs : ∀ a, a ∈ s ↔ a ∈ c.choices ∧ a ∈ I) :
    s = c.chosenAtoms I := by
  ext a
  simp [hs]

/-- Computable finite set of head atoms of `c` belonging to a decidable interpretation `I`. -/
def chosenFinset {α : Type u} [DecidableEq α] (c : ChoiceRule α) (I : Set α)
    [DecidablePred (· ∈ I)] : Finset α :=
  c.choices.toFinset.filter (· ∈ I)

/-- Definitional unfolding of `ChoiceRule.chosenFinset`. -/
lemma chosenFinset_def {α : Type u} [DecidableEq α] (c : ChoiceRule α) (I : Set α)
    [DecidablePred (· ∈ I)] :
    c.chosenFinset I = c.choices.toFinset.filter (· ∈ I) := rfl

/-- Membership characterization for `ChoiceRule.chosenFinset`. -/
@[simp, grind =]
lemma mem_chosenFinset_iff {α : Type u} [DecidableEq α] (c : ChoiceRule α) (I : Set α)
    [DecidablePred (· ∈ I)] (a : α) :
    a ∈ c.chosenFinset I ↔ a ∈ c.choices ∧ a ∈ I := by
  simp [chosenFinset_def]

/-- `ChoiceRule.chosenFinset` coincides extensionally with `ChoiceRule.chosenAtoms`. -/
lemma chosenFinset_eq_chosenAtoms {α : Type u} [DecidableEq α] (c : ChoiceRule α) (I : Set α)
    [DecidablePred (· ∈ I)] :
    c.chosenFinset I = c.chosenAtoms I := by
  ext a
  simp

/-- Cardinality of `ChoiceRule.chosenFinset` equals that of `ChoiceRule.chosenAtoms`. -/
@[simp]
lemma chosenFinset_card {α : Type u} [DecidableEq α] (c : ChoiceRule α) (I : Set α)
    [DecidablePred (· ∈ I)] :
    (c.chosenFinset I).card = (c.chosenAtoms I).card :=
  congrArg Finset.card (chosenFinset_eq_chosenAtoms c I)

/-- Satisfaction of a ground choice rule `c` by an interpretation `I : Set α`: whenever every
positive body atom belongs to `I` and no negative body atom belongs to `I`, the cardinality of
`{a ∈ c.choices | a ∈ I}` is at least `c.lower` and (when `c.upper = some u`) at most `u`. -/
def Satisfies {α : Type u} (c : ChoiceRule α) (I : Set α) : Prop :=
  (∀ a ∈ c.posBody, a ∈ I) → (∀ b ∈ c.negBody, b ∉ I) →
    ∃ s : Finset α,
      (∀ a, a ∈ s ↔ a ∈ c.choices ∧ a ∈ I) ∧
      c.lower ≤ s.card ∧
      (∀ u, c.upper = some u → s.card ≤ u)

/-- Definitional unfolding of `ChoiceRule.Satisfies`. -/
lemma satisfies_def {α : Type u} (c : ChoiceRule α) (I : Set α) :
    c.Satisfies I =
      ((∀ a ∈ c.posBody, a ∈ I) → (∀ b ∈ c.negBody, b ∉ I) →
        ∃ s : Finset α,
          (∀ a, a ∈ s ↔ a ∈ c.choices ∧ a ∈ I) ∧
          c.lower ≤ s.card ∧
          (∀ u, c.upper = some u → s.card ≤ u)) :=
  rfl

/-- Characterization of `ChoiceRule.Satisfies`. -/
@[simp, grind =]
lemma satisfies_iff {α : Type u} (c : ChoiceRule α) (I : Set α) :
    c.Satisfies I ↔
      ((∀ a ∈ c.posBody, a ∈ I) → (∀ b ∈ c.negBody, b ∉ I) →
        ∃ s : Finset α,
          (∀ a, a ∈ s ↔ a ∈ c.choices ∧ a ∈ I) ∧
          c.lower ≤ s.card ∧
          (∀ u, c.upper = some u → s.card ≤ u)) :=
  Iff.rfl

/-- Characterization of `ChoiceRule.Satisfies` in terms of `chosenAtoms`. -/
lemma satisfies_iff_chosenAtoms {α : Type u} (c : ChoiceRule α) (I : Set α) :
    c.Satisfies I ↔
      ((∀ a ∈ c.posBody, a ∈ I) → (∀ b ∈ c.negBody, b ∉ I) →
        c.lower ≤ (c.chosenAtoms I).card ∧
        (∀ u, c.upper = some u → (c.chosenAtoms I).card ≤ u)) := by
  rw [satisfies_iff]
  constructor
  · intro h hpos hneg
    obtain ⟨s, hs, hlo, hhi⟩ := h hpos hneg
    have hseq : s = c.chosenAtoms I := chosenAtoms_eq_of_mem_iff hs
    subst hseq
    exact ⟨hlo, hhi⟩
  · intro h hpos hneg
    obtain ⟨hlo, hhi⟩ := h hpos hneg
    exact ⟨c.chosenAtoms I, mem_chosenAtoms_iff c I, hlo, hhi⟩

/-- Characterization of `ChoiceRule.Satisfies` given an explicit finite set `s` witnessing
`{a ∈ c.choices | a ∈ I}`. -/
lemma satisfies_iff_card_of_mem_iff {α : Type u} (c : ChoiceRule α) (I : Set α)
    {s : Finset α} (hs : ∀ a, a ∈ s ↔ a ∈ c.choices ∧ a ∈ I) :
    c.Satisfies I ↔
      ((∀ a ∈ c.posBody, a ∈ I) → (∀ b ∈ c.negBody, b ∉ I) →
        c.lower ≤ s.card ∧ (∀ u, c.upper = some u → s.card ≤ u)) := by
  rw [satisfies_iff_chosenAtoms, chosenAtoms_eq_of_mem_iff hs]

/-- Decidable characterization of `ChoiceRule.Satisfies` using `c.choices.toFinset.filter (· ∈ I)`.
-/
lemma satisfies_of_decidable {α : Type u} [DecidableEq α] (c : ChoiceRule α) (I : Set α)
    [DecidablePred (· ∈ I)] :
    c.Satisfies I ↔
      ((∀ a ∈ c.posBody, a ∈ I) → (∀ b ∈ c.negBody, b ∉ I) →
        c.lower ≤ (c.choices.toFinset.filter (· ∈ I)).card ∧
        (∀ u, c.upper = some u → (c.choices.toFinset.filter (· ∈ I)).card ≤ u)) := by
  refine satisfies_iff_card_of_mem_iff c I ?_
  intro a
  simp

/-- Characterization of `ChoiceRule.Satisfies` via `chosenFinset`. -/
lemma satisfies_iff_chosenFinset {α : Type u} [DecidableEq α] (c : ChoiceRule α) (I : Set α)
    [DecidablePred (· ∈ I)] :
    c.Satisfies I ↔
      ((∀ a ∈ c.posBody, a ∈ I) → (∀ b ∈ c.negBody, b ∉ I) →
        c.lower ≤ (c.chosenFinset I).card ∧
        (∀ u, c.upper = some u → (c.chosenFinset I).card ≤ u)) :=
  satisfies_of_decidable c I

/-- A choice rule is satisfied whenever its positive body fails in `I`. -/
lemma satisfies_of_posBody_not_subset {α : Type u} {c : ChoiceRule α} {I : Set α}
    (hpos : ¬ ∀ a ∈ c.posBody, a ∈ I) :
    c.Satisfies I := by
  rw [satisfies_iff]
  intro h
  exact absurd h hpos

/-- A choice rule is satisfied whenever its negative body intersects `I`. -/
lemma satisfies_of_negBody_inter {α : Type u} {c : ChoiceRule α} {I : Set α}
    (hneg : ¬ ∀ b ∈ c.negBody, b ∉ I) :
    c.Satisfies I := by
  rw [satisfies_iff]
  intro _ h
  exact absurd h hneg

/-- Satisfaction of a choice rule with unbounded upper limit (`c.upper = none`). -/
lemma satisfies_upper_none_iff {α : Type u} {c : ChoiceRule α} (hu : c.upper = none)
    (I : Set α) :
    c.Satisfies I ↔
      ((∀ a ∈ c.posBody, a ∈ I) → (∀ b ∈ c.negBody, b ∉ I) →
        c.lower ≤ (c.chosenAtoms I).card) := by
  rw [satisfies_iff_chosenAtoms]
  simp [hu]

/-- Satisfaction of a choice rule with a finite upper bound (`c.upper = some u`). -/
lemma satisfies_upper_some_iff {α : Type u} {c : ChoiceRule α} {u : ℕ} (hu : c.upper = some u)
    (I : Set α) :
    c.Satisfies I ↔
      ((∀ a ∈ c.posBody, a ∈ I) → (∀ b ∈ c.negBody, b ∉ I) →
        c.lower ≤ (c.chosenAtoms I).card ∧ (c.chosenAtoms I).card ≤ u) := by
  rw [satisfies_iff_chosenAtoms]
  simp [hu]

end ChoiceRule

end ChoiceRules

section ExtendedPrograms

/-- An extended ground ASP program `(normal, choice)` pairing a normal ASP program with a set
of ground choice rules. -/
@[ext]
structure ExtendedProgram (α : Type u) : Type u where
  /-- Normal ASP rules of the program. -/
  normal : Program α
  /-- Ground choice rules of the program. -/
  choice : Set (ChoiceRule α)

namespace ExtendedProgram

/-- Empty extended program instance `(∅, ∅)`. -/
instance instEmptyCollection {α : Type u} : EmptyCollection (ExtendedProgram α) :=
  ⟨⟨∅, ∅⟩⟩

/-- Normal part of the empty extended program is empty. -/
@[simp, grind =]
lemma empty_normal {α : Type u} : (∅ : ExtendedProgram α).normal = ∅ := rfl

/-- Choice part of the empty extended program is empty. -/
@[simp, grind =]
lemma empty_choice {α : Type u} : (∅ : ExtendedProgram α).choice = ∅ := rfl

/-- Embeds a normal ASP program `P` as an extended program `(P, ∅)`. -/
def ofNormal {α : Type u} (P : Program α) : ExtendedProgram α :=
  ⟨P, ∅⟩

/-- Definitional unfolding of `ExtendedProgram.ofNormal`. -/
lemma ofNormal_def {α : Type u} (P : Program α) :
    ofNormal P = ⟨P, ∅⟩ := rfl

/-- The normal component of `ofNormal P` is `P`. -/
@[simp, grind =]
lemma ofNormal_normal {α : Type u} (P : Program α) :
    (ofNormal P).normal = P := rfl

/-- The choice component of `ofNormal P` is empty. -/
@[simp, grind =]
lemma ofNormal_choice {α : Type u} (P : Program α) :
    (ofNormal P).choice = ∅ := rfl

/-- Embedding the empty normal program yields the empty extended program. -/
@[simp]
lemma ofNormal_empty {α : Type u} :
    ofNormal (∅ : Program α) = (∅ : ExtendedProgram α) := rfl

/-- `ExtendedProgram.ofNormal` is injective. -/
lemma ofNormal_injective {α : Type u} :
    Function.Injective (ofNormal : Program α → ExtendedProgram α) := by
  intro P Q h
  exact congrArg ExtendedProgram.normal h

/-- Embeds a set of choice rules `C` as an extended program `(∅, C)`. -/
def ofChoice {α : Type u} (C : Set (ChoiceRule α)) : ExtendedProgram α :=
  ⟨∅, C⟩

/-- Definitional unfolding of `ExtendedProgram.ofChoice`. -/
lemma ofChoice_def {α : Type u} (C : Set (ChoiceRule α)) :
    ofChoice C = ⟨∅, C⟩ := rfl

/-- The normal component of `ofChoice C` is empty. -/
@[simp, grind =]
lemma ofChoice_normal {α : Type u} (C : Set (ChoiceRule α)) :
    (ofChoice C).normal = ∅ := rfl

/-- The choice component of `ofChoice C` is `C`. -/
@[simp, grind =]
lemma ofChoice_choice {α : Type u} (C : Set (ChoiceRule α)) :
    (ofChoice C).choice = C := rfl

/-- Componentwise union of two extended ASP programs. -/
def union {α : Type u} (P Q : ExtendedProgram α) : ExtendedProgram α :=
  ⟨P.normal ∪ Q.normal, P.choice ∪ Q.choice⟩

/-- Definitional unfolding of `ExtendedProgram.union`. -/
lemma union_def {α : Type u} (P Q : ExtendedProgram α) :
    P.union Q = ⟨P.normal ∪ Q.normal, P.choice ∪ Q.choice⟩ := rfl

/-- Normal component of `P.union Q`. -/
@[simp, grind =]
lemma union_normal {α : Type u} (P Q : ExtendedProgram α) :
    (P.union Q).normal = P.normal ∪ Q.normal := rfl

/-- Choice component of `P.union Q`. -/
@[simp, grind =]
lemma union_choice {α : Type u} (P Q : ExtendedProgram α) :
    (P.union Q).choice = P.choice ∪ Q.choice := rfl

/-- Adjoins a normal program `Φ` to an extended program `P`, giving `(P.normal ∪ Φ, P.choice)`. -/
def unionNormal {α : Type u} (P : ExtendedProgram α) (Φ : Program α) : ExtendedProgram α :=
  ⟨P.normal ∪ Φ, P.choice⟩

/-- Definitional unfolding of `ExtendedProgram.unionNormal`. -/
lemma unionNormal_def {α : Type u} (P : ExtendedProgram α) (Φ : Program α) :
    P.unionNormal Φ = ⟨P.normal ∪ Φ, P.choice⟩ := rfl

/-- Normal component of `P.unionNormal Φ`. -/
@[simp, grind =]
lemma unionNormal_normal {α : Type u} (P : ExtendedProgram α) (Φ : Program α) :
    (P.unionNormal Φ).normal = P.normal ∪ Φ := rfl

/-- Choice component of `P.unionNormal Φ`. -/
@[simp, grind =]
lemma unionNormal_choice {α : Type u} (P : ExtendedProgram α) (Φ : Program α) :
    (P.unionNormal Φ).choice = P.choice := rfl

/-- `P.unionNormal Φ` coincides with `P.union (ofNormal Φ)`. -/
lemma unionNormal_eq_union_ofNormal {α : Type u} (P : ExtendedProgram α) (Φ : Program α) :
    P.unionNormal Φ = P.union (ofNormal Φ) := by
  ext
  · simp
  · simp

/-- Classical modelhood for an extended program `P`: `I` models every normal rule in `P.normal`
and satisfies every choice rule in `P.choice`. -/
def IsModel {α : Type u} (P : ExtendedProgram α) (I : Set α) : Prop :=
  Normal.IsModel P.normal I ∧ ∀ c ∈ P.choice, c.Satisfies I

/-- Definitional unfolding of `ExtendedProgram.IsModel`. -/
lemma isModel_def {α : Type u} (P : ExtendedProgram α) (I : Set α) :
    P.IsModel I = (Normal.IsModel P.normal I ∧ ∀ c ∈ P.choice, c.Satisfies I) := rfl

/-- Characterization of `ExtendedProgram.IsModel`. -/
@[simp, grind =]
lemma isModel_iff {α : Type u} (P : ExtendedProgram α) (I : Set α) :
    P.IsModel I ↔ Normal.IsModel P.normal I ∧ ∀ c ∈ P.choice, c.Satisfies I := Iff.rfl

/-- An extended model satisfies the normal component. -/
lemma IsModel.normal_model {α : Type u} {P : ExtendedProgram α} {I : Set α}
    (h : P.IsModel I) :
    Normal.IsModel P.normal I :=
  h.1

/-- An extended model satisfies every choice rule. -/
lemma IsModel.choice_satisfies {α : Type u} {P : ExtendedProgram α} {I : Set α}
    (h : P.IsModel I) :
    ∀ c ∈ P.choice, c.Satisfies I :=
  h.2

/-- Every interpretation models the empty extended program. -/
lemma isModel_empty {α : Type u} (I : Set α) :
    (∅ : ExtendedProgram α).IsModel I := by
  simp [Normal.isModel_iff]

/-- Extended modelhood on `ofNormal P` coincides with normal modelhood on `P`. -/
lemma isModel_ofNormal_iff {α : Type u} (P : Program α) (I : Set α) :
    (ofNormal P).IsModel I ↔ Normal.IsModel P I := by
  simp

/-- Extended modelhood distributes as conjunction over `ExtendedProgram.union`. -/
lemma isModel_union_iff {α : Type u} (P Q : ExtendedProgram α) (I : Set α) :
    (P.union Q).IsModel I ↔ P.IsModel I ∧ Q.IsModel I := by
  simp only [isModel_iff, union_normal, union_choice, Normal.isModel_union_iff, Set.mem_union]
  constructor
  · rintro ⟨⟨hPn, hQn⟩, hC⟩
    exact ⟨⟨hPn, fun c hc ↦ hC c (Or.inl hc)⟩, ⟨hQn, fun c hc ↦ hC c (Or.inr hc)⟩⟩
  · rintro ⟨⟨hPn, hPc⟩, ⟨hQn, hQc⟩⟩
    refine ⟨⟨hPn, hQn⟩, fun c hc ↦ ?_⟩
    rcases hc with hc | hc
    · exact hPc c hc
    · exact hQc c hc

/-- Extended modelhood on `P.unionNormal Φ` splits into `P.IsModel I` and normal modelhood of `Φ`.
-/
lemma isModel_unionNormal_iff {α : Type u} (P : ExtendedProgram α) (Φ : Program α) (I : Set α) :
    (P.unionNormal Φ).IsModel I ↔ P.IsModel I ∧ Normal.IsModel Φ I := by
  simp only [isModel_iff, unionNormal_normal, unionNormal_choice, Normal.isModel_union_iff]
  exact ⟨fun ⟨⟨hP, hΦ⟩, hC⟩ ↦ ⟨⟨hP, hC⟩, hΦ⟩, fun ⟨⟨hP, hC⟩, hΦ⟩ ↦ ⟨⟨hP, hΦ⟩, hC⟩⟩

/-- Antimonotonicity of extended modelhood under componentwise inclusion. -/
lemma IsModel.mono {α : Type u} {P₁ P₂ : ExtendedProgram α} {I : Set α}
    (hnorm : P₁.normal ⊆ P₂.normal) (hchoice : P₁.choice ⊆ P₂.choice) (h₂ : P₂.IsModel I) :
    P₁.IsModel I :=
  ⟨h₂.normal_model.mono hnorm, fun c hc ↦ h₂.choice_satisfies c (hchoice hc)⟩

/-- The extended Gelfond--Lifschitz reduct `P^I` of an extended program `P` relative to `I`:
combines `Normal.reduct P.normal I` with positive definite rules `a ← B⁺(c)` for each
choice rule `c ∈ P.choice` whose negative body is disjoint from `I` and each `a ∈ c.choices`
belonging to `I`. -/
def reduct {α : Type u} (P : ExtendedProgram α) (I : Set α) : Program α :=
  Normal.reduct P.normal I ∪
    { r' | ∃ c ∈ P.choice, ∃ a, (∀ b ∈ c.negBody, b ∉ I) ∧ a ∈ c.choices ∧ a ∈ I ∧
      r' = ⟨.atom a, c.posBody, []⟩ }

/-- Definitional unfolding of `ExtendedProgram.reduct`. -/
lemma reduct_def {α : Type u} (P : ExtendedProgram α) (I : Set α) :
    P.reduct I =
      Normal.reduct P.normal I ∪
        { r' | ∃ c ∈ P.choice, ∃ a, (∀ b ∈ c.negBody, b ∉ I) ∧ a ∈ c.choices ∧ a ∈ I ∧
          r' = ⟨.atom a, c.posBody, []⟩ } :=
  rfl

/-- Membership characterization for `ExtendedProgram.reduct`. -/
@[simp, grind =]
lemma mem_reduct_iff {α : Type u} (P : ExtendedProgram α) (I : Set α) (r' : Rule α) :
    r' ∈ P.reduct I ↔
      r' ∈ Normal.reduct P.normal I ∨
      ∃ c ∈ P.choice, ∃ a, (∀ b ∈ c.negBody, b ∉ I) ∧ a ∈ c.choices ∧ a ∈ I ∧
        r' = ⟨.atom a, c.posBody, []⟩ :=
  Iff.rfl

/-- The reduct of the empty extended program is empty. -/
@[simp, grind =]
lemma reduct_empty {α : Type u} (I : Set α) :
    (∅ : ExtendedProgram α).reduct I = ∅ := by
  ext r'
  simp

/-- The extended reduct of `ofNormal P` equals the normal Gelfond--Lifschitz reduct `P^I`. -/
@[simp, grind =]
lemma reduct_ofNormal {α : Type u} (P : Program α) (I : Set α) :
    (ofNormal P).reduct I = Normal.reduct P I := by
  ext r'
  simp

/-- The extended reduct distributes over `ExtendedProgram.union`. -/
@[simp, grind =]
lemma reduct_union {α : Type u} (P Q : ExtendedProgram α) (I : Set α) :
    (P.union Q).reduct I = P.reduct I ∪ Q.reduct I := by
  ext r'
  simp only [mem_reduct_iff, union_normal, union_choice, Normal.reduct_union, Set.mem_union]
  constructor
  · rintro ((hr | hr) | ⟨c, hc | hc, a, hneg, haC, haI, rfl⟩)
    · exact Or.inl (Or.inl hr)
    · exact Or.inr (Or.inl hr)
    · exact Or.inl (Or.inr ⟨c, hc, a, hneg, haC, haI, rfl⟩)
    · exact Or.inr (Or.inr ⟨c, hc, a, hneg, haC, haI, rfl⟩)
  · rintro ((hr | ⟨c, hc, a, hneg, haC, haI, rfl⟩) | (hr | ⟨c, hc, a, hneg, haC, haI, rfl⟩))
    · exact Or.inl (Or.inl hr)
    · exact Or.inr ⟨c, Or.inl hc, a, hneg, haC, haI, rfl⟩
    · exact Or.inl (Or.inr hr)
    · exact Or.inr ⟨c, Or.inr hc, a, hneg, haC, haI, rfl⟩

/-- The extended reduct of `P.unionNormal Φ` equals `P.reduct I ∪ Normal.reduct Φ I`. -/
lemma reduct_unionNormal {α : Type u} (P : ExtendedProgram α) (Φ : Program α) (I : Set α) :
    (P.unionNormal Φ).reduct I = P.reduct I ∪ Normal.reduct Φ I := by
  ext r'
  simp only [mem_reduct_iff, unionNormal_normal, unionNormal_choice, Normal.reduct_union,
    Set.mem_union]
  constructor
  · rintro ((hr | hr) | hC)
    · exact Or.inl (Or.inl hr)
    · exact Or.inr hr
    · exact Or.inl (Or.inr hC)
  · rintro ((hr | hC) | hr)
    · exact Or.inl (Or.inl hr)
    · exact Or.inr hC
    · exact Or.inl (Or.inr hr)

/-- Monotonicity of `ExtendedProgram.reduct` with respect to componentwise program inclusion. -/
lemma reduct_mono_program {α : Type u} {P Q : ExtendedProgram α}
    (hnorm : P.normal ⊆ Q.normal) (hchoice : P.choice ⊆ Q.choice) (I : Set α) :
    P.reduct I ⊆ Q.reduct I := by
  rintro r' hr'
  rw [mem_reduct_iff] at hr' ⊢
  rcases hr' with hr' | ⟨c, hc, a, hneg, haC, haI, rfl⟩
  · exact Or.inl (Normal.reduct_mono_program hnorm I hr')
  · exact Or.inr ⟨c, hchoice hc, a, hneg, haC, haI, rfl⟩

/-- Every rule in `P.reduct I` has empty negative body. -/
lemma negBody_eq_nil_of_mem_reduct {α : Type u} {P : ExtendedProgram α} {I : Set α} {r' : Rule α}
    (hr' : r' ∈ P.reduct I) :
    r'.negBody = [] := by
  rw [mem_reduct_iff] at hr'
  rcases hr' with hr' | ⟨_, _, _, _, _, _, rfl⟩
  · exact Normal.negBody_eq_nil_of_mem_reduct hr'
  · rfl

/-- Applying the normal reduct to `P.reduct I` leaves `P.reduct I` unchanged. -/
lemma reduct_reduct {α : Type u} (P : ExtendedProgram α) (I J : Set α) :
    Normal.reduct (P.reduct I) J = P.reduct I :=
  Normal.reduct_eq_self_of_positive (fun _ hr' ↦ negBody_eq_nil_of_mem_reduct hr') J

/-- Extended stable model predicate: `I` is a stable model of `P` if `I` satisfies every choice
rule in `P.choice` and `I` is a `⊆`-minimal model of the extended reduct `P.reduct I`. -/
def IsStableModel {α : Type u} (P : ExtendedProgram α) (I : Set α) : Prop :=
  (∀ c ∈ P.choice, c.Satisfies I) ∧
  Normal.IsModel (P.reduct I) I ∧
  ∀ J, J ⊆ I → Normal.IsModel (P.reduct I) J → J = I

/-- Definitional unfolding of `ExtendedProgram.IsStableModel`. -/
lemma isStableModel_def {α : Type u} (P : ExtendedProgram α) (I : Set α) :
    P.IsStableModel I =
      ((∀ c ∈ P.choice, c.Satisfies I) ∧
        Normal.IsModel (P.reduct I) I ∧
        ∀ J, J ⊆ I → Normal.IsModel (P.reduct I) J → J = I) :=
  rfl

/-- Characterization of `ExtendedProgram.IsStableModel`. -/
@[simp, grind =]
lemma isStableModel_iff {α : Type u} (P : ExtendedProgram α) (I : Set α) :
    P.IsStableModel I ↔
      (∀ c ∈ P.choice, c.Satisfies I) ∧
      Normal.IsModel (P.reduct I) I ∧
      ∀ J, J ⊆ I → Normal.IsModel (P.reduct I) J → J = I :=
  Iff.rfl

/-- Every stable model `I` of `P` satisfies all choice rules in `P.choice`. -/
lemma IsStableModel.choice_satisfies {α : Type u} {P : ExtendedProgram α} {I : Set α}
    (h : P.IsStableModel I) :
    ∀ c ∈ P.choice, c.Satisfies I :=
  h.1

/-- Every stable model `I` of `P` models the extended reduct `P.reduct I`. -/
lemma IsStableModel.reduct_model {α : Type u} {P : ExtendedProgram α} {I : Set α}
    (h : P.IsStableModel I) :
    Normal.IsModel (P.reduct I) I :=
  h.2.1

/-- Every stable model `I` of `P` is a `⊆`-minimal model of `P.reduct I`. -/
lemma IsStableModel.minimal {α : Type u} {P : ExtendedProgram α} {I J : Set α}
    (h : P.IsStableModel I) (hJI : J ⊆ I) (hJ : Normal.IsModel (P.reduct I) J) :
    J = I :=
  h.2.2 J hJI hJ

/-- Equivalence between extended stable modelhood of `P` and choice-rule satisfaction together
with normal stable modelhood of the positive program `P.reduct I`. -/
lemma isStableModel_iff_choice_and_reduct_stable {α : Type u} (P : ExtendedProgram α)
    (I : Set α) :
    P.IsStableModel I ↔
      (∀ c ∈ P.choice, c.Satisfies I) ∧ Normal.IsStableModel (P.reduct I) I := by
  rw [isStableModel_iff,
    Normal.isStableModel_iff_minimal_of_positive (fun _ hr' ↦ negBody_eq_nil_of_mem_reduct hr')]

/-- The set `AS(P)` of all stable models (answer sets) of an extended program `P`. -/
def answerSets {α : Type u} (P : ExtendedProgram α) : Set (Set α) :=
  { I | P.IsStableModel I }

/-- Definitional unfolding of `ExtendedProgram.answerSets`. -/
lemma answerSets_def {α : Type u} (P : ExtendedProgram α) :
    P.answerSets = { I | P.IsStableModel I } := rfl

/-- Membership characterization for `ExtendedProgram.answerSets`. -/
@[simp, grind =]
lemma mem_answerSets_iff {α : Type u} (P : ExtendedProgram α) (I : Set α) :
    I ∈ P.answerSets ↔ P.IsStableModel I := Iff.rfl

section Properties

/-- Normal embedding: an interpretation `I` is an extended stable model of `ofNormal P` if and
only if `I` is a normal stable model of `P`. -/
theorem isStableModel_ofNormal_iff {α : Type u} (P : Program α) (I : Set α) :
    (ofNormal P).IsStableModel I ↔ Normal.IsStableModel P I := by
  rw [isStableModel_iff, Normal.isStableModel_iff, reduct_ofNormal]
  simp

/-- Set-level normal embedding: `(ofNormal P).answerSets = Normal.answerSets P`. -/
theorem answerSets_ofNormal {α : Type u} (P : Program α) :
    (ofNormal P).answerSets = Normal.answerSets P := by
  ext I
  rw [mem_answerSets_iff, isStableModel_ofNormal_iff, Normal.mem_answerSets_iff]

/-- If `P.choice = ∅`, then `P` has the same stable models as `P.normal`. -/
theorem isStableModel_iff_of_choice_empty {α : Type u} {P : ExtendedProgram α}
    (hchoice : P.choice = ∅) (I : Set α) :
    P.IsStableModel I ↔ Normal.IsStableModel P.normal I := by
  have hP : P = ofNormal P.normal := by
    ext
    · simp
    · simp [hchoice]
  rw [hP, isStableModel_ofNormal_iff]
  rfl

/-- Every stable model of an extended program `P` models both `P.normal` and `P.choice`. -/
theorem IsStableModel.isModel {α : Type u} {P : ExtendedProgram α} {I : Set α}
    (hI : P.IsStableModel I) :
    P.IsModel I := by
  rw [isModel_iff]
  refine ⟨?_, hI.choice_satisfies⟩
  rw [Normal.isModel_iff]
  intro r hrP
  rw [Rule.satisfies_iff]
  intro hpos hneg
  have hrRed : (⟨r.head, r.posBody, []⟩ : Rule α) ∈ P.reduct I := by
    rw [mem_reduct_iff]
    refine Or.inl ?_
    rw [Normal.mem_reduct_iff]
    exact ⟨r, hrP, hneg, rfl⟩
  have hsat : (⟨r.head, r.posBody, []⟩ : Rule α).Satisfies I :=
    (Normal.isModel_iff (P.reduct I) I).mp hI.reduct_model _ hrRed
  rw [Rule.satisfies_iff] at hsat
  exact hsat hpos (by simp)

/-- Every stable model of `P` classically models its normal component `P.normal`. -/
theorem IsStableModel.normal_model {α : Type u} {P : ExtendedProgram α} {I : Set α}
    (hI : P.IsStableModel I) :
    Normal.IsModel P.normal I :=
  hI.isModel.normal_model

/-- If a fact `Rule.fact a` belongs to `P.normal`, then `a` belongs to every stable model of `P`.
-/
theorem IsStableModel.fact_mem {α : Type u} {P : ExtendedProgram α} {I : Set α} {a : α}
    (hI : P.IsStableModel I) (hfact : Rule.fact a ∈ P.normal) :
    a ∈ I :=
  (Rule.satisfies_fact_iff a I).mp
    ((Normal.isModel_iff P.normal I).mp hI.normal_model (Rule.fact a) hfact)

/-- Constraint filtering: adjoining a set `Φ` of ground constraints to `P.normal` filters the
stable models of `P` to those that classically model `Φ`. -/
theorem isStableModel_union_constraints_iff {α : Type u} {P : ExtendedProgram α} {Φ : Program α}
    (hΦ : ∀ c ∈ Φ, c.isConstraint) (I : Set α) :
    IsStableModel ⟨P.normal ∪ Φ, P.choice⟩ I ↔ IsStableModel P I ∧ Normal.IsModel Φ I := by
  change (P.unionNormal Φ).IsStableModel I ↔ P.IsStableModel I ∧ Normal.IsModel Φ I
  constructor
  · intro h
    have hmod : (P.unionNormal Φ).IsModel I := h.isModel
    have hΦI : Normal.IsModel Φ I := ((isModel_unionNormal_iff P Φ I).mp hmod).2
    refine ⟨⟨h.choice_satisfies, ?_, ?_⟩, hΦI⟩
    · have hred : Normal.IsModel (P.reduct I ∪ Normal.reduct Φ I) I := by
        simpa [reduct_unionNormal] using h.reduct_model
      exact (Normal.isModel_union_iff (P.reduct I) (Normal.reduct Φ I) I).mp hred |>.1
    · intro J hJI hJP
      refine h.minimal hJI ?_
      rw [reduct_unionNormal, Normal.isModel_union_iff]
      refine ⟨hJP, ?_⟩
      rw [Normal.isModel_iff]
      rintro r' hr'
      rw [Normal.mem_reduct_iff] at hr'
      rcases hr' with ⟨c, hcΦ, hcneg, rfl⟩
      have hcBot : c.head = .bot := (Rule.isConstraint_iff c).mp (hΦ c hcΦ)
      rw [Rule.satisfies_iff]
      intro hposJ _
      have hposI : ∀ a ∈ c.posBody, a ∈ I := fun a ha ↦ hJI (hposJ a ha)
      have hsat := (Normal.isModel_iff Φ I).mp hΦI c hcΦ
      rw [Rule.satisfies_iff] at hsat
      obtain ⟨a, ha, _⟩ := hsat hposI hcneg
      rw [hcBot] at ha
      cases ha
  · rintro ⟨hP, hΦI⟩
    refine ⟨hP.choice_satisfies, ?_, ?_⟩
    · rw [reduct_unionNormal, Normal.isModel_union_iff]
      refine ⟨hP.reduct_model, ?_⟩
      rw [Normal.isModel_iff]
      rintro r' hr'
      rw [Normal.mem_reduct_iff] at hr'
      rcases hr' with ⟨c, hcΦ, hcneg, rfl⟩
      rw [Rule.satisfies_iff]
      intro hpos _
      have hsat := (Normal.isModel_iff Φ I).mp hΦI c hcΦ
      rw [Rule.satisfies_iff] at hsat
      exact hsat hpos hcneg
    · intro J hJI hJ
      rw [reduct_unionNormal, Normal.isModel_union_iff] at hJ
      exact hP.minimal hJI hJ.1

/-- Constraint filtering for `P.unionNormal Φ`. -/
theorem isStableModel_unionNormal_constraints_iff {α : Type u} {P : ExtendedProgram α}
    {Φ : Program α} (hΦ : ∀ c ∈ Φ, c.isConstraint) (I : Set α) :
    (P.unionNormal Φ).IsStableModel I ↔ P.IsStableModel I ∧ Normal.IsModel Φ I :=
  isStableModel_union_constraints_iff hΦ I

/-- Set-level constraint filtering for extended programs:
`AS((P.normal ∪ Φ, P.choice)) = { I ∈ AS(P) | IsModel Φ I }`. -/
theorem answerSets_union_constraints {α : Type u} {P : ExtendedProgram α} {Φ : Program α}
    (hΦ : ∀ c ∈ Φ, c.isConstraint) :
    answerSets ⟨P.normal ∪ Φ, P.choice⟩ = { I ∈ answerSets P | Normal.IsModel Φ I } := by
  ext I
  simp only [mem_answerSets_iff]
  exact isStableModel_union_constraints_iff hΦ I

/-- Atom support: every atom `a` belonging to a stable model `I` of `P` is either the head of a
rule `r ∈ P.normal` whose body holds in `I`, or belongs to `c.choices` for a choice rule
`c ∈ P.choice` whose body holds in `I`. -/
theorem IsStableModel.atom_support {α : Type u} {P : ExtendedProgram α} {I : Set α}
    (hI : P.IsStableModel I) {a : α} (ha : a ∈ I) :
    (∃ r ∈ P.normal, r.head = .atom a ∧
      (∀ x ∈ r.posBody, x ∈ I) ∧ (∀ y ∈ r.negBody, y ∉ I)) ∨
    (∃ c ∈ P.choice, a ∈ c.choices ∧
      (∀ x ∈ c.posBody, x ∈ I) ∧ (∀ y ∈ c.negBody, y ∉ I)) := by
  by_contra hnone
  let J : Set α := I \ {a}
  have hJI : J ⊆ I := Set.sdiff_subset
  have hJ_model : Normal.IsModel (P.reduct I) J := by
    rw [Normal.isModel_iff]
    intro r' hr'
    rw [mem_reduct_iff] at hr'
    rcases hr' with hr' | ⟨c, hc, b, hneg, hbc, hbI, rfl⟩
    · rw [Normal.mem_reduct_iff] at hr'
      rcases hr' with ⟨r, hrP, hneg, rfl⟩
      rw [Rule.satisfies_iff]
      intro hposJ _
      have hposI : ∀ x ∈ r.posBody, x ∈ I := fun x hx ↦ hJI (hposJ x hx)
      have hrRed : (⟨r.head, r.posBody, []⟩ : Rule α) ∈ P.reduct I := by
        rw [mem_reduct_iff]
        refine Or.inl ?_
        rw [Normal.mem_reduct_iff]
        exact ⟨r, hrP, hneg, rfl⟩
      have hsat : (⟨r.head, r.posBody, []⟩ : Rule α).Satisfies I :=
        (Normal.isModel_iff (P.reduct I) I).mp hI.reduct_model _ hrRed
      rw [Rule.satisfies_iff] at hsat
      obtain ⟨b, hb, hbI⟩ := hsat hposI (by simp)
      refine ⟨b, hb, hbI, ?_⟩
      intro hba
      rw [Set.mem_singleton_iff] at hba
      subst hba
      exact hnone (Or.inl ⟨r, hrP, hb, hposI, hneg⟩)
    · rw [Rule.satisfies_atom_iff]
      intro hposJ _
      have hposI : ∀ x ∈ c.posBody, x ∈ I := fun x hx ↦ hJI (hposJ x hx)
      refine ⟨hbI, ?_⟩
      intro hba
      rw [Set.mem_singleton_iff] at hba
      subst hba
      exact hnone (Or.inr ⟨c, hc, hbc, hposI, hneg⟩)
  have hJI_eq : J = I := hI.minimal hJI hJ_model
  have haJ : a ∈ J := hJI_eq ▸ ha
  exact haJ.2 rfl

end Properties

end ExtendedProgram

end ExtendedPrograms

section Examples

/-- Choosing exactly `1` out of `2` distinct ground atoms (`1 { a₀ ; a₁ } 1`) produces exactly two
distinct stable models `{a₀}` and `{a₁}`. -/
theorem exists_choice_exact_one_answerSets_example :
    ∃ (Sig : RelSignature.{0}) (Const : Type)
      (P : ExtendedProgram (RelAtom Sig Const))
      (I J : Set (RelAtom Sig Const)),
      P.normal = ∅ ∧ (∃ c, P.choice = {c} ∧ c.lower = 1 ∧ c.upper = some 1) ∧
      I ≠ J ∧ P.answerSets = {I, J} := by
  let Sig : RelSignature.{0} := ⟨Unit, fun _ ↦ 1⟩
  let a₀ : RelAtom Sig Bool := ⟨(), fun _ ↦ false⟩
  let a₁ : RelAtom Sig Bool := ⟨(), fun _ ↦ true⟩
  have hne : a₀ ≠ a₁ := by
    intro h
    exact Bool.false_ne_true
      (congrFun (eq_of_heq (RelAtom.ext_iff.mp h).2) ⟨0, Nat.zero_lt_one⟩)
  let c : ChoiceRule (RelAtom Sig Bool) := ⟨[a₀, a₁], 1, some 1, [], []⟩
  let P : ExtendedProgram (RelAtom Sig Bool) := ⟨∅, {c}⟩
  have hSat₀ : c.Satisfies {a₀} := by
    rw [ChoiceRule.satisfies_iff]
    intro _ _
    refine ⟨{a₀}, ?_, by simp [c], ?_⟩
    · intro x
      simp only [c, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_singleton_iff]
      constructor
      · rintro rfl
        exact ⟨Or.inl rfl, rfl⟩
      · rintro ⟨_, rfl⟩
        rfl
    · intro u hu
      cases hu
      simp
  have hSat₁ : c.Satisfies {a₁} := by
    rw [ChoiceRule.satisfies_iff]
    intro _ _
    refine ⟨{a₁}, ?_, by simp [c], ?_⟩
    · intro x
      simp only [c, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_singleton_iff]
      constructor
      · rintro rfl
        exact ⟨Or.inr rfl, rfl⟩
      · rintro ⟨_, rfl⟩
        rfl
    · intro u hu
      cases hu
      simp
  have hStable₀ : P.IsStableModel {a₀} := by
    rw [ExtendedProgram.isStableModel_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro c' hc'
      rw [Set.mem_singleton_iff] at hc'
      subst hc'
      exact hSat₀
    · rw [Normal.isModel_iff]
      intro r' hr'
      rw [ExtendedProgram.mem_reduct_iff] at hr'
      rcases hr' with hr' | ⟨c', hc', x, _, hxC, hxI, rfl⟩
      · rw [Normal.mem_reduct_iff] at hr'
        rcases hr' with ⟨_, hr, _⟩
        exact False.elim hr
      · rw [Set.mem_singleton_iff] at hxI
        subst hxI
        rw [Rule.satisfies_atom_iff]
        intro _ _
        exact Set.mem_singleton _
    · intro K hKI hK
      refine Set.Subset.antisymm hKI ?_
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have hr' : (⟨.atom a₀, [], []⟩ : Rule (RelAtom Sig Bool)) ∈ P.reduct {a₀} := by
        rw [ExtendedProgram.mem_reduct_iff]
        refine Or.inr ⟨c, Set.mem_singleton c, a₀, ?_, by simp [c], Set.mem_singleton a₀, rfl⟩
        intro b hb
        cases hb
      have hsat : (⟨.atom a₀, [], []⟩ : Rule (RelAtom Sig Bool)).Satisfies K :=
        (Normal.isModel_iff (P.reduct {a₀}) K).mp hK _ hr'
      rw [Rule.satisfies_atom_iff] at hsat
      exact hsat (by simp) (by simp)
  have hStable₁ : P.IsStableModel {a₁} := by
    rw [ExtendedProgram.isStableModel_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro c' hc'
      rw [Set.mem_singleton_iff] at hc'
      subst hc'
      exact hSat₁
    · rw [Normal.isModel_iff]
      intro r' hr'
      rw [ExtendedProgram.mem_reduct_iff] at hr'
      rcases hr' with hr' | ⟨c', hc', x, _, hxC, hxI, rfl⟩
      · rw [Normal.mem_reduct_iff] at hr'
        rcases hr' with ⟨_, hr, _⟩
        exact False.elim hr
      · rw [Set.mem_singleton_iff] at hxI
        subst hxI
        rw [Rule.satisfies_atom_iff]
        intro _ _
        exact Set.mem_singleton _
    · intro K hKI hK
      refine Set.Subset.antisymm hKI ?_
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have hr' : (⟨.atom a₁, [], []⟩ : Rule (RelAtom Sig Bool)) ∈ P.reduct {a₁} := by
        rw [ExtendedProgram.mem_reduct_iff]
        refine Or.inr ⟨c, Set.mem_singleton c, a₁, ?_, by simp [c], Set.mem_singleton a₁, rfl⟩
        intro b hb
        cases hb
      have hsat : (⟨.atom a₁, [], []⟩ : Rule (RelAtom Sig Bool)).Satisfies K :=
        (Normal.isModel_iff (P.reduct {a₁}) K).mp hK _ hr'
      rw [Rule.satisfies_atom_iff] at hsat
      exact hsat (by simp) (by simp)
  refine ⟨Sig, Bool, P, {a₀}, {a₁}, rfl, ⟨c, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro heq
    have : a₀ ∈ ({a₁} : Set (RelAtom Sig Bool)) := heq ▸ Set.mem_singleton a₀
    exact hne this
  · ext K
    simp only [ExtendedProgram.mem_answerSets_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hK
      have hKc : c.Satisfies K := hK.choice_satisfies c (Set.mem_singleton c)
      rw [ChoiceRule.satisfies_iff] at hKc
      obtain ⟨s, hs, hlo, hhi⟩ := hKc (by simp [c]) (by simp [c])
      have hcard : s.card = 1 := Nat.le_antisymm (hhi 1 rfl) hlo
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      have hx_spec := (hs x).mp (Finset.mem_singleton_self x)
      have hK_eq : K = {x} := by
        ext y
        simp only [Set.mem_singleton_iff]
        constructor
        · intro hyK
          rcases hK.atom_support hyK with ⟨r, hr, _⟩ | ⟨c', hc', hyC, _⟩
          · exact False.elim hr
          · rw [Set.mem_singleton_iff] at hc'
            subst hc'
            have hys : y ∈ ({x} : Finset (RelAtom Sig Bool)) := (hs y).mpr ⟨hyC, hyK⟩
            exact Finset.mem_singleton.mp hys
        · rintro rfl
          exact hx_spec.2
      subst hK_eq
      have hx_mem : x ∈ [a₀, a₁] := hx_spec.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_mem
      rcases hx_mem with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact hStable₀
      · exact hStable₁

/-- In contrast to normal programs, extended programs with choice rules need not form an
antichain: `0 { a₀ } 1` admits both `∅` and `{a₀}` as stable models with `∅ ⊂ {a₀}`. -/
theorem exists_choice_antichain_failure_example :
    ∃ (Sig : RelSignature.{0}) (Const : Type)
      (P : ExtendedProgram (RelAtom Sig Const))
      (I J : Set (RelAtom Sig Const)),
      P.IsStableModel I ∧ P.IsStableModel J ∧ I ⊂ J := by
  let Sig : RelSignature.{0} := ⟨Unit, fun _ ↦ 1⟩
  let a₀ : RelAtom Sig Bool := ⟨(), fun _ ↦ false⟩
  let c : ChoiceRule (RelAtom Sig Bool) := ⟨[a₀], 0, some 1, [], []⟩
  let P : ExtendedProgram (RelAtom Sig Bool) := ⟨∅, {c}⟩
  have hI : P.IsStableModel ∅ := by
    rw [ExtendedProgram.isStableModel_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro c' hc'
      rw [Set.mem_singleton_iff] at hc'
      subst hc'
      rw [ChoiceRule.satisfies_iff]
      intro _ _
      refine ⟨∅, ?_, Nat.zero_le 0, ?_⟩
      · intro x
        simp
      · intro u hu
        cases hu
        exact Nat.zero_le 1
    · rw [Normal.isModel_iff]
      intro r' hr'
      rw [ExtendedProgram.mem_reduct_iff] at hr'
      rcases hr' with hr' | ⟨_, _, _, _, _, hx, _⟩
      · rw [Normal.mem_reduct_iff] at hr'
        rcases hr' with ⟨_, hr, _⟩
        exact False.elim hr
      · exact False.elim hx
    · intro K hK _
      exact Set.Subset.antisymm hK (Set.empty_subset K)
  have hJ : P.IsStableModel {a₀} := by
    rw [ExtendedProgram.isStableModel_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro c' hc'
      rw [Set.mem_singleton_iff] at hc'
      subst hc'
      rw [ChoiceRule.satisfies_iff]
      intro _ _
      refine ⟨{a₀}, ?_, Nat.zero_le 1, ?_⟩
      · intro x
        simp [c]
      · intro u hu
        cases hu
        exact le_rfl
    · rw [Normal.isModel_iff]
      intro r' hr'
      rw [ExtendedProgram.mem_reduct_iff] at hr'
      rcases hr' with hr' | ⟨c', hc', x, _, _, hx, rfl⟩
      · rw [Normal.mem_reduct_iff] at hr'
        rcases hr' with ⟨_, hr, _⟩
        exact False.elim hr
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [Rule.satisfies_atom_iff]
        intro _ _
        exact Set.mem_singleton _
    · intro K hKJ hK
      refine Set.Subset.antisymm hKJ ?_
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have hr' : (⟨.atom a₀, [], []⟩ : Rule (RelAtom Sig Bool)) ∈ P.reduct {a₀} := by
        rw [ExtendedProgram.mem_reduct_iff]
        refine Or.inr ⟨c, Set.mem_singleton c, a₀, ?_, by simp [c], Set.mem_singleton a₀, rfl⟩
        intro b hb
        cases hb
      have hsat : (⟨.atom a₀, [], []⟩ : Rule (RelAtom Sig Bool)).Satisfies K :=
        (Normal.isModel_iff (P.reduct {a₀}) K).mp hK _ hr'
      rw [Rule.satisfies_atom_iff] at hsat
      exact hsat (by simp) (by simp)
  refine ⟨Sig, Bool, P, ∅, {a₀}, hI, hJ, ?_⟩
  refine ⟨Set.empty_subset {a₀}, ?_⟩
  intro hsub
  exact hsub (Set.mem_singleton a₀)

/-- Combining a choice rule `1 { a₀ ; a₁ } 1`, a normal derivation rule `b ← a₀`, and a
ground integrity constraint `⊥ ← a₁` isolates the unique stable model `{a₀, b}`. -/
theorem exists_choice_normal_and_constraint_example :
    ∃ (Sig : RelSignature.{0}) (Const : Type)
      (P : ExtendedProgram (RelAtom Sig Const)) (Φ : Program (RelAtom Sig Const))
      (I : Set (RelAtom Sig Const)),
      (∀ r ∈ Φ, r.isConstraint) ∧
      (P.unionNormal Φ).answerSets = {I} := by
  let Sig : RelSignature.{0} := ⟨Bool, fun _ ↦ 1⟩
  let a₀ : RelAtom Sig Bool := ⟨false, fun _ ↦ false⟩
  let a₁ : RelAtom Sig Bool := ⟨false, fun _ ↦ true⟩
  let b : RelAtom Sig Bool := ⟨true, fun _ ↦ false⟩
  have ha₀₁ : a₀ ≠ a₁ := by
    intro h
    exact Bool.false_ne_true
      (congrFun (eq_of_heq (RelAtom.ext_iff.mp h).2) ⟨0, Nat.zero_lt_one⟩)
  have ha₀b : a₀ ≠ b := by
    intro h
    cases (RelAtom.ext_iff.mp h).1
  have ha₁b : a₁ ≠ b := by
    intro h
    cases (RelAtom.ext_iff.mp h).1
  let c : ChoiceRule (RelAtom Sig Bool) := ⟨[a₀, a₁], 1, some 1, [], []⟩
  let r_norm : Rule (RelAtom Sig Bool) := ⟨.atom b, [a₀], []⟩
  let r_con : Rule (RelAtom Sig Bool) := Rule.constraint [a₁] []
  let P : ExtendedProgram (RelAtom Sig Bool) := ⟨{r_norm}, {c}⟩
  let Φ : Program (RelAtom Sig Bool) := {r_con}
  have hΦ : ∀ r ∈ Φ, r.isConstraint := by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    exact Rule.isConstraint_constraint [a₁] []
  let I : Set (RelAtom Sig Bool) := {a₀, b}
  have hI_mem : (∀ x, x ∈ ({a₀} : Finset (RelAtom Sig Bool)) ↔ x ∈ c.choices ∧ x ∈ I) := by
    intro x
    simp only [c, I, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    · rintro ⟨hxC, hxI⟩
      rcases hxC with rfl | rfl
      · rfl
      · rcases hxI with h | h
        · exact absurd h ha₀₁.symm
        · exact absurd h ha₁b
  have hP_I : P.IsStableModel I := by
    rw [ExtendedProgram.isStableModel_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro c' hc'
      rw [Set.mem_singleton_iff] at hc'
      subst hc'
      rw [ChoiceRule.satisfies_iff_card_of_mem_iff c I hI_mem]
      intro _ _
      refine ⟨by simp [c], fun u hu ↦ by cases hu; simp⟩
    · rw [Normal.isModel_iff]
      intro r' hr'
      rw [ExtendedProgram.mem_reduct_iff] at hr'
      rcases hr' with hr' | ⟨c', hc', x, _, hxC, hxI, rfl⟩
      · rw [Normal.mem_reduct_iff] at hr'
        rcases hr' with ⟨r, hr, _, rfl⟩
        rw [Set.mem_singleton_iff] at hr
        subst hr
        rw [Rule.satisfies_atom_iff]
        intro _ _
        exact Or.inr rfl
      · rw [Set.mem_singleton_iff] at hc'
        subst hc'
        have hx_sing : x ∈ ({a₀} : Finset (RelAtom Sig Bool)) := (hI_mem x).mpr ⟨hxC, hxI⟩
        rw [Finset.mem_singleton] at hx_sing
        subst hx_sing
        rw [Rule.satisfies_atom_iff]
        intro _ _
        exact Or.inl rfl
    · intro K hKI hK
      refine Set.Subset.antisymm hKI ?_
      have ha₀K : a₀ ∈ K := by
        have hr' : (⟨.atom a₀, [], []⟩ : Rule (RelAtom Sig Bool)) ∈ P.reduct I := by
          rw [ExtendedProgram.mem_reduct_iff]
          refine Or.inr ⟨c, Set.mem_singleton c, a₀, ?_, by simp [c], Or.inl rfl, rfl⟩
          intro y hy
          cases hy
        have hsat := (Normal.isModel_iff (P.reduct I) K).mp hK _ hr'
        rw [Rule.satisfies_atom_iff] at hsat
        exact hsat (by simp) (by simp)
      have hbK : b ∈ K := by
        have hr' : (⟨.atom b, [a₀], []⟩ : Rule (RelAtom Sig Bool)) ∈ P.reduct I := by
          rw [ExtendedProgram.mem_reduct_iff]
          refine Or.inl ?_
          rw [Normal.mem_reduct_iff]
          exact ⟨r_norm, Set.mem_singleton r_norm, fun y hy ↦ by simp [r_norm] at hy, rfl⟩
        have hsat := (Normal.isModel_iff (P.reduct I) K).mp hK _ hr'
        rw [Rule.satisfies_atom_iff] at hsat
        exact hsat (by simp [ha₀K]) (by simp)
      intro x hx
      rcases hx with rfl | rfl
      · exact ha₀K
      · exact hbK
  have hΦ_I : Normal.IsModel Φ I := by
    rw [Normal.isModel_iff]
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    rw [Rule.satisfies_of_isConstraint (Rule.isConstraint_constraint [a₁] [])]
    rintro ⟨hpos, _⟩
    have ha₁I : a₁ ∈ I := hpos a₁ (by simp)
    rcases ha₁I with h | h
    · exact ha₀₁ h.symm
    · exact ha₁b h
  refine ⟨Sig, Bool, P, Φ, I, hΦ, ?_⟩
  ext K
  rw [ExtendedProgram.mem_answerSets_iff,
    ExtendedProgram.isStableModel_unionNormal_constraints_iff hΦ K, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hPK, hΦK⟩
    have ha₁nK : a₁ ∉ K := by
      intro ha₁K
      have hsat := (Normal.isModel_iff Φ K).mp hΦK r_con (Set.mem_singleton r_con)
      rw [Rule.satisfies_of_isConstraint (Rule.isConstraint_constraint [a₁] [])] at hsat
      exact hsat ⟨fun x hx ↦ by
        rw [Rule.constraint_posBody, List.mem_singleton] at hx
        subst hx
        exact ha₁K, fun y hy ↦ by cases hy⟩
    have hKc : c.Satisfies K := hPK.choice_satisfies c (Set.mem_singleton c)
    rw [ChoiceRule.satisfies_iff] at hKc
    obtain ⟨s, hs, hlo, hhi⟩ := hKc (by simp [c]) (by simp [c])
    have hcard : s.card = 1 := Nat.le_antisymm (hhi 1 rfl) hlo
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    have hx_spec := (hs x).mp (Finset.mem_singleton_self x)
    have hx_eq : x = a₀ := by
      have hx_mem : x ∈ [a₀, a₁] := hx_spec.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_mem
      rcases hx_mem with rfl | rfl
      · rfl
      · exact absurd hx_spec.2 ha₁nK
    subst hx_eq
    have ha₀K : a₀ ∈ K := hx_spec.2
    have hbK : b ∈ K := by
      have hsat := (Normal.isModel_iff P.normal K).mp hPK.normal_model r_norm
        (Set.mem_singleton r_norm)
      rw [Rule.satisfies_atom_iff] at hsat
      exact hsat (by simp [ha₀K]) (by simp)
    ext y
    simp only [I, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hyK
      rcases hPK.atom_support hyK with ⟨r, hr, hhead, _⟩ | ⟨c', hc', hyC, _⟩
      · rw [Set.mem_singleton_iff] at hr
        subst hr
        simp only [r_norm, Head.atom.injEq] at hhead
        exact Or.inr hhead.symm
      · rw [Set.mem_singleton_iff] at hc'
        subst hc'
        have hys : y ∈ ({a₀} : Finset (RelAtom Sig Bool)) := (hs y).mpr ⟨hyC, hyK⟩
        exact Or.inl (Finset.mem_singleton.mp hys)
    · rintro (rfl | rfl)
      · exact ha₀K
      · exact hbK
  · rintro rfl
    exact ⟨hP_I, hΦ_I⟩

/-- Choice-rule cardinality counts distinct chosen head atoms rather than list multiplicity:
for `[a₀, a₀, a₁]` with `a₀ ≠ a₁` and exact bound `2`, `{a₀}` fails satisfaction while `{a₀, a₁}`
succeeds, verified via `ChoiceRule.satisfies_of_decidable`. -/
theorem exists_choice_decidable_dedup_example :
    ∃ (Sig : RelSignature.{0}) (Const : Type)
      (c : ChoiceRule (RelAtom Sig Const))
      (I J : Set (RelAtom Sig Const)),
      ¬ c.Satisfies I ∧ c.Satisfies J := by
  let Sig : RelSignature.{0} := ⟨Unit, fun _ ↦ 1⟩
  let a₀ : RelAtom Sig Bool := ⟨(), fun _ ↦ false⟩
  let a₁ : RelAtom Sig Bool := ⟨(), fun _ ↦ true⟩
  have hne : a₀ ≠ a₁ := by
    intro h
    exact Bool.false_ne_true
      (congrFun (eq_of_heq (RelAtom.ext_iff.mp h).2) ⟨0, Nat.zero_lt_one⟩)
  let c : ChoiceRule (RelAtom Sig Bool) := ⟨[a₀, a₀, a₁], 2, some 2, [], []⟩
  have hI_filter : c.choices.toFinset.filter (· ∈ ({a₀} : Set (RelAtom Sig Bool))) = {a₀} := by
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton, c, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Or.inl h, h⟩⟩
  have hJ_filter :
      c.choices.toFinset.filter (· ∈ ({a₀, a₁} : Set (RelAtom Sig Bool))) = {a₀, a₁} := by
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, c,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hset⟩
      exact hset
    · intro hset
      refine ⟨?_, hset⟩
      rcases hset with rfl | rfl
      · simp
      · simp
  have hnSatI : ¬ c.Satisfies {a₀} := by
    rw [ChoiceRule.satisfies_of_decidable c ({a₀} : Set (RelAtom Sig Bool)), hI_filter]
    intro h
    have hlo : 2 ≤ ({a₀} : Finset (RelAtom Sig Bool)).card := (h (by simp [c]) (by simp [c])).1
    simp at hlo
  have hSatJ : c.Satisfies {a₀, a₁} := by
    rw [ChoiceRule.satisfies_of_decidable c ({a₀, a₁} : Set (RelAtom Sig Bool)), hJ_filter]
    intro _ _
    have hcard : ({a₀, a₁} : Finset (RelAtom Sig Bool)).card = 2 :=
      Finset.card_pair hne
    refine ⟨?_, ?_⟩
    · simp [c, hcard]
    · intro u hu
      cases hu
      exact le_of_eq hcard
  exact ⟨Sig, Bool, c, {a₀}, {a₀, a₁}, hnSatI, hSatJ⟩

end Examples

end AnswerSet
