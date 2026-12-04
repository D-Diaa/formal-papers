module

public import PaperLib.Logic.AnswerSet.Relational
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.FixedPoints

/-!
# Normal Answer Set Programming and Stable Model Semantics

This module formalizes normal Answer Set Programming (ASP) over ground atoms and relational
programs: rule heads (`⊥` or atom), normal rules `(head, posBody, negBody)`, ground instantiation,
classical satisfaction, the Gelfond--Lifschitz reduct, stable models (answer sets), the monotone
immediate consequence operator `T_P`, and the fundamental structural properties of stable models.

## Main declarations

- `AnswerSet.Normal.Head`, `AnswerSet.Normal.Rule`, `AnswerSet.Normal.Program`,
  `AnswerSet.Normal.GroundProgram`, `AnswerSet.Normal.groundInstantiation`,
  `AnswerSet.Normal.groundInstantiationOver`: rule heads, normal rules, programs, and ground
  instantiation.
- `AnswerSet.Normal.Rule.Satisfies`, `AnswerSet.Normal.IsModel`, `AnswerSet.Normal.reduct`,
  `AnswerSet.Normal.IsStableModel`, `AnswerSet.Normal.answerSets`: satisfaction, modelhood,
  Gelfond--Lifschitz reduct `P^I`, and stable model semantics.
- `AnswerSet.Normal.immediateConsequence`, `AnswerSet.Normal.leastModel`: monotone immediate
  consequence operator `T_P` and its Knaster--Tarski least fixed point.
- `AnswerSet.Normal.IsStableModel.isModel`, `AnswerSet.Normal.IsStableModel.antichain`,
  `AnswerSet.Normal.isStableModel_iff_minimal_of_positive`,
  `AnswerSet.Normal.isStableModel_eq_lfp_of_positive_noConstraints`,
  `AnswerSet.Normal.isStableModel_union_constraints_iff`,
  `AnswerSet.Normal.IsStableModel.head_support`: core structural theorems for normal ASP.
-/

@[expose] public section

namespace AnswerSet.Normal

open PaperLib.RelModelTheory (RelSignature RelAtom)
open PaperLib.AnswerSet (Term Atom)

universe u v w

section RulesAndPrograms

/-- The head of a normal ASP rule over atom type `α`: either falsum (`⊥`, for an integrity
constraint) or an atomic head `a₀`. -/
inductive Head (α : Type u) : Type u
  /-- Falsum head `⊥` (integrity constraint). -/
  | bot : Head α
  /-- Atomic head `a₀`. -/
  | atom (a : α) : Head α
  deriving DecidableEq

namespace Head

/-- Maps a function `f : α → β` over a rule head, preserving `⊥`. -/
def map {α : Type u} {β : Type v} (f : α → β) : Head α → Head β
  | .bot => .bot
  | .atom a => .atom (f a)

/-- Mapping over `⊥` yields `⊥`. -/
@[simp, grind =]
lemma map_bot {α : Type u} {β : Type v} (f : α → β) :
    (Head.bot : Head α).map f = .bot := rfl

/-- Mapping over `Head.atom a` yields `Head.atom (f a)`. -/
@[simp, grind =]
lemma map_atom {α : Type u} {β : Type v} (f : α → β) (a : α) :
    (Head.atom a).map f = .atom (f a) := rfl

/-- Mapping with `id` preserves a rule head. -/
@[simp]
lemma map_id {α : Type u} (h : Head α) : h.map id = h := by
  cases h with
  | bot => rfl
  | atom _ => rfl

/-- Composition law for `Head.map`. -/
lemma map_comp {α β γ : Type*} (g : β → γ) (f : α → β) (h : Head α) :
    (h.map f).map g = h.map (g ∘ f) := by
  cases h with
  | bot => rfl
  | atom _ => rfl

/-- Applies a ground substitution `θ : Var → Const` to a non-ground rule head. -/
def subst {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) : Head (Atom Sig Var Const) → Head (RelAtom Sig Const) :=
  Head.map (Atom.subst θ)

/-- Definitional unfolding of `Head.subst`. -/
lemma subst_def {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (h : Head (Atom Sig Var Const)) :
    h.subst θ = h.map (Atom.subst θ) := rfl

/-- Ground substitution preserves the falsum head `⊥`. -/
@[simp, grind =]
lemma subst_bot {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) :
    (Head.bot : Head (Atom Sig Var Const)).subst θ = .bot := rfl

/-- Ground substitution applies `Atom.subst θ` to an atomic head. -/
@[simp, grind =]
lemma subst_atom {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (a : Atom Sig Var Const) :
    (Head.atom a).subst θ = .atom (a.subst θ) := rfl

/-- Number of head literals (`0` for `⊥`, `1` for an atomic head). -/
def litCount {α : Type u} : Head α → ℕ
  | .bot => 0
  | .atom _ => 1

/-- Falsum has zero head literals. -/
@[simp, grind =]
lemma litCount_bot {α : Type u} : (Head.bot : Head α).litCount = 0 := rfl

/-- An atomic head contributes one literal. -/
@[simp, grind =]
lemma litCount_atom {α : Type u} (a : α) : (Head.atom a).litCount = 1 := rfl

/-- Mapping preserves head literal count. -/
@[simp, grind =]
lemma litCount_map {α : Type u} {β : Type v} (f : α → β) (h : Head α) :
    (h.map f).litCount = h.litCount := by
  cases h with
  | bot => rfl
  | atom _ => rfl

/-- Ground substitution preserves head literal count. -/
@[simp, grind =]
lemma litCount_subst {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (h : Head (Atom Sig Var Const)) :
    (h.subst θ).litCount = h.litCount := by
  cases h with
  | bot => rfl
  | atom _ => rfl

/-- Set of constant symbols occurring in a non-ground rule head. -/
def consts {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w} :
    Head (Atom Sig Var Const) → Set Const
  | .bot => ∅
  | .atom a => a.consts

/-- Falsum head contains no constant symbols. -/
@[simp, grind =]
lemma consts_bot {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w} :
    (Head.bot : Head (Atom Sig Var Const)).consts = ∅ := rfl

/-- Constant symbols of an atomic head `Head.atom a` are `a.consts`. -/
@[simp, grind =]
lemma consts_atom {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (a : Atom Sig Var Const) :
    (Head.atom a).consts = a.consts := rfl

end Head

/-- A normal ASP rule `(head, posBody, negBody)` representing
`head ← posBody, not negBody` over atom type `α`. -/
@[ext]
structure Rule (α : Type u) : Type u where
  /-- Rule head (`⊥` for a constraint, `atom a₀` for a definite or normal rule). -/
  head : Head α
  /-- Finite list of positive body atoms `B⁺(r)`. -/
  posBody : List α
  /-- Finite list of negative body atoms `B⁻(r)`. -/
  negBody : List α
  deriving DecidableEq

namespace Rule

/-- Predicate characterizing facts: rules with empty positive and negative bodies. -/
def isFact {α : Type u} (r : Rule α) : Prop :=
  r.posBody = [] ∧ r.negBody = []

/-- Definitional unfolding of `Rule.isFact`. -/
lemma isFact_def {α : Type u} (r : Rule α) :
    r.isFact = (r.posBody = [] ∧ r.negBody = []) := rfl

/-- Characterization of `Rule.isFact`. -/
@[simp, grind =]
lemma isFact_iff {α : Type u} (r : Rule α) :
    r.isFact ↔ r.posBody = [] ∧ r.negBody = [] := Iff.rfl

/-- Predicate characterizing integrity constraints: rules whose head is `⊥`. -/
def isConstraint {α : Type u} (r : Rule α) : Prop :=
  r.head = .bot

/-- Definitional unfolding of `Rule.isConstraint`. -/
lemma isConstraint_def {α : Type u} (r : Rule α) :
    r.isConstraint = (r.head = .bot) := rfl

/-- Characterization of `Rule.isConstraint`. -/
@[simp, grind =]
lemma isConstraint_iff {α : Type u} (r : Rule α) :
    r.isConstraint ↔ r.head = .bot := Iff.rfl

/-- Predicate characterizing positive rules: rules with empty negative body `B⁻(r) = []`. -/
def isPositive {α : Type u} (r : Rule α) : Prop :=
  r.negBody = []

/-- Definitional unfolding of `Rule.isPositive`. -/
lemma isPositive_def {α : Type u} (r : Rule α) :
    r.isPositive = (r.negBody = []) := rfl

/-- Characterization of `Rule.isPositive`. -/
@[simp, grind =]
lemma isPositive_iff {α : Type u} (r : Rule α) :
    r.isPositive ↔ r.negBody = [] := Iff.rfl

/-- Constructs an atomic fact `a ← .` with empty positive and negative bodies. -/
def fact {α : Type u} (a : α) : Rule α :=
  ⟨.atom a, [], []⟩

/-- The head of `Rule.fact a` is `.atom a`. -/
@[simp, grind =]
lemma fact_head {α : Type u} (a : α) : (fact a).head = .atom a := rfl

/-- The positive body of `Rule.fact a` is empty. -/
@[simp, grind =]
lemma fact_posBody {α : Type u} (a : α) : (fact a).posBody = [] := rfl

/-- The negative body of `Rule.fact a` is empty. -/
@[simp, grind =]
lemma fact_negBody {α : Type u} (a : α) : (fact a).negBody = [] := rfl

/-- Every `Rule.fact a` is a fact. -/
lemma isFact_fact {α : Type u} (a : α) : (fact a).isFact := ⟨rfl, rfl⟩

/-- No `Rule.fact a` is a constraint. -/
lemma not_isConstraint_fact {α : Type u} (a : α) : ¬ (fact a).isConstraint := by
  simp [isConstraint]

/-- Constructs a constraint `⊥ ← pos, not neg`. -/
def constraint {α : Type u} (pos neg : List α) : Rule α :=
  ⟨.bot, pos, neg⟩

/-- The head of `Rule.constraint pos neg` is `.bot`. -/
@[simp, grind =]
lemma constraint_head {α : Type u} (pos neg : List α) :
    (constraint pos neg).head = .bot := rfl

/-- The positive body of `Rule.constraint pos neg` is `pos`. -/
@[simp, grind =]
lemma constraint_posBody {α : Type u} (pos neg : List α) :
    (constraint pos neg).posBody = pos := rfl

/-- The negative body of `Rule.constraint pos neg` is `neg`. -/
@[simp, grind =]
lemma constraint_negBody {α : Type u} (pos neg : List α) :
    (constraint pos neg).negBody = neg := rfl

/-- Every `Rule.constraint pos neg` is a constraint. -/
lemma isConstraint_constraint {α : Type u} (pos neg : List α) :
    (constraint pos neg).isConstraint := rfl

/-- Maps a function `f : α → β` componentwise across a rule. -/
def map {α : Type u} {β : Type v} (f : α → β) (r : Rule α) : Rule β where
  head := r.head.map f
  posBody := r.posBody.map f
  negBody := r.negBody.map f

/-- Head of `r.map f`. -/
@[simp, grind =]
lemma map_head {α : Type u} {β : Type v} (f : α → β) (r : Rule α) :
    (r.map f).head = r.head.map f := rfl

/-- Positive body of `r.map f`. -/
@[simp, grind =]
lemma map_posBody {α : Type u} {β : Type v} (f : α → β) (r : Rule α) :
    (r.map f).posBody = r.posBody.map f := rfl

/-- Negative body of `r.map f`. -/
@[simp, grind =]
lemma map_negBody {α : Type u} {β : Type v} (f : α → β) (r : Rule α) :
    (r.map f).negBody = r.negBody.map f := rfl

/-- Mapping with `id` preserves a rule. -/
@[simp]
lemma map_id {α : Type u} (r : Rule α) : r.map id = r := by
  ext
  · simp
  · simp
  · simp

/-- Composition law for `Rule.map`. -/
lemma map_comp {α β γ : Type*} (g : β → γ) (f : α → β) (r : Rule α) :
    (r.map f).map g = r.map (g ∘ f) := by
  ext
  · simp [Head.map_comp]
  · simp
  · simp

/-- Applies a ground substitution `θ : Var → Const` componentwise to a non-ground rule. -/
def subst {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (r : Rule (Atom Sig Var Const)) : Rule (RelAtom Sig Const) :=
  r.map (Atom.subst θ)

/-- Definitional unfolding of `Rule.subst`. -/
lemma subst_def {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (r : Rule (Atom Sig Var Const)) :
    r.subst θ = r.map (Atom.subst θ) := rfl

/-- Head of `r.subst θ`. -/
@[simp, grind =]
lemma subst_head {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (r : Rule (Atom Sig Var Const)) :
    (r.subst θ).head = r.head.subst θ := rfl

/-- Positive body of `r.subst θ`. -/
@[simp, grind =]
lemma subst_posBody {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (r : Rule (Atom Sig Var Const)) :
    (r.subst θ).posBody = r.posBody.map (Atom.subst θ) := rfl

/-- Negative body of `r.subst θ`. -/
@[simp, grind =]
lemma subst_negBody {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (r : Rule (Atom Sig Var Const)) :
    (r.subst θ).negBody = r.negBody.map (Atom.subst θ) := rfl

/-- Total number of literals in a rule: `head.litCount + posBody.length + negBody.length`. -/
def litCount {α : Type u} (r : Rule α) : ℕ :=
  r.head.litCount + r.posBody.length + r.negBody.length

/-- Definitional unfolding of `Rule.litCount`. -/
lemma litCount_def {α : Type u} (r : Rule α) :
    r.litCount = r.head.litCount + r.posBody.length + r.negBody.length := rfl

/-- Mapping preserves rule literal count. -/
@[simp, grind =]
lemma litCount_map {α : Type u} {β : Type v} (f : α → β) (r : Rule α) :
    (r.map f).litCount = r.litCount := by
  simp [litCount_def]

/-- Ground substitution preserves rule literal count. -/
@[simp, grind =]
lemma litCount_subst {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (r : Rule (Atom Sig Var Const)) :
    (r.subst θ).litCount = r.litCount := by
  simp [subst_def]

/-- `Rule.map` preserves `isFact`. -/
lemma isFact_map {α : Type u} {β : Type v} (f : α → β) (r : Rule α) :
    (r.map f).isFact ↔ r.isFact := by
  simp [isFact_iff]

/-- `Rule.map` preserves `isConstraint`. -/
lemma isConstraint_map {α : Type u} {β : Type v} (f : α → β) (r : Rule α) :
    (r.map f).isConstraint ↔ r.isConstraint := by
  cases h : r.head with
  | bot => simp [isConstraint_iff, h]
  | atom _ => simp [isConstraint_iff, h]

/-- `Rule.map` preserves `isPositive`. -/
lemma isPositive_map {α : Type u} {β : Type v} (f : α → β) (r : Rule α) :
    (r.map f).isPositive ↔ r.isPositive := by
  simp [isPositive_iff]

/-- Ground substitution preserves `isConstraint`. -/
lemma isConstraint_subst {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (r : Rule (Atom Sig Var Const)) :
    (r.subst θ).isConstraint ↔ r.isConstraint :=
  isConstraint_map (Atom.subst θ) r

/-- Ground substitution preserves `isPositive`. -/
lemma isPositive_subst {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (r : Rule (Atom Sig Var Const)) :
    (r.subst θ).isPositive ↔ r.isPositive :=
  isPositive_map (Atom.subst θ) r

/-- Set of constant symbols occurring in a non-ground rule. -/
def consts {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (r : Rule (Atom Sig Var Const)) : Set Const :=
  r.head.consts ∪ { c | ∃ a ∈ r.posBody, c ∈ a.consts } ∪ { c | ∃ a ∈ r.negBody, c ∈ a.consts }

/-- Definitional unfolding of `Rule.consts`. -/
lemma consts_def {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (r : Rule (Atom Sig Var Const)) :
    r.consts = r.head.consts ∪ { c | ∃ a ∈ r.posBody, c ∈ a.consts } ∪
      { c | ∃ a ∈ r.negBody, c ∈ a.consts } := rfl

/-- Membership characterization for `Rule.consts`. -/
@[simp, grind =]
lemma mem_consts_iff {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (r : Rule (Atom Sig Var Const)) (c : Const) :
    c ∈ r.consts ↔ c ∈ r.head.consts ∨ (∃ a ∈ r.posBody, c ∈ a.consts) ∨
      (∃ a ∈ r.negBody, c ∈ a.consts) := by
  simp only [consts_def, Set.mem_union, Set.mem_ofPred_eq, or_assoc]

end Rule

/-- A normal ASP program over atom type `α` is a set of rules `Set (Rule α)`. -/
abbrev Program (α : Type u) : Type u := Set (Rule α)

/-- A ground normal ASP program over signature `Sig` and constant domain `Const`. -/
abbrev GroundProgram (Sig : RelSignature.{u}) (Const : Type w) : Type (max u w) :=
  Program (RelAtom Sig Const)

/-- Set of constant symbols occurring in a non-ground program `P`. -/
def Program.consts {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (P : Program (Atom Sig Var Const)) : Set Const :=
  { c | ∃ r ∈ P, c ∈ r.consts }

/-- Definitional unfolding of `Program.consts`. -/
lemma Program.consts_def {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (P : Program (Atom Sig Var Const)) :
    P.consts = { c | ∃ r ∈ P, c ∈ r.consts } := rfl

/-- Membership characterization for `Program.consts`. -/
@[simp, grind =]
lemma Program.mem_consts_iff {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (P : Program (Atom Sig Var Const)) (c : Const) :
    c ∈ P.consts ↔ ∃ r ∈ P, c ∈ r.consts := Iff.rfl

/-- Ground instantiation `P_grd` of a non-ground program `P` under all substitutions
`θ : Var → Const`. -/
def groundInstantiation {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (P : Program (Atom Sig Var Const)) : GroundProgram Sig Const :=
  { r' | ∃ r ∈ P, ∃ θ : Var → Const, r' = r.subst θ }

/-- Definitional unfolding of `groundInstantiation`. -/
lemma groundInstantiation_def {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (P : Program (Atom Sig Var Const)) :
    groundInstantiation P = { r' | ∃ r ∈ P, ∃ θ : Var → Const, r' = r.subst θ } := rfl

/-- Membership characterization for `groundInstantiation`. -/
@[simp, grind =]
lemma mem_groundInstantiation_iff {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (P : Program (Atom Sig Var Const)) (r' : Rule (RelAtom Sig Const)) :
    r' ∈ groundInstantiation P ↔ ∃ r ∈ P, ∃ θ : Var → Const, r' = r.subst θ := Iff.rfl

/-- Ground instantiation of the empty program is empty. -/
@[simp]
lemma groundInstantiation_empty {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w} :
    groundInstantiation (∅ : Program (Atom Sig Var Const)) = ∅ := by
  ext r'
  simp

/-- Ground instantiation distributes over program union. -/
lemma groundInstantiation_union {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (P Q : Program (Atom Sig Var Const)) :
    groundInstantiation (P ∪ Q) = groundInstantiation P ∪ groundInstantiation Q := by
  ext r'
  simp only [mem_groundInstantiation_iff, Set.mem_union]
  constructor
  · rintro ⟨r, hr | hr, θ, rfl⟩
    · exact Or.inl ⟨r, hr, θ, rfl⟩
    · exact Or.inr ⟨r, hr, θ, rfl⟩
  · rintro (⟨r, hr, θ, rfl⟩ | ⟨r, hr, θ, rfl⟩)
    · exact ⟨r, Or.inl hr, θ, rfl⟩
    · exact ⟨r, Or.inr hr, θ, rfl⟩

/-- Ground instantiation is monotone in the non-ground program. -/
lemma groundInstantiation_mono {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    {P Q : Program (Atom Sig Var Const)} (hPQ : P ⊆ Q) :
    groundInstantiation P ⊆ groundInstantiation Q := by
  rintro r' ⟨r, hr, θ, rfl⟩
  exact ⟨r, hPQ hr, θ, rfl⟩

/-- Ground instantiation of a non-ground program `P` restricted to substitutions `θ : Var → Const`
taking values in a constant subset `C : Set Const`. -/
def groundInstantiationOver {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (P : Program (Atom Sig Var Const)) (C : Set Const) : GroundProgram Sig Const :=
  { r' | ∃ r ∈ P, ∃ θ : Var → Const, (∀ v, θ v ∈ C) ∧ r' = r.subst θ }

/-- Definitional unfolding of `groundInstantiationOver`. -/
lemma groundInstantiationOver_def {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (P : Program (Atom Sig Var Const)) (C : Set Const) :
    groundInstantiationOver P C =
      { r' | ∃ r ∈ P, ∃ θ : Var → Const, (∀ v, θ v ∈ C) ∧ r' = r.subst θ } := rfl

/-- Membership characterization for `groundInstantiationOver`. -/
@[simp, grind =]
lemma mem_groundInstantiationOver_iff {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (P : Program (Atom Sig Var Const)) (C : Set Const) (r' : Rule (RelAtom Sig Const)) :
    r' ∈ groundInstantiationOver P C ↔
      ∃ r ∈ P, ∃ θ : Var → Const, (∀ v, θ v ∈ C) ∧ r' = r.subst θ := Iff.rfl

/-- Ground instantiation over `Set.univ` coincides with full `groundInstantiation`. -/
@[simp]
lemma groundInstantiationOver_univ {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (P : Program (Atom Sig Var Const)) :
    groundInstantiationOver P Set.univ = groundInstantiation P := by
  ext r'
  simp

/-- Ground instantiation of the empty program over `C` is empty. -/
@[simp]
lemma groundInstantiationOver_empty {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (C : Set Const) :
    groundInstantiationOver (∅ : Program (Atom Sig Var Const)) C = ∅ := by
  ext r'
  simp

/-- Ground instantiation over `C` distributes over program union. -/
lemma groundInstantiationOver_union {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (P Q : Program (Atom Sig Var Const)) (C : Set Const) :
    groundInstantiationOver (P ∪ Q) C =
      groundInstantiationOver P C ∪ groundInstantiationOver Q C := by
  ext r'
  simp only [mem_groundInstantiationOver_iff, Set.mem_union]
  constructor
  · rintro ⟨r, hr | hr, θ, hC, rfl⟩
    · exact Or.inl ⟨r, hr, θ, hC, rfl⟩
    · exact Or.inr ⟨r, hr, θ, hC, rfl⟩
  · rintro (⟨r, hr, θ, hC, rfl⟩ | ⟨r, hr, θ, hC, rfl⟩)
    · exact ⟨r, Or.inl hr, θ, hC, rfl⟩
    · exact ⟨r, Or.inr hr, θ, hC, rfl⟩

/-- Ground instantiation over `C` is monotone in both the program and the constant subset `C`. -/
lemma groundInstantiationOver_mono {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    {P Q : Program (Atom Sig Var Const)} {C D : Set Const} (hPQ : P ⊆ Q) (hCD : C ⊆ D) :
    groundInstantiationOver P C ⊆ groundInstantiationOver Q D := by
  rintro r' ⟨r, hr, θ, hθ, rfl⟩
  exact ⟨r, hPQ hr, θ, fun v ↦ hCD (hθ v), rfl⟩

/-- Restricted ground instantiation is contained in unrestricted ground instantiation. -/
lemma groundInstantiationOver_subset_groundInstantiation
    {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (P : Program (Atom Sig Var Const)) (C : Set Const) :
    groundInstantiationOver P C ⊆ groundInstantiation P := by
  rw [← groundInstantiationOver_univ P]
  exact groundInstantiationOver_mono Set.Subset.rfl (Set.subset_univ C)

end RulesAndPrograms

section Semantics

/-- Satisfaction of a ground rule `r` by an interpretation `I : Set α`: whenever every positive
body atom is in `I` and no negative body atom is in `I`, the head is an atom `a ∈ I`. -/
def Rule.Satisfies {α : Type u} (r : Rule α) (I : Set α) : Prop :=
  (∀ a ∈ r.posBody, a ∈ I) → (∀ b ∈ r.negBody, b ∉ I) → ∃ a, r.head = .atom a ∧ a ∈ I

/-- Definitional unfolding of `Rule.Satisfies`. -/
lemma Rule.satisfies_def {α : Type u} (r : Rule α) (I : Set α) :
    r.Satisfies I =
      ((∀ a ∈ r.posBody, a ∈ I) → (∀ b ∈ r.negBody, b ∉ I) → ∃ a, r.head = .atom a ∧ a ∈ I) :=
  rfl

/-- Characterization of `Rule.Satisfies`. -/
@[simp, grind =]
lemma Rule.satisfies_iff {α : Type u} (r : Rule α) (I : Set α) :
    r.Satisfies I ↔
      ((∀ a ∈ r.posBody, a ∈ I) → (∀ b ∈ r.negBody, b ∉ I) → ∃ a, r.head = .atom a ∧ a ∈ I) :=
  Iff.rfl

/-- Satisfaction of an atomic-headed rule `a₀ ← pos, not neg`. -/
lemma Rule.satisfies_atom_iff {α : Type u} (a₀ : α) (pos neg : List α) (I : Set α) :
    (⟨.atom a₀, pos, neg⟩ : Rule α).Satisfies I ↔
      ((∀ a ∈ pos, a ∈ I) → (∀ b ∈ neg, b ∉ I) → a₀ ∈ I) := by
  simp [Rule.satisfies_iff]

/-- Satisfaction of a constraint rule `⊥ ← pos, not neg`: its body does not hold in `I`. -/
lemma Rule.satisfies_bot_iff {α : Type u} (pos neg : List α) (I : Set α) :
    (⟨.bot, pos, neg⟩ : Rule α).Satisfies I ↔
      ¬ ((∀ a ∈ pos, a ∈ I) ∧ (∀ b ∈ neg, b ∉ I)) := by
  simp [Rule.satisfies_iff, not_and]

/-- Satisfaction of a fact `a ← .` reduces to `a ∈ I`. -/
lemma Rule.satisfies_fact_iff {α : Type u} (a : α) (I : Set α) :
    (Rule.fact a).Satisfies I ↔ a ∈ I := by
  simp [Rule.fact]

/-- Satisfaction of any constraint `r` (`r.isConstraint`) holds iff its body fails in `I`. -/
lemma Rule.satisfies_of_isConstraint {α : Type u} {r : Rule α} (hc : r.isConstraint)
    (I : Set α) :
    r.Satisfies I ↔ ¬ ((∀ a ∈ r.posBody, a ∈ I) ∧ (∀ b ∈ r.negBody, b ∉ I)) := by
  rcases r with ⟨h, pos, neg⟩
  rw [Rule.isConstraint_iff] at hc
  dsimp at hc
  subst hc
  exact Rule.satisfies_bot_iff pos neg I

/-- Satisfaction of any rule with atomic head `r.head = .atom a₀`. -/
lemma Rule.satisfies_of_head_atom {α : Type u} {r : Rule α} {a₀ : α} (ha : r.head = .atom a₀)
    (I : Set α) :
    r.Satisfies I ↔ ((∀ a ∈ r.posBody, a ∈ I) → (∀ b ∈ r.negBody, b ∉ I) → a₀ ∈ I) := by
  rcases r with ⟨h, pos, neg⟩
  dsimp at ha
  subst ha
  exact Rule.satisfies_atom_iff a₀ pos neg I

/-- Satisfaction of a positive constraint is downward closed under subset inclusion. -/
lemma Rule.Satisfies.of_subset_of_isConstraint_of_negBody_nil {α : Type u} {r : Rule α}
    {I J : Set α} (hc : r.isConstraint) (hneg : r.negBody = []) (hJI : J ⊆ I)
    (hI : r.Satisfies I) :
    r.Satisfies J := by
  rw [Rule.satisfies_of_isConstraint hc] at hI ⊢
  rintro ⟨hposJ, _⟩
  exact hI ⟨fun a ha ↦ hJI (hposJ a ha), fun b hb ↦ by simp [hneg] at hb⟩

/-- Classical modelhood: `I` models ground program `P` if `I` satisfies every rule in `P`. -/
def IsModel {α : Type u} (P : Program α) (I : Set α) : Prop :=
  ∀ r ∈ P, r.Satisfies I

/-- Definitional unfolding of `IsModel`. -/
lemma isModel_def {α : Type u} (P : Program α) (I : Set α) :
    IsModel P I = ∀ r ∈ P, r.Satisfies I := rfl

/-- Characterization of `IsModel`. -/
@[simp, grind =]
lemma isModel_iff {α : Type u} (P : Program α) (I : Set α) :
    IsModel P I ↔ ∀ r ∈ P, r.Satisfies I := Iff.rfl

/-- Every interpretation models the empty program. -/
lemma isModel_empty {α : Type u} (I : Set α) : IsModel (∅ : Program α) I := by
  simp

/-- Modelhood for a singleton program `{r}` is rule satisfaction `r.Satisfies I`. -/
lemma isModel_singleton {α : Type u} (r : Rule α) (I : Set α) :
    IsModel ({r} : Program α) I ↔ r.Satisfies I := by
  simp

/-- Modelhood for `insert r P`. -/
lemma isModel_insert {α : Type u} (r : Rule α) (P : Program α) (I : Set α) :
    IsModel (insert r P) I ↔ r.Satisfies I ∧ IsModel P I := by
  simp

/-- Modelhood distributes as conjunction over program union. -/
lemma isModel_union_iff {α : Type u} (P Q : Program α) (I : Set α) :
    IsModel (P ∪ Q) I ↔ IsModel P I ∧ IsModel Q I := by
  simp only [isModel_iff, Set.mem_union]
  constructor
  · intro h
    exact ⟨fun r hr ↦ h r (Or.inl hr), fun r hr ↦ h r (Or.inr hr)⟩
  · rintro ⟨hP, hQ⟩ r (hr | hr)
    · exact hP r hr
    · exact hQ r hr

/-- Antimonotonicity of modelhood in the program: models of `P₂` are models of every subprogram
`P₁ ⊆ P₂`. -/
lemma IsModel.mono {α : Type u} {P₁ P₂ : Program α} {I : Set α}
    (hsub : P₁ ⊆ P₂) (h₂ : IsModel P₂ I) :
    IsModel P₁ I :=
  fun r hr ↦ h₂ r (hsub hr)

/-- The Gelfond--Lifschitz reduct `P^I` of a ground program `P` relative to an interpretation `I`:
retains `(H(r), B⁺(r), [])` for each `r ∈ P` whose negative body is disjoint from `I`. -/
def reduct {α : Type u} (P : Program α) (I : Set α) : Program α :=
  { r' | ∃ r ∈ P, (∀ b ∈ r.negBody, b ∉ I) ∧ r' = ⟨r.head, r.posBody, []⟩ }

/-- Definitional unfolding of `reduct`. -/
lemma reduct_def {α : Type u} (P : Program α) (I : Set α) :
    reduct P I = { r' | ∃ r ∈ P, (∀ b ∈ r.negBody, b ∉ I) ∧ r' = ⟨r.head, r.posBody, []⟩ } :=
  rfl

/-- Membership characterization for the Gelfond--Lifschitz reduct `reduct P I`. -/
@[simp, grind =]
lemma mem_reduct_iff {α : Type u} (P : Program α) (I : Set α) (r' : Rule α) :
    r' ∈ reduct P I ↔ ∃ r ∈ P, (∀ b ∈ r.negBody, b ∉ I) ∧ r' = ⟨r.head, r.posBody, []⟩ :=
  Iff.rfl

/-- The reduct of the empty program is empty. -/
@[simp, grind =]
lemma reduct_empty {α : Type u} (I : Set α) : reduct (∅ : Program α) I = ∅ := by
  ext r'
  simp

/-- The Gelfond--Lifschitz reduct distributes over program union. -/
@[simp, grind =]
lemma reduct_union {α : Type u} (P Q : Program α) (I : Set α) :
    reduct (P ∪ Q) I = reduct P I ∪ reduct Q I := by
  ext r'
  simp only [mem_reduct_iff, Set.mem_union]
  constructor
  · rintro ⟨r, hr | hr, hneg, rfl⟩
    · exact Or.inl ⟨r, hr, hneg, rfl⟩
    · exact Or.inr ⟨r, hr, hneg, rfl⟩
  · rintro (⟨r, hr, hneg, rfl⟩ | ⟨r, hr, hneg, rfl⟩)
    · exact ⟨r, Or.inl hr, hneg, rfl⟩
    · exact ⟨r, Or.inr hr, hneg, rfl⟩

/-- Monotonicity of the Gelfond--Lifschitz reduct with respect to program inclusion. -/
lemma reduct_mono_program {α : Type u} {P Q : Program α} (hPQ : P ⊆ Q) (I : Set α) :
    reduct P I ⊆ reduct Q I := by
  rintro r' ⟨r, hr, hneg, rfl⟩
  exact ⟨r, hPQ hr, hneg, rfl⟩

/-- Antimonotonicity of the Gelfond--Lifschitz reduct with respect to the interpretation:
if `I ⊆ J`, then `P^J ⊆ P^I`. -/
lemma reduct_antimono_interp {α : Type u} (P : Program α) {I J : Set α} (hIJ : I ⊆ J) :
    reduct P J ⊆ reduct P I := by
  rintro r' ⟨r, hr, hneg, rfl⟩
  exact ⟨r, hr, fun b hb hbI ↦ hneg b hb (hIJ hbI), rfl⟩

/-- Every rule in a Gelfond--Lifschitz reduct has empty negative body. -/
lemma negBody_eq_nil_of_mem_reduct {α : Type u} {P : Program α} {I : Set α} {r' : Rule α}
    (hr' : r' ∈ reduct P I) :
    r'.negBody = [] := by
  rcases hr' with ⟨_, _, _, rfl⟩
  rfl

/-- The Gelfond--Lifschitz reduct of a positive program equals the program itself. -/
lemma reduct_eq_self_of_positive {α : Type u} {P : Program α}
    (hpos : ∀ r ∈ P, r.negBody = []) (I : Set α) :
    reduct P I = P := by
  ext r'
  simp only [mem_reduct_iff]
  constructor
  · rintro ⟨r, hrP, _, rfl⟩
    have hneg : r.negBody = [] := hpos r hrP
    have heq : (⟨r.head, r.posBody, []⟩ : Rule α) = r := by
      cases r
      simp only at hneg
      subst hneg
      rfl
    simpa [heq] using hrP
  · intro hr'P
    have hneg : r'.negBody = [] := hpos r' hr'P
    refine ⟨r', hr'P, fun b hb ↦ by simp [hneg] at hb, ?_⟩
    cases r'
    simp only at hneg
    subst hneg
    rfl

/-- The reduct operator is idempotent on any interpretation: `(P^I)^J = P^I`. -/
lemma reduct_reduct {α : Type u} (P : Program α) (I J : Set α) :
    reduct (reduct P I) J = reduct P I :=
  reduct_eq_self_of_positive (fun _ hr' ↦ negBody_eq_nil_of_mem_reduct hr') J

/-- Stable model (answer set) predicate: `I` is a stable model of `P` if `I` is a `⊆`-minimal
model of its Gelfond--Lifschitz reduct `P^I`. -/
def IsStableModel {α : Type u} (P : Program α) (I : Set α) : Prop :=
  IsModel (reduct P I) I ∧ ∀ J, J ⊆ I → IsModel (reduct P I) J → J = I

/-- Definitional unfolding of `IsStableModel`. -/
lemma isStableModel_def {α : Type u} (P : Program α) (I : Set α) :
    IsStableModel P I = (IsModel (reduct P I) I ∧ ∀ J, J ⊆ I → IsModel (reduct P I) J → J = I) :=
  rfl

/-- Characterization of `IsStableModel`. -/
@[simp, grind =]
lemma isStableModel_iff {α : Type u} (P : Program α) (I : Set α) :
    IsStableModel P I ↔ IsModel (reduct P I) I ∧ ∀ J, J ⊆ I → IsModel (reduct P I) J → J = I :=
  Iff.rfl

/-- Every stable model `I` of `P` models the reduct `P^I`. -/
lemma IsStableModel.reduct_model {α : Type u} {P : Program α} {I : Set α}
    (h : IsStableModel P I) :
    IsModel (reduct P I) I :=
  h.1

/-- Every stable model `I` of `P` is a `⊆`-minimal model of `P^I`. -/
lemma IsStableModel.minimal {α : Type u} {P : Program α} {I J : Set α}
    (h : IsStableModel P I) (hJI : J ⊆ I) (hJ : IsModel (reduct P I) J) :
    J = I :=
  h.2 J hJI hJ

/-- The set `AS(P)` of all stable models (answer sets) of a ground program `P`. -/
def answerSets {α : Type u} (P : Program α) : Set (Set α) :=
  { I | IsStableModel P I }

/-- Definitional unfolding of `answerSets`. -/
lemma answerSets_def {α : Type u} (P : Program α) :
    answerSets P = { I | IsStableModel P I } := rfl

/-- Membership characterization for `answerSets`. -/
@[simp, grind =]
lemma mem_answerSets_iff {α : Type u} (P : Program α) (I : Set α) :
    I ∈ answerSets P ↔ IsStableModel P I := Iff.rfl

/-- The monotone immediate consequence operator `T_P : Set α →o Set α` associated with the
atomic-headed positive bodies of rules in `P`. -/
def immediateConsequence {α : Type u} (P : Program α) : Set α →o Set α where
  toFun I := { a | ∃ r ∈ P, r.head = .atom a ∧ ∀ b ∈ r.posBody, b ∈ I }
  monotone' _ _ hIJ _ := fun ⟨r, hrP, hhead, hpos⟩ ↦
    ⟨r, hrP, hhead, fun b hb ↦ hIJ (hpos b hb)⟩

/-- Characterization of membership in `immediateConsequence P I`. -/
@[simp, grind =]
lemma immediateConsequence_apply {α : Type u} (P : Program α) (I : Set α) (a : α) :
    a ∈ immediateConsequence P I ↔ ∃ r ∈ P, r.head = .atom a ∧ ∀ b ∈ r.posBody, b ∈ I :=
  Iff.rfl

/-- For a positive, constraint-free program `P`, `I` is a pre-fixed point of `T_P` if and only if
`I` is a model of `P`. -/
lemma immediateConsequence_subset_iff_isModel_of_positive_noConstraints {α : Type u}
    {P : Program α} (hpos : ∀ r ∈ P, r.negBody = []) (hnobot : ∀ r ∈ P, r.head ≠ .bot)
    (I : Set α) :
    immediateConsequence P I ⊆ I ↔ IsModel P I := by
  constructor
  · intro hle r hrP hbody _
    cases hhead : r.head with
    | bot => exact absurd hhead (hnobot r hrP)
    | atom a =>
      exact ⟨a, rfl, hle ⟨r, hrP, hhead, hbody⟩⟩
  · rintro hI a ⟨r, hrP, hhead, hbody⟩
    have hsat := hI r hrP hbody (fun b hb ↦ by simp [hpos r hrP] at hb)
    rcases hsat with ⟨a', ha', ha'I⟩
    rw [hhead, Head.atom.injEq] at ha'
    exact ha' ▸ ha'I

/-- The Knaster--Tarski least fixed point `lfp(T_P)` of the immediate consequence operator. -/
def leastModel {α : Type u} (P : Program α) : Set α :=
  OrderHom.lfp (immediateConsequence P)

/-- Definitional unfolding of `leastModel`. -/
lemma leastModel_def {α : Type u} (P : Program α) :
    leastModel P = OrderHom.lfp (immediateConsequence P) := rfl

/-- `leastModel P` is a fixed point of `immediateConsequence P`. -/
lemma immediateConsequence_leastModel {α : Type u} (P : Program α) :
    immediateConsequence P (leastModel P) = leastModel P :=
  OrderHom.map_lfp (immediateConsequence P)

/-- For a positive, constraint-free program `P`, `leastModel P` is a model of `P`. -/
lemma leastModel_isModel_of_positive_noConstraints {α : Type u} {P : Program α}
    (hpos : ∀ r ∈ P, r.negBody = []) (hnobot : ∀ r ∈ P, r.head ≠ .bot) :
    IsModel P (leastModel P) :=
  (immediateConsequence_subset_iff_isModel_of_positive_noConstraints hpos hnobot
    (leastModel P)).mp (immediateConsequence_leastModel P).le

/-- For any positive program `P`, `leastModel P` is contained in every model `I` of `P`. -/
lemma leastModel_subset_of_isModel_of_positive {α : Type u} {P : Program α}
    (hpos : ∀ r ∈ P, r.negBody = []) {I : Set α} (hI : IsModel P I) :
    leastModel P ⊆ I := by
  refine OrderHom.lfp_le (immediateConsequence P) ?_
  rintro a ⟨r, hrP, hhead, hbody⟩
  have hsat := hI r hrP hbody (fun b hb ↦ by simp [hpos r hrP] at hb)
  rcases hsat with ⟨a', ha', ha'I⟩
  rw [hhead, Head.atom.injEq] at ha'
  exact ha' ▸ ha'I

end Semantics

section Properties

/-- Every stable model of a ground program `P` is a classical model of `P`. -/
theorem IsStableModel.isModel {α : Type u} {P : Program α} {I : Set α}
    (hI : IsStableModel P I) :
    IsModel P I := by
  intro r hrP hpos hneg
  exact hI.reduct_model ⟨r.head, r.posBody, []⟩ ⟨r, hrP, hneg, rfl⟩ hpos (by simp)

/-- If a fact `Rule.fact a` belongs to `P`, then `a` belongs to every stable model of `P`. -/
theorem IsStableModel.fact_mem {α : Type u} {P : Program α} {I : Set α} {a : α}
    (hI : IsStableModel P I) (hfact : Rule.fact a ∈ P) :
    a ∈ I :=
  (Rule.satisfies_fact_iff a I).mp (hI.isModel (Rule.fact a) hfact)

/-- Antichain property: stable models of a ground program `P` are pairwise `⊆`-incomparable. -/
theorem IsStableModel.antichain {α : Type u} {P : Program α} {I J : Set α}
    (hI : IsStableModel P I) (hJ : IsStableModel P J) (hIJ : I ⊆ J) :
    I = J := by
  have hmodelPJ : IsModel (reduct P J) I := by
    intro r' hr'
    have hr'I : r' ∈ reduct P I := reduct_antimono_interp P hIJ hr'
    rcases hr'I with ⟨r, hrP, hneg, rfl⟩
    intro hpos _
    exact hI.isModel r hrP hpos hneg
  exact hJ.minimal hIJ hmodelPJ

/-- For a positive program `P`, `I` is a stable model iff `I` is a `⊆`-minimal model of `P`. -/
theorem isStableModel_iff_minimal_of_positive {α : Type u} {P : Program α}
    (hpos : ∀ r ∈ P, r.negBody = []) (I : Set α) :
    IsStableModel P I ↔ IsModel P I ∧ ∀ J ⊆ I, IsModel P J → J = I := by
  rw [isStableModel_iff, reduct_eq_self_of_positive hpos I]

/-- For a positive, constraint-free program `P`, `I` is a stable model iff `I` equals the least
fixed point `OrderHom.lfp (immediateConsequence P)`. -/
theorem isStableModel_eq_lfp_of_positive_noConstraints {α : Type u} {P : Program α}
    (hpos : ∀ r ∈ P, r.negBody = []) (hnobot : ∀ r ∈ P, r.head ≠ .bot) (I : Set α) :
    IsStableModel P I ↔ I = OrderHom.lfp (immediateConsequence P) := by
  rw [isStableModel_iff_minimal_of_positive hpos]
  constructor
  · rintro ⟨hI, hmin⟩
    have hL_sub : OrderHom.lfp (immediateConsequence P) ⊆ I :=
      leastModel_subset_of_isModel_of_positive hpos hI
    have hL_mod : IsModel P (OrderHom.lfp (immediateConsequence P)) :=
      leastModel_isModel_of_positive_noConstraints hpos hnobot
    exact (hmin _ hL_sub hL_mod).symm
  · rintro rfl
    refine ⟨leastModel_isModel_of_positive_noConstraints hpos hnobot, ?_⟩
    intro J hJI hJ
    exact Set.Subset.antisymm hJI (leastModel_subset_of_isModel_of_positive hpos hJ)

/-- Every positive, constraint-free ground program admits a unique stable model. -/
theorem existsUnique_isStableModel_of_positive_noConstraints {α : Type u} {P : Program α}
    (hpos : ∀ r ∈ P, r.negBody = []) (hnobot : ∀ r ∈ P, r.head ≠ .bot) :
    ∃! I : Set α, IsStableModel P I :=
  ⟨OrderHom.lfp (immediateConsequence P),
    (isStableModel_eq_lfp_of_positive_noConstraints hpos hnobot _).mpr rfl,
    fun I hI ↦ (isStableModel_eq_lfp_of_positive_noConstraints hpos hnobot I).mp hI⟩

/-- Constraint filtering: adding a set `Φ` of ground constraints filters stable models of `P` to
those that classically satisfy `Φ`. -/
theorem isStableModel_union_constraints_iff {α : Type u} {P Φ : Program α}
    (hΦ : ∀ c ∈ Φ, c.isConstraint) (I : Set α) :
    IsStableModel (P ∪ Φ) I ↔ IsStableModel P I ∧ IsModel Φ I := by
  constructor
  · intro h
    have hmod : IsModel (P ∪ Φ) I := h.isModel
    have hmodΦ : IsModel Φ I := (isModel_union_iff P Φ I).mp hmod |>.2
    refine ⟨⟨?_, ?_⟩, hmodΦ⟩
    · exact h.reduct_model.mono (reduct_mono_program Set.subset_union_left I)
    · intro J hJI hJP
      refine h.minimal hJI ?_
      rw [reduct_union, isModel_union_iff]
      refine ⟨hJP, ?_⟩
      rintro r' ⟨c, hcΦ, hcneg, rfl⟩
      have hcBot : c.head = .bot := (Rule.isConstraint_iff c).mp (hΦ c hcΦ)
      intro hposJ _
      have hposI : ∀ a ∈ c.posBody, a ∈ I := fun a ha ↦ hJI (hposJ a ha)
      obtain ⟨a, ha, _⟩ := hmodΦ c hcΦ hposI hcneg
      rw [hcBot] at ha
      cases ha
  · rintro ⟨hP, hΦI⟩
    refine ⟨?_, ?_⟩
    · rw [reduct_union, isModel_union_iff]
      refine ⟨hP.reduct_model, ?_⟩
      rintro r' ⟨c, hcΦ, hcneg, rfl⟩ hpos _
      exact hΦI c hcΦ hpos hcneg
    · intro J hJI hJ
      rw [reduct_union, isModel_union_iff] at hJ
      exact hP.minimal hJI hJ.1

/-- Set-level constraint filtering: `AS(P ∪ Φ) = { I ∈ AS(P) | IsModel Φ I }` for any set `Φ`
of ground constraints. -/
theorem answerSets_union_constraints {α : Type u} {P Φ : Program α}
    (hΦ : ∀ c ∈ Φ, c.isConstraint) :
    answerSets (P ∪ Φ) = { I ∈ answerSets P | IsModel Φ I } := by
  ext I
  simp only [mem_answerSets_iff]
  exact isStableModel_union_constraints_iff hΦ I

/-- Head support: every atom `a` belonging to a stable model `I` of `P` is the head of some
rule `r ∈ P` whose positive body holds in `I` and whose negative body is disjoint from `I`. -/
theorem IsStableModel.head_support {α : Type u} {P : Program α} {I : Set α}
    (hI : IsStableModel P I) {a : α} (ha : a ∈ I) :
    ∃ r ∈ P, r.head = .atom a ∧ (∀ x ∈ r.posBody, x ∈ I) ∧ ∀ y ∈ r.negBody, y ∉ I := by
  by_contra hnone
  let J : Set α := I \ {a}
  have hJI : J ⊆ I := Set.sdiff_subset
  have hJ_model : IsModel (reduct P I) J := by
    rintro r' ⟨r, hrP, hneg, rfl⟩ hposJ _
    have hposI : ∀ x ∈ r.posBody, x ∈ I := fun x hx ↦ hJI (hposJ x hx)
    obtain ⟨b, hb, hbI⟩ := hI.reduct_model ⟨r.head, r.posBody, []⟩ ⟨r, hrP, hneg, rfl⟩
      hposI (by simp)
    refine ⟨b, hb, hbI, ?_⟩
    intro hba
    rw [Set.mem_singleton_iff] at hba
    subst hba
    exact hnone ⟨r, hrP, hb, hposI, hneg⟩
  have hJI_eq : J = I := hI.minimal hJI hJ_model
  have haJ : a ∈ J := hJI_eq ▸ ha
  exact haJ.2 rfl

end Properties

section Examples

/-- Existence of a relational ground program having a classical model that is not a stable model,
and in fact having no stable models (`a ← not a`). -/
theorem exists_model_and_empty_answerSets :
    ∃ (Sig : RelSignature.{0}) (Const : Type) (P : GroundProgram Sig Const)
      (I : Set (RelAtom Sig Const)),
      IsModel P I ∧ answerSets P = ∅ := by
  let Sig : RelSignature.{0} := ⟨Unit, fun _ ↦ 1⟩
  let a₀ : RelAtom Sig Bool := ⟨(), fun _ ↦ false⟩
  let r : Rule (RelAtom Sig Bool) := ⟨.atom a₀, [], [a₀]⟩
  let P : GroundProgram Sig Bool := {r}
  refine ⟨Sig, Bool, P, {a₀}, ?_, ?_⟩
  · intro r' hr'
    rw [Set.mem_singleton_iff] at hr'
    subst hr'
    simp [r]
  · ext I
    simp only [mem_answerSets_iff, Set.mem_empty_iff_false, iff_false]
    intro hI
    by_cases ha₀ : a₀ ∈ I
    · have hred : reduct P I = ∅ := by
        ext r'
        simp only [mem_reduct_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨r', hr', hneg, _⟩
        rw [Set.mem_singleton_iff] at hr'
        subst hr'
        exact hneg a₀ (by simp [r]) ha₀
      have hempty : (∅ : Set (RelAtom Sig Bool)) = I := by
        refine hI.minimal (Set.empty_subset I) ?_
        rw [hred]
        exact isModel_empty ∅
      have : a₀ ∈ (∅ : Set (RelAtom Sig Bool)) := hempty ▸ ha₀
      exact this
    · have hsat := (Rule.satisfies_atom_iff a₀ [] [a₀] I).mp
        (hI.isModel r (Set.mem_singleton r))
      exact ha₀ (hsat (fun _ h ↦ by cases h) fun b hb ↦ by
        rw [List.mem_singleton] at hb
        subst hb
        exact ha₀)

/-- Existence of a relational ground program with two distinct incomparable stable models,
together with constraint filtering isolating a unique stable model. -/
theorem exists_multiple_stableModels_and_constraint_filter :
    ∃ (Sig : RelSignature.{0}) (Const : Type) (P Φ : GroundProgram Sig Const)
      (I J : Set (RelAtom Sig Const)),
      (∀ c ∈ Φ, c.isConstraint) ∧
      IsStableModel P I ∧ IsStableModel P J ∧ I ≠ J ∧
      IsStableModel (P ∪ Φ) I ∧ ¬ IsStableModel (P ∪ Φ) J := by
  let Sig : RelSignature.{0} := ⟨Unit, fun _ ↦ 1⟩
  let a₀ : RelAtom Sig Bool := ⟨(), fun _ ↦ false⟩
  let a₁ : RelAtom Sig Bool := ⟨(), fun _ ↦ true⟩
  have hne : a₀ ≠ a₁ := by
    intro h
    exact Bool.false_ne_true
      (congrFun (eq_of_heq (RelAtom.ext_iff.mp h).2) ⟨0, Nat.zero_lt_one⟩)
  let r₀ : Rule (RelAtom Sig Bool) := ⟨.atom a₀, [], [a₁]⟩
  let r₁ : Rule (RelAtom Sig Bool) := ⟨.atom a₁, [], [a₀]⟩
  let P : GroundProgram Sig Bool := {r₀, r₁}
  let c : Rule (RelAtom Sig Bool) := Rule.constraint [a₁] []
  let Φ : GroundProgram Sig Bool := {c}
  have hΦ : ∀ x ∈ Φ, x.isConstraint := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Rule.isConstraint_constraint [a₁] []
  have hI : IsStableModel P {a₀} := by
    refine ⟨?_, ?_⟩
    · rintro r' ⟨r, hrP, hneg, rfl⟩
      rcases hrP with rfl | rfl
      · simp [r₀]
      · exfalso
        exact hneg a₀ (by simp [r₁]) (Set.mem_singleton a₀)
    · intro J hJI hJ
      refine Set.Subset.antisymm hJI ?_
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have hr₀ : ⟨.atom a₀, [], []⟩ ∈ reduct P {a₀} := by
        refine ⟨r₀, Set.mem_insert r₀ {r₁}, ?_, rfl⟩
        intro b hb
        simp only [r₀, List.mem_singleton] at hb
        subst hb
        exact hne.symm
      obtain ⟨a, ha, haJ⟩ := hJ ⟨.atom a₀, [], []⟩ hr₀ (by simp) (by simp)
      cases ha
      exact haJ
  have hJ : IsStableModel P {a₁} := by
    refine ⟨?_, ?_⟩
    · rintro r' ⟨r, hrP, hneg, rfl⟩
      rcases hrP with rfl | rfl
      · exfalso
        exact hneg a₁ (by simp [r₀]) (Set.mem_singleton a₁)
      · simp [r₁]
    · intro K hKJ hK
      refine Set.Subset.antisymm hKJ ?_
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have hr₁ : ⟨.atom a₁, [], []⟩ ∈ reduct P {a₁} := by
        refine ⟨r₁, Set.mem_insert_of_mem r₀ (Set.mem_singleton r₁), ?_, rfl⟩
        intro b hb
        simp only [r₁, List.mem_singleton] at hb
        subst hb
        exact hne
      obtain ⟨a, ha, haK⟩ := hK ⟨.atom a₁, [], []⟩ hr₁ (by simp) (by simp)
      cases ha
      exact haK
  refine ⟨Sig, Bool, P, Φ, {a₀}, {a₁}, hΦ, hI, hJ, ?_, ?_, ?_⟩
  · intro heq
    have : a₀ ∈ ({a₁} : Set (RelAtom Sig Bool)) := heq ▸ Set.mem_singleton a₀
    exact hne this
  · rw [isStableModel_union_constraints_iff hΦ {a₀}]
    refine ⟨hI, ?_⟩
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simp [c, hne.symm]
  · rw [isStableModel_union_constraints_iff hΦ {a₁}]
    intro hbad
    have hsat : c.Satisfies {a₁} := hbad.2 c (Set.mem_singleton c)
    simp [c] at hsat

/-- Ground instantiation of a positive, constraint-free relational non-ground program has a unique
stable model coinciding with `leastModel`. -/
theorem exists_positive_groundInstantiation_lfp_example :
    ∃ (Sig : RelSignature.{0}) (Var Const : Type)
      (P_ng : Program (Atom Sig Var Const)) (I : Set (RelAtom Sig Const)),
      (∀ r ∈ groundInstantiation P_ng, r.negBody = []) ∧
      (∀ r ∈ groundInstantiation P_ng, r.head ≠ .bot) ∧
      IsStableModel (groundInstantiation P_ng) I ∧
      I = leastModel (groundInstantiation P_ng) := by
  let Sig : RelSignature.{0} := ⟨Bool, fun _ ↦ 1⟩
  let a : RelAtom Sig Bool := ⟨false, fun _ ↦ false⟩
  let b : RelAtom Sig Bool := ⟨true, fun _ ↦ false⟩
  let r₁ : Rule (Atom Sig Unit Bool) := Rule.fact ⟨false, fun _ ↦ .const false⟩
  let r₂ : Rule (Atom Sig Unit Bool) :=
    ⟨.atom ⟨true, fun _ ↦ .var ()⟩, [⟨false, fun _ ↦ .var ()⟩], []⟩
  let P_ng : Program (Atom Sig Unit Bool) := {r₁, r₂}
  let P : GroundProgram Sig Bool := groundInstantiation P_ng
  have hpos : ∀ r ∈ P, r.negBody = [] := by
    rintro r' ⟨r, hr, θ, rfl⟩
    rcases hr with rfl | rfl
    · rfl
    · rfl
  have hnobot : ∀ r ∈ P, r.head ≠ .bot := by
    rintro r' ⟨r, hr, θ, rfl⟩
    rcases hr with rfl | rfl
    · simp [r₁]
    · simp [r₂]
  have hmod : IsModel P {a, b} := by
    rintro r' ⟨r, hr, θ, rfl⟩
    rcases hr with rfl | rfl
    · have hr₁_eq : r₁.subst θ = Rule.fact a := rfl
      rw [hr₁_eq, Rule.satisfies_fact_iff]
      exact Set.mem_insert a {b}
    · intro hpos _
      have hmem : (⟨false, fun _ ↦ θ ()⟩ : RelAtom Sig Bool) ∈ ({a, b} : Set _) :=
        hpos _ (by simp [r₂])
      have hθ : θ () = false := by
        rcases hmem with ha' | hb'
        · exact congrFun (eq_of_heq (RelAtom.ext_iff.mp ha').2) ⟨0, Nat.zero_lt_one⟩
        · cases (RelAtom.ext_iff.mp hb').1
      refine ⟨b, ?_, Or.inr rfl⟩
      refine congrArg Head.atom ?_
      ext
      · rfl
      · simp [hθ, b]
  have hst : IsStableModel P {a, b} := by
    rw [isStableModel_iff_minimal_of_positive hpos]
    refine ⟨hmod, ?_⟩
    intro J hJsub hJmod
    refine Set.Subset.antisymm hJsub ?_
    have haJ : a ∈ J :=
      (Rule.satisfies_fact_iff a J).mp
        (hJmod _ ⟨r₁, Set.mem_insert r₁ {r₂}, fun _ ↦ false, rfl⟩)
    have hr₂_mem : (⟨.atom b, [a], []⟩ : Rule (RelAtom Sig Bool)) ∈ P :=
      ⟨r₂, Set.mem_insert_of_mem r₁ (Set.mem_singleton r₂), fun _ ↦ false, rfl⟩
    obtain ⟨b', hb', hb'J⟩ := hJmod _ hr₂_mem
      (fun x hx ↦ by rw [List.mem_singleton] at hx; subst hx; exact haJ)
      (fun _ h ↦ by cases h)
    cases hb'
    intro x hx
    rcases hx with rfl | rfl
    · exact haJ
    · exact hb'J
  refine ⟨Sig, Unit, Bool, P_ng, {a, b}, hpos, hnobot, hst, ?_⟩
  exact (isStableModel_eq_lfp_of_positive_noConstraints hpos hnobot {a, b}).mp hst

end Examples


end AnswerSet.Normal
