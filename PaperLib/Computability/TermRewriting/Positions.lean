module

public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Infix
public import TauCeti.ModelTheory.Term.Substitution

/-!
# Positions, Replacement Maps, and Unification for First-Order Terms

This module develops the positional calculus of first-order terms over an arbitrary
`FirstOrder.Language`, including subterm extraction, subterm replacement, context-sensitive
replacement maps, active and frozen positions and variables, `μ`-linearity, `μ`-homogeneity,
monotone propagation along active positions, and syntactic and equational unification.

All proofs rely solely on standard Lean axioms.

## Main declarations

* `FirstOrder.Language.TermPos`, `TermPos.Disjoint`: positions in a term and parallel disjointness.
* `FirstOrder.Language.ReplacementMap`, `ReplacementMap.top`, `ReplacementMap.bot`:
  context-sensitive replacement maps and their extreme elements.
* `FirstOrder.Language.RootSymbol`: tagged function symbols `Σ k, L.Functions k`.
* `FirstOrder.Language.Term.IsVar`, `Term.rootSymbol?`, `Term.subtermAt`, `Term.replaceAt`:
  basic positional operations on first-order terms.
* `FirstOrder.Language.Term.positions`, `Term.nonVarPositions`, `Term.subtermPositions`,
  `Term.varPositions`: position sets of a term.
* `FirstOrder.Language.Term.activePositions`, `Term.activeNonVarPositions`,
  `Term.activeVarPositions`, `Term.frozenPositions`, `Term.activeVars`, `Term.frozenVars`,
  `Term.IsMuHomogeneous`, `Term.IsMuLinear`, `Term.IsLinear`: context-sensitive positional
  predicates and variable classifications.
* `FirstOrder.Language.Term.IsUnifier`, `Term.IsMoreGeneral`, `Term.IsMGU`, `Term.IsEUnifier`,
  `Term.IsCompleteSetOfEUnifiers`: syntactic and equational unification predicates.
* `FirstOrder.Language.Term.IsMuPropagating`, `Term.replaceAt_rel_of_active`,
  `Term.subst_reflTransGen_of_not_frozen`, `Term.subst_transGen_of_active`,
  `Term.subst_replaceAt_eq_of_unique_varPos`: propagation and substitution-lifting theorems.
-/

@[expose] public section

namespace FirstOrder.Language

universe u v w

/-! ### Term positions and parallel disjointness -/

/-- A position in a first-order term, represented as a finite list of child indices. -/
abbrev TermPos : Type := List ℕ

namespace TermPos

/-- Two positions are disjoint (parallel) when neither is a prefix of the other. -/
def Disjoint (p q : TermPos) : Prop :=
  ¬ (p <+: q) ∧ ¬ (q <+: p)

/-- Definitional equation for `TermPos.Disjoint`. -/
theorem disjoint_def :
    TermPos.Disjoint = fun p q ↦ ¬ (p <+: q) ∧ ¬ (q <+: p) := rfl

/-- Characterization of disjoint positions in terms of list prefixes. -/
@[simp]
theorem disjoint_iff (p q : TermPos) :
    TermPos.Disjoint p q ↔ ¬ (p <+: q) ∧ ¬ (q <+: p) := Iff.rfl

/-- Disjointness of positions is symmetric. -/
theorem Disjoint.symm {p q : TermPos} (h : TermPos.Disjoint p q) : TermPos.Disjoint q p :=
  ⟨h.2, h.1⟩

/-- Any two positions are either comparable in the prefix order or disjoint. -/
theorem prefix_or_disjoint (p q : TermPos) :
    p <+: q ∨ q <+: p ∨ TermPos.Disjoint p q := by
  classical
  by_cases h1 : p <+: q
  · exact Or.inl h1
  · by_cases h2 : q <+: p
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- Positions starting with distinct head indices are disjoint. -/
theorem disjoint_cons_of_ne {i j : ℕ} (h : i ≠ j) (p q : TermPos) :
    TermPos.Disjoint (i :: p) (j :: q) :=
  ⟨fun ⟨_, hr⟩ ↦ h (List.cons.inj hr).1, fun ⟨_, hr⟩ ↦ h (List.cons.inj hr).1.symm⟩

/-- Two nonempty positions are disjoint iff their heads differ or their tails are disjoint. -/
theorem disjoint_cons_cons_iff (i j : ℕ) (p q : TermPos) :
    TermPos.Disjoint (i :: p) (j :: q) ↔ i ≠ j ∨ TermPos.Disjoint p q := by
  by_cases hij : i = j
  · subst hij
    simp [List.cons_prefix_cons]
  · exact ⟨fun _ ↦ Or.inl hij, fun _ ↦ disjoint_cons_of_ne hij p q⟩

end TermPos

/-! ### Replacement maps and root symbols -/

/-- A context-sensitive replacement map assigning to each `k`-ary function symbol of `L` the set
of its active (replaceable) argument positions. -/
abbrev ReplacementMap (L : Language.{u, v}) :=
  ∀ {k : ℕ}, L.Functions k → Set (Fin k)

namespace ReplacementMap

/-- The top replacement map, making every argument position of every function symbol active. -/
def top (L : Language.{u, v}) : ReplacementMap L :=
  fun _ ↦ Set.univ

/-- Definitional equation for `ReplacementMap.top`. -/
theorem top_def (L : Language.{u, v}) :
    (ReplacementMap.top L : ReplacementMap L) = fun {_} _ ↦ Set.univ := rfl

/-- Every argument of every function symbol is active under `ReplacementMap.top`. -/
@[simp]
theorem top_apply (L : Language.{u, v}) {k : ℕ} (f : L.Functions k) :
    ReplacementMap.top L f = Set.univ := rfl

/-- The bottom replacement map, freezing every argument position of every function symbol. -/
def bot (L : Language.{u, v}) : ReplacementMap L :=
  fun _ ↦ ∅

/-- Definitional equation for `ReplacementMap.bot`. -/
theorem bot_def (L : Language.{u, v}) :
    (ReplacementMap.bot L : ReplacementMap L) = fun {_} _ ↦ ∅ := rfl

/-- No argument of any function symbol is active under `ReplacementMap.bot`. -/
@[simp]
theorem bot_apply (L : Language.{u, v}) {k : ℕ} (f : L.Functions k) :
    ReplacementMap.bot L f = ∅ := rfl

end ReplacementMap

/-- A tagged function symbol of `L`, pairing an arity with a symbol of that arity. -/
abbrev RootSymbol (L : Language.{u, v}) :=
  Σ k : ℕ, L.Functions k

/-! ### Positional operations and sets on first-order terms -/

namespace Term

variable {L : Language.{u, v}} {α β : Type w}

/-- Predicate stating that a term is a variable. -/
def IsVar (t : L.Term α) : Prop := ∃ x, t = Term.var x

/-- Definitional equation for `Term.IsVar`. -/
theorem isVar_def : (IsVar : L.Term α → Prop) = fun t ↦ ∃ x, t = Term.var x := rfl

/-- Characterization of variable terms. -/
theorem isVar_iff (t : L.Term α) : t.IsVar ↔ ∃ x, t = Term.var x := Iff.rfl

/-- Every variable term satisfies `Term.IsVar`. -/
@[simp]
theorem isVar_var (x : α) : (Term.var x : L.Term α).IsVar := ⟨x, rfl⟩

/-- No function-application term satisfies `Term.IsVar`. -/
@[simp]
theorem not_isVar_func {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term α) :
    ¬ (Term.func f ts).IsVar := by
  rintro ⟨_, h⟩; cases h

/-- The root function symbol of a term, or `none` if the term is a variable. -/
def rootSymbol? : L.Term α → Option (RootSymbol L)
  | var _ => none
  | @func _ _ k f _ => some ⟨k, f⟩

/-- A variable has no root function symbol. -/
@[simp]
theorem rootSymbol?_var (x : α) : (Term.var x : L.Term α).rootSymbol? = none := rfl

/-- The root function symbol of `Term.func f ts` is `some ⟨k, f⟩`. -/
@[simp]
theorem rootSymbol?_func {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term α) :
    (Term.func f ts).rootSymbol? = some ⟨k, f⟩ := rfl

/-- Extracts the subterm at position `p`, returning `none` if `p` is out of bounds. -/
def subtermAt : L.Term α → TermPos → Option (L.Term α)
  | t, [] => some t
  | var _, _ :: _ => none
  | @func _ _ k _ ts, i :: p =>
    if h : i < k then (ts ⟨i, h⟩).subtermAt p else none

/-- The subterm at the root position `[]` is the term itself. -/
@[simp]
theorem subtermAt_nil (t : L.Term α) : t.subtermAt [] = some t := by cases t <;> rfl

/-- A variable has no subterms at nonempty positions. -/
@[simp]
theorem subtermAt_var_cons (x : α) (i : ℕ) (p : TermPos) :
    (Term.var x : L.Term α).subtermAt (i :: p) = none := rfl

/-- Subterm extraction at a nonempty position of a function application descends to the child. -/
@[simp]
theorem subtermAt_func_cons {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term α)
    (i : ℕ) (p : TermPos) :
    (Term.func f ts).subtermAt (i :: p) =
      if h : i < k then (ts ⟨i, h⟩).subtermAt p else none := rfl

/-- Replaces the subterm at position `p` by `u`, leaving the term unchanged if `p` is out of
bounds. -/
def replaceAt : L.Term α → TermPos → L.Term α → L.Term α
  | _, [], u => u
  | var x, _ :: _, _ => var x
  | @func _ _ k f ts, i :: p, u =>
    if h : i < k then
      func f (Function.update ts ⟨i, h⟩ ((ts ⟨i, h⟩).replaceAt p u))
    else
      func f ts

/-- Replacing at the root position `[]` returns the replacement term. -/
@[simp]
theorem replaceAt_nil (t u : L.Term α) : t.replaceAt [] u = u := by cases t <;> rfl

/-- Replacing at a nonempty position of a variable leaves the variable unchanged. -/
@[simp]
theorem replaceAt_var_cons (x : α) (i : ℕ) (p : TermPos) (u : L.Term α) :
    (Term.var x : L.Term α).replaceAt (i :: p) u = Term.var x := rfl

/-- Replacement at a nonempty position of a function application updates the corresponding child. -/
@[simp]
theorem replaceAt_func_cons {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term α)
    (i : ℕ) (p : TermPos) (u : L.Term α) :
    (Term.func f ts).replaceAt (i :: p) u =
      if h : i < k then
        Term.func f (Function.update ts ⟨i, h⟩ ((ts ⟨i, h⟩).replaceAt p u))
      else
        Term.func f ts := rfl

/-- The set of valid positions of a term. -/
def positions (t : L.Term α) : Set TermPos := {p | (t.subtermAt p).isSome}

/-- Definitional equation for `Term.positions`. -/
theorem positions_def :
    (positions : L.Term α → Set TermPos) = fun t ↦ {p | (t.subtermAt p).isSome} := rfl

/-- Membership characterization for `Term.positions`. -/
@[simp]
theorem mem_positions_iff (t : L.Term α) (p : TermPos) :
    p ∈ t.positions ↔ (t.subtermAt p).isSome := Iff.rfl

/-- A position is valid in `t` iff `t.subtermAt p` returns some subterm. -/
theorem mem_positions_iff_exists (t : L.Term α) (p : TermPos) :
    p ∈ t.positions ↔ ∃ s, t.subtermAt p = some s := Option.isSome_iff_exists

/-- The root position `[]` belongs to every term's set of positions. -/
theorem nil_mem_positions (t : L.Term α) : [] ∈ t.positions := by simp

/-- The set of non-variable (function-symbol) positions of a term. -/
def nonVarPositions (t : L.Term α) : Set TermPos :=
  {p | ∃ (k : ℕ) (f : L.Functions k) (ts : Fin k → L.Term α),
    t.subtermAt p = some (Term.func f ts)}

/-- Definitional equation for `Term.nonVarPositions`. -/
theorem nonVarPositions_def :
    (nonVarPositions : L.Term α → Set TermPos) =
      fun t ↦ {p | ∃ (k : ℕ) (f : L.Functions k) (ts : Fin k → L.Term α),
        t.subtermAt p = some (Term.func f ts)} := rfl

/-- Membership characterization for `Term.nonVarPositions`. -/
theorem mem_nonVarPositions_iff (t : L.Term α) (p : TermPos) :
    p ∈ t.nonVarPositions ↔
      ∃ (k : ℕ) (f : L.Functions k) (ts : Fin k → L.Term α),
        t.subtermAt p = some (Term.func f ts) := Iff.rfl

/-- Every non-variable position is a valid position. -/
theorem nonVarPositions_subset_positions (t : L.Term α) :
    t.nonVarPositions ⊆ t.positions := by
  rintro p ⟨_, _, _, h⟩; simp [h]

/-- The set of positions in `t` at which the subterm equals `s`. -/
def subtermPositions (t s : L.Term α) : Set TermPos := {p | t.subtermAt p = some s}

/-- Definitional equation for `Term.subtermPositions`. -/
theorem subtermPositions_def :
    (subtermPositions : L.Term α → L.Term α → Set TermPos) =
      fun t s ↦ {p | t.subtermAt p = some s} := rfl

/-- Membership characterization for `Term.subtermPositions`. -/
@[simp]
theorem mem_subtermPositions_iff (t s : L.Term α) (p : TermPos) :
    p ∈ t.subtermPositions s ↔ t.subtermAt p = some s := Iff.rfl

/-- The set of positions in `t` at which the variable `x` occurs. -/
def varPositions (x : α) (t : L.Term α) : Set TermPos := t.subtermPositions (Term.var x)

/-- Definitional equation for `Term.varPositions`. -/
theorem varPositions_def (x : α) :
    (varPositions x : L.Term α → Set TermPos) = fun t ↦ t.subtermPositions (Term.var x) := rfl

/-- Membership characterization for `Term.varPositions`. -/
@[simp]
theorem mem_varPositions_iff (x : α) (t : L.Term α) (p : TermPos) :
    p ∈ t.varPositions x ↔ t.subtermAt p = some (Term.var x) := Iff.rfl

/-! ### Active and frozen positions and variables -/

/-- The set of `μ`-active (context-sensitively replaceable) positions of a term. -/
def activePositions (μ : ReplacementMap L) : L.Term α → Set TermPos
  | var _ => {[]}
  | @func _ _ k f ts =>
    {p | match p with
      | [] => True
      | i :: q => ∃ h : i < k, ⟨i, h⟩ ∈ μ f ∧ q ∈ activePositions μ (ts ⟨i, h⟩)}

/-- The root position `[]` is always `μ`-active. -/
@[simp]
theorem nil_mem_activePositions (μ : ReplacementMap L) (t : L.Term α) :
    [] ∈ t.activePositions μ := by
  cases t <;> simp [activePositions]

/-- No nonempty position is active in a variable term. -/
@[simp]
theorem not_cons_mem_activePositions_var (μ : ReplacementMap L) (x : α) (i : ℕ) (p : TermPos) :
    i :: p ∉ (Term.var x : L.Term α).activePositions μ := by
  simp [activePositions]

/-- A nonempty position `i :: p` is `μ`-active in `func f ts` iff `i` is a `μ`-active argument
index of `f` and `p` is `μ`-active in the `i`-th child. -/
@[simp]
theorem cons_mem_activePositions_func (μ : ReplacementMap L) {k : ℕ} (f : L.Functions k)
    (ts : Fin k → L.Term α) (i : ℕ) (p : TermPos) :
    i :: p ∈ (Term.func f ts).activePositions μ ↔
      ∃ h : i < k, ⟨i, h⟩ ∈ μ f ∧ p ∈ (ts ⟨i, h⟩).activePositions μ := by
  simp [activePositions]

/-- The set of `μ`-active non-variable positions of a term. -/
def activeNonVarPositions (μ : ReplacementMap L) (t : L.Term α) : Set TermPos :=
  t.activePositions μ ∩ t.nonVarPositions

/-- Definitional equation for `Term.activeNonVarPositions`. -/
theorem activeNonVarPositions_def (μ : ReplacementMap L) :
    (activeNonVarPositions μ : L.Term α → Set TermPos) =
      fun t ↦ t.activePositions μ ∩ t.nonVarPositions := rfl

/-- Membership characterization for `Term.activeNonVarPositions`. -/
@[simp]
theorem mem_activeNonVarPositions_iff (μ : ReplacementMap L) (t : L.Term α) (p : TermPos) :
    p ∈ t.activeNonVarPositions μ ↔ p ∈ t.activePositions μ ∧ p ∈ t.nonVarPositions := Iff.rfl

/-- The set of `μ`-active positions at which the variable `x` occurs in `t`. -/
def activeVarPositions (μ : ReplacementMap L) (x : α) (t : L.Term α) : Set TermPos :=
  t.activePositions μ ∩ t.varPositions x

/-- Definitional equation for `Term.activeVarPositions`. -/
theorem activeVarPositions_def (μ : ReplacementMap L) (x : α) :
    (activeVarPositions μ x : L.Term α → Set TermPos) =
      fun t ↦ t.activePositions μ ∩ t.varPositions x := rfl

/-- Membership characterization for `Term.activeVarPositions`. -/
@[simp]
theorem mem_activeVarPositions_iff (μ : ReplacementMap L) (x : α) (t : L.Term α) (p : TermPos) :
    p ∈ t.activeVarPositions μ x ↔
      p ∈ t.activePositions μ ∧ t.subtermAt p = some (Term.var x) := Iff.rfl

/-- The set of `μ`-frozen positions of a term, i.e. valid positions that are not `μ`-active. -/
def frozenPositions (μ : ReplacementMap L) (t : L.Term α) : Set TermPos :=
  t.positions \ t.activePositions μ

/-- Definitional equation for `Term.frozenPositions`. -/
theorem frozenPositions_def (μ : ReplacementMap L) :
    (frozenPositions μ : L.Term α → Set TermPos) =
      fun t ↦ t.positions \ t.activePositions μ := rfl

/-- Membership characterization for `Term.frozenPositions`. -/
theorem mem_frozenPositions_iff (μ : ReplacementMap L) (t : L.Term α) (p : TermPos) :
    p ∈ t.frozenPositions μ ↔ p ∈ t.positions ∧ p ∉ t.activePositions μ := Iff.rfl

/-- The set of variables occurring at least once at a `μ`-active position of `t`. -/
def activeVars (μ : ReplacementMap L) (t : L.Term α) : Set α :=
  {x | (t.activeVarPositions μ x).Nonempty}

/-- Definitional equation for `Term.activeVars`. -/
theorem activeVars_def (μ : ReplacementMap L) :
    (activeVars μ : L.Term α → Set α) = fun t ↦ {x | (t.activeVarPositions μ x).Nonempty} := rfl

/-- Membership characterization for `Term.activeVars`. -/
@[simp]
theorem mem_activeVars_iff (μ : ReplacementMap L) (t : L.Term α) (x : α) :
    x ∈ t.activeVars μ ↔ (t.activeVarPositions μ x).Nonempty := Iff.rfl

/-- The set of variables occurring at least once at a `μ`-frozen position of `t`. -/
def frozenVars (μ : ReplacementMap L) (t : L.Term α) : Set α :=
  {x | ∃ p ∈ t.frozenPositions μ, t.subtermAt p = some (Term.var x)}

/-- Definitional equation for `Term.frozenVars`. -/
theorem frozenVars_def (μ : ReplacementMap L) :
    (frozenVars μ : L.Term α → Set α) =
      fun t ↦ {x | ∃ p ∈ t.frozenPositions μ, t.subtermAt p = some (Term.var x)} := rfl

/-- Membership characterization for `Term.frozenVars`. -/
@[simp]
theorem mem_frozenVars_iff (μ : ReplacementMap L) (t : L.Term α) (x : α) :
    x ∈ t.frozenVars μ ↔ ∃ p ∈ t.frozenPositions μ, t.subtermAt p = some (Term.var x) := Iff.rfl

/-- A term is `μ`-homogeneous if no variable occurs at both a `μ`-active position and a
`μ`-frozen position. -/
def IsMuHomogeneous (μ : ReplacementMap L) (t : L.Term α) : Prop :=
  _root_.Disjoint (t.activeVars μ) (t.frozenVars μ)

/-- Definitional equation for `Term.IsMuHomogeneous`. -/
theorem isMuHomogeneous_def (μ : ReplacementMap L) :
    (IsMuHomogeneous μ : L.Term α → Prop) =
      fun t ↦ _root_.Disjoint (t.activeVars μ) (t.frozenVars μ) := rfl

/-- Characterization of `μ`-homogeneity. -/
@[simp]
theorem isMuHomogeneous_iff (μ : ReplacementMap L) (t : L.Term α) :
    t.IsMuHomogeneous μ ↔ _root_.Disjoint (t.activeVars μ) (t.frozenVars μ) := Iff.rfl

/-- A term is `μ`-linear if each variable occurs at most once at a `μ`-active position. -/
def IsMuLinear (μ : ReplacementMap L) (t : L.Term α) : Prop :=
  ∀ x p q, p ∈ t.activeVarPositions μ x → q ∈ t.activeVarPositions μ x → p = q

/-- Definitional equation for `Term.IsMuLinear`. -/
theorem isMuLinear_def (μ : ReplacementMap L) :
    (IsMuLinear μ : L.Term α → Prop) =
      fun t ↦ ∀ x p q, p ∈ t.activeVarPositions μ x → q ∈ t.activeVarPositions μ x → p = q := rfl

/-- Characterization of `μ`-linearity. -/
theorem isMuLinear_iff (μ : ReplacementMap L) (t : L.Term α) :
    t.IsMuLinear μ ↔
      ∀ x p q, p ∈ t.activeVarPositions μ x → q ∈ t.activeVarPositions μ x → p = q := Iff.rfl

/-- A term is linear if every variable occurs at most once in it. -/
def IsLinear (t : L.Term α) : Prop := t.IsMuLinear (ReplacementMap.top L)

/-- Definitional equation for `Term.IsLinear`. -/
theorem isLinear_def :
    (IsLinear : L.Term α → Prop) = fun t ↦ t.IsMuLinear (ReplacementMap.top L) := rfl

/-- Characterization of linearity via `ReplacementMap.top`. -/
@[simp]
theorem isLinear_iff (t : L.Term α) :
    t.IsLinear ↔ t.IsMuLinear (ReplacementMap.top L) := Iff.rfl

/-! ### Unification and equational unification -/

/-- A substitution `σ` unifies `s` and `t` when `s.subst σ = t.subst σ`. -/
def IsUnifier (σ : α → L.Term β) (s t : L.Term α) : Prop := s.subst σ = t.subst σ

/-- Definitional equation for `Term.IsUnifier`. -/
theorem isUnifier_def :
    (IsUnifier : (α → L.Term β) → L.Term α → L.Term α → Prop) =
      fun σ s t ↦ s.subst σ = t.subst σ := rfl

/-- Characterization of syntactic unifiers. -/
@[simp]
theorem isUnifier_iff (σ : α → L.Term β) (s t : L.Term α) :
    IsUnifier σ s t ↔ s.subst σ = t.subst σ := Iff.rfl

/-- A substitution `σ` is more general than `τ` when `τ` factors through `σ`. -/
def IsMoreGeneral {γ : Type w} (σ : α → L.Term β) (τ : α → L.Term γ) : Prop :=
  ∃ δ : β → L.Term γ, ∀ x, (σ x).subst δ = τ x

/-- Definitional equation for `Term.IsMoreGeneral`. -/
theorem isMoreGeneral_def {γ : Type w} :
    (IsMoreGeneral : (α → L.Term β) → (α → L.Term γ) → Prop) =
      fun σ τ ↦ ∃ δ : β → L.Term γ, ∀ x, (σ x).subst δ = τ x := rfl

/-- Characterization of substitution generality. -/
@[simp]
theorem isMoreGeneral_iff {γ : Type w} (σ : α → L.Term β) (τ : α → L.Term γ) :
    IsMoreGeneral σ τ ↔ ∃ δ : β → L.Term γ, ∀ x, (σ x).subst δ = τ x := Iff.rfl

/-- A substitution `σ` is a most general unifier (MGU) of `s` and `t` if it unifies them and is
more general than every unifier of `s` and `t` into the same target term algebra. -/
def IsMGU (σ : α → L.Term β) (s t : L.Term α) : Prop :=
  IsUnifier σ s t ∧ ∀ τ : α → L.Term β, IsUnifier τ s t → IsMoreGeneral σ τ

/-- Definitional equation for `Term.IsMGU`. -/
theorem isMGU_def :
    (IsMGU : (α → L.Term β) → L.Term α → L.Term α → Prop) =
      fun σ s t ↦ IsUnifier σ s t ∧ ∀ τ : α → L.Term β, IsUnifier τ s t → IsMoreGeneral σ τ := rfl

/-- Characterization of most general unifiers. -/
theorem isMGU_iff (σ : α → L.Term β) (s t : L.Term α) :
    IsMGU σ s t ↔ IsUnifier σ s t ∧ ∀ τ : α → L.Term β, IsUnifier τ s t → IsMoreGeneral σ τ :=
  Iff.rfl

/-- A substitution `σ` is an `E`-unifier of `s` and `t` when `E (s.subst σ) (t.subst σ)` holds. -/
def IsEUnifier (E : L.Term β → L.Term β → Prop) (σ : α → L.Term β) (s t : L.Term α) : Prop :=
  E (s.subst σ) (t.subst σ)

/-- Definitional equation for `Term.IsEUnifier`. -/
theorem isEUnifier_def (E : L.Term β → L.Term β → Prop) :
    (IsEUnifier E : (α → L.Term β) → L.Term α → L.Term α → Prop) =
      fun σ s t ↦ E (s.subst σ) (t.subst σ) := rfl

/-- Characterization of `E`-unifiers. -/
@[simp]
theorem isEUnifier_iff (E : L.Term β → L.Term β → Prop) (σ : α → L.Term β) (s t : L.Term α) :
    IsEUnifier E σ s t ↔ E (s.subst σ) (t.subst σ) := Iff.rfl

/-- A set `U` of substitutions is a complete set of `E`-unifiers of `s` and `t` on a variable set
`V` when every `σ ∈ U` is an `E`-unifier and every `E`-unifier `τ` is `E`-subsumed on `V` by some
`σ ∈ U`. -/
def IsCompleteSetOfEUnifiers (E : L.Term β → L.Term β → Prop) (V : Set α)
    (U : Set (α → L.Term β)) (s t : L.Term α) : Prop :=
  (∀ σ ∈ U, IsEUnifier E σ s t) ∧
    ∀ τ : α → L.Term β, IsEUnifier E τ s t →
      ∃ σ ∈ U, ∃ δ : β → L.Term β, ∀ x ∈ V, E ((σ x).subst δ) (τ x)

/-- Definitional equation for `Term.IsCompleteSetOfEUnifiers`. -/
theorem isCompleteSetOfEUnifiers_def (E : L.Term β → L.Term β → Prop) (V : Set α) :
    (IsCompleteSetOfEUnifiers E V : Set (α → L.Term β) → L.Term α → L.Term α → Prop) =
      fun U s t ↦ (∀ σ ∈ U, IsEUnifier E σ s t) ∧
        ∀ τ : α → L.Term β, IsEUnifier E τ s t →
          ∃ σ ∈ U, ∃ δ : β → L.Term β, ∀ x ∈ V, E ((σ x).subst δ) (τ x) := rfl

/-- Characterization of complete sets of `E`-unifiers. -/
theorem isCompleteSetOfEUnifiers_iff (E : L.Term β → L.Term β → Prop) (V : Set α)
    (U : Set (α → L.Term β)) (s t : L.Term α) :
    IsCompleteSetOfEUnifiers E V U s t ↔
      (∀ σ ∈ U, IsEUnifier E σ s t) ∧
        ∀ τ : α → L.Term β, IsEUnifier E τ s t →
          ∃ σ ∈ U, ∃ δ : β → L.Term β, ∀ x ∈ V, E ((σ x).subst δ) (τ x) := Iff.rfl

/-- A singleton containing an MGU is a complete set of syntactic (`Eq`) unifiers on every `V`. -/
theorem isCompleteSetOfEUnifiers_singleton_of_isMGU {σ : α → L.Term β} {s t : L.Term α}
    (h : IsMGU σ s t) (V : Set α) :
    IsCompleteSetOfEUnifiers Eq V {σ} s t :=
  ⟨fun _ hσ' ↦ hσ' ▸ h.1, fun τ hτ ↦
    let ⟨δ, hδ⟩ := h.2 τ hτ
    ⟨σ, Set.mem_singleton σ, δ, fun x _ ↦ hδ x⟩⟩

/-! ### Basic substitution identities -/

/-- Every substitution is more general than itself. -/
theorem isMoreGeneral_refl (σ : α → L.Term β) : IsMoreGeneral σ σ :=
  ⟨Term.var, fun x ↦ subst_var (σ x)⟩

/-- Generality of substitutions is transitive. -/
theorem isMoreGeneral_trans {γ δ : Type w} {σ : α → L.Term β} {τ : α → L.Term γ}
    {ρ : α → L.Term δ} (h₁ : IsMoreGeneral σ τ) (h₂ : IsMoreGeneral τ ρ) :
    IsMoreGeneral σ ρ := by
  obtain ⟨θ₁, hθ₁⟩ := h₁; obtain ⟨θ₂, hθ₂⟩ := h₂
  exact ⟨fun y ↦ (θ₁ y).subst θ₂, fun x ↦ by rw [← subst_subst, hθ₁ x, hθ₂ x]⟩

/-! ### Structural API for subterms and replacements -/

/-- Extracting a subterm at `p ++ q` factors sequentially via `Option.bind`. -/
theorem subtermAt_append (t : L.Term α) (p q : TermPos) :
    t.subtermAt (p ++ q) = (t.subtermAt p).bind (fun s ↦ s.subtermAt q) := by
  induction p generalizing t with
  | nil => simp
  | cons i p ih =>
    cases t with
    | var _ => simp
    | func _ ts =>
      simp only [List.cons_append, subtermAt_func_cons]
      split_ifs with h
      · exact ih (ts ⟨i, h⟩)
      · rfl

/-- If `t.subtermAt p = some s`, then `t.subtermAt (p ++ q) = s.subtermAt q`. -/
theorem subtermAt_append_of_eq {t s : L.Term α} {p q : TermPos} (h : t.subtermAt p = some s) :
    t.subtermAt (p ++ q) = s.subtermAt q := by
  rw [subtermAt_append, h, Option.bind_some]

/-- Replacing at an out-of-bounds position leaves the term unchanged. -/
theorem replaceAt_of_subtermAt_none {t u : L.Term α} {p : TermPos} (h : t.subtermAt p = none) :
    t.replaceAt p u = t := by
  induction p generalizing t with
  | nil => simp at h
  | cons i p ih =>
    cases t with
    | var _ => rfl
    | func _ ts =>
      simp only [subtermAt_func_cons, replaceAt_func_cons] at h ⊢
      split_ifs with hi
      · simp only [hi, dite_true] at h
        rw [ih h, Function.update_eq_self]
      · rfl

/-- Replacing at `p ++ q` when `t.subtermAt p = some s` equals replacing at `p` by
`s.replaceAt q u`. -/
theorem replaceAt_append {t s u : L.Term α} {p q : TermPos} (h : t.subtermAt p = some s) :
    t.replaceAt (p ++ q) u = t.replaceAt p (s.replaceAt q u) := by
  induction p generalizing t with
  | nil =>
    simp only [subtermAt_nil, Option.some.injEq] at h
    subst h; simp
  | cons i p ih =>
    cases t with
    | var _ => simp at h
    | func _ ts =>
      simp only [List.cons_append, subtermAt_func_cons, replaceAt_func_cons] at h ⊢
      split_ifs with hi
      · simp only [hi, dite_true] at h
        rw [ih h]
      · simp [hi] at h

/-- Reading back the position just replaced returns `some u` whenever the position is valid. -/
theorem subtermAt_replaceAt_self {t u : L.Term α} {p : TermPos} (hp : p ∈ t.positions) :
    (t.replaceAt p u).subtermAt p = some u := by
  induction p generalizing t with
  | nil => simp
  | cons i p ih =>
    cases t with
    | var _ => simp at hp
    | func _ ts =>
      simp only [mem_positions_iff, subtermAt_func_cons] at hp
      split_ifs at hp with hi
      · simp only [replaceAt_func_cons, hi, dite_true, subtermAt_func_cons, Function.update_self]
        exact ih hp
      · simp at hp

/-- Replacing twice at the same position overwrites the first replacement. -/
theorem replaceAt_replaceAt_self (t u v : L.Term α) (p : TermPos) :
    (t.replaceAt p u).replaceAt p v = t.replaceAt p v := by
  induction p generalizing t with
  | nil => simp
  | cons i p ih =>
    cases t with
    | var _ => rfl
    | func _ ts =>
      simp only [replaceAt_func_cons]
      split_ifs with hi
      · simp only [replaceAt_func_cons, hi, dite_true, Function.update_self,
          Function.update_idem, ih]
      · simp [replaceAt_func_cons, hi]

/-- Replacing a valid position by its own existing subterm leaves the term unchanged. -/
theorem replaceAt_subtermAt_self {t s : L.Term α} {p : TermPos} (h : t.subtermAt p = some s) :
    t.replaceAt p s = t := by
  induction p generalizing t with
  | nil =>
    simp only [subtermAt_nil, Option.some.injEq] at h
    subst h; simp
  | cons i p ih =>
    cases t with
    | var _ => simp at h
    | func _ ts =>
      simp only [subtermAt_func_cons] at h
      split_ifs at h with hi
      simp only [replaceAt_func_cons, hi, dite_true, ih h, Function.update_eq_self]

/-- Replacing at position `p` does not alter the subterm at any position `q` disjoint from `p`. -/
theorem subtermAt_replaceAt_of_disjoint (t u : L.Term α) {p q : TermPos}
    (h : TermPos.Disjoint p q) :
    (t.replaceAt p u).subtermAt q = t.subtermAt q := by
  induction p generalizing t q with
  | nil => exact absurd List.nil_prefix h.1
  | cons i p ih =>
    cases q with
    | nil => exact absurd List.nil_prefix h.2
    | cons j q =>
      cases t with
      | var _ => rfl
      | @func k _ ts =>
        simp only [replaceAt_func_cons]
        split_ifs with hi
        · simp only [subtermAt_func_cons]
          split_ifs with hj
          · by_cases hij : i = j
            · subst hij
              have hd := ((TermPos.disjoint_cons_cons_iff i i p q).mp h).resolve_left
                (not_not.mpr rfl)
              simpa [Function.update_self] using ih (ts ⟨i, hi⟩) hd
            · have hne : (⟨j, hj⟩ : Fin k) ≠ ⟨i, hi⟩ := fun heq ↦ hij (congrArg Fin.val heq).symm
              simp [Function.update_of_ne hne]
          · rfl
        · rfl

/-- Replacements at disjoint positions commute. -/
theorem replaceAt_comm_of_disjoint (t u v : L.Term α) {p q : TermPos}
    (h : TermPos.Disjoint p q) :
    (t.replaceAt p u).replaceAt q v = (t.replaceAt q v).replaceAt p u := by
  induction p generalizing t q with
  | nil => exact absurd List.nil_prefix h.1
  | cons i p ih =>
    cases q with
    | nil => exact absurd List.nil_prefix h.2
    | cons j q =>
      cases t with
      | var _ => rfl
      | @func k _ ts =>
        simp only [replaceAt_func_cons]
        by_cases hi : i < k
        · by_cases hj : j < k
          · simp only [hi, hj, dite_true, replaceAt_func_cons]
            by_cases hij : i = j
            · subst hij
              have hd := ((TermPos.disjoint_cons_cons_iff i i p q).mp h).resolve_left
                (not_not.mpr rfl)
              simp only [Function.update_self, Function.update_idem, ih (ts ⟨i, hi⟩) hd]
            · have hne : (⟨i, hi⟩ : Fin k) ≠ ⟨j, hj⟩ := fun heq ↦ hij (congrArg Fin.val heq)
              rw [Function.update_of_ne hne.symm, Function.update_of_ne hne,
                Function.update_comm hne.symm]
          · simp [hi, hj, replaceAt_func_cons]
        · by_cases hj : j < k <;> simp [hi, hj, replaceAt_func_cons]

/-! ### Interaction of positions and replacement with substitution -/

/-- Extracting a subterm at a valid position commutes with substitution. -/
theorem subtermAt_subst {t : L.Term α} {p : TermPos} (hp : p ∈ t.positions) (σ : α → L.Term β) :
    (t.subst σ).subtermAt p = (t.subtermAt p).map (fun s ↦ s.subst σ) := by
  induction p generalizing t with
  | nil => simp
  | cons i p ih =>
    cases t with
    | var _ => simp at hp
    | func _ ts =>
      simp only [mem_positions_iff, subtermAt_func_cons] at hp
      split_ifs at hp with hi
      · simp only [subst, subtermAt_func_cons, hi, dite_true]
        exact ih hp
      · simp at hp

/-- If `t.subtermAt p = some s`, then `(t.subst σ).subtermAt p = some (s.subst σ)`. -/
theorem subtermAt_subst_of_eq {t s : L.Term α} {p : TermPos} (h : t.subtermAt p = some s)
    (σ : α → L.Term β) :
    (t.subst σ).subtermAt p = some (s.subst σ) := by
  rw [subtermAt_subst (by simp [h]) σ, h]; rfl

/-- Replacing at a valid position commutes with substitution. -/
theorem replaceAt_subst {t : L.Term α} {p : TermPos} (hp : p ∈ t.positions) (u : L.Term α)
    (σ : α → L.Term β) :
    (t.replaceAt p u).subst σ = (t.subst σ).replaceAt p (u.subst σ) := by
  induction p generalizing t with
  | nil => simp
  | cons i p ih =>
    cases t with
    | var _ => simp at hp
    | func _ ts =>
      simp only [mem_positions_iff, subtermAt_func_cons] at hp
      split_ifs at hp with hi
      · simp only [replaceAt_func_cons, hi, dite_true, subst]
        congr 1; funext j
        by_cases hj : j = ⟨i, hi⟩
        · subst hj; simpa only [Function.update_self] using ih hp
        · simp [Function.update_of_ne hj]
      · simp at hp

/-- Positions of a substituted term `t.subst σ` decompose into non-variable positions of `t` and
extensions of variable positions of `t` by positions of the substituted terms. -/
theorem positions_subst (t : L.Term α) (σ : α → L.Term β) (p : TermPos) :
    p ∈ (t.subst σ).positions ↔
      p ∈ t.nonVarPositions ∨
        ∃ q u x, q ∈ t.varPositions x ∧ p = q ++ u ∧ u ∈ (σ x).positions := by
  induction t generalizing p with
  | var x =>
    refine ⟨fun hp ↦ Or.inr ⟨[], p, x, by simp, rfl, hp⟩, ?_⟩
    rintro (⟨_, _, _, h⟩ | ⟨q, u, y, hq, rfl, hu⟩)
    · cases p <;> simp at h
    · cases q with
      | nil =>
        simp only [mem_varPositions_iff, subtermAt_nil, Option.some.injEq, var.injEq] at hq
        subst hq; simpa using hu
      | cons _ _ => simp at hq
  | func f ts ih =>
    cases p with
    | nil => exact ⟨fun _ ↦ Or.inl ⟨_, f, ts, rfl⟩, fun _ ↦ by simp⟩
    | cons i p' =>
      constructor
      · intro hp
        simp only [mem_positions_iff, subst, subtermAt_func_cons] at hp
        split_ifs at hp with hi
        · rcases (ih ⟨i, hi⟩ p').mp hp with ⟨k', g, us, hg⟩ | ⟨q, u, x, hq, rfl, hu⟩
          · exact Or.inl ⟨k', g, us, by simp [hi, hg]⟩
          · exact Or.inr ⟨i :: q, u, x, by simpa [hi] using hq, rfl, hu⟩
        · simp at hp
      · rintro (⟨k', g, us, hg⟩ | ⟨q, u, x, hq, hp, hu⟩)
        · simp only [subtermAt_func_cons] at hg
          split_ifs at hg with hi
          simpa [subst, hi] using (ih ⟨i, hi⟩ p').mpr (Or.inl ⟨k', g, us, hg⟩)
        · cases q with
          | nil => simp at hq
          | cons j q' =>
            rcases List.cons.inj hp with ⟨rfl, rfl⟩
            simp only [mem_varPositions_iff, subtermAt_func_cons] at hq
            split_ifs at hq with hi
            simpa [subst, hi] using (ih ⟨i, hi⟩ (q' ++ u)).mpr (Or.inr ⟨q', u, x, hq, rfl, hu⟩)

/-! ### Active positions, top replacement map, and variable finsets -/

/-- Every `μ`-active position of a term is a valid position. -/
theorem activePositions_subset_positions (μ : ReplacementMap L) (t : L.Term α) :
    t.activePositions μ ⊆ t.positions := by
  intro p hp
  induction t generalizing p with
  | var x =>
    cases p with
    | nil => simp
    | cons i p' => exact absurd hp (not_cons_mem_activePositions_var μ x i p')
  | func f ts ih =>
    cases p with
    | nil => simp
    | cons i p' =>
      obtain ⟨hi, _, hp'⟩ := (cons_mem_activePositions_func μ f ts i p').mp hp
      simpa [hi] using ih ⟨i, hi⟩ hp'

/-- A concatenated position `p ++ q` is `μ`-active in `t` iff `p` is `μ`-active in `t` and `q` is
`μ`-active in the subterm at `p`. -/
theorem activePositions_append_iff (μ : ReplacementMap L) (t : L.Term α) (p q : TermPos) :
    p ++ q ∈ t.activePositions μ ↔
      p ∈ t.activePositions μ ∧ ∃ s, t.subtermAt p = some s ∧ q ∈ s.activePositions μ := by
  induction p generalizing t with
  | nil => simp
  | cons i p ih =>
    cases t with
    | var _ => simp
    | func f ts =>
      simp only [List.cons_append, cons_mem_activePositions_func, subtermAt_func_cons]
      constructor
      · rintro ⟨hi, hμ, hrec⟩
        obtain ⟨hp, s, hs, hq⟩ := (ih (ts ⟨i, hi⟩)).mp hrec
        exact ⟨⟨hi, hμ, hp⟩, s, by simp [hi, hs], hq⟩
      · rintro ⟨⟨hi, hμ, hp⟩, s, hs, hq⟩
        simp only [hi, dite_true] at hs
        exact ⟨hi, hμ, (ih (ts ⟨i, hi⟩)).mpr ⟨hp, s, hs, hq⟩⟩

/-- Exact characterization of `μ`-active positions in a substituted term `t.subst σ`. -/
theorem mem_activePositions_subst_iff (μ : ReplacementMap L) (t : L.Term α) (σ : α → L.Term β)
    (p : TermPos) :
    p ∈ (t.subst σ).activePositions μ ↔
      p ∈ t.activeNonVarPositions μ ∨
        ∃ q u x, q ∈ t.activeVarPositions μ x ∧ p = q ++ u ∧ u ∈ (σ x).activePositions μ := by
  induction t generalizing p with
  | var x =>
    refine ⟨fun hp ↦ Or.inr ⟨[], p, x, by simp, rfl, hp⟩, ?_⟩
    rintro (⟨_, _, _, _, h⟩ | ⟨q, u, y, ⟨_, hq⟩, rfl, hu⟩)
    · cases p <;> simp at h
    · cases q with
      | nil =>
        simp only [mem_varPositions_iff, subtermAt_nil, Option.some.injEq, var.injEq] at hq
        subst hq; simpa using hu
      | cons _ _ => simp at hq
  | func f ts ih =>
    cases p with
    | nil => exact ⟨fun _ ↦ Or.inl ⟨nil_mem_activePositions μ _, _, f, ts, rfl⟩,
        fun _ ↦ nil_mem_activePositions μ _⟩
    | cons i p' =>
      constructor
      · intro hp
        obtain ⟨hi, hμ, hp'⟩ := (cons_mem_activePositions_func μ f _ i p').mp hp
        rcases (ih ⟨i, hi⟩ p').mp hp' with
          ⟨hact, k', g, us, hg⟩ | ⟨q, u, x, ⟨hact, hq⟩, rfl, hu⟩
        · exact Or.inl ⟨(cons_mem_activePositions_func μ f ts i p').mpr ⟨hi, hμ, hact⟩,
            k', g, us, by simp [hi, hg]⟩
        · exact Or.inr ⟨i :: q, u, x,
            ⟨(cons_mem_activePositions_func μ f ts i q).mpr ⟨hi, hμ, hact⟩,
              by simpa [hi] using hq⟩, rfl, hu⟩
      · rintro (⟨hact, k', g, us, hg⟩ | ⟨q, u, x, ⟨hact, hq⟩, hp, hu⟩)
        · obtain ⟨hi, hμ, hact'⟩ := (cons_mem_activePositions_func μ f ts i p').mp hact
          simp only [subtermAt_func_cons, hi, dite_true] at hg
          exact (cons_mem_activePositions_func μ f _ i p').mpr
            ⟨hi, hμ, (ih ⟨i, hi⟩ p').mpr (Or.inl ⟨hact', k', g, us, hg⟩)⟩
        · cases q with
          | nil => simp at hq
          | cons j q' =>
            rcases List.cons.inj hp with ⟨rfl, rfl⟩
            obtain ⟨hi, hμ, hact'⟩ := (cons_mem_activePositions_func μ f ts i q').mp hact
            simp only [mem_varPositions_iff, subtermAt_func_cons, hi, dite_true] at hq
            exact (cons_mem_activePositions_func μ f _ i (q' ++ u)).mpr
              ⟨hi, hμ, (ih ⟨i, hi⟩ (q' ++ u)).mpr (Or.inr ⟨q', u, x, ⟨hact', hq⟩, rfl, hu⟩)⟩

/-- Any `μ`-active position in `t.subst σ` is either a `μ`-active non-variable position of `t` or
a `μ`-active variable position of `t` extended by a `μ`-active position of the substituted term. -/
theorem activePositions_subst_cases {μ : ReplacementMap L} {t : L.Term α} {σ : α → L.Term β}
    {p : TermPos} (hp : p ∈ (t.subst σ).activePositions μ) :
    p ∈ t.activeNonVarPositions μ ∨
      ∃ q u x, q ∈ t.activeVarPositions μ x ∧ p = q ++ u ∧ u ∈ (σ x).activePositions μ :=
  (mem_activePositions_subst_iff μ t σ p).mp hp

/-- Under `ReplacementMap.top`, every valid position is active. -/
@[simp]
theorem activePositions_top (t : L.Term α) :
    t.activePositions (ReplacementMap.top L) = t.positions := by
  ext p
  induction t generalizing p with
  | var _ => cases p <;> simp
  | func f ts ih =>
    cases p with
    | nil => simp
    | cons i p' =>
      simp only [cons_mem_activePositions_func, ReplacementMap.top_apply, Set.mem_univ, true_and,
        mem_positions_iff, subtermAt_func_cons]
      refine ⟨fun ⟨hi, hp'⟩ ↦ by simpa [hi] using (ih ⟨i, hi⟩ p').mp hp', fun hp ↦ ?_⟩
      split_ifs at hp with hi
      · exact ⟨hi, (ih ⟨i, hi⟩ p').mpr hp⟩
      · simp at hp

/-- Under `ReplacementMap.top`, a term has no frozen positions. -/
@[simp]
theorem frozenPositions_top (t : L.Term α) :
    t.frozenPositions (ReplacementMap.top L) = ∅ := by
  simp [frozenPositions]

/-- Under `ReplacementMap.top`, a term has no frozen variables. -/
@[simp]
theorem frozenVars_top (t : L.Term α) :
    t.frozenVars (ReplacementMap.top L) = ∅ := by
  ext x; simp

/-- Every term is `μ`-homogeneous under `ReplacementMap.top`. -/
theorem isMuHomogeneous_top (t : L.Term α) :
    t.IsMuHomogeneous (ReplacementMap.top L) := by
  rw [isMuHomogeneous_iff, frozenVars_top]; exact Set.disjoint_empty _

/-- Substitutions agreeing on every variable occurring in `t` yield the same substituted term. -/
theorem subst_eq_of_eq_on_varPositions {t : L.Term α} {σ τ : α → L.Term β}
    (h : ∀ x, (t.varPositions x).Nonempty → σ x = τ x) :
    t.subst σ = t.subst τ := by
  induction t with
  | var x => exact h x ⟨[], by simp⟩
  | func _ ts ih =>
    simp only [subst]; congr 1; funext i
    exact ih i fun x ⟨p, hp⟩ ↦ h x ⟨i.1 :: p, by simpa using hp⟩

/-- A variable belongs to `t.varFinset` iff it occurs at some position in `t`. -/
theorem mem_varFinset_iff_varPositions_nonempty [DecidableEq α] (t : L.Term α) (x : α) :
    x ∈ t.varFinset ↔ (t.varPositions x).Nonempty := by
  induction t with
  | var y =>
    simp only [varFinset, Finset.mem_singleton]
    refine ⟨fun h ↦ h ▸ ⟨[], by simp⟩, fun ⟨p, hp⟩ ↦ ?_⟩
    cases p with
    | nil =>
      simp only [mem_varPositions_iff, subtermAt_nil, Option.some.injEq, var.injEq] at hp
      exact hp.symm
    | cons _ _ => simp at hp
  | func _ ts ih =>
    simp only [varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ let ⟨p, hp⟩ := (ih i).mp hi; ⟨i.1 :: p, by simpa using hp⟩, ?_⟩
    rintro ⟨p, hp⟩
    cases p with
    | nil => simp at hp
    | cons i p' =>
      simp only [mem_varPositions_iff, subtermAt_func_cons] at hp
      split_ifs at hp with hi
      exact ⟨⟨i, hi⟩, (ih ⟨i, hi⟩).mpr ⟨p', hp⟩⟩

/-- Substitutions agreeing on `t.varFinset` produce identical results on `t`. -/
theorem subst_eq_of_eq_on_varFinset [DecidableEq α] {t : L.Term α} {σ τ : α → L.Term β}
    (h : ∀ x ∈ t.varFinset, σ x = τ x) :
    t.subst σ = t.subst τ :=
  subst_eq_of_eq_on_varPositions fun x hx ↦
    h x ((mem_varFinset_iff_varPositions_nonempty t x).mpr hx)

/-! ### Context-sensitive propagation and substitution lifting -/

/-- A binary relation on terms is `μ`-propagating if it is preserved under replacing any
`μ`-active direct argument of a function symbol. -/
def IsMuPropagating (μ : ReplacementMap L) (rel : L.Term α → L.Term α → Prop) : Prop :=
  ∀ {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term α) (i : Fin k) (u : L.Term α),
    i ∈ μ f → rel (ts i) u → rel (Term.func f ts) (Term.func f (Function.update ts i u))

/-- Definitional equation for `Term.IsMuPropagating`. -/
theorem isMuPropagating_def (μ : ReplacementMap L) :
    (IsMuPropagating μ : (L.Term α → L.Term α → Prop) → Prop) =
      fun rel ↦ ∀ {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term α) (i : Fin k) (u : L.Term α),
        i ∈ μ f → rel (ts i) u → rel (Term.func f ts) (Term.func f (Function.update ts i u)) := rfl

/-- The reflexive-transitive closure of a `μ`-propagating relation is `μ`-propagating. -/
theorem IsMuPropagating.reflTransGen {μ : ReplacementMap L} {rel : L.Term α → L.Term α → Prop}
    (hprop : IsMuPropagating μ rel) :
    IsMuPropagating μ (Relation.ReflTransGen rel) := by
  intro _ f ts i _ hi h
  induction h with
  | refl => rw [Function.update_eq_self]
  | tail _ hbc ih =>
    refine Relation.ReflTransGen.tail ih ?_
    simpa [Function.update_idem] using hprop f (Function.update ts i _) i _ hi (by simpa using hbc)

/-- The transitive closure of a `μ`-propagating relation is `μ`-propagating. -/
theorem IsMuPropagating.transGen {μ : ReplacementMap L} {rel : L.Term α → L.Term α → Prop}
    (hprop : IsMuPropagating μ rel) :
    IsMuPropagating μ (Relation.TransGen rel) := by
  intro _ f ts i _ hi h
  induction h with
  | single hab => exact Relation.TransGen.single (hprop f ts i _ hi hab)
  | tail _ hbc ih =>
    refine Relation.TransGen.tail ih ?_
    simpa [Function.update_idem] using hprop f (Function.update ts i _) i _ hi (by simpa using hbc)

/-- A `μ`-propagating relation lifts from a subterm at any `μ`-active position `p` to the whole
term. -/
theorem replaceAt_rel_of_active {μ : ReplacementMap L} {rel : L.Term α → L.Term α → Prop}
    (hprop : IsMuPropagating μ rel) {t s u : L.Term α} {p : TermPos}
    (hp : p ∈ t.activePositions μ) (hsub : t.subtermAt p = some s) (hrel : rel s u) :
    rel t (t.replaceAt p u) := by
  induction p generalizing t with
  | nil =>
    simp only [subtermAt_nil, Option.some.injEq] at hsub
    subst hsub; simpa using hrel
  | cons i p ih =>
    cases t with
    | var x => exact absurd hp (not_cons_mem_activePositions_var μ x i p)
    | func f ts =>
      obtain ⟨hi, hμ, hp'⟩ := (cons_mem_activePositions_func μ f ts i p).mp hp
      simp only [subtermAt_func_cons, hi, dite_true] at hsub
      simp only [replaceAt_func_cons, hi, dite_true]
      exact hprop f ts ⟨i, hi⟩ _ hμ (ih hp' hsub)

private theorem not_mem_frozenVars_child {μ : ReplacementMap L} {k : ℕ} {f : L.Functions k}
    {ts : Fin k → L.Term α} {x : α} (hx : x ∉ (Term.func f ts).frozenVars μ) (i : Fin k) :
    x ∉ (ts i).frozenVars μ := by
  intro hfr
  obtain ⟨p, hp, hsub⟩ := (mem_frozenVars_iff μ (ts i) x).mp hfr
  apply hx
  refine ⟨i.1 :: p, ⟨by simpa using hp.1, fun hact ↦ ?_⟩, by simpa using hsub⟩
  exact hp.2 ((cons_mem_activePositions_func μ f ts i.1 p).mp hact).2.2

private theorem not_mem_varPositions_of_not_mem_mu {μ : ReplacementMap L} {k : ℕ}
    {f : L.Functions k} {ts : Fin k → L.Term α} {x : α}
    (hx : x ∉ (Term.func f ts).frozenVars μ) {i : Fin k} (hi : i ∉ μ f)
    {p : TermPos} (hp : p ∈ (ts i).varPositions x) : False := by
  rw [mem_varPositions_iff] at hp
  apply hx
  refine ⟨i.1 :: p, ⟨by simp [hp], fun hact ↦ ?_⟩, by simpa using hp⟩
  exact hi ((cons_mem_activePositions_func μ f ts i.1 p).mp hact).2.1

private theorem func_reflTransGen_of_forall {μ : ReplacementMap L}
    {rel : L.Term β → L.Term β → Prop} (hprop : IsMuPropagating μ rel)
    {k : ℕ} (f : L.Functions k) (us vs : Fin k → L.Term β)
    (hact : ∀ i : Fin k, i ∈ μ f → Relation.ReflTransGen rel (us i) (vs i))
    (hfrz : ∀ i : Fin k, i ∉ μ f → us i = vs i) :
    Relation.ReflTransGen rel (Term.func f us) (Term.func f vs) := by
  classical
  have haux : ∀ n ≤ k,
      Relation.ReflTransGen rel (Term.func f us)
        (Term.func f (fun j ↦ if j.1 < n then vs j else us j)) := by
    intro n hn
    induction n with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ m ih =>
      let j₀ : Fin k := ⟨m, Nat.lt_of_succ_le hn⟩
      let ws : Fin k → L.Term β := fun j ↦ if j.1 < m then vs j else us j
      have hih := ih (Nat.le_of_succ_le hn)
      have hupd : (fun j : Fin k ↦ if j.1 < m + 1 then vs j else us j) =
          Function.update ws j₀ (vs j₀) := by
        funext j
        by_cases hj : j = j₀
        · subst hj; simp [j₀]
        · rw [Function.update_of_ne hj]
          have hne : j.1 ≠ m := fun hval ↦ hj (Fin.ext hval)
          simp only [ws, Nat.lt_succ_iff]
          by_cases hlt : j.1 < m
          · simp [hlt, Nat.le_of_lt hlt]
          · have hnotle : ¬ j.1 ≤ m := fun hle ↦ hlt (Nat.lt_of_le_of_ne hle hne)
            simp [hlt, hnotle]
      rw [hupd]
      by_cases hμ : j₀ ∈ μ f
      · have hws : ws j₀ = us j₀ := by simp [ws, j₀]
        exact Relation.ReflTransGen.trans hih
          (hprop.reflTransGen f ws j₀ (vs j₀) hμ (hws.symm ▸ hact j₀ hμ))
      · have heq : vs j₀ = ws j₀ := by simp [ws, j₀, hfrz j₀ hμ]
        rw [heq, Function.update_eq_self]; exact hih
  simpa using haux k (le_refl k)

/-- If `x` does not occur at any `μ`-frozen position of `t`, then a reflexive-transitive `rel`-step
on `σ x` lifts along `t.subst` whenever `rel` is `μ`-propagating. -/
theorem subst_reflTransGen_of_not_frozen {μ : ReplacementMap L}
    {rel : L.Term β → L.Term β → Prop} (hprop : IsMuPropagating μ rel)
    {t : L.Term α} {x : α} (hx : x ∉ t.frozenVars μ)
    {σ σ' : α → L.Term β} (hrel : Relation.ReflTransGen rel (σ x) (σ' x))
    (heq : ∀ y ≠ x, σ y = σ' y) :
    Relation.ReflTransGen rel (t.subst σ) (t.subst σ') := by
  classical
  induction t with
  | var y =>
    by_cases hy : y = x
    · subst hy; exact hrel
    · rw [subst, subst, heq y hy]
  | func f ts ih =>
    simp only [subst]
    refine func_reflTransGen_of_forall hprop f _ _
      (fun i _ ↦ ih i (not_mem_frozenVars_child hx i))
      (fun i hi ↦ subst_eq_of_eq_on_varPositions fun y ⟨p, hp⟩ ↦ ?_)
    by_cases hy : y = x
    · subst hy; exact absurd hp (not_mem_varPositions_of_not_mem_mu hx hi)
    · exact heq y hy

/-- If `x` occurs at a `μ`-active position and at no `μ`-frozen position of `t`, then a positive
transitive `rel`-step on `σ x` lifts to a positive transitive step along `t.subst`. -/
theorem subst_transGen_of_active {μ : ReplacementMap L}
    {rel : L.Term β → L.Term β → Prop} (hprop : IsMuPropagating μ rel)
    {t : L.Term α} {x : α} (hx_act : x ∈ t.activeVars μ) (hx_nf : x ∉ t.frozenVars μ)
    {σ σ' : α → L.Term β} (hrel : Relation.TransGen rel (σ x) (σ' x))
    (heq : ∀ y ≠ x, σ y = σ' y) :
    Relation.TransGen rel (t.subst σ) (t.subst σ') := by
  classical
  induction t with
  | var y =>
    obtain ⟨p, _, hp⟩ := (mem_activeVars_iff μ (Term.var y) x).mp hx_act
    cases p with
    | nil =>
      simp only [mem_varPositions_iff, subtermAt_nil, Option.some.injEq, var.injEq] at hp
      subst hp; exact hrel
    | cons _ _ => simp at hp
  | @func k f ts ih =>
    obtain ⟨p, hact, hsub⟩ := (mem_activeVars_iff μ (Term.func f ts) x).mp hx_act
    cases p with
    | nil => simp at hsub
    | cons i p' =>
      obtain ⟨hi, hμ, hp'⟩ := (cons_mem_activePositions_func μ f ts i p').mp hact
      simp only [mem_varPositions_iff, subtermAt_func_cons, hi, dite_true] at hsub
      let j₀ : Fin k := ⟨i, hi⟩
      have hstep₁ : Relation.TransGen rel
          (Term.func f (fun j ↦ (ts j).subst σ))
          (Term.func f (Function.update (fun j ↦ (ts j).subst σ) j₀ ((ts j₀).subst σ'))) :=
        hprop.transGen f _ j₀ _ hμ (ih j₀ ⟨p', hp', hsub⟩ (not_mem_frozenVars_child hx_nf j₀))
      have hstep₂ : Relation.ReflTransGen rel
          (Term.func f (Function.update (fun j ↦ (ts j).subst σ) j₀ ((ts j₀).subst σ')))
          (Term.func f (fun j ↦ (ts j).subst σ')) := by
        refine func_reflTransGen_of_forall hprop f _ _ (fun j _ ↦ ?_) (fun j hj ↦ ?_)
        · by_cases hjj₀ : j = j₀
          · subst hjj₀; rw [Function.update_self]
          · rw [Function.update_of_ne hjj₀]
            exact subst_reflTransGen_of_not_frozen hprop (not_mem_frozenVars_child hx_nf j)
              hrel.to_reflTransGen heq
        · have hne : j ≠ j₀ := fun h ↦ hj (h ▸ hμ)
          rw [Function.update_of_ne hne]
          refine subst_eq_of_eq_on_varPositions fun y ⟨q, hq⟩ ↦ ?_
          by_cases hy : y = x
          · subst hy; exact absurd hq (not_mem_varPositions_of_not_mem_mu hx_nf hj)
          · exact heq y hy
      simpa [subst] using Relation.TransGen.trans_left hstep₁ hstep₂

/-- If `x` occurs uniquely in `t` at position `p`, then replacing position `p` in `t.subst σ` by
`u` yields `t.subst (Function.update σ x u)`. -/
theorem subst_replaceAt_eq_of_unique_var [DecidableEq α] {t : L.Term α} {p : TermPos} {x : α}
    (hp : t.subtermAt p = some (Term.var x))
    (huniq : ∀ q, t.subtermAt q = some (Term.var x) → q = p)
    (σ : α → L.Term β) (u : L.Term β) :
    (t.subst σ).replaceAt p u = t.subst (Function.update σ x u) := by
  induction t generalizing p with
  | var y =>
    cases p with
    | nil =>
      simp only [subtermAt_nil, Option.some.injEq, var.injEq] at hp
      subst hp; simp
    | cons _ _ => simp at hp
  | func f ts ih =>
    cases p with
    | nil => simp at hp
    | cons i p' =>
      simp only [subtermAt_func_cons] at hp
      split_ifs at hp with hi
      simp only [subst, replaceAt_func_cons, hi, dite_true]
      congr 1; funext j
      by_cases hj : j = ⟨i, hi⟩
      · subst hj
        simpa only [Function.update_self] using
          ih ⟨i, hi⟩ hp fun q hq ↦ (List.cons.inj (huniq (i :: q) (by simpa [hi] using hq))).2
      · rw [Function.update_of_ne hj]
        refine subst_eq_of_eq_on_varPositions fun y ⟨q, hq⟩ ↦ ?_
        by_cases hy : y = x
        · subst hy
          rw [mem_varPositions_iff] at hq
          exact absurd (Fin.ext (List.cons.inj (huniq (j.1 :: q) (by simpa using hq))).1) hj
        · simp [Function.update_of_ne hy]

/-- In a `μ`-linear and `μ`-homogeneous term `t`, replacing a `μ`-active occurrence `p` of `x` in
`t.subst σ` by `u` agrees with updating `σ` at `x` to `u`. -/
theorem subst_replaceAt_eq_of_unique_varPos [DecidableEq α] {μ : ReplacementMap L}
    {t : L.Term α} {p : TermPos} {x : α} {σ σ' : α → L.Term β} {u : L.Term β}
    (hlin : t.IsMuLinear μ) (hhom : t.IsMuHomogeneous μ)
    (hp : p ∈ t.activeVarPositions μ x) (hσ' : σ' = Function.update σ x u) :
    (t.subst σ).replaceAt p u = t.subst σ' := by
  subst hσ'
  refine subst_replaceAt_eq_of_unique_var hp.2 (fun q hq ↦ ?_) σ u
  classical
  by_cases hact : q ∈ t.activePositions μ
  · exact hlin x q p ⟨hact, hq⟩ hp
  · exact absurd ⟨q, ⟨by simp [hq], hact⟩, hq⟩ (Set.disjoint_left.mp hhom ⟨p, hp⟩)

/-! ### Sharpness and non-vacuity examples -/

/-- Every term is `μ`-linear under `ReplacementMap.bot`, because only the root position is active.
-/
theorem isMuLinear_bot (t : L.Term α) : t.IsMuLinear (ReplacementMap.bot L) := by
  intro x p q hp hq
  have hnil : ∀ r ∈ t.activePositions (ReplacementMap.bot L), r = [] := by
    intro r hr
    cases r with
    | nil => rfl
    | cons i r' =>
      cases t with
      | var y => exact absurd hr (not_cons_mem_activePositions_var _ y i r')
      | func f ts =>
        obtain ⟨_, hμ, _⟩ := (cons_mem_activePositions_func _ f ts i r').mp hr
        simp at hμ
  rw [hnil p hp.1, hnil q hq.1]

/-- A binary application repeating the same variable in both arguments is not linear. -/
theorem not_isLinear_func_dup (f : L.Functions 2) (x : α) :
    ¬ (Term.func f ![Term.var x, Term.var x]).IsLinear := by
  intro hlin
  have h0 : [0] ∈ (Term.func f ![Term.var x, Term.var x]).activeVarPositions
      (ReplacementMap.top L) x := by simp [activeVarPositions]
  have h1 : [1] ∈ (Term.func f ![Term.var x, Term.var x]).activeVarPositions
      (ReplacementMap.top L) x := by simp [activeVarPositions]
  have heq := hlin x [0] [1] h0 h1
  simp at heq

/-- There exists a concrete signature and term that is `μ`-linear under `ReplacementMap.bot` yet
not linear. -/
theorem exists_isMuLinear_bot_not_isLinear :
    ∃ (L : Language.{0, 0}) (t : L.Term Unit),
      t.IsMuLinear (ReplacementMap.bot L) ∧ ¬ t.IsLinear := by
  let L : Language.{0, 0} := ⟨fun n ↦ PLift (n = 2), fun _ ↦ PEmpty⟩
  let f : L.Functions 2 := ⟨rfl⟩
  exact ⟨L, Term.func f ![Term.var (), Term.var ()], isMuLinear_bot _, not_isLinear_func_dup f ()⟩

/-- There exists a concrete signature, replacement map `μ`, and term that is `μ`-linear yet fails
to be `μ`-homogeneous (having one active and one frozen occurrence of the same variable). -/
theorem exists_isMuLinear_not_isMuHomogeneous :
    ∃ (L : Language.{0, 0}) (μ : ReplacementMap L) (t : L.Term Unit),
      t.IsMuLinear μ ∧ ¬ t.IsMuHomogeneous μ := by
  let L : Language.{0, 0} := ⟨fun n ↦ PLift (n = 2), fun _ ↦ PEmpty⟩
  let μ : ReplacementMap L := fun _ ↦ {i | i.1 = 0}
  let f : L.Functions 2 := ⟨rfl⟩
  let t : L.Term Unit := Term.func f ![Term.var (), Term.var ()]
  refine ⟨L, μ, t, ?_, ?_⟩
  · intro x p q hp hq
    have hEqZero : ∀ r ∈ t.activeVarPositions μ x, r = [0] := by
      intro r hr
      cases r with
      | nil => simp [t] at hr
      | cons i r' =>
        obtain ⟨hact, _⟩ := hr
        obtain ⟨hi, hμ, hr'⟩ := (cons_mem_activePositions_func μ f _ i r').mp hact
        have hi0 : i = 0 := hμ
        subst hi0
        cases r' with
        | nil => rfl
        | cons j r'' => exact absurd hr' (not_cons_mem_activePositions_var μ () j r'')
    rw [hEqZero p hp, hEqZero q hq]
  · intro hhom
    have hact : () ∈ t.activeVars μ :=
      ⟨[0], (cons_mem_activePositions_func μ f _ 0 []).mpr
        ⟨by decide, rfl, nil_mem_activePositions μ _⟩, by simp [t]⟩
    have hfrz : () ∈ t.frozenVars μ :=
      ⟨[1], ⟨by simp [t], fun h ↦ by
        obtain ⟨_, hμ, _⟩ := (cons_mem_activePositions_func μ f _ 1 []).mp h
        simp [μ] at hμ⟩, by simp [t]⟩
    exact Set.disjoint_left.mp hhom hact hfrz

end Term

end FirstOrder.Language
