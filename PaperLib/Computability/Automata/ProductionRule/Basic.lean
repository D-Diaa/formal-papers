module

public import PaperLib.Computability.Automata.GeneratingSeries
public import Mathlib.Computability.ContextFreeGrammar

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.GetD
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Common
import Mathlib.Tactic.Use

/-!
# Right-Linear Regular Grammars and Chomsky–Schützenberger Systems

Foundational theory of right-linear regular grammars (`ProductionRule`, `RegularGrammar`),
one-step and multi-step derivations (`RegularGrammar.Yields`, `RegularGrammar.Derivation`,
`RegularGrammar.Derives`), generated languages (`RegularGrammar.languageFrom`,
`RegularGrammar.language`), unambiguity and reachability (`RegularGrammar.IsUnambiguous`,
`RegularGrammar.IsReachable`), equivalence with `ContextFreeGrammar`, automaton-to-grammar
constructions (`dfaToGrammar`, `dfaTrimmedGrammar`), and the Chomsky–Schützenberger linear
generating-series equations (`chomsky_schutzenberger_regular`,
`chomsky_schutzenberger_regular_pairs`, `intGeneratingSeries_dfaTrimmedGrammar_languageFrom`),
proved under standard Lean axioms.

## Main declarations

- `ProductionRule`, `ProductionRule.lhsVar`, `ProductionRule.rhsSymbols`,
  `ProductionRule.toContextFreeRule`: right-linear production rules `A → a B` and `A → ε` and
  their embedding into `ContextFreeRule`.
- `termStr`, `nonterminal_notMem_termStr`: embedding of terminal words `List α` into
  `List (Symbol α V)`.
- `RegularGrammar`, `RegularGrammar.Yields`, `RegularGrammar.Derivation`, `RegularGrammar.Derives`,
  `RegularGrammar.languageFrom`, `RegularGrammar.language`, `RegularGrammar.IsUnambiguous`,
  `RegularGrammar.IsReachable`, `RegularGrammar.toContextFreeGrammar`,
  `RegularGrammar.language_eq_toContextFreeGrammar`: right-linear regular grammars, derivation
  structure, deterministic unambiguity (`RegularGrammar.isUnambiguous_of_deterministic`), and
  language preservation into `ContextFreeGrammar`.
- `dfaToGrammar`, `languageFrom_dfaToGrammar`, `language_dfaToGrammar`,
  `exists_regularGrammar_of_isRegular`, `dfaTrimmedGrammar`, `languageFrom_dfaTrimmedGrammar`,
  `language_dfaTrimmedGrammar`, `isUnambiguous_dfaTrimmedGrammar`,
  `isReachable_dfaTrimmedGrammar_iff`: canonical and sink-trimmed DFA-to-grammar constructions.
- `coeff_zero_intGeneratingSeries_languageFrom`, `coeff_succ_intGeneratingSeries_languageFrom`,
  `chomsky_schutzenberger_regular_pairs`, `chomsky_schutzenberger_regular`,
  `intGeneratingSeries_dfaTrimmedGrammar_languageFrom`: Chomsky–Schützenberger linear systems
  for univariate integer length generating series `Language.intGeneratingSeries`.
-/

public section

/-! ### Production Rules and Terminal Embeddings -/

/-- Production rule of a right-linear regular grammar: either `A → a B` or `A → ε`. -/
inductive ProductionRule (V α : Type*) : Type _
  | step (lhs : V) (term : α) (rhs : V)
  | eps (lhs : V)
  deriving DecidableEq

namespace ProductionRule

variable {V α : Type*}

/-- Left-hand nonterminal variable of a production rule. -/
@[expose]
def lhsVar : ProductionRule V α → V
  | .step A _ _ => A
  | .eps A => A

@[simp, grind =]
theorem lhsVar_step (A : V) (a : α) (B : V) :
    (ProductionRule.step A a B).lhsVar = A := rfl

@[simp, grind =]
theorem lhsVar_eps (A : V) :
    (ProductionRule.eps (α := α) A).lhsVar = A := rfl

/-- Right-hand symbol string in `(α ⊕ V)*` of a production rule. -/
@[expose]
def rhsSymbols : ProductionRule V α → List (Symbol α V)
  | .step _ a B => [Symbol.terminal a, Symbol.nonterminal B]
  | .eps _ => []

@[simp, grind =]
theorem rhsSymbols_step (A : V) (a : α) (B : V) :
    (ProductionRule.step A a B).rhsSymbols = [Symbol.terminal a, Symbol.nonterminal B] := rfl

@[simp, grind =]
theorem rhsSymbols_eps (A : V) :
    (ProductionRule.eps (α := α) A).rhsSymbols = [] := rfl

/-- Embeds a right-linear production rule into `ContextFreeRule α V`. -/
@[expose]
def toContextFreeRule (r : ProductionRule V α) : ContextFreeRule α V where
  input := r.lhsVar
  output := r.rhsSymbols

@[simp, grind =]
theorem toContextFreeRule_input (r : ProductionRule V α) :
    r.toContextFreeRule.input = r.lhsVar := rfl

@[simp, grind =]
theorem toContextFreeRule_output (r : ProductionRule V α) :
    r.toContextFreeRule.output = r.rhsSymbols := rfl

end ProductionRule

/-- Embeds a terminal word `x : List α` into `List (Symbol α V)`. -/
@[expose]
def termStr {α : Type*} (V : Type*) (x : List α) : List (Symbol α V) :=
  x.map Symbol.terminal

theorem termStr_def {α : Type*} (V : Type*) (x : List α) :
    termStr V x = x.map Symbol.terminal := rfl

@[simp, grind =]
theorem termStr_nil {α : Type*} (V : Type*) : termStr V ([] : List α) = [] := rfl

@[simp, grind =]
theorem termStr_cons {α : Type*} (V : Type*) (a : α) (x : List α) :
    termStr V (a :: x) = Symbol.terminal a :: termStr V x := rfl

@[simp, grind =]
theorem termStr_append {α : Type*} (V : Type*) (x y : List α) :
    termStr V (x ++ y) = termStr V x ++ termStr V y := by
  simp [termStr_def]

@[simp, grind =]
theorem length_termStr {α : Type*} (V : Type*) (x : List α) :
    (termStr V x).length = x.length := by
  simp [termStr_def]

theorem termStr_injective {α : Type*} (V : Type*) :
    Function.Injective (termStr (α := α) V) :=
  List.map_injective_iff.mpr fun _ _ h ↦ Symbol.terminal.inj h

@[simp, grind =]
theorem termStr_inj {α : Type*} {V : Type*} {x y : List α} :
    termStr V x = termStr V y ↔ x = y :=
  (termStr_injective V).eq_iff

@[simp]
theorem nonterminal_notMem_termStr {α V : Type*} (x : List α) (A : V) :
    Symbol.nonterminal A ∉ termStr V x := by
  rw [termStr_def]
  simp

/-! ### Right-Linear Regular Grammars and Derivations -/

/-- A right-linear regular grammar `C = (V, α, rules, start)` with finite rule set `rules` and
start variable `start : V`. -/
structure RegularGrammar (V α : Type*) where
  /-- Finite set of production rules `A → a B` and `A → ε`. -/
  rules : Finset (ProductionRule V α)
  /-- Start variable `S ∈ V`. -/
  start : V

namespace RegularGrammar

section GrammarAPI

variable {V α : Type*}

/-- One-step yield relation `x A ⇒ x α` for `x ∈ α*` and `(A → α) ∈ C.rules`. -/
inductive Yields (C : RegularGrammar V α) : List (Symbol α V) → List (Symbol α V) → Prop
  | intro (x : List α) (r : ProductionRule V α) (hr : r ∈ C.rules) :
      C.Yields (termStr V x ++ [Symbol.nonterminal r.lhsVar]) (termStr V x ++ r.rhsSymbols)

/-- Explicit derivation path `s₀ ⇒ s₁ ⇒ ⋯ ⇒ sₖ` in a regular grammar `C`. -/
inductive Derivation (C : RegularGrammar V α) : List (Symbol α V) → List (Symbol α V) → Type _
  | refl (s : List (Symbol α V)) : C.Derivation s s
  | step {s₁ s₂ s₃ : List (Symbol α V)} (h : C.Yields s₁ s₂) (d : C.Derivation s₂ s₃) :
      C.Derivation s₁ s₃

/-- Reflexive-transitive derivability relation `s ⇒* t` in `C`. -/
def Derives (C : RegularGrammar V α) (s t : List (Symbol α V)) : Prop :=
  Nonempty (C.Derivation s t)

theorem derives_def (C : RegularGrammar V α) (s t : List (Symbol α V)) :
    C.Derives s t = Nonempty (C.Derivation s t) := by
  unfold Derives
  rfl

theorem derives_iff {C : RegularGrammar V α} {s t : List (Symbol α V)} :
    C.Derives s t ↔ Nonempty (C.Derivation s t) := by
  rw [derives_def]

/-- The language of terminal words derivable from variable `A : V` in `C`. -/
def languageFrom (C : RegularGrammar V α) (A : V) : Language α :=
  {x : List α | C.Derives [Symbol.nonterminal A] (termStr V x)}

theorem languageFrom_def (C : RegularGrammar V α) (A : V) :
    C.languageFrom A = {x : List α | C.Derives [Symbol.nonterminal A] (termStr V x)} := by
  unfold languageFrom
  rfl

@[simp, grind =]
theorem mem_languageFrom_iff {C : RegularGrammar V α} {A : V} {x : List α} :
    x ∈ C.languageFrom A ↔ C.Derives [Symbol.nonterminal A] (termStr V x) := by
  rw [languageFrom_def]
  rfl

/-- The language generated by `C` from its start variable `C.start`. -/
def language (C : RegularGrammar V α) : Language α :=
  C.languageFrom C.start

theorem language_def (C : RegularGrammar V α) :
    C.language = C.languageFrom C.start := by
  unfold language
  rfl

@[simp, grind =]
theorem mem_language_iff {C : RegularGrammar V α} {x : List α} :
    x ∈ C.language ↔ C.Derives [Symbol.nonterminal C.start] (termStr V x) := by
  rw [language_def, mem_languageFrom_iff]

/-- A regular grammar `C` is unambiguous if every terminal word `x ∈ C.language` has a unique
derivation from the start symbol `C.start`. -/
def IsUnambiguous (C : RegularGrammar V α) : Prop :=
  ∀ x ∈ C.language, Subsingleton (C.Derivation [Symbol.nonterminal C.start] (termStr V x))

theorem isUnambiguous_def (C : RegularGrammar V α) :
    C.IsUnambiguous =
      ∀ x ∈ C.language, Subsingleton (C.Derivation [Symbol.nonterminal C.start] (termStr V x)) := by
  unfold IsUnambiguous
  rfl

theorem isUnambiguous_iff {C : RegularGrammar V α} :
    C.IsUnambiguous ↔
      ∀ x ∈ C.language, Subsingleton (C.Derivation [Symbol.nonterminal C.start] (termStr V x)) := by
  rw [isUnambiguous_def]

/-- A variable `A : V` is reachable in `C` if some string `s ∈ (α ⊕ V)*` containing `A` can be
derived from `C.start`. -/
def IsReachable (C : RegularGrammar V α) (A : V) : Prop :=
  ∃ s : List (Symbol α V), Symbol.nonterminal A ∈ s ∧ C.Derives [Symbol.nonterminal C.start] s

theorem isReachable_def (C : RegularGrammar V α) (A : V) :
    C.IsReachable A =
      ∃ s : List (Symbol α V),
        Symbol.nonterminal A ∈ s ∧ C.Derives [Symbol.nonterminal C.start] s := by
  unfold IsReachable
  rfl

theorem isReachable_iff {C : RegularGrammar V α} {A : V} :
    C.IsReachable A ↔
      ∃ s : List (Symbol α V),
        Symbol.nonterminal A ∈ s ∧ C.Derives [Symbol.nonterminal C.start] s := by
  rw [isReachable_def]

end GrammarAPI

section DerivationStructure

variable {V α : Type*}

private lemma termStr_append_nonterminal_ne_termStr (p x : List α) (A : V) :
    termStr V p ++ [Symbol.nonterminal A] ≠ termStr V x := by
  intro h
  have hmem : Symbol.nonterminal A ∈ termStr V x := by
    rw [← h]
    simp
  exact nonterminal_notMem_termStr x A hmem

/-- A pure terminal string `termStr V x` admits no outgoing one-step yield in `C`. -/
theorem not_yields_termStr {C : RegularGrammar V α} (x : List α) (t : List (Symbol α V)) :
    ¬ C.Yields (termStr V x) t := by
  intro h
  generalize hs : termStr V x = s at h
  cases h with
  | intro x' r _ =>
    exact termStr_append_nonterminal_ne_termStr x' x r.lhsVar hs.symm

/-- Characterization of one-step yields from `termStr V x ++ [Symbol.nonterminal A]`. -/
theorem yields_termStr_nonterminal_iff {C : RegularGrammar V α} {x : List α} {A : V}
    {t : List (Symbol α V)} :
    C.Yields (termStr V x ++ [Symbol.nonterminal A]) t ↔
      (ProductionRule.eps A ∈ C.rules ∧ t = termStr V x) ∨
        ∃ (a : α) (B : V),
          ProductionRule.step A a B ∈ C.rules ∧
            t = termStr V (x ++ [a]) ++ [Symbol.nonterminal B] := by
  constructor
  · intro h
    generalize hs : termStr V x ++ [Symbol.nonterminal A] = s at h
    cases h with
    | intro x' r hr =>
      have h1 : termStr V x' = termStr V x := List.append_inj_left' hs.symm rfl
      have h2 : ([Symbol.nonterminal r.lhsVar] : List (Symbol α V)) = [Symbol.nonterminal A] :=
        List.append_inj_right' hs.symm rfl
      have hx : x' = x := termStr_inj.mp h1
      have hlhs : r.lhsVar = A := Symbol.nonterminal.inj (List.singleton_injective h2)
      subst hx
      cases r with
      | eps A' =>
        simp only [ProductionRule.lhsVar_eps] at hlhs
        subst hlhs
        exact Or.inl ⟨hr, by simp⟩
      | step A' a B =>
        simp only [ProductionRule.lhsVar_step] at hlhs
        subst hlhs
        refine Or.inr ⟨a, B, hr, ?_⟩
        simp [List.append_assoc]
  · rintro (⟨hr, rfl⟩ | ⟨a, B, hr, rfl⟩)
    · simpa using Yields.intro x (ProductionRule.eps A) hr
    · simpa [List.append_assoc] using Yields.intro x (ProductionRule.step A a B) hr

/-- Characterization of one-step yields from a single variable `[Symbol.nonterminal A]`. -/
theorem yields_singleton_nonterminal_iff {C : RegularGrammar V α} {A : V}
    {t : List (Symbol α V)} :
    C.Yields [Symbol.nonterminal A] t ↔
      (ProductionRule.eps A ∈ C.rules ∧ t = []) ∨
        ∃ (a : α) (B : V),
          ProductionRule.step A a B ∈ C.rules ∧
            t = [Symbol.terminal a, Symbol.nonterminal B] := by
  simpa using yields_termStr_nonterminal_iff (C := C) (x := []) (A := A) (t := t)

/-- Left-concatenating a terminal word `w` preserves one-step yields. -/
theorem Yields.prependTerm {C : RegularGrammar V α} (w : List α) {s t : List (Symbol α V)}
    (h : C.Yields s t) : C.Yields (termStr V w ++ s) (termStr V w ++ t) := by
  cases h with
  | intro x r hr =>
    have h1 : termStr V w ++ (termStr V x ++ [Symbol.nonterminal r.lhsVar]) =
        termStr V (w ++ x) ++ [Symbol.nonterminal r.lhsVar] := by
      simp [List.append_assoc]
    have h2 : termStr V w ++ (termStr V x ++ r.rhsSymbols) =
        termStr V (w ++ x) ++ r.rhsSymbols := by
      simp [List.append_assoc]
    rw [h1, h2]
    exact Yields.intro (w ++ x) r hr

private lemma exists_of_yields_prependTerm {C : RegularGrammar V α} (w : List α)
    {s u : List (Symbol α V)} (h : C.Yields (termStr V w ++ s) u) :
    ∃ t : List (Symbol α V), u = termStr V w ++ t ∧ C.Yields s t := by
  generalize hs : termStr V w ++ s = lhs at h
  cases h with
  | intro z r hr =>
    have hwz : w.length ≤ z.length := by
      by_contra hlt
      push Not at hlt
      have hget1 : (termStr V w ++ s)[z.length]? = some (Symbol.terminal (w[z.length])) := by
        rw [List.getElem?_append_left (by simp [hlt])]
        simp [termStr_def, hlt]
      have hget2 : (termStr V z ++ [Symbol.nonterminal r.lhsVar])[z.length]? =
          some (Symbol.nonterminal r.lhsVar) := by
        rw [List.getElem?_append_right (by simp)]
        simp
      rw [hs] at hget1
      have heq := Option.some.inj (hget1.symm.trans hget2)
      cases heq
    have hz : z = z.take w.length ++ z.drop w.length := (List.take_append_drop w.length z).symm
    have hlen : (termStr V w).length = (termStr V (z.take w.length)).length := by
      simp [Nat.min_eq_left hwz]
    have hsplit : termStr V w ++ s =
        termStr V (z.take w.length) ++
          (termStr V (z.drop w.length) ++ [Symbol.nonterminal r.lhsVar]) := by
      simpa [← termStr_append, ← List.append_assoc, ← hz] using hs
    obtain ⟨hw_eq, hs_eq⟩ := List.append_inj hsplit hlen
    have hw_take : w = z.take w.length := termStr_inj.mp hw_eq
    refine ⟨termStr V (z.drop w.length) ++ r.rhsSymbols, ?_, ?_⟩
    · conv_lhs => rw [hz, ← hw_take]
      simp [List.append_assoc]
    · rw [hs_eq]
      exact Yields.intro (z.drop w.length) r hr

/-- Every derivation between distinct strings decomposes into an initial `Yields` step followed by
a continuation derivation. -/
theorem Derivation.exists_step_of_ne {C : RegularGrammar V α} {s₁ s₃ : List (Symbol α V)}
    (hne : s₁ ≠ s₃) (d : C.Derivation s₁ s₃) :
    ∃ (m : List (Symbol α V)) (h : C.Yields s₁ m) (d' : C.Derivation m s₃),
      d = .step h d' := by
  cases d with
  | refl _ => exact absurd rfl hne
  | step h d' => exact ⟨_, h, d', rfl⟩

private lemma Derivation.eq_refl_of_forall_not_yields {C : RegularGrammar V α}
    {s : List (Symbol α V)} (hn : ∀ u, ¬ C.Yields s u) (d : C.Derivation s s) :
    d = .refl s := by
  cases d with
  | refl _ => rfl
  | step h _ => exact absurd h (hn _)

/-- Prepending a terminal word `w` functorially extends derivations in `C`. -/
def Derivation.prependTerm {C : RegularGrammar V α} (w : List α) :
    ∀ {s t : List (Symbol α V)},
      C.Derivation s t → C.Derivation (termStr V w ++ s) (termStr V w ++ t)
  | _, _, .refl s => .refl (termStr V w ++ s)
  | _, _, .step h d => .step (h.prependTerm w) (d.prependTerm w)

/-- Concatenation (transitivity) of derivations in `C`. -/
def Derivation.trans {C : RegularGrammar V α} :
    ∀ {s₁ s₂ s₃ : List (Symbol α V)},
      C.Derivation s₁ s₂ → C.Derivation s₂ s₃ → C.Derivation s₁ s₃
  | _, _, _, .refl _, d₂ => d₂
  | _, _, _, .step h d₁, d₂ => .step h (d₁.trans d₂)

/-- Intermediate state reached after the first step of a derivation (or `s` for `.refl s`). -/
@[expose]
def Derivation.nextState {C : RegularGrammar V α} :
    ∀ {s t : List (Symbol α V)}, C.Derivation s t → List (Symbol α V)
  | _, _, .refl s => s
  | _, _, .step (s₂ := s₂) _ _ => s₂

@[simp]
theorem Derivation.nextState_refl {C : RegularGrammar V α} (s : List (Symbol α V)) :
    (Derivation.refl (C := C) s).nextState = s := rfl

@[simp]
theorem Derivation.nextState_step {C : RegularGrammar V α} {s₁ s₂ s₃ : List (Symbol α V)}
    (h : C.Yields s₁ s₂) (d : C.Derivation s₂ s₃) :
    (Derivation.step h d).nextState = s₂ := rfl

/-- Left-concatenating a fixed derivation `d₀` is injective on continuation derivations. -/
theorem Derivation.trans_left_injective {C : RegularGrammar V α} {s₁ s₂ s₃ : List (Symbol α V)}
    (d₀ : C.Derivation s₁ s₂) :
    Function.Injective (Derivation.trans d₀ : C.Derivation s₂ s₃ → C.Derivation s₁ s₃) := by
  induction d₀ with
  | refl _ =>
    intro d₁ d₂ h
    exact h
  | step _ _ ih =>
    intro d₁ d₂ h
    have htail : _ = _ := eq_of_heq (Derivation.step.inj h).2
    exact ih htail

/-- `Derivation.prependTerm w` is injective on derivations with fixed endpoints. -/
theorem Derivation.prependTerm_injective {C : RegularGrammar V α} (w : List α)
    {s t : List (Symbol α V)} :
    Function.Injective
      (Derivation.prependTerm w :
        C.Derivation s t → C.Derivation (termStr V w ++ s) (termStr V w ++ t)) := by
  intro d₁
  induction d₁ with
  | refl _ =>
    intro d₂ h
    cases d₂ with
    | refl _ => rfl
    | step _ _ =>
      dsimp only [Derivation.prependTerm] at h
      nomatch h
  | @step s₁ m₁ s₃ h₁ d₁' ih =>
    intro d₂ h
    cases d₂ with
    | refl _ =>
      dsimp only [Derivation.prependTerm] at h
      nomatch h
    | @step _ m₂ _ h₂ d₂' =>
      have hm_app : termStr V w ++ m₁ = termStr V w ++ m₂ :=
        congrArg Derivation.nextState h
      have hm : m₁ = m₂ := List.append_cancel_left hm_app
      subst hm
      have hh : h₁ = h₂ := Subsingleton.elim h₁ h₂
      subst hh
      have hd : d₁'.prependTerm w = d₂'.prependTerm w :=
        eq_of_heq (Derivation.step.inj h).2
      exact congrArg (Derivation.step h₁) (ih hd)

/-- Prepending a terminal word `w` preserves derivability. -/
theorem Derives.prependTerm {C : RegularGrammar V α} (w : List α) {s t : List (Symbol α V)}
    (h : C.Derives s t) : C.Derives (termStr V w ++ s) (termStr V w ++ t) := by
  rcases derives_iff.mp h with ⟨d⟩
  exact derives_iff.mpr ⟨d.prependTerm w⟩

/-- Derivability in `C` is transitive. -/
theorem Derives.trans {C : RegularGrammar V α} {s₁ s₂ s₃ : List (Symbol α V)}
    (h₁ : C.Derives s₁ s₂) (h₂ : C.Derives s₂ s₃) : C.Derives s₁ s₃ := by
  rcases derives_iff.mp h₁ with ⟨d₁⟩
  rcases derives_iff.mp h₂ with ⟨d₂⟩
  exact derives_iff.mpr ⟨d₁.trans d₂⟩

private lemma exists_of_derives_prependTerm_aux {C : RegularGrammar V α} (w : List α)
    {lhs u : List (Symbol α V)} (d : C.Derivation lhs u) :
    ∀ {s : List (Symbol α V)}, lhs = termStr V w ++ s →
      ∃ t : List (Symbol α V), u = termStr V w ++ t ∧ C.Derives s t := by
  induction d with
  | refl _ =>
    intro s hs
    exact ⟨s, hs, derives_iff.mpr ⟨.refl s⟩⟩
  | step hy _ ih =>
    intro s hs
    rw [hs] at hy
    obtain ⟨m, rfl, hym⟩ := exists_of_yields_prependTerm w hy
    obtain ⟨t, rfl, hmt⟩ := ih rfl
    exact ⟨t, rfl, Derives.trans (derives_iff.mpr ⟨.step hym (.refl m)⟩) hmt⟩

private lemma exists_of_derives_prependTerm {C : RegularGrammar V α} (w : List α)
    {s u : List (Symbol α V)} (h : C.Derives (termStr V w ++ s) u) :
    ∃ t : List (Symbol α V), u = termStr V w ++ t ∧ C.Derives s t := by
  rcases derives_iff.mp h with ⟨d⟩
  exact exists_of_derives_prependTerm_aux w d rfl

/-- Any derivation starting from a pure terminal string `termStr V x` preserves `termStr V x`. -/
theorem derivation_termStr_eq_target {C : RegularGrammar V α} {x : List α}
    {t : List (Symbol α V)} (d : C.Derivation (termStr V x) t) : t = termStr V x := by
  generalize hs : termStr V x = s at d
  cases d with
  | refl _ => rfl
  | step h _ =>
    rw [← hs] at h
    exact absurd h (not_yields_termStr x _)

/-- Derivations between pure terminal strings are subsingletons (at most `Derivation.refl`). -/
theorem subsingleton_derivation_termStr (C : RegularGrammar V α) (x y : List α) :
    Subsingleton (C.Derivation (termStr V x) (termStr V y)) := by
  refine ⟨fun d₁ d₂ ↦ ?_⟩
  have hxy : y = x := termStr_inj.mp (derivation_termStr_eq_target d₁)
  subst hxy
  have h1 := Derivation.eq_refl_of_forall_not_yields (not_yields_termStr y) d₁
  have h2 := Derivation.eq_refl_of_forall_not_yields (not_yields_termStr y) d₂
  exact h1.trans h2.symm

/-- Every string derived from `termStr V p ++ [Symbol.nonterminal A]` is either a terminated word
`termStr V (p ++ r)` or a right-linear string `termStr V (p ++ r) ++ [Symbol.nonterminal B]`. -/
theorem derivation_from_nonterminal_shape {C : RegularGrammar V α} {p : List α} {A : V}
    {s : List (Symbol α V)} (d : C.Derivation (termStr V p ++ [Symbol.nonterminal A]) s) :
    (∃ r : List α, s = termStr V (p ++ r)) ∨
      ∃ (r : List α) (B : V), s = termStr V (p ++ r) ++ [Symbol.nonterminal B] := by
  generalize hs₀ : termStr V p ++ [Symbol.nonterminal A] = s₀ at d
  induction d generalizing p A with
  | refl _ =>
    refine Or.inr ⟨[], A, ?_⟩
    simpa using hs₀.symm
  | step hy d' ih =>
    rw [← hs₀] at hy
    rcases yields_termStr_nonterminal_iff.mp hy with ⟨_, rfl⟩ | ⟨a, B, _, rfl⟩
    · refine Or.inl ⟨[], ?_⟩
      simpa using derivation_termStr_eq_target d'
    · rcases ih (p := p ++ [a]) (A := B) rfl with ⟨r, hr⟩ | ⟨r, B', hr⟩
      · exact Or.inl ⟨a :: r, by simpa [List.append_assoc] using hr⟩
      · exact Or.inr ⟨a :: r, B', by simpa [List.append_assoc] using hr⟩

/-- Any string derivable from `[Symbol.nonterminal A]` is either `termStr V x` or
`termStr V x ++ [Symbol.nonterminal B]`. -/
theorem derives_from_nonterminal_eq_or_eq {C : RegularGrammar V α} {A : V}
    {s : List (Symbol α V)} (h : C.Derives [Symbol.nonterminal A] s) :
    (∃ x : List α, s = termStr V x) ∨
      ∃ (x : List α) (B : V), s = termStr V x ++ [Symbol.nonterminal B] := by
  rcases derives_iff.mp h with ⟨d⟩
  have d' : C.Derivation (termStr V [] ++ [Symbol.nonterminal A]) s := by simpa using d
  rcases derivation_from_nonterminal_shape d' with ⟨x, hx⟩ | ⟨x, B, hx⟩
  · exact Or.inl ⟨x, by simpa using hx⟩
  · exact Or.inr ⟨x, B, by simpa using hx⟩

private lemma prefix_of_derivation_termStr {C : RegularGrammar V α} {p z : List α} {A : V}
    (d : C.Derivation (termStr V p ++ [Symbol.nonterminal A]) (termStr V z)) :
    ∃ r : List α, z = p ++ r := by
  rcases derivation_from_nonterminal_shape d with ⟨r, hr⟩ | ⟨r, B, hr⟩
  · exact ⟨r, termStr_inj.mp hr⟩
  · exfalso
    exact termStr_append_nonterminal_ne_termStr (p ++ r) z B hr.symm

/-- The start variable of any regular grammar is reachable. -/
theorem isReachable_start (C : RegularGrammar V α) : C.IsReachable C.start :=
  isReachable_iff.mpr ⟨[Symbol.nonterminal C.start], by simp, derives_iff.mpr ⟨.refl _⟩⟩

/-- A variable `A` is reachable in `C` if and only if `C.start` derives a string of the form
`termStr V b ++ [Symbol.nonterminal A]`. -/
theorem isReachable_iff_exists_termStr {C : RegularGrammar V α} {A : V} :
    C.IsReachable A ↔
      ∃ b : List α,
        C.Derives [Symbol.nonterminal C.start] (termStr V b ++ [Symbol.nonterminal A]) := by
  rw [isReachable_iff]
  constructor
  · rintro ⟨s, hmem, hder⟩
    rcases derives_from_nonterminal_eq_or_eq hder with ⟨b, rfl⟩ | ⟨b, B, rfl⟩
    · exact absurd hmem (nonterminal_notMem_termStr b A)
    · simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | hB
      · exact absurd hmem (nonterminal_notMem_termStr b A)
      · cases Symbol.nonterminal.inj hB
        exact ⟨b, hder⟩
  · rintro ⟨b, hb⟩
    exact ⟨termStr V b ++ [Symbol.nonterminal A], by simp, hb⟩

/-- If `A` is reachable in `C`, then `C.start` derives `termStr V b ++ [Symbol.nonterminal A]` for
some terminal prefix `b`. -/
theorem exists_derives_termStr_of_isReachable {C : RegularGrammar V α} {A : V}
    (h : C.IsReachable A) :
    ∃ b : List α,
      C.Derives [Symbol.nonterminal C.start] (termStr V b ++ [Symbol.nonterminal A]) :=
  isReachable_iff_exists_termStr.mp h

/-- The empty word belongs to `C.languageFrom A` if and only if `A → ε` is a rule of `C`. -/
theorem nil_mem_languageFrom_iff {C : RegularGrammar V α} {A : V} :
    [] ∈ C.languageFrom A ↔ ProductionRule.eps A ∈ C.rules := by
  rw [mem_languageFrom_iff, derives_iff]
  constructor
  · rintro ⟨d⟩
    have hne : ([Symbol.nonterminal A] : List (Symbol α V)) ≠ termStr V [] := by
      simp
    obtain ⟨m, hy, d', _⟩ := d.exists_step_of_ne hne
    rcases yields_singleton_nonterminal_iff.mp hy with ⟨hr, _⟩ | ⟨a, B, _, rfl⟩
    · exact hr
    · exfalso
      have hd' : C.Derivation (termStr V [a] ++ [Symbol.nonterminal B]) (termStr V []) := by
        simpa using d'
      obtain ⟨r, hr⟩ := prefix_of_derivation_termStr hd'
      simp at hr
  · intro hr
    refine ⟨.step (yields_singleton_nonterminal_iff.mpr (Or.inl ⟨hr, rfl⟩)) ?_⟩
    rw [termStr_nil]
    exact .refl []

/-- A nonempty word `a :: y` belongs to `C.languageFrom A` if and only if there is a rule
`A → a B` in `C` with `y ∈ C.languageFrom B`. -/
theorem cons_mem_languageFrom_iff {C : RegularGrammar V α} {A : V} {a : α} {y : List α} :
    a :: y ∈ C.languageFrom A ↔
      ∃ B : V, ProductionRule.step A a B ∈ C.rules ∧ y ∈ C.languageFrom B := by
  rw [mem_languageFrom_iff]
  constructor
  · intro h
    rcases derives_iff.mp h with ⟨d⟩
    have hne : ([Symbol.nonterminal A] : List (Symbol α V)) ≠ termStr V (a :: y) := by
      simp
    obtain ⟨m, hy, d', _⟩ := d.exists_step_of_ne hne
    rcases yields_singleton_nonterminal_iff.mp hy with ⟨_, rfl⟩ | ⟨b, B, hr, rfl⟩
    · exfalso
      have d0 : C.Derivation (termStr V []) (termStr V (a :: y)) := by
        simpa using d'
      have heq := termStr_inj.mp (derivation_termStr_eq_target d0)
      simp at heq
    · have hpre : C.Derives (termStr V [b] ++ [Symbol.nonterminal B]) (termStr V (a :: y)) :=
        derives_iff.mpr ⟨by simpa using d'⟩
      obtain ⟨t, ht, hBt⟩ := exists_of_derives_prependTerm [b] hpre
      simp only [termStr_cons, termStr_nil, List.singleton_append, List.cons.injEq,
        Symbol.terminal.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩
      exact ⟨B, hr, mem_languageFrom_iff.mpr hBt⟩
  · rintro ⟨B, hr, hy⟩
    rcases derives_iff.mp (mem_languageFrom_iff.mp hy) with ⟨d⟩
    refine derives_iff.mpr
      ⟨.step (yields_singleton_nonterminal_iff.mpr (Or.inr ⟨a, B, hr, rfl⟩)) ?_⟩
    have dpre := d.prependTerm [a]
    simpa using dpre

/-- A single nonterminal `[Symbol.nonterminal A]` derives `[Symbol.nonterminal B]` with empty
terminal prefix if and only if `A = B`. -/
theorem nil_derives_nonterminal_iff {C : RegularGrammar V α} {A B : V} :
    C.Derives [Symbol.nonterminal A] [Symbol.nonterminal B] ↔ A = B := by
  constructor
  · intro h
    by_contra hne
    rcases derives_iff.mp h with ⟨d⟩
    have hne_list : ([Symbol.nonterminal A] : List (Symbol α V)) ≠ [Symbol.nonterminal B] := by
      simpa using hne
    obtain ⟨m, hy, d', _⟩ := d.exists_step_of_ne hne_list
    rcases yields_singleton_nonterminal_iff.mp hy with ⟨_, rfl⟩ | ⟨a, B', _, rfl⟩
    · have d0 : C.Derivation (termStr V []) [Symbol.nonterminal B] := by simpa using d'
      have heq := derivation_termStr_eq_target d0
      simp at heq
    · have hd' : C.Derives (termStr V [a] ++ [Symbol.nonterminal B']) [Symbol.nonterminal B] :=
        derives_iff.mpr ⟨by simpa using d'⟩
      obtain ⟨t, ht, _⟩ := exists_of_derives_prependTerm [a] hd'
      simp at ht
  · rintro rfl
    exact derives_iff.mpr ⟨.refl _⟩

/-- First-step characterization of deriving `termStr V (a :: u) ++ [Symbol.nonterminal B]` from
`[Symbol.nonterminal A]`. -/
theorem cons_derives_termStr_nonterminal_iff {C : RegularGrammar V α} {A B : V} {a : α}
    {u : List α} :
    C.Derives [Symbol.nonterminal A] (termStr V (a :: u) ++ [Symbol.nonterminal B]) ↔
      ∃ A' : V, ProductionRule.step A a A' ∈ C.rules ∧
        C.Derives [Symbol.nonterminal A'] (termStr V u ++ [Symbol.nonterminal B]) := by
  constructor
  · intro h
    rcases derives_iff.mp h with ⟨d⟩
    have hne : ([Symbol.nonterminal A] : List (Symbol α V)) ≠
        termStr V (a :: u) ++ [Symbol.nonterminal B] := by
      intro heq
      have hlen := congrArg List.length heq
      simp at hlen
    obtain ⟨m, hy, d', _⟩ := d.exists_step_of_ne hne
    rcases yields_singleton_nonterminal_iff.mp hy with ⟨_, rfl⟩ | ⟨b, A', hr, rfl⟩
    · exfalso
      have d0 : C.Derivation (termStr V []) (termStr V (a :: u) ++ [Symbol.nonterminal B]) := by
        simpa using d'
      have heq := derivation_termStr_eq_target d0
      simp at heq
    · have hd' : C.Derives (termStr V [b] ++ [Symbol.nonterminal A'])
          (termStr V (a :: u) ++ [Symbol.nonterminal B]) :=
        derives_iff.mpr ⟨by simpa using d'⟩
      obtain ⟨t, ht, hA't⟩ := exists_of_derives_prependTerm [b] hd'
      simp only [termStr_cons, termStr_nil, List.cons_append, List.cons.injEq,
        Symbol.terminal.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩
      exact ⟨A', hr, hA't⟩
  · rintro ⟨A', hr, hder⟩
    rcases derives_iff.mp hder with ⟨d⟩
    refine derives_iff.mpr
      ⟨.step (yields_singleton_nonterminal_iff.mpr (Or.inr ⟨a, A', hr, rfl⟩)) ?_⟩
    simpa [List.cons_append] using d.prependTerm [a]

private lemma subsingleton_derivation_append_of_deterministic {C : RegularGrammar V α}
    (hdet : ∀ (A : V) (a : α) (B₁ B₂ : V),
      ProductionRule.step A a B₁ ∈ C.rules →
        ProductionRule.step A a B₂ ∈ C.rules → B₁ = B₂)
    (y : List α) :
    ∀ (p : List α) (A : V),
      Subsingleton
        (C.Derivation (termStr V p ++ [Symbol.nonterminal A]) (termStr V (p ++ y))) := by
  induction y with
  | nil =>
    intro p A
    simp only [List.append_nil]
    refine ⟨fun d₁ d₂ ↦ ?_⟩
    have hne := termStr_append_nonterminal_ne_termStr p p A
    obtain ⟨m₁, h₁, d₁', rfl⟩ := d₁.exists_step_of_ne hne
    obtain ⟨m₂, h₂, d₂', rfl⟩ := d₂.exists_step_of_ne hne
    have hm₁ : m₁ = termStr V p := by
      rcases yields_termStr_nonterminal_iff.mp h₁ with ⟨_, rfl⟩ | ⟨a, B, _, rfl⟩
      · rfl
      · obtain ⟨r, hr⟩ := prefix_of_derivation_termStr d₁'
        simp [List.append_assoc] at hr
    have hm₂ : m₂ = termStr V p := by
      rcases yields_termStr_nonterminal_iff.mp h₂ with ⟨_, rfl⟩ | ⟨a, B, _, rfl⟩
      · rfl
      · obtain ⟨r, hr⟩ := prefix_of_derivation_termStr d₂'
        simp [List.append_assoc] at hr
    subst hm₁; subst hm₂
    have hh : h₁ = h₂ := Subsingleton.elim h₁ h₂
    have hd : d₁' = d₂' := (subsingleton_derivation_termStr C p p).elim d₁' d₂'
    rw [hh, hd]
  | cons a y' ih =>
    intro p A
    refine ⟨fun d₁ d₂ ↦ ?_⟩
    have hne := termStr_append_nonterminal_ne_termStr p (p ++ a :: y') A
    obtain ⟨m₁, h₁, d₁', rfl⟩ := d₁.exists_step_of_ne hne
    obtain ⟨m₂, h₂, d₂', rfl⟩ := d₂.exists_step_of_ne hne
    have step_eq : ∀ {m : List (Symbol α V)}
        (h : C.Yields (termStr V p ++ [Symbol.nonterminal A]) m)
        (d' : C.Derivation m (termStr V (p ++ a :: y'))),
        ∃ B : V, ProductionRule.step A a B ∈ C.rules ∧
          m = termStr V (p ++ [a]) ++ [Symbol.nonterminal B] := by
      intro m h d'
      rcases yields_termStr_nonterminal_iff.mp h with ⟨_, rfl⟩ | ⟨b, B, hr, rfl⟩
      · exfalso
        have heq := termStr_inj.mp (derivation_termStr_eq_target d')
        simp at heq
      · obtain ⟨r, hr_eq⟩ := prefix_of_derivation_termStr d'
        simp only [List.append_assoc, List.singleton_append, List.append_cancel_left_eq,
          List.cons.injEq] at hr_eq
        rcases hr_eq with ⟨rfl, _⟩
        exact ⟨B, hr, rfl⟩
    obtain ⟨B₁, hr₁, hm₁⟩ := step_eq h₁ d₁'
    obtain ⟨B₂, hr₂, hm₂⟩ := step_eq h₂ d₂'
    have hB : B₁ = B₂ := hdet A a B₁ B₂ hr₁ hr₂
    subst hB; subst hm₁; subst hm₂
    have hh : h₁ = h₂ := Subsingleton.elim h₁ h₂
    have hd : d₁' = d₂' := by
      have hsub :
          Subsingleton
            (C.Derivation (termStr V (p ++ [a]) ++ [Symbol.nonterminal B₁])
              (termStr V (p ++ a :: y'))) := by
        simpa [List.append_assoc] using ih (p ++ [a]) B₁
      exact hsub.elim d₁' d₂'
    rw [hh, hd]

/-- In a right-linear regular grammar where each `(A, a)` has at most one transition target `B`
with `(A → a B) ∈ C.rules`, every terminal word has at most one derivation from any variable `A`. -/
theorem subsingleton_derivation_of_deterministic {C : RegularGrammar V α}
    (hdet : ∀ (A : V) (a : α) (B₁ B₂ : V),
      ProductionRule.step A a B₁ ∈ C.rules →
        ProductionRule.step A a B₂ ∈ C.rules → B₁ = B₂)
    (A : V) (x : List α) :
    Subsingleton (C.Derivation [Symbol.nonterminal A] (termStr V x)) := by
  simpa using subsingleton_derivation_append_of_deterministic hdet x [] A

/-- Deterministic right-linear regular grammars (at most one rule `A → a B` per pair `(A, a)`) are
unambiguous. -/
theorem isUnambiguous_of_deterministic {C : RegularGrammar V α}
    (hdet : ∀ (A : V) (a : α) (B₁ B₂ : V),
      ProductionRule.step A a B₁ ∈ C.rules →
        ProductionRule.step A a B₂ ∈ C.rules → B₁ = B₂) :
    C.IsUnambiguous :=
  isUnambiguous_iff.mpr fun x _ ↦ subsingleton_derivation_of_deterministic hdet C.start x

end DerivationStructure

section ContextFreeBridge

variable {V : Type} {α : Type*}

/-- Converts a right-linear regular grammar `C` into an equivalent `ContextFreeGrammar α`
whose nonterminal type is `V`. -/
@[expose]
noncomputable def toContextFreeGrammar (C : RegularGrammar V α) : ContextFreeGrammar α where
  NT := V
  initial := C.start
  rules := by
    classical
    exact C.rules.image ProductionRule.toContextFreeRule

theorem toContextFreeGrammar_def (C : RegularGrammar V α) :
    C.toContextFreeGrammar =
      ⟨V, C.start, by classical exact C.rules.image ProductionRule.toContextFreeRule⟩ := by
  unfold toContextFreeGrammar
  rfl

private lemma produces_mk_of_yields {C : RegularGrammar V α}
    (rules : Finset (ContextFreeRule α V))
    (hrules : ∀ r ∈ C.rules, r.toContextFreeRule ∈ rules)
    {s t : List (Symbol α V)} (h : C.Yields s t) :
    (⟨V, C.start, rules⟩ : ContextFreeGrammar α).Produces s t := by
  cases h with
  | intro x r hr =>
    have hrew : r.toContextFreeRule.Rewrites (termStr V x ++ [Symbol.nonterminal r.lhsVar])
        (termStr V x ++ r.rhsSymbols) := by
      simpa using ContextFreeRule.rewrites_iff.mpr ⟨termStr V x, [], by simp, by simp⟩
    exact ⟨r.toContextFreeRule, hrules r hr, hrew⟩

private lemma derives_mk_of_derivation {C : RegularGrammar V α}
    (rules : Finset (ContextFreeRule α V))
    (hrules : ∀ r ∈ C.rules, r.toContextFreeRule ∈ rules) :
    ∀ {s t : List (Symbol α V)}, C.Derivation s t →
      (⟨V, C.start, rules⟩ : ContextFreeGrammar α).Derives s t
  | _, _, .refl _ => Relation.ReflTransGen.refl
  | _, _, .step hy d =>
    Relation.ReflTransGen.head (produces_mk_of_yields rules hrules hy)
      (derives_mk_of_derivation rules hrules d)

private lemma derives_mk_of_derives {C : RegularGrammar V α}
    (rules : Finset (ContextFreeRule α V))
    (hrules : ∀ r ∈ C.rules, r.toContextFreeRule ∈ rules)
    {s t : List (Symbol α V)} (h : C.Derives s t) :
    (⟨V, C.start, rules⟩ : ContextFreeGrammar α).Derives s t := by
  rcases derives_iff.mp h with ⟨d⟩
  exact derives_mk_of_derivation rules hrules d

private lemma derives_of_produces_mk {C : RegularGrammar V α}
    (rules : Finset (ContextFreeRule α V))
    (hrules : ∀ cf ∈ rules, ∃ r ∈ C.rules, r.toContextFreeRule = cf)
    {p : List α} {A : V} {u : List (Symbol α V)}
    (hprod : (⟨V, C.start, rules⟩ : ContextFreeGrammar α).Produces
      (termStr V p ++ [Symbol.nonterminal A]) u) :
    C.Derives (termStr V p ++ [Symbol.nonterminal A]) u ∧
      ((∃ r : List α, u = termStr V (p ++ r)) ∨
        ∃ (r : List α) (B : V), u = termStr V (p ++ r) ++ [Symbol.nonterminal B]) := by
  rcases hprod with ⟨cf, hcf, hrew⟩
  rcases hrules cf hcf with ⟨r, hr, rfl⟩
  obtain ⟨q₁, q₂, h₁, h₂⟩ := ContextFreeRule.rewrites_iff.mp hrew
  have hmem : Symbol.nonterminal r.lhsVar ∈ termStr V p ++ [Symbol.nonterminal A] := by
    rw [h₁]
    simp
  simp only [List.mem_append, List.mem_singleton, Symbol.nonterminal.injEq] at hmem
  rcases hmem with hmem | rfl
  · exact absurd hmem (nonterminal_notMem_termStr p r.lhsVar)
  · rw [ProductionRule.toContextFreeRule_input, List.append_assoc] at h₁
    have hq₂ : q₂ = [] := by
      by_contra hq₂_ne
      have hlen1 : (termStr V p).length = q₁.length + q₂.length := by
        have h := congrArg List.length h₁
        simp only [List.length_append, List.length_cons, List.length_nil] at h
        omega
      have hq₂_pos : 0 < q₂.length := List.length_pos_of_ne_nil hq₂_ne
      have hlen_p : p.length = q₁.length + q₂.length := by simpa using hlen1
      have hlt : q₁.length < p.length := by omega
      have hget1 : (termStr V p ++ [Symbol.nonterminal r.lhsVar])[q₁.length]? =
          some (Symbol.terminal (p[q₁.length]'hlt)) := by
        rw [List.getElem?_append_left (by simpa using hlt),
          List.getElem?_eq_getElem (by simpa using hlt)]
        simp [termStr_def]
      have hget2 : (q₁ ++ ([Symbol.nonterminal r.lhsVar] ++ q₂))[q₁.length]? =
          some (Symbol.nonterminal r.lhsVar) := by
        rw [List.getElem?_append_right le_rfl]
        simp
      rw [h₁] at hget1
      cases Option.some.inj (hget1.symm.trans hget2)
    subst hq₂
    simp only [List.append_nil] at h₁
    have hq₁ : q₁ = termStr V p := (List.append_inj_left' h₁ rfl).symm
    subst hq₁
    have hy : C.Yields (termStr V p ++ [Symbol.nonterminal r.lhsVar])
        (termStr V p ++ r.rhsSymbols) :=
      Yields.intro p r hr
    have hu : u = termStr V p ++ r.rhsSymbols := by
      simpa [ProductionRule.toContextFreeRule_output] using h₂
    rw [hu]
    refine ⟨derives_iff.mpr ⟨.step hy (.refl _)⟩, ?_⟩
    cases r with
    | eps _ => exact Or.inl ⟨[], by simp⟩
    | step _ a B => exact Or.inr ⟨[a], B, by simp [List.append_assoc]⟩

private lemma derives_of_derives_mk_aux {C : RegularGrammar V α}
    (rules : Finset (ContextFreeRule α V))
    (hrules : ∀ cf ∈ rules, ∃ r ∈ C.rules, r.toContextFreeRule = cf)
    {s t : List (Symbol α V)}
    (h : (⟨V, C.start, rules⟩ : ContextFreeGrammar α).Derives s t) :
    ∀ {p : List α} {A : V}, s = termStr V p ++ [Symbol.nonterminal A] →
      C.Derives (termStr V p ++ [Symbol.nonterminal A]) t ∧
        ((∃ r : List α, t = termStr V (p ++ r)) ∨
          ∃ (r : List α) (B : V), t = termStr V (p ++ r) ++ [Symbol.nonterminal B]) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro p A hp
    rw [hp]
    exact ⟨derives_iff.mpr ⟨.refl _⟩, Or.inr ⟨[], A, by simp⟩⟩
  | @head s₁ s₂ hprod h2t ih =>
    intro p A hs₁
    rw [hs₁] at hprod
    obtain ⟨h12, hshape⟩ := derives_of_produces_mk rules hrules hprod
    rcases hshape with ⟨r, rfl⟩ | ⟨r, B, rfl⟩
    · have heq : termStr V (p ++ r) = t := by
        cases Relation.ReflTransGen.cases_head h2t with
        | inl h => exact h
        | inr hex =>
          obtain ⟨m, hm, _⟩ := hex
          rcases hm with ⟨cf, hcf, hrew⟩
          rcases hrules cf hcf with ⟨r', _, rfl⟩
          have hin : Symbol.nonterminal r'.lhsVar ∈ termStr V (p ++ r) := by
            simpa using hrew.nonterminal_input_mem
          exact absurd hin (nonterminal_notMem_termStr (p ++ r) r'.lhsVar)
      rw [← heq]
      exact ⟨h12, Or.inl ⟨r, rfl⟩⟩
    · obtain ⟨h23, hshape'⟩ := ih rfl
      refine ⟨h12.trans h23, ?_⟩
      rcases hshape' with ⟨r', rfl⟩ | ⟨r', B', rfl⟩
      · exact Or.inl ⟨r ++ r', by simp [List.append_assoc]⟩
      · exact Or.inr ⟨r ++ r', B', by simp [List.append_assoc]⟩

/-- The language generated by `C.toContextFreeGrammar` coincides with `C.language`. -/
theorem language_eq_toContextFreeGrammar (C : RegularGrammar V α) :
    C.toContextFreeGrammar.language = C.language := by
  classical
  let rules := C.rules.image ProductionRule.toContextFreeRule
  have hcfg : C.toContextFreeGrammar = ⟨V, C.start, rules⟩ := toContextFreeGrammar_def C
  rw [hcfg]
  ext x
  rw [ContextFreeGrammar.mem_language_iff, RegularGrammar.mem_language_iff]
  have hterm : (x.map Symbol.terminal : List (Symbol α V)) = termStr V x := (termStr_def V x).symm
  rw [hterm]
  have h1 : ∀ r ∈ C.rules, r.toContextFreeRule ∈ rules :=
    fun r hr ↦ Finset.mem_image_of_mem _ hr
  have h2 : ∀ cf ∈ rules, ∃ r ∈ C.rules, r.toContextFreeRule = cf :=
    fun cf hcf ↦ Finset.mem_image.mp hcf
  refine ⟨fun h ↦ ?_, derives_mk_of_derives rules h1⟩
  have hstart : ([Symbol.nonterminal C.start] : List (Symbol α V)) =
      termStr V [] ++ [Symbol.nonterminal C.start] := by
    simp
  exact (derives_of_derives_mk_aux rules h2 h hstart).1

end ContextFreeBridge

end RegularGrammar

/-! ### Grammars Associated to Finite State Automata -/

/-- Canonical right-linear regular grammar associated to a deterministic finite state automaton
`D : DFA α Q` on finite state set `Q` and finite alphabet `α`, with rules `q → a (D.step q a)` for
all `q ∈ Q`, `a ∈ α` and `q → ε` for all `q ∈ D.accept`. -/
noncomputable def dfaToGrammar {Q α : Type*} [Fintype Q] [Fintype α] (D : DFA α Q) :
    RegularGrammar Q α where
  rules := by
    classical
    exact
      ((Finset.univ : Finset (Q × α)).image fun p ↦
          ProductionRule.step p.1 p.2 (D.step p.1 p.2)) ∪
        ((Finset.univ.filter fun q : Q ↦ q ∈ D.accept).image ProductionRule.eps)
  start := D.start

theorem dfaToGrammar_def {Q α : Type*} [Fintype Q] [Fintype α] (D : DFA α Q) :
    dfaToGrammar D =
      by
        classical
        exact
          { rules :=
              ((Finset.univ : Finset (Q × α)).image fun p ↦
                  ProductionRule.step p.1 p.2 (D.step p.1 p.2)) ∪
                ((Finset.univ.filter fun q : Q ↦ q ∈ D.accept).image ProductionRule.eps)
            start := D.start } := by
  unfold dfaToGrammar
  rfl

@[simp, grind =]
theorem dfaToGrammar_start {Q α : Type*} [Fintype Q] [Fintype α] (D : DFA α Q) :
    (dfaToGrammar D).start = D.start := by
  unfold dfaToGrammar
  rfl

@[simp, grind =]
theorem step_mem_dfaToGrammar_rules_iff {Q α : Type*} [Fintype Q] [Fintype α] {D : DFA α Q}
    {q : Q} {a : α} {q' : Q} :
    ProductionRule.step q a q' ∈ (dfaToGrammar D).rules ↔ D.step q a = q' := by
  classical
  simp [dfaToGrammar, Prod.exists]

@[simp, grind =]
theorem eps_mem_dfaToGrammar_rules_iff {Q α : Type*} [Fintype Q] [Fintype α] {D : DFA α Q}
    {q : Q} :
    ProductionRule.eps q ∈ (dfaToGrammar D).rules ↔ q ∈ D.accept := by
  classical
  simp [dfaToGrammar]

/-- The right-linear grammar `dfaToGrammar D` of any finite state automaton `D` is unambiguous. -/
theorem isUnambiguous_dfaToGrammar {Q α : Type*} [Fintype Q] [Fintype α] (D : DFA α Q) :
    (dfaToGrammar D).IsUnambiguous := by
  refine RegularGrammar.isUnambiguous_of_deterministic fun q a B₁ B₂ h₁ h₂ ↦ ?_
  rw [step_mem_dfaToGrammar_rules_iff] at h₁ h₂
  exact h₁.symm.trans h₂

/-- The language derived from state `q` in `dfaToGrammar D` equals `D.acceptsFrom q`. -/
@[simp, grind =]
theorem languageFrom_dfaToGrammar {Q α : Type*} [Fintype Q] [Fintype α] (D : DFA α Q) (q : Q) :
    (dfaToGrammar D).languageFrom q = D.acceptsFrom q := by
  ext x
  induction x generalizing q with
  | nil =>
    rw [RegularGrammar.nil_mem_languageFrom_iff, eps_mem_dfaToGrammar_rules_iff,
      DFA.mem_acceptsFrom, DFA.evalFrom_nil]
  | cons a y ih =>
    rw [RegularGrammar.cons_mem_languageFrom_iff, DFA.mem_acceptsFrom, DFA.evalFrom_cons,
      ← DFA.mem_acceptsFrom]
    simp [ih]

/-- The language generated by `dfaToGrammar D` equals the language `D.accepts` accepted by `D`. -/
@[simp, grind =]
theorem language_dfaToGrammar {Q α : Type*} [Fintype Q] [Fintype α] (D : DFA α Q) :
    (dfaToGrammar D).language = D.accepts := by
  rw [RegularGrammar.language_def, dfaToGrammar_start, languageFrom_dfaToGrammar]
  rfl

/-- If `D : DFA α Q` accepts a language `L`, then `dfaToGrammar D` generates `L`. -/
theorem language_dfaToGrammar_of_accepts {Q α : Type*} [Fintype Q] [Fintype α] {L : Language α}
    (D : DFA α Q) (hD : D.accepts = L) :
    (dfaToGrammar D).language = L := by
  rw [language_dfaToGrammar, hD]

/-- Every regular language over a finite alphabet is generated by an unambiguous right-linear
regular grammar over a finite variable set. -/
theorem exists_regularGrammar_of_isRegular.{u} {α : Type u} [Finite α] {L : Language α}
    (hL : L.IsRegular) :
    ∃ (Q : Type u) (_ : Fintype Q) (C : RegularGrammar Q α),
      C.language = L ∧ C.IsUnambiguous := by
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨Q, hfin, D, hD⟩ := Language.isRegular_iff.mp hL
  exact ⟨Q, hfin, dfaToGrammar D, language_dfaToGrammar_of_accepts D hD,
    isUnambiguous_dfaToGrammar D⟩

/-! ### Sink-Trimmed Automaton Grammar on `Option S` -/

/-- Right-linear regular grammar on the non-reject states `S` of an automaton `D : DFA α (Option S)`
with start variable `s₀ : S`, rules `s → a s'` whenever `D.step (some s) a = some s'`, and `s → ε`
for every `s : S`. -/
noncomputable def dfaTrimmedGrammar {S α : Type*} [Fintype S] [Fintype α]
    (D : DFA α (Option S)) (s₀ : S) : RegularGrammar S α where
  rules := by
    classical
    exact
      (((Finset.univ : Finset (S × α × S)).filter fun t ↦
          D.step (some t.1) t.2.1 = some t.2.2).image fun t ↦
            ProductionRule.step t.1 t.2.1 t.2.2) ∪
        ((Finset.univ : Finset S).image ProductionRule.eps)
  start := s₀

theorem dfaTrimmedGrammar_def {S α : Type*} [Fintype S] [Fintype α]
    (D : DFA α (Option S)) (s₀ : S) :
    dfaTrimmedGrammar D s₀ =
      by
        classical
        exact
          { rules :=
              (((Finset.univ : Finset (S × α × S)).filter fun t ↦
                  D.step (some t.1) t.2.1 = some t.2.2).image fun t ↦
                    ProductionRule.step t.1 t.2.1 t.2.2) ∪
                ((Finset.univ : Finset S).image ProductionRule.eps)
            start := s₀ } := by
  unfold dfaTrimmedGrammar
  rfl

@[simp, grind =]
theorem dfaTrimmedGrammar_start {S α : Type*} [Fintype S] [Fintype α]
    (D : DFA α (Option S)) (s₀ : S) :
    (dfaTrimmedGrammar D s₀).start = s₀ := by
  unfold dfaTrimmedGrammar
  rfl

@[simp, grind =]
theorem step_mem_dfaTrimmedGrammar_rules_iff {S α : Type*} [Fintype S] [Fintype α]
    {D : DFA α (Option S)} {s₀ s : S} {a : α} {s' : S} :
    ProductionRule.step s a s' ∈ (dfaTrimmedGrammar D s₀).rules ↔
      D.step (some s) a = some s' := by
  classical
  simp [dfaTrimmedGrammar, Prod.exists]

@[simp]
theorem eps_mem_dfaTrimmedGrammar_rules {S α : Type*} [Fintype S] [Fintype α]
    (D : DFA α (Option S)) (s₀ s : S) :
    ProductionRule.eps s ∈ (dfaTrimmedGrammar D s₀).rules := by
  classical
  simp [dfaTrimmedGrammar]

/-- The sink-trimmed grammar `dfaTrimmedGrammar D s₀` is always unambiguous. -/
theorem isUnambiguous_dfaTrimmedGrammar {S α : Type*} [Fintype S] [Fintype α]
    (D : DFA α (Option S)) (s₀ : S) :
    (dfaTrimmedGrammar D s₀).IsUnambiguous := by
  refine RegularGrammar.isUnambiguous_of_deterministic fun s a s₁ s₂ h₁ h₂ ↦ ?_
  rw [step_mem_dfaTrimmedGrammar_rules_iff] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

private lemma evalFrom_none_eq_none {S α : Type*} {D : DFA α (Option S)}
    (hnone : ∀ a : α, D.step none a = none) (x : List α) :
    D.evalFrom none x = none := by
  induction x with
  | nil => rfl
  | cons a y ih => rw [DFA.evalFrom_cons, hnone, ih]

/-- When `none` is an absorbing reject state and `D.accept = {q | q.isSome}`, the language derived
from `s` in `dfaTrimmedGrammar D s₀` equals `D.acceptsFrom (some s)`. -/
theorem languageFrom_dfaTrimmedGrammar {S α : Type*} [Fintype S] [Fintype α]
    (D : DFA α (Option S)) (s₀ : S) (haccept : D.accept = {q | q.isSome})
    (hnone : ∀ a : α, D.step none a = none) (s : S) :
    (dfaTrimmedGrammar D s₀).languageFrom s = D.acceptsFrom (some s) := by
  ext x
  induction x generalizing s with
  | nil =>
    rw [RegularGrammar.nil_mem_languageFrom_iff, DFA.mem_acceptsFrom, DFA.evalFrom_nil, haccept]
    simp
  | cons a y ih =>
    rw [RegularGrammar.cons_mem_languageFrom_iff, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
    cases hstep : D.step (some s) a with
    | none =>
      simp [step_mem_dfaTrimmedGrammar_rules_iff, hstep, evalFrom_none_eq_none hnone, haccept]
    | some s' =>
      simp [step_mem_dfaTrimmedGrammar_rules_iff, hstep, ih, DFA.mem_acceptsFrom]

/-- When `D.start = some s₀`, `D.accept = {q | q.isSome}`, and `none` is absorbing, the sink-trimmed
grammar `dfaTrimmedGrammar D s₀` generates `D.accepts`. -/
theorem language_dfaTrimmedGrammar {S α : Type*} [Fintype S] [Fintype α]
    (D : DFA α (Option S)) (s₀ : S) (hstart : D.start = some s₀)
    (haccept : D.accept = {q | q.isSome}) (hnone : ∀ a : α, D.step none a = none) :
    (dfaTrimmedGrammar D s₀).language = D.accepts := by
  rw [RegularGrammar.language_def, dfaTrimmedGrammar_start,
    languageFrom_dfaTrimmedGrammar D s₀ haccept hnone s₀]
  ext x
  simp [DFA.mem_accepts, DFA.mem_acceptsFrom, DFA.eval, hstart]

private lemma derives_dfaTrimmedGrammar_iff_evalFrom {S α : Type*} [Fintype S] [Fintype α]
    (D : DFA α (Option S)) (s₀ : S) (hnone : ∀ a : α, D.step none a = none)
    (s₁ s₂ : S) (w : List α) :
    (dfaTrimmedGrammar D s₀).Derives [Symbol.nonterminal s₁]
        (termStr S w ++ [Symbol.nonterminal s₂]) ↔
      D.evalFrom (some s₁) w = some s₂ := by
  induction w generalizing s₁ with
  | nil =>
    simp only [termStr_nil, List.nil_append, RegularGrammar.nil_derives_nonterminal_iff,
      DFA.evalFrom_nil, Option.some.injEq]
  | cons a u ih =>
    rw [RegularGrammar.cons_derives_termStr_nonterminal_iff, DFA.evalFrom_cons]
    cases hstep : D.step (some s₁) a with
    | none =>
      simp [step_mem_dfaTrimmedGrammar_rules_iff, hstep, evalFrom_none_eq_none hnone]
    | some s' =>
      simp only [step_mem_dfaTrimmedGrammar_rules_iff, hstep, Option.some.injEq,
        exists_eq_left', ih]

/-- When `none` is an absorbing state of `D`, a variable `s : S` is reachable in
`dfaTrimmedGrammar D s₀` if and only if some input word transitions `D` from `some s₀` to
`some s`. -/
theorem isReachable_dfaTrimmedGrammar_iff {S α : Type*} [Fintype S] [Fintype α]
    (D : DFA α (Option S)) (s₀ : S) (hnone : ∀ a : α, D.step none a = none) (s : S) :
    (dfaTrimmedGrammar D s₀).IsReachable s ↔
      ∃ w : List α, D.evalFrom (some s₀) w = some s := by
  rw [RegularGrammar.isReachable_iff_exists_termStr, dfaTrimmedGrammar_start]
  exact exists_congr fun w ↦ derives_dfaTrimmedGrammar_iff_evalFrom D s₀ hnone s₀ s w

/-! ### Chomsky–Schützenberger System -/

private lemma eq_of_step_and_mem_languageFrom {V α : Type*} {C : RegularGrammar V α}
    (hUnamb : C.IsUnambiguous) {A : V} (hReachA : C.IsReachable A) {a : α} {B₁ B₂ : V}
    {y : List α} (hr₁ : ProductionRule.step A a B₁ ∈ C.rules)
    (hr₂ : ProductionRule.step A a B₂ ∈ C.rules)
    (hy₁ : y ∈ C.languageFrom B₁) (hy₂ : y ∈ C.languageFrom B₂) :
    B₁ = B₂ := by
  obtain ⟨b, hb⟩ := RegularGrammar.exists_derives_termStr_of_isReachable hReachA
  rcases RegularGrammar.derives_iff.mp hb with ⟨d₀⟩
  rcases RegularGrammar.derives_iff.mp (RegularGrammar.mem_languageFrom_iff.mp hy₁) with ⟨d₁⟩
  rcases RegularGrammar.derives_iff.mp (RegularGrammar.mem_languageFrom_iff.mp hy₂) with ⟨d₂⟩
  have d₁' : C.Derivation [Symbol.terminal a, Symbol.nonterminal B₁] (termStr V (a :: y)) := by
    simpa using d₁.prependTerm [a]
  have d₂' : C.Derivation [Symbol.terminal a, Symbol.nonterminal B₂] (termStr V (a :: y)) := by
    simpa using d₂.prependTerm [a]
  let p₁ : C.Derivation [Symbol.nonterminal A] (termStr V (a :: y)) :=
    .step (RegularGrammar.yields_singleton_nonterminal_iff.mpr (Or.inr ⟨a, B₁, hr₁, rfl⟩)) d₁'
  let p₂ : C.Derivation [Symbol.nonterminal A] (termStr V (a :: y)) :=
    .step (RegularGrammar.yields_singleton_nonterminal_iff.mpr (Or.inr ⟨a, B₂, hr₂, rfl⟩)) d₂'
  let q₁ := d₀.trans (p₁.prependTerm b)
  let q₂ := d₀.trans (p₂.prependTerm b)
  have hmem : b ++ a :: y ∈ C.language := by
    rw [RegularGrammar.mem_language_iff, RegularGrammar.derives_iff, termStr_append]
    exact ⟨q₁⟩
  have hSub : Subsingleton
      (C.Derivation [Symbol.nonterminal C.start] (termStr V b ++ termStr V (a :: y))) := by
    rw [← termStr_append]
    exact RegularGrammar.isUnambiguous_iff.mp hUnamb (b ++ a :: y) hmem
  have hq : q₁ = q₂ := hSub.elim q₁ q₂
  have hp_pre : p₁.prependTerm b = p₂.prependTerm b :=
    RegularGrammar.Derivation.trans_left_injective d₀ hq
  have hp : p₁ = p₂ := RegularGrammar.Derivation.prependTerm_injective b hp_pre
  have hnext : ([Symbol.terminal a, Symbol.nonterminal B₁] : List (Symbol α V)) =
      [Symbol.terminal a, Symbol.nonterminal B₂] :=
    congrArg RegularGrammar.Derivation.nextState hp
  simpa using hnext

/-- Constant term (`n = 0` coefficient) of `Language.intGeneratingSeries (C.languageFrom A)`:
equals `1` if `A → ε` is a rule of `C`, and `0` otherwise. -/
theorem coeff_zero_intGeneratingSeries_languageFrom {V α : Type*} (C : RegularGrammar V α)
    (A : V) :
    PowerSeries.coeff 0 (Language.intGeneratingSeries (C.languageFrom A)) =
      by classical exact if ProductionRule.eps A ∈ C.rules then 1 else 0 := by
  classical
  rw [Language.coeff_intGeneratingSeries, Language.wordCount_def]
  split_ifs with hr
  · have huniq : Unique ↥{x : List α | x ∈ C.languageFrom A ∧ x.length = 0} :=
      { default := ⟨[], RegularGrammar.nil_mem_languageFrom_iff.mpr hr, rfl⟩
        uniq := fun ⟨x, _, hlen⟩ ↦ Subtype.ext (List.length_eq_zero_iff.mp hlen) }
    rw [Nat.card_unique]
    rfl
  · have hemp : IsEmpty ↥{x : List α | x ∈ C.languageFrom A ∧ x.length = 0} :=
      ⟨fun ⟨x, hx, hlen⟩ ↦ by
        rw [List.length_eq_zero_iff.mp hlen] at hx
        exact hr (RegularGrammar.nil_mem_languageFrom_iff.mp hx)⟩
    rw [Nat.card_of_isEmpty]
    rfl

/-- Positive-degree recurrence (`n + 1` coefficient) for
`Language.intGeneratingSeries (C.languageFrom A)` when `C` is unambiguous and `A` is reachable. -/
theorem coeff_succ_intGeneratingSeries_languageFrom {V α : Type*} [Fintype V] [Fintype α]
    (C : RegularGrammar V α) (hUnamb : C.IsUnambiguous) {A : V} (hReachA : C.IsReachable A)
    (n : ℕ) :
    PowerSeries.coeff (n + 1) (Language.intGeneratingSeries (C.languageFrom A)) =
      ∑ p ∈ (by classical exact
          (Finset.univ.filter fun p : α × V ↦ ProductionRule.step A p.1 p.2 ∈ C.rules) :
            Finset (α × V)),
        PowerSeries.coeff n (Language.intGeneratingSeries (C.languageFrom p.2)) := by
  classical
  let stepPairs : Finset (α × V) :=
    Finset.univ.filter fun p : α × V ↦ ProductionRule.step A p.1 p.2 ∈ C.rules
  change PowerSeries.coeff (n + 1) (Language.intGeneratingSeries (C.languageFrom A)) =
    ∑ p ∈ stepPairs, PowerSeries.coeff n (Language.intGeneratingSeries (C.languageFrom p.2))
  let Dom := (p : ↥stepPairs) × ↥{y : List α | y ∈ C.languageFrom p.1.2 ∧ y.length = n}
  let Cod := ↥{x : List α | x ∈ C.languageFrom A ∧ x.length = n + 1}
  let ψ : Dom → Cod := fun ⟨⟨⟨a, B⟩, hp⟩, ⟨y, hyB, hylen⟩⟩ ↦
    ⟨a :: y, RegularGrammar.cons_mem_languageFrom_iff.mpr
      ⟨B, (Finset.mem_filter.mp hp).2, hyB⟩, by simp [hylen]⟩
  have hbij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨a₁, B₁⟩, hp₁⟩, ⟨y₁, hy₁, hlen₁⟩⟩ ⟨⟨⟨a₂, B₂⟩, hp₂⟩, ⟨y₂, hy₂, hlen₂⟩⟩ heq
      have hcons : a₁ :: y₁ = a₂ :: y₂ := congrArg Subtype.val heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
      have hB : B₁ = B₂ := eq_of_step_and_mem_languageFrom hUnamb hReachA
        (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2 hy₁ hy₂
      subst hB
      rfl
    · rintro ⟨x, hxA, hxlen⟩
      cases x with
      | nil => simp at hxlen
      | cons a y =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hxlen
        obtain ⟨B, hr, hyB⟩ := RegularGrammar.cons_mem_languageFrom_iff.mp hxA
        have hp : (a, B) ∈ stepPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
        exact ⟨⟨⟨(a, B), hp⟩, ⟨y, hyB, hxlen⟩⟩, rfl⟩
  have hfin : ∀ p : ↥stepPairs, Finite ↥{y : List α | y ∈ C.languageFrom p.1.2 ∧ y.length = n} :=
    fun p ↦ (Language.finite_words_of_length (C.languageFrom p.1.2) n).to_subtype
  have hcard : Nat.card Cod =
      ∑ p ∈ stepPairs, Nat.card ↥{y : List α | y ∈ C.languageFrom p.2 ∧ y.length = n} := by
    rw [← Nat.card_eq_of_bijective ψ hbij, Nat.card_sigma]
    exact Finset.sum_coe_sort stepPairs
      (fun p ↦ Nat.card ↥{y : List α | y ∈ C.languageFrom p.2 ∧ y.length = n})
  simp only [Language.coeff_intGeneratingSeries, Language.wordCount_def]
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast hcard

private lemma sum_rules_filter_step_eq {V α M : Type*} [Fintype V] [Fintype α] [AddCommMonoid M]
    (C : RegularGrammar V α) (A : V) (g : ProductionRule V α → M)
    [DecidablePred fun r : ProductionRule V α ↦ ∃ a B, r = ProductionRule.step A a B]
    [DecidablePred fun p : α × V ↦ ProductionRule.step A p.1 p.2 ∈ C.rules] :
    (∑ r ∈ C.rules.filter (fun r ↦ ∃ a B, r = ProductionRule.step A a B), g r) =
      ∑ p ∈ Finset.univ.filter (fun p : α × V ↦ ProductionRule.step A p.1 p.2 ∈ C.rules),
        g (ProductionRule.step A p.1 p.2) := by
  classical
  let stepRules := C.rules.filter fun r ↦ ∃ a B, r = ProductionRule.step A a B
  let stepPairs := Finset.univ.filter fun p : α × V ↦ ProductionRule.step A p.1 p.2 ∈ C.rules
  have hr_eq : C.rules.filter (fun r ↦ ∃ a B, r = ProductionRule.step A a B) = stepRules := by
    ext r; simp [stepRules]
  have hp_eq : Finset.univ.filter (fun p : α × V ↦ ProductionRule.step A p.1 p.2 ∈ C.rules) =
      stepPairs := by
    ext p; simp [stepPairs]
  rw [hr_eq, hp_eq]
  have himg : stepRules = stepPairs.image (fun p : α × V ↦ ProductionRule.step A p.1 p.2) := by
    ext r
    simp only [stepRules, stepPairs, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and, Prod.exists]
    constructor
    · rintro ⟨hr, a, B, rfl⟩
      exact ⟨a, B, hr, rfl⟩
    · rintro ⟨a, B, hr, rfl⟩
      exact ⟨hr, a, B, rfl⟩
  rw [himg, Finset.sum_image]
  rintro ⟨a₁, B₁⟩ _ ⟨a₂, B₂⟩ _ heq
  cases heq
  rfl

/-- Linear growth-series equation for an unambiguous reachable regular grammar `C`, summed over
pairs `(a, B) : α × V` with `(A → a B) ∈ C.rules`. -/
theorem chomsky_schutzenberger_regular_pairs {V α : Type*} [Fintype V] [Fintype α]
    (C : RegularGrammar V α) (hUnamb : C.IsUnambiguous) (hReach : ∀ B : V, C.IsReachable B)
    (A : V) :
    Language.intGeneratingSeries (C.languageFrom A) =
      by classical exact
        if ProductionRule.eps A ∈ C.rules then
          PowerSeries.X *
            (∑ p ∈ Finset.univ.filter
                (fun p : α × V ↦ ProductionRule.step A p.1 p.2 ∈ C.rules),
              Language.intGeneratingSeries (C.languageFrom p.2)) + 1
        else
          PowerSeries.X *
            (∑ p ∈ Finset.univ.filter
                (fun p : α × V ↦ ProductionRule.step A p.1 p.2 ∈ C.rules),
              Language.intGeneratingSeries (C.languageFrom p.2)) := by
  classical
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_intGeneratingSeries_languageFrom]
    split_ifs <;> simp [PowerSeries.coeff_mul]
  | succ m =>
    have hcoeff := coeff_succ_intGeneratingSeries_languageFrom C hUnamb (hReach A) m
    rw [hcoeff]
    split_ifs <;> simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]

/-- Linear growth-series system for an unambiguous regular grammar `C` in which every variable is
reachable: for each variable `A`, the growth series of `C.languageFrom A` equals
`X * ∑_{(A → a B) ∈ C.rules} Language.intGeneratingSeries (C.languageFrom B) + 1` when
`(A → ε) ∈ C.rules` and
`X * ∑_{(A → a B) ∈ C.rules} Language.intGeneratingSeries (C.languageFrom B)` otherwise. -/
theorem chomsky_schutzenberger_regular {V α : Type*} [Fintype V] [Fintype α]
    (C : RegularGrammar V α) (hUnamb : C.IsUnambiguous) (hReach : ∀ B : V, C.IsReachable B)
    (A : V) :
    Language.intGeneratingSeries (C.languageFrom A) =
      by classical exact
        if ProductionRule.eps A ∈ C.rules then
          PowerSeries.X *
            (∑ r ∈ C.rules.filter (fun r ↦ ∃ a B, r = ProductionRule.step A a B),
              match r with
              | ProductionRule.step _ _ B => Language.intGeneratingSeries (C.languageFrom B)
              | ProductionRule.eps _ => 0) + 1
        else
          PowerSeries.X *
            (∑ r ∈ C.rules.filter (fun r ↦ ∃ a B, r = ProductionRule.step A a B),
              match r with
              | ProductionRule.step _ _ B => Language.intGeneratingSeries (C.languageFrom B)
              | ProductionRule.eps _ => 0) := by
  classical
  rw [chomsky_schutzenberger_regular_pairs C hUnamb hReach A]
  split_ifs <;> rw [sum_rules_filter_step_eq]

/-- Growth-series linear equation for `dfaTrimmedGrammar D s₀` when every state `s : S` is
reachable: summing over alphabet letters `a : α` according to `D.step (some s) a`. -/
theorem intGeneratingSeries_dfaTrimmedGrammar_languageFrom {S α : Type*} [Fintype S] [Fintype α]
    (D : DFA α (Option S)) (s₀ : S)
    (hReach : ∀ s : S, (dfaTrimmedGrammar D s₀).IsReachable s) (s : S) :
    Language.intGeneratingSeries ((dfaTrimmedGrammar D s₀).languageFrom s) =
      PowerSeries.X *
        (∑ a : α,
          match D.step (some s) a with
          | some s' => Language.intGeneratingSeries ((dfaTrimmedGrammar D s₀).languageFrom s')
          | none => 0) + 1 := by
  classical
  have hmain := chomsky_schutzenberger_regular_pairs (dfaTrimmedGrammar D s₀)
    (isUnambiguous_dfaTrimmedGrammar D s₀) hReach s
  simp only [eps_mem_dfaTrimmedGrammar_rules, ↓reduceIte] at hmain
  rw [hmain]
  congr 2
  let fiber : α → Finset (α × S) := fun a ↦
    match D.step (some s) a with
    | some s' => {(a, s')}
    | none => ∅
  have hfilter :
      (Finset.univ.filter fun p : α × S ↦
          ProductionRule.step s p.1 p.2 ∈ (dfaTrimmedGrammar D s₀).rules) =
        (Finset.univ : Finset α).biUnion fiber := by
    ext ⟨a, s'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      step_mem_dfaTrimmedGrammar_rules_iff, Finset.mem_biUnion]
    constructor
    · intro h
      refine ⟨a, ?_⟩
      simp [fiber, h]
    · rintro ⟨a', ha'⟩
      dsimp only [fiber] at ha'
      cases hstep : D.step (some s) a' with
      | none =>
        rw [hstep] at ha'
        exact absurd ha' (Finset.notMem_empty _)
      | some s'' =>
        rw [hstep, Finset.mem_singleton, Prod.mk.injEq] at ha'
        rcases ha' with ⟨rfl, rfl⟩
        exact hstep
  rw [hfilter, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [fiber]
    cases D.step (some s) a <;> simp
  · intro a₁ _ a₂ _ hne t ht₁ ht₂ x hx
    have hx₁ := ht₁ hx
    have hx₂ := ht₂ hx
    dsimp only [fiber] at hx₁ hx₂
    cases h₁ : D.step (some s) a₁ with
    | none =>
      rw [h₁] at hx₁
      exact absurd hx₁ (Finset.notMem_empty _)
    | some s₁ =>
      cases h₂ : D.step (some s) a₂ with
      | none =>
        rw [h₂] at hx₂
        exact absurd hx₂ (Finset.notMem_empty _)
      | some s₂ =>
        rw [h₁, Finset.mem_singleton] at hx₁
        rw [h₂, Finset.mem_singleton] at hx₂
        exact absurd (congrArg Prod.fst (hx₁.symm.trans hx₂)) hne

end
