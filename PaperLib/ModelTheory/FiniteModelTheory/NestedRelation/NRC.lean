module

public import PaperLib.ModelTheory.FiniteModelTheory.NestedRelation.DeltaZero

/-!
# Nested Relational Calculus (NRC)

This module defines the well-typed syntax and standard set-theoretic semantics of the Nested
Relational Calculus (`NRC`), including the singleton-extraction operator `get_T`, fragment
predicates for `get`-free and `ur`-only `get` expressions, capture-free variable renaming and
substitution, and standard derived macros (Booleans, conditionals, set intersection,
`Δ₀`-comprehension/filtering, definability of general `get_T` from `get_ur`, and Boolean-valued
equality and membership queries).

## Main definitions

- `PaperLib.NestedRelation.NRCBoundedExpr`, `PaperLib.NestedRelation.NRCExpr`: inductive syntax of
  well-typed `NRC` expressions with free variables `α : NRType → Type v` and bound de Bruijn
  context `Γ : List NRType`, covering variables, `unit`, pairing, projections, singletons,
  singleton extraction `get_T`, dependent big union `⋃ {E | x ∈ E'}`, empty set, binary union,
  and set difference.
- `PaperLib.NestedRelation.NRCBoundedExpr.IsGetFree`,
  `PaperLib.NestedRelation.NRCBoundedExpr.IsUrGetOnly`: syntactic fragments restricting
  occurrences of `get_T`.
- `PaperLib.NestedRelation.NRCBoundedExpr.eval`, `PaperLib.NestedRelation.NRCExpr.eval`: standard
  evaluation over `NRVal U` parameterized by a default Ur-element `d : U`.
- `PaperLib.NestedRelation.NRCBoundedExpr.boolTrue`,
  `PaperLib.NestedRelation.NRCBoundedExpr.boolFalse`,
  `PaperLib.NestedRelation.NRCBoundedExpr.boolNot`,
  `PaperLib.NestedRelation.NRCBoundedExpr.condSet`,
  `PaperLib.NestedRelation.NRCBoundedExpr.cond`,
  `PaperLib.NestedRelation.NRCBoundedExpr.inter`,
  `PaperLib.NestedRelation.NRCBoundedExpr.filter`,
  `PaperLib.NestedRelation.NRCBoundedExpr.getFromUrGet`,
  `PaperLib.NestedRelation.NRCBoundedExpr.eqExpr`,
  `PaperLib.NestedRelation.NRCBoundedExpr.memExpr`: standard derived macros.

## Main results

- `PaperLib.NestedRelation.NRCBoundedExpr.eval_filter`: evaluation correctness of `NRC` filtering.
- `PaperLib.NestedRelation.NRCBoundedExpr.isUrGetOnly_getFromUrGet` and
  `PaperLib.NestedRelation.NRCBoundedExpr.eval_getFromUrGet_singleton`: definability of general
  `get_T` from `get_ur`.
- `PaperLib.NestedRelation.NRCBoundedExpr.eval_eqExpr` and
  `PaperLib.NestedRelation.NRCBoundedExpr.eval_memExpr`: correctness of Boolean equality and
  membership queries.

## References

- P. Buneman, S. Naqvi, V. Tannen, L. Wong, *Principles of programming with complex objects and
  collection types*, Theoretical Computer Science 149(1) (1995), 3–48,
  DOI `10.1016/0304-3975(95)00024-q`.
- L. Wong, *Normal Forms and Conservative Extension Properties for Query Languages over Collection
  Types*, Journal of Computer and System Sciences 52(3) (1996), 495–505,
  DOI `10.1006/jcss.1996.0037`.
-/

public section

universe u v w

open FirstOrder.MSLanguage

namespace PaperLib.NestedRelation

/-! ### NRC Syntax and Fragments -/

/-- Well-typed expressions of the Nested Relational Calculus (`NRC`) over a typed free-variable
family `α : NRType → Type v` and bound de Bruijn variable context `Γ : List NRType`. -/
inductive NRCBoundedExpr (α : NRType → Type v) : List NRType → NRType → Type v where
  /-- Free or bound variable `x`. -/
  | var {Γ : List NRType} {t : NRType} : α t ⊕ BVar Γ t → NRCBoundedExpr α Γ t
  /-- Unit constant `⟨⟩`. -/
  | unit {Γ : List NRType} : NRCBoundedExpr α Γ .unit
  /-- Binary tuple constructor `⟨E₁, E₂⟩`. -/
  | pair {Γ : List NRType} {t₁ t₂ : NRType} :
      NRCBoundedExpr α Γ t₁ → NRCBoundedExpr α Γ t₂ → NRCBoundedExpr α Γ (.prod t₁ t₂)
  /-- First projection `π₁(E)`. -/
  | fst {Γ : List NRType} {t₁ t₂ : NRType} :
      NRCBoundedExpr α Γ (.prod t₁ t₂) → NRCBoundedExpr α Γ t₁
  /-- Second projection `π₂(E)`. -/
  | snd {Γ : List NRType} {t₁ t₂ : NRType} :
      NRCBoundedExpr α Γ (.prod t₁ t₂) → NRCBoundedExpr α Γ t₂
  /-- Singleton constructor `{E}`. -/
  | singleton {Γ : List NRType} {t : NRType} :
      NRCBoundedExpr α Γ t → NRCBoundedExpr α Γ (.set t)
  /-- Singleton extraction operator `get_T(E)`. -/
  | get {Γ : List NRType} {t : NRType} :
      NRCBoundedExpr α Γ (.set t) → NRCBoundedExpr α Γ t
  /-- Indexed big union `⋃ { body(x) | x ∈ dom }`. -/
  | bigUnion {Γ : List NRType} {s t : NRType} :
      NRCBoundedExpr α (s :: Γ) (.set t) → NRCBoundedExpr α Γ (.set s) →
      NRCBoundedExpr α Γ (.set t)
  /-- Empty set constant `∅_T`. -/
  | empty {Γ : List NRType} (t : NRType) : NRCBoundedExpr α Γ (.set t)
  /-- Binary set union `E₁ ∪ E₂`. -/
  | union {Γ : List NRType} {t : NRType} :
      NRCBoundedExpr α Γ (.set t) → NRCBoundedExpr α Γ (.set t) → NRCBoundedExpr α Γ (.set t)
  /-- Binary set difference `E₁ \ E₂`. -/
  | diff {Γ : List NRType} {t : NRType} :
      NRCBoundedExpr α Γ (.set t) → NRCBoundedExpr α Γ (.set t) → NRCBoundedExpr α Γ (.set t)

/-- Closed-binder `NRC` expressions (empty bound context `[]`) over free variables `α`. -/
abbrev NRCExpr (α : NRType → Type v) (t : NRType) : Type v := NRCBoundedExpr α [] t

namespace NRCBoundedExpr

/-- Free variable constructor `fvar a := var (Sum.inl a)`. -/
abbrev fvar {α : NRType → Type v} {Γ : List NRType} {t : NRType} (a : α t) :
    NRCBoundedExpr α Γ t :=
  .var (.inl a)

/-- Bound variable constructor `bvar b := var (Sum.inr b)`. -/
abbrev bvar {α : NRType → Type v} {Γ : List NRType} {t : NRType} (b : BVar Γ t) :
    NRCBoundedExpr α Γ t :=
  .var (.inr b)

/-- Syntactic size (number of AST nodes) of an `NRC` expression. -/
def size {α : NRType → Type v} : ∀ {Γ : List NRType} {t : NRType}, NRCBoundedExpr α Γ t → ℕ
  | _, _, .var _ => 1
  | _, _, .unit => 1
  | _, _, .pair e₁ e₂ => 1 + e₁.size + e₂.size
  | _, _, .fst e => 1 + e.size
  | _, _, .snd e => 1 + e.size
  | _, _, .singleton e => 1 + e.size
  | _, _, .get e => 1 + e.size
  | _, _, .bigUnion body dom => 1 + body.size + dom.size
  | _, _, .empty _ => 1
  | _, _, .union e₁ e₂ => 1 + e₁.size + e₂.size
  | _, _, .diff e₁ e₂ => 1 + e₁.size + e₂.size

@[simp] lemma size_var {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (x : α t ⊕ BVar Γ t) : (NRCBoundedExpr.var x).size = 1 := by rfl

@[simp] lemma size_unit {α : NRType → Type v} {Γ : List NRType} :
    (NRCBoundedExpr.unit (α := α) (Γ := Γ)).size = 1 := by rfl

@[simp] lemma size_pair {α : NRType → Type v} {Γ : List NRType} {t₁ t₂ : NRType}
    (e₁ : NRCBoundedExpr α Γ t₁) (e₂ : NRCBoundedExpr α Γ t₂) :
    (NRCBoundedExpr.pair e₁ e₂).size = 1 + e₁.size + e₂.size := by rfl

@[simp] lemma size_fst {α : NRType → Type v} {Γ : List NRType} {t₁ t₂ : NRType}
    (e : NRCBoundedExpr α Γ (.prod t₁ t₂)) : e.fst.size = 1 + e.size := by rfl

@[simp] lemma size_snd {α : NRType → Type v} {Γ : List NRType} {t₁ t₂ : NRType}
    (e : NRCBoundedExpr α Γ (.prod t₁ t₂)) : e.snd.size = 1 + e.size := by rfl

@[simp] lemma size_singleton {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e : NRCBoundedExpr α Γ t) : e.singleton.size = 1 + e.size := by rfl

@[simp] lemma size_get {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e : NRCBoundedExpr α Γ (.set t)) : e.get.size = 1 + e.size := by rfl

@[simp] lemma size_bigUnion {α : NRType → Type v} {Γ : List NRType} {s t : NRType}
    (body : NRCBoundedExpr α (s :: Γ) (.set t)) (dom : NRCBoundedExpr α Γ (.set s)) :
    (NRCBoundedExpr.bigUnion body dom).size = 1 + body.size + dom.size := by rfl

@[simp] lemma size_empty {α : NRType → Type v} {Γ : List NRType} (t : NRType) :
    (NRCBoundedExpr.empty (α := α) (Γ := Γ) t).size = 1 := by rfl

@[simp] lemma size_union {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e₁ e₂ : NRCBoundedExpr α Γ (.set t)) :
    (NRCBoundedExpr.union e₁ e₂).size = 1 + e₁.size + e₂.size := by rfl

@[simp] lemma size_diff {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e₁ e₂ : NRCBoundedExpr α Γ (.set t)) :
    (NRCBoundedExpr.diff e₁ e₂).size = 1 + e₁.size + e₂.size := by rfl

/-- Every `NRC` expression has positive syntactic size. -/
theorem size_pos {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e : NRCBoundedExpr α Γ t) : 0 < e.size := by
  cases e <;> simp <;> omega

/-- Predicate characterizing `get`-free `NRC` expressions (the core `NRC` fragment). -/
def IsGetFree {α : NRType → Type v} :
    ∀ {Γ : List NRType} {t : NRType}, NRCBoundedExpr α Γ t → Prop
  | _, _, .var _ => True
  | _, _, .unit => True
  | _, _, .pair e₁ e₂ => e₁.IsGetFree ∧ e₂.IsGetFree
  | _, _, .fst e => e.IsGetFree
  | _, _, .snd e => e.IsGetFree
  | _, _, .singleton e => e.IsGetFree
  | _, _, .get _ => False
  | _, _, .bigUnion body dom => body.IsGetFree ∧ dom.IsGetFree
  | _, _, .empty _ => True
  | _, _, .union e₁ e₂ => e₁.IsGetFree ∧ e₂.IsGetFree
  | _, _, .diff e₁ e₂ => e₁.IsGetFree ∧ e₂.IsGetFree

@[simp] lemma isGetFree_var {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (x : α t ⊕ BVar Γ t) : (NRCBoundedExpr.var x).IsGetFree := trivial

@[simp] lemma isGetFree_unit {α : NRType → Type v} {Γ : List NRType} :
    (NRCBoundedExpr.unit (α := α) (Γ := Γ)).IsGetFree := trivial

@[simp] lemma isGetFree_pair {α : NRType → Type v} {Γ : List NRType} {t₁ t₂ : NRType}
    (e₁ : NRCBoundedExpr α Γ t₁) (e₂ : NRCBoundedExpr α Γ t₂) :
    (NRCBoundedExpr.pair e₁ e₂).IsGetFree ↔ e₁.IsGetFree ∧ e₂.IsGetFree := Iff.rfl

@[simp] lemma isGetFree_fst {α : NRType → Type v} {Γ : List NRType} {t₁ t₂ : NRType}
    (e : NRCBoundedExpr α Γ (.prod t₁ t₂)) : e.fst.IsGetFree ↔ e.IsGetFree := Iff.rfl

@[simp] lemma isGetFree_snd {α : NRType → Type v} {Γ : List NRType} {t₁ t₂ : NRType}
    (e : NRCBoundedExpr α Γ (.prod t₁ t₂)) : e.snd.IsGetFree ↔ e.IsGetFree := Iff.rfl

@[simp] lemma isGetFree_singleton {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e : NRCBoundedExpr α Γ t) : e.singleton.IsGetFree ↔ e.IsGetFree := Iff.rfl

@[simp] lemma not_isGetFree_get {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e : NRCBoundedExpr α Γ (.set t)) : ¬ e.get.IsGetFree := not_false

@[simp] lemma isGetFree_bigUnion {α : NRType → Type v} {Γ : List NRType} {s t : NRType}
    (body : NRCBoundedExpr α (s :: Γ) (.set t)) (dom : NRCBoundedExpr α Γ (.set s)) :
    (NRCBoundedExpr.bigUnion body dom).IsGetFree ↔ body.IsGetFree ∧ dom.IsGetFree := Iff.rfl

@[simp] lemma isGetFree_empty {α : NRType → Type v} {Γ : List NRType} (t : NRType) :
    (NRCBoundedExpr.empty (α := α) (Γ := Γ) t).IsGetFree := trivial

@[simp] lemma isGetFree_union {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e₁ e₂ : NRCBoundedExpr α Γ (.set t)) :
    (NRCBoundedExpr.union e₁ e₂).IsGetFree ↔ e₁.IsGetFree ∧ e₂.IsGetFree := Iff.rfl

@[simp] lemma isGetFree_diff {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e₁ e₂ : NRCBoundedExpr α Γ (.set t)) :
    (NRCBoundedExpr.diff e₁ e₂).IsGetFree ↔ e₁.IsGetFree ∧ e₂.IsGetFree := Iff.rfl

/-- Predicate characterizing `NRC` expressions in which `get_T` is applied only at `T = ur`. -/
def IsUrGetOnly {α : NRType → Type v} :
    ∀ {Γ : List NRType} {t : NRType}, NRCBoundedExpr α Γ t → Prop
  | _, _, .var _ => True
  | _, _, .unit => True
  | _, _, .pair e₁ e₂ => e₁.IsUrGetOnly ∧ e₂.IsUrGetOnly
  | _, _, .fst e => e.IsUrGetOnly
  | _, _, .snd e => e.IsUrGetOnly
  | _, _, .singleton e => e.IsUrGetOnly
  | _, t, .get e => t = .ur ∧ e.IsUrGetOnly
  | _, _, .bigUnion body dom => body.IsUrGetOnly ∧ dom.IsUrGetOnly
  | _, _, .empty _ => True
  | _, _, .union e₁ e₂ => e₁.IsUrGetOnly ∧ e₂.IsUrGetOnly
  | _, _, .diff e₁ e₂ => e₁.IsUrGetOnly ∧ e₂.IsUrGetOnly

@[simp] lemma isUrGetOnly_var {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (x : α t ⊕ BVar Γ t) : (NRCBoundedExpr.var x).IsUrGetOnly := trivial

@[simp] lemma isUrGetOnly_unit {α : NRType → Type v} {Γ : List NRType} :
    (NRCBoundedExpr.unit (α := α) (Γ := Γ)).IsUrGetOnly := trivial

@[simp] lemma isUrGetOnly_pair {α : NRType → Type v} {Γ : List NRType} {t₁ t₂ : NRType}
    (e₁ : NRCBoundedExpr α Γ t₁) (e₂ : NRCBoundedExpr α Γ t₂) :
    (NRCBoundedExpr.pair e₁ e₂).IsUrGetOnly ↔ e₁.IsUrGetOnly ∧ e₂.IsUrGetOnly := Iff.rfl

@[simp] lemma isUrGetOnly_fst {α : NRType → Type v} {Γ : List NRType} {t₁ t₂ : NRType}
    (e : NRCBoundedExpr α Γ (.prod t₁ t₂)) : e.fst.IsUrGetOnly ↔ e.IsUrGetOnly := Iff.rfl

@[simp] lemma isUrGetOnly_snd {α : NRType → Type v} {Γ : List NRType} {t₁ t₂ : NRType}
    (e : NRCBoundedExpr α Γ (.prod t₁ t₂)) : e.snd.IsUrGetOnly ↔ e.IsUrGetOnly := Iff.rfl

@[simp] lemma isUrGetOnly_singleton {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e : NRCBoundedExpr α Γ t) : e.singleton.IsUrGetOnly ↔ e.IsUrGetOnly := Iff.rfl

@[simp] lemma isUrGetOnly_get {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e : NRCBoundedExpr α Γ (.set t)) : e.get.IsUrGetOnly ↔ t = .ur ∧ e.IsUrGetOnly := Iff.rfl

@[simp] lemma isUrGetOnly_bigUnion {α : NRType → Type v} {Γ : List NRType} {s t : NRType}
    (body : NRCBoundedExpr α (s :: Γ) (.set t)) (dom : NRCBoundedExpr α Γ (.set s)) :
    (NRCBoundedExpr.bigUnion body dom).IsUrGetOnly ↔ body.IsUrGetOnly ∧ dom.IsUrGetOnly := Iff.rfl

@[simp] lemma isUrGetOnly_empty {α : NRType → Type v} {Γ : List NRType} (t : NRType) :
    (NRCBoundedExpr.empty (α := α) (Γ := Γ) t).IsUrGetOnly := trivial

@[simp] lemma isUrGetOnly_union {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e₁ e₂ : NRCBoundedExpr α Γ (.set t)) :
    (NRCBoundedExpr.union e₁ e₂).IsUrGetOnly ↔ e₁.IsUrGetOnly ∧ e₂.IsUrGetOnly := Iff.rfl

@[simp] lemma isUrGetOnly_diff {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e₁ e₂ : NRCBoundedExpr α Γ (.set t)) :
    (NRCBoundedExpr.diff e₁ e₂).IsUrGetOnly ↔ e₁.IsUrGetOnly ∧ e₂.IsUrGetOnly := Iff.rfl

/-- Every `get`-free `NRC` expression trivially satisfies `IsUrGetOnly`. -/
theorem IsGetFree.isUrGetOnly {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    {e : NRCBoundedExpr α Γ t} (h : e.IsGetFree) : e.IsUrGetOnly := by
  induction e with
  | var _ | unit | empty _ => trivial
  | pair _ _ ih₁ ih₂ => exact And.intro (ih₁ h.1) (ih₂ h.2)
  | fst _ ih | snd _ ih | singleton _ ih => exact ih h
  | get _ => exact False.elim h
  | bigUnion _ _ ih₁ ih₂ | union _ _ ih₁ ih₂ | diff _ _ ih₁ ih₂ =>
      exact And.intro (ih₁ h.1) (ih₂ h.2)

/-! ### Renaming, Context Shifting, and Standard Evaluation -/

/-- Renames free and bound variables along a context-preserving map `g`. -/
def mapVars {α : NRType → Type v} {β : NRType → Type w} :
    ∀ {Γ Δ : List NRType},
      (∀ ⦃t⦄, α t ⊕ BVar Γ t → β t ⊕ BVar Δ t) →
      ∀ {t : NRType}, NRCBoundedExpr α Γ t → NRCBoundedExpr β Δ t
  | _, _, g, _, .var x => .var (g x)
  | _, _, _, _, .unit => .unit
  | _, _, g, _, .pair e₁ e₂ => .pair (e₁.mapVars g) (e₂.mapVars g)
  | _, _, g, _, .fst e => .fst (e.mapVars g)
  | _, _, g, _, .snd e => .snd (e.mapVars g)
  | _, _, g, _, .singleton e => .singleton (e.mapVars g)
  | _, _, g, _, .get e => .get (e.mapVars g)
  | _, _, g, _, .bigUnion body dom =>
      .bigUnion (body.mapVars (BVar.liftVarMap g)) (dom.mapVars g)
  | _, _, _, _, .empty t => .empty t
  | _, _, g, _, .union e₁ e₂ => .union (e₁.mapVars g) (e₂.mapVars g)
  | _, _, g, _, .diff e₁ e₂ => .diff (e₁.mapVars g) (e₂.mapVars g)

@[simp] lemma mapVars_var {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (g : ∀ ⦃t⦄, α t ⊕ BVar Γ t → β t ⊕ BVar Δ t) {t : NRType} (x : α t ⊕ BVar Γ t) :
    (NRCBoundedExpr.var x).mapVars g = .var (g x) := by rfl

@[simp] lemma mapVars_unit {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (g : ∀ ⦃t⦄, α t ⊕ BVar Γ t → β t ⊕ BVar Δ t) :
    (NRCBoundedExpr.unit (α := α) (Γ := Γ)).mapVars g = .unit := by rfl

@[simp] lemma mapVars_pair {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (g : ∀ ⦃t⦄, α t ⊕ BVar Γ t → β t ⊕ BVar Δ t) {t₁ t₂ : NRType}
    (e₁ : NRCBoundedExpr α Γ t₁) (e₂ : NRCBoundedExpr α Γ t₂) :
    (NRCBoundedExpr.pair e₁ e₂).mapVars g = .pair (e₁.mapVars g) (e₂.mapVars g) := by rfl

@[simp] lemma mapVars_fst {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (g : ∀ ⦃t⦄, α t ⊕ BVar Γ t → β t ⊕ BVar Δ t) {t₁ t₂ : NRType}
    (e : NRCBoundedExpr α Γ (.prod t₁ t₂)) :
    e.fst.mapVars g = (e.mapVars g).fst := by rfl

@[simp] lemma mapVars_snd {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (g : ∀ ⦃t⦄, α t ⊕ BVar Γ t → β t ⊕ BVar Δ t) {t₁ t₂ : NRType}
    (e : NRCBoundedExpr α Γ (.prod t₁ t₂)) :
    e.snd.mapVars g = (e.mapVars g).snd := by rfl

@[simp] lemma mapVars_singleton {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (g : ∀ ⦃t⦄, α t ⊕ BVar Γ t → β t ⊕ BVar Δ t) {t : NRType} (e : NRCBoundedExpr α Γ t) :
    e.singleton.mapVars g = (e.mapVars g).singleton := by rfl

@[simp] lemma mapVars_get {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (g : ∀ ⦃t⦄, α t ⊕ BVar Γ t → β t ⊕ BVar Δ t) {t : NRType} (e : NRCBoundedExpr α Γ (.set t)) :
    e.get.mapVars g = (e.mapVars g).get := by rfl

@[simp] lemma mapVars_bigUnion {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (g : ∀ ⦃t⦄, α t ⊕ BVar Γ t → β t ⊕ BVar Δ t) {s t : NRType}
    (body : NRCBoundedExpr α (s :: Γ) (.set t)) (dom : NRCBoundedExpr α Γ (.set s)) :
    (NRCBoundedExpr.bigUnion body dom).mapVars g =
      .bigUnion (body.mapVars (BVar.liftVarMap g)) (dom.mapVars g) := by rfl

@[simp] lemma mapVars_empty {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (g : ∀ ⦃t⦄, α t ⊕ BVar Γ t → β t ⊕ BVar Δ t) (t : NRType) :
    (NRCBoundedExpr.empty (α := α) (Γ := Γ) t).mapVars g = .empty t := by rfl

@[simp] lemma mapVars_union {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (g : ∀ ⦃t⦄, α t ⊕ BVar Γ t → β t ⊕ BVar Δ t) {t : NRType}
    (e₁ e₂ : NRCBoundedExpr α Γ (.set t)) :
    (NRCBoundedExpr.union e₁ e₂).mapVars g = .union (e₁.mapVars g) (e₂.mapVars g) := by rfl

@[simp] lemma mapVars_diff {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (g : ∀ ⦃t⦄, α t ⊕ BVar Γ t → β t ⊕ BVar Δ t) {t : NRType}
    (e₁ e₂ : NRCBoundedExpr α Γ (.set t)) :
    (NRCBoundedExpr.diff e₁ e₂).mapVars g = .diff (e₁.mapVars g) (e₂.mapVars g) := by rfl

/-- Shifts an `NRC` expression in bound context `Γ` into `s₀ :: Γ`. -/
def shiftBound {α : NRType → Type v} {Γ : List NRType} {s₀ t : NRType}
    (e : NRCBoundedExpr α Γ t) : NRCBoundedExpr α (s₀ :: Γ) t :=
  e.mapVars (fun _ x ↦ x.map id BVar.succ)

/-- Unfolding equation for `NRCBoundedExpr.shiftBound`. -/
lemma shiftBound_def {α : NRType → Type v} {Γ : List NRType} {s₀ t : NRType}
    (e : NRCBoundedExpr α Γ t) :
    e.shiftBound (s₀ := s₀) = e.mapVars (fun _ x ↦ x.map id BVar.succ) := by rfl

/-- Renaming variables preserves `IsGetFree`. -/
theorem IsGetFree.mapVars {α : NRType → Type v} {β : NRType → Type w}
    {Γ Δ : List NRType} (g : ∀ ⦃t⦄, α t ⊕ BVar Γ t → β t ⊕ BVar Δ t)
    {t : NRType} {e : NRCBoundedExpr α Γ t} (h : e.IsGetFree) :
    (e.mapVars g).IsGetFree := by
  induction e generalizing Δ with
  | var _ | unit | empty _ => trivial
  | pair _ _ ih₁ ih₂ => exact And.intro (ih₁ g h.1) (ih₂ g h.2)
  | fst _ ih | snd _ ih | singleton _ ih => exact ih g h
  | get _ => exact False.elim h
  | bigUnion _ _ ih₁ ih₂ => exact And.intro (ih₁ (BVar.liftVarMap g) h.1) (ih₂ g h.2)
  | union _ _ ih₁ ih₂ | diff _ _ ih₁ ih₂ => exact And.intro (ih₁ g h.1) (ih₂ g h.2)

/-- Shifting bound variables preserves `IsGetFree`. -/
theorem IsGetFree.shiftBound {α : NRType → Type v} {Γ : List NRType} {s₀ t : NRType}
    {e : NRCBoundedExpr α Γ t} (h : e.IsGetFree) :
    (e.shiftBound (s₀ := s₀)).IsGetFree :=
  h.mapVars _

/-- Renaming variables preserves `IsUrGetOnly`. -/
theorem IsUrGetOnly.mapVars {α : NRType → Type v} {β : NRType → Type w}
    {Γ Δ : List NRType} (g : ∀ ⦃t⦄, α t ⊕ BVar Γ t → β t ⊕ BVar Δ t)
    {t : NRType} {e : NRCBoundedExpr α Γ t} (h : e.IsUrGetOnly) :
    (e.mapVars g).IsUrGetOnly := by
  induction e generalizing Δ with
  | var _ | unit | empty _ => trivial
  | pair _ _ ih₁ ih₂ => exact And.intro (ih₁ g h.1) (ih₂ g h.2)
  | fst _ ih | snd _ ih | singleton _ ih => exact ih g h
  | get _ ih => exact And.intro h.1 (ih g h.2)
  | bigUnion _ _ ih₁ ih₂ => exact And.intro (ih₁ (BVar.liftVarMap g) h.1) (ih₂ g h.2)
  | union _ _ ih₁ ih₂ | diff _ _ ih₁ ih₂ => exact And.intro (ih₁ g h.1) (ih₂ g h.2)

/-- Shifting bound variables preserves `IsUrGetOnly`. -/
theorem IsUrGetOnly.shiftBound {α : NRType → Type v} {Γ : List NRType} {s₀ t : NRType}
    {e : NRCBoundedExpr α Γ t} (h : e.IsUrGetOnly) :
    (e.shiftBound (s₀ := s₀)).IsUrGetOnly :=
  h.mapVars _

/-- Standard set-theoretic evaluation of an `NRC` expression in context `Γ` over `NRVal U` with
default Ur-element `d : U`, free-variable valuation `v`, and bound assignment `xs`. -/
noncomputable def eval {α : NRType → Type v} {U : Type u} (d : U) :
    ∀ {Γ : List NRType},
      (∀ t, α t → NRVal U t) → (∀ ⦃t⦄, BVar Γ t → NRVal U t) →
      ∀ {t : NRType}, NRCBoundedExpr α Γ t → NRVal U t
  | _, v, xs, _, .var x => Delta0BoundedFormula.envSum v xs _ x
  | _, _, _, _, .unit => PUnit.unit
  | _, v, xs, _, .pair e₁ e₂ => (e₁.eval d v xs, e₂.eval d v xs)
  | _, v, xs, _, .fst e => (e.eval d v xs).1
  | _, v, xs, _, .snd e => (e.eval d v xs).2
  | _, v, xs, _, .singleton e => ({e.eval d v xs} : Set (NRVal U _))
  | _, v, xs, _, .get e => singletonGet d (e.eval d v xs)
  | _, v, xs, _, .bigUnion body dom =>
      ⋃ x ∈ (dom.eval d v xs : Set (NRVal U _)),
        (body.eval d v (BVar.cons x xs) : Set (NRVal U _))
  | _, _, _, _, .empty _ => (∅ : Set (NRVal U _))
  | _, v, xs, _, .union e₁ e₂ => (e₁.eval d v xs : Set _) ∪ (e₂.eval d v xs : Set _)
  | _, v, xs, _, .diff e₁ e₂ => (e₁.eval d v xs : Set _) \ (e₂.eval d v xs : Set _)

@[simp] lemma eval_var {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ t, α t → NRVal U t) (xs : ∀ ⦃t⦄, BVar Γ t → NRVal U t)
    {t : NRType} (x : α t ⊕ BVar Γ t) :
    (NRCBoundedExpr.var x).eval d v xs = Delta0BoundedFormula.envSum v xs t x := by rfl

@[simp] lemma eval_unit {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ t, α t → NRVal U t) (xs : ∀ ⦃t⦄, BVar Γ t → NRVal U t) :
    (NRCBoundedExpr.unit (α := α) (Γ := Γ)).eval d v xs = PUnit.unit := by rfl

@[simp] lemma eval_pair {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ t, α t → NRVal U t) (xs : ∀ ⦃t⦄, BVar Γ t → NRVal U t)
    {t₁ t₂ : NRType} (e₁ : NRCBoundedExpr α Γ t₁) (e₂ : NRCBoundedExpr α Γ t₂) :
    (NRCBoundedExpr.pair e₁ e₂).eval d v xs = (e₁.eval d v xs, e₂.eval d v xs) := by rfl

@[simp] lemma eval_fst {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ t, α t → NRVal U t) (xs : ∀ ⦃t⦄, BVar Γ t → NRVal U t)
    {t₁ t₂ : NRType} (e : NRCBoundedExpr α Γ (.prod t₁ t₂)) :
    e.fst.eval d v xs = (e.eval d v xs).1 := by rfl

@[simp] lemma eval_snd {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ t, α t → NRVal U t) (xs : ∀ ⦃t⦄, BVar Γ t → NRVal U t)
    {t₁ t₂ : NRType} (e : NRCBoundedExpr α Γ (.prod t₁ t₂)) :
    e.snd.eval d v xs = (e.eval d v xs).2 := by rfl

@[simp] lemma eval_singleton {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ t, α t → NRVal U t) (xs : ∀ ⦃t⦄, BVar Γ t → NRVal U t)
    {t : NRType} (e : NRCBoundedExpr α Γ t) :
    e.singleton.eval d v xs = ({e.eval d v xs} : Set (NRVal U t)) := by rfl

@[simp] lemma eval_get {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ t, α t → NRVal U t) (xs : ∀ ⦃t⦄, BVar Γ t → NRVal U t)
    {t : NRType} (e : NRCBoundedExpr α Γ (.set t)) :
    e.get.eval d v xs = singletonGet d (e.eval d v xs) := by rfl

@[simp] lemma eval_bigUnion {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ r, α r → NRVal U r) (xs : ∀ ⦃r⦄, BVar Γ r → NRVal U r) {s t : NRType}
    (body : NRCBoundedExpr α (s :: Γ) (.set t)) (dom : NRCBoundedExpr α Γ (.set s)) :
    (NRCBoundedExpr.bigUnion body dom).eval d v xs =
      ⋃ x ∈ (dom.eval d v xs : Set (NRVal U s)),
        (body.eval d v (BVar.cons x xs) : Set (NRVal U t)) := by rfl

@[simp] lemma eval_empty {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ t, α t → NRVal U t) (xs : ∀ ⦃t⦄, BVar Γ t → NRVal U t) (t : NRType) :
    (NRCBoundedExpr.empty (α := α) (Γ := Γ) t).eval d v xs = (∅ : Set (NRVal U t)) := by rfl

@[simp] lemma eval_union {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ t, α t → NRVal U t) (xs : ∀ ⦃t⦄, BVar Γ t → NRVal U t)
    {t : NRType} (e₁ e₂ : NRCBoundedExpr α Γ (.set t)) :
    (NRCBoundedExpr.union e₁ e₂).eval d v xs =
      (e₁.eval d v xs : Set (NRVal U t)) ∪ (e₂.eval d v xs : Set (NRVal U t)) := by rfl

@[simp] lemma eval_diff {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ t, α t → NRVal U t) (xs : ∀ ⦃t⦄, BVar Γ t → NRVal U t)
    {t : NRType} (e₁ e₂ : NRCBoundedExpr α Γ (.set t)) :
    (NRCBoundedExpr.diff e₁ e₂).eval d v xs =
      (e₁.eval d v xs : Set (NRVal U t)) \ (e₂.eval d v xs : Set (NRVal U t)) := by rfl

/-- Evaluation of a renamed `NRC` expression equals evaluation under the pulled-back assignment. -/
theorem eval_mapVars {α : NRType → Type v} {β : NRType → Type w} {U : Type u} (d : U) :
    ∀ {Γ Δ : List NRType}
      (g : ∀ ⦃t⦄, α t ⊕ BVar Γ t → β t ⊕ BVar Δ t)
      (v : ∀ t, β t → NRVal U t) (xs : ∀ ⦃t⦄, BVar Δ t → NRVal U t)
      {t : NRType} (e : NRCBoundedExpr α Γ t),
      (e.mapVars g).eval d v xs =
        e.eval d
          (fun r a ↦ Delta0BoundedFormula.envSum v xs r (g (.inl a)))
          (fun ⦃r⦄ b ↦ Delta0BoundedFormula.envSum v xs r (g (.inr b)))
  | _, _, g, v, xs, _, .var x => by
    simp only [mapVars, eval_var]
    cases x <;> simp
  | _, _, _, _, _, _, .unit => rfl
  | _, _, g, v, xs, _, .pair e₁ e₂ => by
    simp [mapVars, eval_mapVars d g v xs e₁, eval_mapVars d g v xs e₂]
  | _, _, g, v, xs, _, .fst e => by simp [mapVars, eval_mapVars d g v xs e]
  | _, _, g, v, xs, _, .snd e => by simp [mapVars, eval_mapVars d g v xs e]
  | _, _, g, v, xs, _, .singleton e => by simp [mapVars, eval_mapVars d g v xs e]
  | _, _, g, v, xs, _, .get e => by simp [mapVars, eval_mapVars d g v xs e]
  | _, _, g, v, xs, _, .bigUnion body dom => by
    simp only [mapVars, eval_bigUnion, eval_mapVars d g v xs dom]
    refine Set.iUnion₂_congr fun a _ ↦ ?_
    rw [eval_mapVars d (BVar.liftVarMap g) v (BVar.cons a xs) body]
    congr 2
    · funext r a_1
      simp only [BVar.liftVarMap]
      cases g (.inl a_1) <;> simp
    · funext r b
      simp only [BVar.liftVarMap]
      cases b with
      | zero => simp
      | succ b' => cases h : g (.inr b') <;> simp [h]
  | _, _, _, _, _, _, .empty _ => rfl
  | _, _, g, v, xs, _, .union e₁ e₂ => by
    simp [mapVars, eval_mapVars d g v xs e₁, eval_mapVars d g v xs e₂]
  | _, _, g, v, xs, _, .diff e₁ e₂ => by
    simp [mapVars, eval_mapVars d g v xs e₁, eval_mapVars d g v xs e₂]

/-- Evaluating a shifted expression under `BVar.cons a xs` equals evaluating under `xs`. -/
@[simp] theorem eval_shiftBound {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    {s₀ t : NRType} (v : ∀ r, α r → NRVal U r) (xs : ∀ ⦃r⦄, BVar Γ r → NRVal U r)
    (a : NRVal U s₀) (e : NRCBoundedExpr α Γ t) :
    (e.shiftBound (s₀ := s₀)).eval d v (BVar.cons a xs) = e.eval d v xs := by
  rw [shiftBound, eval_mapVars]
  simp

/-! ### Derived Macros: Booleans, Conditionals, Comprehension, Equality, and `get` Reduction -/

/-- Boolean truth expression `tt := {⟨⟩}` of type `Bool = Set(unit)`. -/
def boolTrue {α : NRType → Type v} {Γ : List NRType} : NRCBoundedExpr α Γ NRType.bool :=
  .singleton .unit

/-- Unfolding equation for `NRCBoundedExpr.boolTrue`. -/
lemma boolTrue_def {α : NRType → Type v} {Γ : List NRType} :
    (boolTrue (α := α) (Γ := Γ)) = .singleton .unit := by rfl

@[simp] theorem eval_boolTrue {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ t, α t → NRVal U t) (xs : ∀ ⦃t⦄, BVar Γ t → NRVal U t) :
    (boolTrue (α := α) (Γ := Γ)).eval d v xs = NestedRelation.boolTrue.{u} := by
  ext ⟨⟩
  simp [boolTrue_def, NestedRelation.boolTrue_def]

/-- Boolean falsity expression `ff := ∅_unit` of type `Bool = Set(unit)`. -/
def boolFalse {α : NRType → Type v} {Γ : List NRType} : NRCBoundedExpr α Γ NRType.bool :=
  .empty .unit

/-- Unfolding equation for `NRCBoundedExpr.boolFalse`. -/
lemma boolFalse_def {α : NRType → Type v} {Γ : List NRType} :
    (boolFalse (α := α) (Γ := Γ)) = .empty .unit := by rfl

@[simp] theorem eval_boolFalse {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ t, α t → NRVal U t) (xs : ∀ ⦃t⦄, BVar Γ t → NRVal U t) :
    (boolFalse (α := α) (Γ := Γ)).eval d v xs = NestedRelation.boolFalse.{u} := by
  simp [boolFalse_def, NestedRelation.boolFalse_def]

/-- Boolean negation macro `¬ B := tt \ B`. -/
def boolNot {α : NRType → Type v} {Γ : List NRType}
    (b : NRCBoundedExpr α Γ NRType.bool) : NRCBoundedExpr α Γ NRType.bool :=
  .diff boolTrue b

/-- Unfolding equation for `NRCBoundedExpr.boolNot`. -/
lemma boolNot_def {α : NRType → Type v} {Γ : List NRType}
    (b : NRCBoundedExpr α Γ NRType.bool) :
    boolNot b = .diff boolTrue b := by rfl

@[simp] theorem eval_boolNot {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ t, α t → NRVal U t) (xs : ∀ ⦃t⦄, BVar Γ t → NRVal U t)
    (b : NRCBoundedExpr α Γ NRType.bool) :
    (boolNot b).eval d v xs =
      NestedRelation.boolTrue.{u} \ (b.eval d v xs : Set PUnit.{u + 1}) := by
  simp [boolNot_def]

/-- Set-valued conditional macro `⋃ { s₁ | x ∈ B } ∪ ⋃ { s₂ | x ∈ ¬B }` returning `s₁` when
`B = tt` and `s₂` when `B = ff`, without using `get`. -/
def condSet {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRCBoundedExpr α Γ NRType.bool)
    (s₁ s₂ : NRCBoundedExpr α Γ (.set t)) : NRCBoundedExpr α Γ (.set t) :=
  .union (.bigUnion s₁.shiftBound b) (.bigUnion s₂.shiftBound (boolNot b))

/-- Unfolding equation for `NRCBoundedExpr.condSet`. -/
lemma condSet_def {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRCBoundedExpr α Γ NRType.bool)
    (s₁ s₂ : NRCBoundedExpr α Γ (.set t)) :
    condSet b s₁ s₂ =
      .union (.bigUnion s₁.shiftBound b) (.bigUnion s₂.shiftBound (boolNot b)) := by rfl

theorem eval_condSet_boolTrue {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ r, α r → NRVal U r) (xs : ∀ ⦃r⦄, BVar Γ r → NRVal U r)
    {t : NRType} {b : NRCBoundedExpr α Γ NRType.bool}
    (hb : b.eval d v xs = NestedRelation.boolTrue.{u})
    (s₁ s₂ : NRCBoundedExpr α Γ (.set t)) :
    (condSet b s₁ s₂).eval d v xs = s₁.eval d v xs := by
  ext z
  simp [condSet_def, hb, NestedRelation.boolTrue_def]

theorem eval_condSet_boolFalse {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ r, α r → NRVal U r) (xs : ∀ ⦃r⦄, BVar Γ r → NRVal U r)
    {t : NRType} {b : NRCBoundedExpr α Γ NRType.bool}
    (hb : b.eval d v xs = NestedRelation.boolFalse.{u})
    (s₁ s₂ : NRCBoundedExpr α Γ (.set t)) :
    (condSet b s₁ s₂).eval d v xs = s₂.eval d v xs := by
  ext z
  simp [condSet_def, hb, NestedRelation.boolTrue_def, NestedRelation.boolFalse_def]

/-- General conditional macro `case(B, E₁, E₂) := get_T(⋃ { {E₁} | x ∈ B } ∪ ⋃ { {E₂} | x ∈ ¬B })`
at any type `T`. -/
def cond {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRCBoundedExpr α Γ NRType.bool)
    (e₁ e₂ : NRCBoundedExpr α Γ t) : NRCBoundedExpr α Γ t :=
  .get (condSet b e₁.singleton e₂.singleton)

/-- Unfolding equation for `NRCBoundedExpr.cond`. -/
lemma cond_def {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRCBoundedExpr α Γ NRType.bool)
    (e₁ e₂ : NRCBoundedExpr α Γ t) :
    cond b e₁ e₂ = .get (condSet b e₁.singleton e₂.singleton) := by rfl

theorem eval_cond_boolTrue {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ r, α r → NRVal U r) (xs : ∀ ⦃r⦄, BVar Γ r → NRVal U r)
    {t : NRType} {b : NRCBoundedExpr α Γ NRType.bool}
    (hb : b.eval d v xs = NestedRelation.boolTrue.{u})
    (e₁ e₂ : NRCBoundedExpr α Γ t) :
    (cond b e₁ e₂).eval d v xs = e₁.eval d v xs := by
  simp [cond_def, eval_condSet_boolTrue d v xs hb]

theorem eval_cond_boolFalse {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ r, α r → NRVal U r) (xs : ∀ ⦃r⦄, BVar Γ r → NRVal U r)
    {t : NRType} {b : NRCBoundedExpr α Γ NRType.bool}
    (hb : b.eval d v xs = NestedRelation.boolFalse.{u})
    (e₁ e₂ : NRCBoundedExpr α Γ t) :
    (cond b e₁ e₂).eval d v xs = e₂.eval d v xs := by
  simp [cond_def, eval_condSet_boolFalse d v xs hb]

/-- Set intersection macro `E₁ ∩ E₂ := E₁ \ (E₁ \ E₂)`. -/
def inter {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (s₁ s₂ : NRCBoundedExpr α Γ (.set t)) : NRCBoundedExpr α Γ (.set t) :=
  .diff s₁ (.diff s₁ s₂)

/-- Unfolding equation for `NRCBoundedExpr.inter`. -/
lemma inter_def {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (s₁ s₂ : NRCBoundedExpr α Γ (.set t)) :
    inter s₁ s₂ = .diff s₁ (.diff s₁ s₂) := by rfl

@[simp] theorem eval_inter {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ r, α r → NRVal U r) (xs : ∀ ⦃r⦄, BVar Γ r → NRVal U r)
    {t : NRType} (s₁ s₂ : NRCBoundedExpr α Γ (.set t)) :
    (inter s₁ s₂).eval d v xs =
      (s₁.eval d v xs : Set (NRVal U t)) ∩ (s₂.eval d v xs : Set (NRVal U t)) := by
  simp [inter_def]

/-- Comprehension / filter macro `{ z ∈ s | pred(z) }` returning the subset of `s` on which
`pred` evaluates to `tt`. -/
def filter {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (pred : NRCBoundedExpr α (t :: Γ) NRType.bool)
    (s : NRCBoundedExpr α Γ (.set t)) : NRCBoundedExpr α Γ (.set t) :=
  .bigUnion (condSet pred (.singleton (.var (.inr .zero))) (.empty t)) s

/-- Unfolding equation for `NRCBoundedExpr.filter`. -/
lemma filter_def {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (pred : NRCBoundedExpr α (t :: Γ) NRType.bool)
    (s : NRCBoundedExpr α Γ (.set t)) :
    filter pred s =
      .bigUnion (condSet pred (.singleton (.var (.inr .zero))) (.empty t)) s := by rfl

theorem eval_filter {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ r, α r → NRVal U r) (xs : ∀ ⦃r⦄, BVar Γ r → NRVal U r) {t : NRType}
    (pred : NRCBoundedExpr α (t :: Γ) NRType.bool)
    (s : NRCBoundedExpr α Γ (.set t)) :
    (filter pred s).eval d v xs =
      { x ∈ (s.eval d v xs : Set (NRVal U t)) |
        pred.eval d v (BVar.cons x xs) = NestedRelation.boolTrue.{u} } := by
  ext x
  simp only [filter_def, eval_bigUnion, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, hx⟩
    rcases eq_boolTrue_or_boolFalse (pred.eval d v (BVar.cons z xs)) with hTrue | hFalse
    · rw [eval_condSet_boolTrue d v (BVar.cons z xs) hTrue] at hx
      simp only [eval_singleton, eval_var, Delta0BoundedFormula.envSum_inr, BVar.cons_zero,
        Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨hz, hTrue⟩
    · rw [eval_condSet_boolFalse d v (BVar.cons z xs) hFalse] at hx
      simp at hx
  · rintro ⟨hx, hTrue⟩
    refine ⟨x, hx, ?_⟩
    rw [eval_condSet_boolTrue d v (BVar.cons x xs) hTrue]
    simp

/-- Definability of general `get_T` from `get_ur` and `get`-free `NRC` constructs by structural
recursion on `T`. -/
def getFromUrGet {α : NRType → Type v} {Γ : List NRType} :
    ∀ (t : NRType), NRCBoundedExpr α Γ (.set t) → NRCBoundedExpr α Γ t
  | .ur, e => .get e
  | .unit, _ => .unit
  | .prod t₁ t₂, e =>
      .pair
        (getFromUrGet t₁ (.bigUnion (.singleton (.fst (.var (.inr .zero)))) e))
        (getFromUrGet t₂ (.bigUnion (.singleton (.snd (.var (.inr .zero)))) e))
  | .set _, e => .bigUnion (.var (.inr .zero)) e

/-- Unfolding equation for `NRCBoundedExpr.getFromUrGet`. -/
lemma getFromUrGet_def {α : NRType → Type v} {Γ : List NRType}
    (t : NRType) (e : NRCBoundedExpr α Γ (.set t)) :
    getFromUrGet t e = match t, e with
      | .ur, e' => .get e'
      | .unit, _ => .unit
      | .prod t₁ t₂, e' =>
          .pair
            (getFromUrGet t₁ (.bigUnion (.singleton (.fst (.var (.inr .zero)))) e'))
            (getFromUrGet t₂ (.bigUnion (.singleton (.snd (.var (.inr .zero)))) e'))
      | .set _, e' => .bigUnion (.var (.inr .zero)) e' := by
  cases t <;> rfl

/-- `getFromUrGet t e` uses `get` only at sort `ur` whenever `e` does. -/
theorem isUrGetOnly_getFromUrGet {α : NRType → Type v} {Γ : List NRType} :
    ∀ (t : NRType) {e : NRCBoundedExpr α Γ (.set t)},
      e.IsUrGetOnly → (getFromUrGet t e).IsUrGetOnly
  | .ur, _, he => And.intro rfl he
  | .unit, _, _ => trivial
  | .prod t₁ t₂, _, he =>
      And.intro
        (isUrGetOnly_getFromUrGet t₁ (And.intro trivial he))
        (isUrGetOnly_getFromUrGet t₂ (And.intro trivial he))
  | .set _, _, he => And.intro trivial he

/-- On every singleton `{x}`, `getFromUrGet t e` evaluates to `x`. -/
theorem eval_getFromUrGet_singleton {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ r, α r → NRVal U r) (xs : ∀ ⦃r⦄, BVar Γ r → NRVal U r) :
    ∀ (t : NRType) {e : NRCBoundedExpr α Γ (.set t)} (x : NRVal U t),
      e.eval d v xs = ({x} : Set (NRVal U t)) → (getFromUrGet t e).eval d v xs = x
  | .ur, e, x, he => by
    simp only [getFromUrGet, eval_get, he]
    exact singletonGet_singleton d x
  | .unit, e, x, _ => by
    cases x
    rfl
  | .prod t₁ t₂, e, (x₁, x₂), he => by
    have h₁ :
        (NRCBoundedExpr.bigUnion (.singleton (.fst (.var (.inr .zero)))) e).eval d v xs =
          ({x₁} : Set (NRVal U t₁)) := by
      ext z
      simp [he]
    have h₂ :
        (NRCBoundedExpr.bigUnion (.singleton (.snd (.var (.inr .zero)))) e).eval d v xs =
          ({x₂} : Set (NRVal U t₂)) := by
      ext z
      simp [he]
    simp only [getFromUrGet, eval_pair]
    exact Prod.ext
      (eval_getFromUrGet_singleton d v xs t₁ x₁ h₁)
      (eval_getFromUrGet_singleton d v xs t₂ x₂ h₂)
  | .set t', e, s, he => by
    ext z
    simp [getFromUrGet, he]

/-- Boolean equality macro `e₁ =_T e₂ := ¬ ⋃ { tt | x ∈ ({e₁} \ {e₂}) }` at every type `T`. -/
def eqExpr {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e₁ e₂ : NRCBoundedExpr α Γ t) : NRCBoundedExpr α Γ NRType.bool :=
  boolNot (.bigUnion boolTrue (.diff (.singleton e₁) (.singleton e₂)))

/-- Unfolding equation for `NRCBoundedExpr.eqExpr`. -/
lemma eqExpr_def {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e₁ e₂ : NRCBoundedExpr α Γ t) :
    eqExpr e₁ e₂ =
      boolNot (.bigUnion boolTrue (.diff (.singleton e₁) (.singleton e₂))) := by rfl

@[simp] theorem eval_eqExpr {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ r, α r → NRVal U r) (xs : ∀ ⦃r⦄, BVar Γ r → NRVal U r)
    {t : NRType} (e₁ e₂ : NRCBoundedExpr α Γ t) :
    (eqExpr e₁ e₂).eval d v xs = boolOfProp.{u} (e₁.eval d v xs = e₂.eval d v xs) := by
  by_cases h : e₁.eval d v xs = e₂.eval d v xs
  · have hdiff :
        (NRCBoundedExpr.bigUnion (boolTrue (α := α) (Γ := t :: Γ))
          (.diff (.singleton e₁) (.singleton e₂))).eval d v xs = NestedRelation.boolFalse.{u} := by
      ext ⟨⟩
      simp [h, NestedRelation.boolFalse_def]
    ext ⟨⟩
    simp [eqExpr_def, hdiff, h, NestedRelation.boolTrue_def, NestedRelation.boolFalse_def]
  · have hdiff :
        (NRCBoundedExpr.bigUnion (boolTrue (α := α) (Γ := t :: Γ))
          (.diff (.singleton e₁) (.singleton e₂))).eval d v xs = NestedRelation.boolTrue.{u} := by
      ext ⟨⟩
      simp only [eval_bigUnion, eval_diff, eval_singleton, Set.mem_iUnion, Set.mem_sdiff,
        Set.mem_singleton_iff, exists_prop, eval_boolTrue, NestedRelation.boolTrue_def,
        Set.mem_univ, iff_true]
      exact ⟨e₁.eval d v xs, ⟨rfl, h⟩, trivial⟩
    ext ⟨⟩
    simp [eqExpr_def, hdiff, h, NestedRelation.boolTrue_def]

/-- Boolean membership macro `e₁ ∈_T e₂ := ⋃ { tt | x ∈ ({e₁} ∩ e₂) }` at every type `T`. -/
def memExpr {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e₁ : NRCBoundedExpr α Γ t) (e₂ : NRCBoundedExpr α Γ (.set t)) :
    NRCBoundedExpr α Γ NRType.bool :=
  .bigUnion boolTrue (inter (.singleton e₁) e₂)

/-- Unfolding equation for `NRCBoundedExpr.memExpr`. -/
lemma memExpr_def {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e₁ : NRCBoundedExpr α Γ t) (e₂ : NRCBoundedExpr α Γ (.set t)) :
    memExpr e₁ e₂ = .bigUnion boolTrue (inter (.singleton e₁) e₂) := by rfl

@[simp] theorem eval_memExpr {α : NRType → Type v} {U : Type u} (d : U) {Γ : List NRType}
    (v : ∀ r, α r → NRVal U r) (xs : ∀ ⦃r⦄, BVar Γ r → NRVal U r)
    {t : NRType} (e₁ : NRCBoundedExpr α Γ t) (e₂ : NRCBoundedExpr α Γ (.set t)) :
    (memExpr e₁ e₂).eval d v xs =
      boolOfProp.{u} (e₁.eval d v xs ∈ (e₂.eval d v xs : Set (NRVal U t))) := by
  ext ⟨⟩
  simp [memExpr_def, NestedRelation.boolTrue_def]

/-! ### `IsGetFree` and `IsUrGetOnly` Preservation on Derived Macros -/

@[simp] lemma isGetFree_boolTrue {α : NRType → Type v} {Γ : List NRType} :
    (boolTrue (α := α) (Γ := Γ)).IsGetFree := trivial

@[simp] lemma isGetFree_boolFalse {α : NRType → Type v} {Γ : List NRType} :
    (boolFalse (α := α) (Γ := Γ)).IsGetFree := trivial

@[simp] lemma isGetFree_boolNot {α : NRType → Type v} {Γ : List NRType}
    (b : NRCBoundedExpr α Γ NRType.bool) :
    (boolNot b).IsGetFree ↔ b.IsGetFree := by
  simp [boolNot_def]

theorem IsGetFree.condSet {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    {b : NRCBoundedExpr α Γ NRType.bool} {s₁ s₂ : NRCBoundedExpr α Γ (.set t)}
    (hb : b.IsGetFree) (h₁ : s₁.IsGetFree) (h₂ : s₂.IsGetFree) :
    (condSet b s₁ s₂).IsGetFree := by
  simp [condSet_def, hb, h₁.shiftBound, h₂.shiftBound]

@[simp] lemma isGetFree_inter {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (s₁ s₂ : NRCBoundedExpr α Γ (.set t)) :
    (inter s₁ s₂).IsGetFree ↔ s₁.IsGetFree ∧ s₂.IsGetFree := by
  simp [inter_def, and_self_left]

theorem IsGetFree.filter {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    {pred : NRCBoundedExpr α (t :: Γ) NRType.bool} {s : NRCBoundedExpr α Γ (.set t)}
    (hp : pred.IsGetFree) (hs : s.IsGetFree) :
    (filter pred s).IsGetFree := by
  rw [filter_def]
  exact ⟨IsGetFree.condSet hp trivial trivial, hs⟩

@[simp] lemma isGetFree_eqExpr {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e₁ e₂ : NRCBoundedExpr α Γ t) :
    (eqExpr e₁ e₂).IsGetFree ↔ e₁.IsGetFree ∧ e₂.IsGetFree := by
  simp [eqExpr_def]

@[simp] lemma isGetFree_memExpr {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e₁ : NRCBoundedExpr α Γ t) (e₂ : NRCBoundedExpr α Γ (.set t)) :
    (memExpr e₁ e₂).IsGetFree ↔ e₁.IsGetFree ∧ e₂.IsGetFree := by
  simp [memExpr_def]

@[simp] lemma isUrGetOnly_boolTrue {α : NRType → Type v} {Γ : List NRType} :
    (boolTrue (α := α) (Γ := Γ)).IsUrGetOnly := trivial

@[simp] lemma isUrGetOnly_boolFalse {α : NRType → Type v} {Γ : List NRType} :
    (boolFalse (α := α) (Γ := Γ)).IsUrGetOnly := trivial

@[simp] lemma isUrGetOnly_boolNot {α : NRType → Type v} {Γ : List NRType}
    (b : NRCBoundedExpr α Γ NRType.bool) :
    (boolNot b).IsUrGetOnly ↔ b.IsUrGetOnly := by
  simp [boolNot_def]

theorem IsUrGetOnly.condSet {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    {b : NRCBoundedExpr α Γ NRType.bool} {s₁ s₂ : NRCBoundedExpr α Γ (.set t)}
    (hb : b.IsUrGetOnly) (h₁ : s₁.IsUrGetOnly) (h₂ : s₂.IsUrGetOnly) :
    (condSet b s₁ s₂).IsUrGetOnly := by
  simp [condSet_def, hb, h₁.shiftBound, h₂.shiftBound]

theorem IsUrGetOnly.cond {α : NRType → Type v} {Γ : List NRType}
    {b : NRCBoundedExpr α Γ NRType.bool} {e₁ e₂ : NRCBoundedExpr α Γ .ur}
    (hb : b.IsUrGetOnly) (h₁ : e₁.IsUrGetOnly) (h₂ : e₂.IsUrGetOnly) :
    (cond b e₁ e₂).IsUrGetOnly := by
  rw [cond_def]
  exact ⟨rfl, IsUrGetOnly.condSet hb h₁ h₂⟩

@[simp] lemma isUrGetOnly_inter {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (s₁ s₂ : NRCBoundedExpr α Γ (.set t)) :
    (inter s₁ s₂).IsUrGetOnly ↔ s₁.IsUrGetOnly ∧ s₂.IsUrGetOnly := by
  simp [inter_def, and_self_left]

theorem IsUrGetOnly.filter {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    {pred : NRCBoundedExpr α (t :: Γ) NRType.bool} {s : NRCBoundedExpr α Γ (.set t)}
    (hp : pred.IsUrGetOnly) (hs : s.IsUrGetOnly) :
    (filter pred s).IsUrGetOnly := by
  rw [filter_def]
  exact ⟨IsUrGetOnly.condSet hp trivial trivial, hs⟩

@[simp] lemma isUrGetOnly_eqExpr {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e₁ e₂ : NRCBoundedExpr α Γ t) :
    (eqExpr e₁ e₂).IsUrGetOnly ↔ e₁.IsUrGetOnly ∧ e₂.IsUrGetOnly := by
  simp [eqExpr_def]

@[simp] lemma isUrGetOnly_memExpr {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (e₁ : NRCBoundedExpr α Γ t) (e₂ : NRCBoundedExpr α Γ (.set t)) :
    (memExpr e₁ e₂).IsUrGetOnly ↔ e₁.IsUrGetOnly ∧ e₂.IsUrGetOnly := by
  simp [memExpr_def]

end NRCBoundedExpr

/-- Closed-binder standard evaluation of `NRCExpr α t`. -/
noncomputable def NRCExpr.eval {α : NRType → Type v} {U : Type u} (d : U)
    (v : ∀ t, α t → NRVal U t) {t : NRType} (e : NRCExpr α t) : NRVal U t :=
  NRCBoundedExpr.eval d v BVar.elimNil e

/-- Unfolding equation for `NRCExpr.eval`. -/
lemma NRCExpr.eval_def {α : NRType → Type v} {U : Type u} (d : U)
    (v : ∀ t, α t → NRVal U t) {t : NRType} (e : NRCExpr α t) :
    e.eval d v = NRCBoundedExpr.eval d v BVar.elimNil e := by rfl

end PaperLib.NestedRelation

end
