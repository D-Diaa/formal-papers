module

public import PaperLib.ModelTheory.FiniteModelTheory.NestedRelation.Types
public import PaperLib.ModelTheory.MultiSorted.Syntax

/-!
# Delta-Zero Formulas over Nested Relations

This module defines typed terms and `Δ₀` formulas over nested relational types using intrinsically
typed de Bruijn bound variables (`FirstOrder.MSLanguage.BVar`) and an arbitrary typed free-variable
family `α : NRType → Type v`. It provides capture-free substitution, De Morgan negation,
extensionality macros (`≡_T`, `∈̃_T`, `⊆_T`), subtype-occurrence bounded quantifiers
(`∀ x ∈_p t`, `∃ x ∈_p t`), Tarski semantics over general nested relational structures and standard
nested relations, the Mostowski collapse invariance theorem for `Δ₀` formulas, the equivalence
between general-model entailment and nested-relation entailment for `Δ₀` formulas, and a
non-extensional counterexample separating primitive membership from membership up to equivalence.

## Main definitions

- `PaperLib.NestedRelation.NRTerm`, `PaperLib.NestedRelation.NRTermIn`: typed terms built from
  variables, unit, pairing, and projections, with size, tuple-term predicate, variable renaming,
  capture-free substitution, free-variable sets, evaluation, and collapse commutation.
- `PaperLib.NestedRelation.Delta0BoundedFormula`, `PaperLib.NestedRelation.Delta0Formula`: `Δ₀`
  formulas built from Ur-element equalities/inequalities, Boolean connectives, and bounded
  quantifiers, with `IsAtomic`, `IsExistentialLeading`, De Morgan `neg`, `substTerm`, `substFree`,
  `substVar`, `open0`, extensionality macros (`equivExt`, `memExt`, `subsetExt`),
  subtype-occurrence quantifiers (`allOcc`, `exOcc`), and Tarski semantics `Realize`.

## Main results

- `PaperLib.NestedRelation.Delta0BoundedFormula.realize_collapse_iff`,
  `PaperLib.NestedRelation.Delta0Formula.entails_iff_entailsStandard`: invariance of `Δ₀` truth
  under the typed Mostowski collapse and equivalence of general-structure entailment with standard
  nested-relation entailment.
- `PaperLib.NestedRelation.Delta0BoundedFormula.realize_equivExt_iff_collapse_eq`,
  `PaperLib.NestedRelation.Delta0BoundedFormula.exists_countermodel_memExt_not_shared_mem`:
  characterization of `≡_T` via collapse equality and separation of `∈̃` from primitive `∈` on
  general structures.

## References

- P. Buneman, S. Naqvi, V. Tannen, L. Wong, *Principles of programming with complex objects and
  collection types*, Theoretical Computer Science 149(1) (1995), 3–48,
  DOI `10.1016/0304-3975(95)00024-q`.
- L. Wong, *Normal Forms and Conservative Extension Properties for Query Languages over Collection
  Types*, Journal of Computer and System Sciences 52(3) (1996), 495–505,
  DOI `10.1006/jcss.1996.0037`.
- T. Jech, *Set Theory*, 3rd Millennium Edition, Springer Monographs in Mathematics (2003),
  DOI `10.1007/3-540-44761-x`.
-/

public section

universe u v w

open FirstOrder.MSLanguage

namespace PaperLib.NestedRelation

/-! ### Nested Relational Terms -/

/-- Typed terms over a family of typed variables `α : NRType → Type v`, built from variables,
the unit constant, binary pairing, and first/second projections. -/
inductive NRTerm (α : NRType → Type v) : NRType → Type v where
  /-- Typed variable. -/
  | var {t : NRType} : α t → NRTerm α t
  /-- Unit constant `⟨⟩`. -/
  | unit : NRTerm α .unit
  /-- Binary pair `⟨t₁, t₂⟩`. -/
  | pair {t₁ t₂ : NRType} : NRTerm α t₁ → NRTerm α t₂ → NRTerm α (.prod t₁ t₂)
  /-- First projection `π₁(t)`. -/
  | fst {t₁ t₂ : NRType} : NRTerm α (.prod t₁ t₂) → NRTerm α t₁
  /-- Second projection `π₂(t)`. -/
  | snd {t₁ t₂ : NRType} : NRTerm α (.prod t₁ t₂) → NRTerm α t₂

/-- Terms with free variables in `α` and bound de Bruijn variables in context `Γ`. -/
abbrev NRTermIn (α : NRType → Type v) (Γ : List NRType) (t : NRType) : Type v :=
  NRTerm (fun s ↦ α s ⊕ BVar Γ s) t

namespace NRTerm

/-- Syntactic size of a term (number of AST nodes). -/
def size {α : NRType → Type v} : ∀ {t : NRType}, NRTerm α t → ℕ
  | _, .var _ => 1
  | _, .unit => 1
  | _, .pair t₁ t₂ => 1 + t₁.size + t₂.size
  | _, .fst t => 1 + t.size
  | _, .snd t => 1 + t.size

@[simp] lemma size_var {α : NRType → Type v} {t : NRType} (x : α t) :
    (NRTerm.var x).size = 1 := by rfl

@[simp] lemma size_unit {α : NRType → Type v} : (NRTerm.unit (α := α)).size = 1 := by rfl

@[simp] lemma size_pair {α : NRType → Type v} {t₁ t₂ : NRType}
    (t₁' : NRTerm α t₁) (t₂' : NRTerm α t₂) :
    (NRTerm.pair t₁' t₂').size = 1 + t₁'.size + t₂'.size := by rfl

@[simp] lemma size_fst {α : NRType → Type v} {t₁ t₂ : NRType} (t : NRTerm α (.prod t₁ t₂)) :
    t.fst.size = 1 + t.size := by rfl

@[simp] lemma size_snd {α : NRType → Type v} {t₁ t₂ : NRType} (t : NRTerm α (.prod t₁ t₂)) :
    t.snd.size = 1 + t.size := by rfl

/-- Every term has positive syntactic size. -/
theorem size_pos {α : NRType → Type v} {t : NRType} (u : NRTerm α t) : 0 < u.size := by
  cases u <;> simp <;> omega

/-- A term is a tuple-term if it is built solely from variables, `unit`, and pairing (no
projections `π₁` or `π₂`). -/
def IsTupleTerm {α : NRType → Type v} : ∀ {t : NRType}, NRTerm α t → Prop
  | _, .var _ => True
  | _, .unit => True
  | _, .pair t₁ t₂ => t₁.IsTupleTerm ∧ t₂.IsTupleTerm
  | _, .fst _ => False
  | _, .snd _ => False

@[simp] lemma isTupleTerm_var {α : NRType → Type v} {t : NRType} (x : α t) :
    (NRTerm.var x).IsTupleTerm := trivial

@[simp] lemma isTupleTerm_unit {α : NRType → Type v} :
    (NRTerm.unit (α := α)).IsTupleTerm := trivial

@[simp] lemma isTupleTerm_pair {α : NRType → Type v} {t₁ t₂ : NRType}
    (t₁' : NRTerm α t₁) (t₂' : NRTerm α t₂) :
    (NRTerm.pair t₁' t₂').IsTupleTerm ↔ t₁'.IsTupleTerm ∧ t₂'.IsTupleTerm := Iff.rfl

@[simp] lemma not_isTupleTerm_fst {α : NRType → Type v} {t₁ t₂ : NRType}
    (t : NRTerm α (.prod t₁ t₂)) : ¬ t.fst.IsTupleTerm := not_false

@[simp] lemma not_isTupleTerm_snd {α : NRType → Type v} {t₁ t₂ : NRType}
    (t : NRTerm α (.prod t₁ t₂)) : ¬ t.snd.IsTupleTerm := not_false

/-- Renames variables occurring in a term along a sort-preserving map `g`. -/
def mapVars {α : NRType → Type v} {β : NRType → Type w} (g : ∀ ⦃t⦄, α t → β t) :
    ∀ {t : NRType}, NRTerm α t → NRTerm β t
  | _, .var x => .var (g x)
  | _, .unit => .unit
  | _, .pair t₁ t₂ => .pair (t₁.mapVars g) (t₂.mapVars g)
  | _, .fst t => .fst (t.mapVars g)
  | _, .snd t => .snd (t.mapVars g)

@[simp] lemma mapVars_var {α : NRType → Type v} {β : NRType → Type w} (g : ∀ ⦃t⦄, α t → β t)
    {t : NRType} (x : α t) : (NRTerm.var x).mapVars g = .var (g x) := by rfl

@[simp] lemma mapVars_unit {α : NRType → Type v} {β : NRType → Type w} (g : ∀ ⦃t⦄, α t → β t) :
    (NRTerm.unit (α := α)).mapVars g = .unit := by rfl

@[simp] lemma mapVars_pair {α : NRType → Type v} {β : NRType → Type w} (g : ∀ ⦃t⦄, α t → β t)
    {t₁ t₂ : NRType} (t₁' : NRTerm α t₁) (t₂' : NRTerm α t₂) :
    (NRTerm.pair t₁' t₂').mapVars g = .pair (t₁'.mapVars g) (t₂'.mapVars g) := by rfl

@[simp] lemma mapVars_fst {α : NRType → Type v} {β : NRType → Type w} (g : ∀ ⦃t⦄, α t → β t)
    {t₁ t₂ : NRType} (t : NRTerm α (.prod t₁ t₂)) :
    t.fst.mapVars g = (t.mapVars g).fst := by rfl

@[simp] lemma mapVars_snd {α : NRType → Type v} {β : NRType → Type w} (g : ∀ ⦃t⦄, α t → β t)
    {t₁ t₂ : NRType} (t : NRTerm α (.prod t₁ t₂)) :
    t.snd.mapVars g = (t.mapVars g).snd := by rfl

/-- Simultaneous substitution of terms for variables in `NRTerm`. -/
def subst {α : NRType → Type v} {β : NRType → Type w} (σ : ∀ ⦃t⦄, α t → NRTerm β t) :
    ∀ {t : NRType}, NRTerm α t → NRTerm β t
  | _, .var x => σ x
  | _, .unit => .unit
  | _, .pair t₁ t₂ => .pair (t₁.subst σ) (t₂.subst σ)
  | _, .fst t => .fst (t.subst σ)
  | _, .snd t => .snd (t.subst σ)

@[simp] lemma subst_var {α : NRType → Type v} {β : NRType → Type w}
    (σ : ∀ ⦃t⦄, α t → NRTerm β t) {t : NRType} (x : α t) :
    (NRTerm.var x).subst σ = σ x := by rfl

@[simp] lemma subst_unit {α : NRType → Type v} {β : NRType → Type w}
    (σ : ∀ ⦃t⦄, α t → NRTerm β t) : (NRTerm.unit (α := α)).subst σ = .unit := by rfl

@[simp] lemma subst_pair {α : NRType → Type v} {β : NRType → Type w}
    (σ : ∀ ⦃t⦄, α t → NRTerm β t) {t₁ t₂ : NRType} (t₁' : NRTerm α t₁) (t₂' : NRTerm α t₂) :
    (NRTerm.pair t₁' t₂').subst σ = .pair (t₁'.subst σ) (t₂'.subst σ) := by rfl

@[simp] lemma subst_fst {α : NRType → Type v} {β : NRType → Type w}
    (σ : ∀ ⦃t⦄, α t → NRTerm β t) {t₁ t₂ : NRType} (t : NRTerm α (.prod t₁ t₂)) :
    t.fst.subst σ = (t.subst σ).fst := by rfl

@[simp] lemma subst_snd {α : NRType → Type v} {β : NRType → Type w}
    (σ : ∀ ⦃t⦄, α t → NRTerm β t) {t₁ t₂ : NRType} (t : NRTerm α (.prod t₁ t₂)) :
    t.snd.subst σ = (t.subst σ).snd := by rfl

/-- Single-variable substitution map `[u / x]` replacing `x : α t₀` with `u : NRTerm α t₀`. -/
def singleSubst {α : NRType → Type v} [∀ t, DecidableEq (α t)] {t₀ : NRType}
    (x : α t₀) (u : NRTerm α t₀) : ∀ ⦃t : NRType⦄, α t → NRTerm α t
  | t, y =>
    if h : t = t₀ then
      if h ▸ y = x then h ▸ u else .var y
    else
      .var y

@[simp] theorem singleSubst_self {α : NRType → Type v} [∀ t, DecidableEq (α t)] {t₀ : NRType}
    (x : α t₀) (u : NRTerm α t₀) : singleSubst x u x = u := by
  simp [singleSubst]

theorem singleSubst_of_ne_type {α : NRType → Type v} [∀ t, DecidableEq (α t)] {t₀ t : NRType}
    (x : α t₀) (u : NRTerm α t₀) (y : α t) (ht : t ≠ t₀) :
    singleSubst x u y = .var y := by
  simp [singleSubst, ht]

theorem singleSubst_of_ne {α : NRType → Type v} [∀ t, DecidableEq (α t)] {t₀ : NRType}
    {x y : α t₀} (u : NRTerm α t₀) (hxy : y ≠ x) :
    singleSubst x u y = .var y := by
  simp [singleSubst, hxy]

/-- Single-variable substitution `s[u / x]` on a term `s`. -/
def substVar {α : NRType → Type v} [∀ t, DecidableEq (α t)] {t₀ t : NRType}
    (x : α t₀) (u : NRTerm α t₀) (s : NRTerm α t) : NRTerm α t :=
  s.subst (singleSubst x u)

/-- Unfolding equation for `NRTerm.substVar`. -/
lemma substVar_def {α : NRType → Type v} [∀ t, DecidableEq (α t)] {t₀ t : NRType}
    (x : α t₀) (u : NRTerm α t₀) (s : NRTerm α t) :
    substVar x u s = s.subst (singleSubst x u) := by rfl

/-- Finite set of typed variables occurring in a term. -/
def vars {α : NRType → Type v} [∀ t, DecidableEq (α t)] :
    ∀ {t : NRType}, NRTerm α t → Finset (Σ s : NRType, α s)
  | t, .var x => {⟨t, x⟩}
  | _, .unit => ∅
  | _, .pair t₁ t₂ => t₁.vars ∪ t₂.vars
  | _, .fst t => t.vars
  | _, .snd t => t.vars

@[simp] lemma vars_var {α : NRType → Type v} [∀ t, DecidableEq (α t)] {t : NRType} (x : α t) :
    (NRTerm.var x).vars = {⟨t, x⟩} := by rfl

@[simp] lemma vars_unit {α : NRType → Type v} [∀ t, DecidableEq (α t)] :
    (NRTerm.unit (α := α)).vars = ∅ := by rfl

@[simp] lemma vars_pair {α : NRType → Type v} [∀ t, DecidableEq (α t)] {t₁ t₂ : NRType}
    (t₁' : NRTerm α t₁) (t₂' : NRTerm α t₂) :
    (NRTerm.pair t₁' t₂').vars = t₁'.vars ∪ t₂'.vars := by rfl

@[simp] lemma vars_fst {α : NRType → Type v} [∀ t, DecidableEq (α t)] {t₁ t₂ : NRType}
    (t : NRTerm α (.prod t₁ t₂)) : t.fst.vars = t.vars := by rfl

@[simp] lemma vars_snd {α : NRType → Type v} [∀ t, DecidableEq (α t)] {t₁ t₂ : NRType}
    (t : NRTerm α (.prod t₁ t₂)) : t.snd.vars = t.vars := by rfl

/-- Finite set of free variables (excluding bound `BVar`s) occurring in a term in context `Γ`. -/
def freeVars {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType} :
    ∀ {t : NRType}, NRTermIn α Γ t → Finset (Σ s : NRType, α s)
  | t, .var (.inl x) => {⟨t, x⟩}
  | _, .var (.inr _) => ∅
  | _, .unit => ∅
  | _, .pair t₁ t₂ => t₁.freeVars ∪ t₂.freeVars
  | _, .fst t => t.freeVars
  | _, .snd t => t.freeVars

@[simp] lemma freeVars_var_inl {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType}
    {t : NRType} (x : α t) :
    (NRTerm.var (.inl x) : NRTermIn α Γ t).freeVars = {⟨t, x⟩} := by rfl

@[simp] lemma freeVars_var_inr {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType}
    {t : NRType} (b : BVar Γ t) :
    (NRTerm.var (.inr b) : NRTermIn α Γ t).freeVars = ∅ := by rfl

@[simp] lemma freeVars_unit {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType} :
    (NRTerm.unit : NRTermIn α Γ .unit).freeVars = ∅ := by rfl

@[simp] lemma freeVars_pair {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType}
    {t₁ t₂ : NRType} (t₁' : NRTermIn α Γ t₁) (t₂' : NRTermIn α Γ t₂) :
    (NRTerm.pair t₁' t₂').freeVars = t₁'.freeVars ∪ t₂'.freeVars := by rfl

@[simp] lemma freeVars_fst {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType}
    {t₁ t₂ : NRType} (t : NRTermIn α Γ (.prod t₁ t₂)) : t.fst.freeVars = t.freeVars := by rfl

@[simp] lemma freeVars_snd {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType}
    {t₁ t₂ : NRType} (t : NRTermIn α Γ (.prod t₁ t₂)) : t.snd.freeVars = t.freeVars := by rfl

/-- Evaluates a term in any nested relational structure `M` under variable assignment `v`. -/
def eval {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    (v : ∀ t, α t → M t) : ∀ {t : NRType}, NRTerm α t → M t
  | _, .var x => v _ x
  | _, .unit => NRStructure.unitVal
  | _, .pair t₁ t₂ => NRStructure.pair (t₁.eval M v) (t₂.eval M v)
  | _, .fst t => NRStructure.fst (t.eval M v)
  | _, .snd t => NRStructure.snd (t.eval M v)

@[simp] lemma eval_var {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    (v : ∀ t, α t → M t) {t : NRType} (x : α t) :
    (NRTerm.var x).eval M v = v t x := by rfl

@[simp] lemma eval_unit {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    (v : ∀ t, α t → M t) :
    (NRTerm.unit (α := α)).eval M v = NRStructure.unitVal := by rfl

@[simp] lemma eval_pair {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    (v : ∀ t, α t → M t) {t₁ t₂ : NRType} (t₁' : NRTerm α t₁) (t₂' : NRTerm α t₂) :
    (NRTerm.pair t₁' t₂').eval M v = NRStructure.pair (t₁'.eval M v) (t₂'.eval M v) := by rfl

@[simp] lemma eval_fst {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    (v : ∀ t, α t → M t) {t₁ t₂ : NRType} (t : NRTerm α (.prod t₁ t₂)) :
    t.fst.eval M v = NRStructure.fst (t.eval M v) := by rfl

@[simp] lemma eval_snd {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    (v : ∀ t, α t → M t) {t₁ t₂ : NRType} (t : NRTerm α (.prod t₁ t₂)) :
    t.snd.eval M v = NRStructure.snd (t.eval M v) := by rfl

/-- Evaluation of a renamed term equals evaluation under the pulled-back assignment. -/
theorem eval_mapVars {α : NRType → Type v} {β : NRType → Type w} (M : NRType → Type u)
    [NRStructure M] (g : ∀ ⦃t⦄, α t → β t) (v : ∀ t, β t → M t) :
    ∀ {t : NRType} (s : NRTerm α t),
      (s.mapVars g).eval M v = s.eval M (fun r x ↦ v r (g x))
  | _, .var _ => rfl
  | _, .unit => rfl
  | _, .pair t₁ t₂ => by simp [eval_mapVars M g v t₁, eval_mapVars M g v t₂]
  | _, .fst t => by simp [eval_mapVars M g v t]
  | _, .snd t => by simp [eval_mapVars M g v t]

/-- Evaluation of a substituted term equals evaluation under the evaluated substitution. -/
theorem eval_subst {α : NRType → Type v} {β : NRType → Type w} (M : NRType → Type u)
    [NRStructure M] (σ : ∀ ⦃t⦄, α t → NRTerm β t) (v : ∀ t, β t → M t) :
    ∀ {t : NRType} (s : NRTerm α t),
      (s.subst σ).eval M v = s.eval M (fun _ x ↦ (σ x).eval M v)
  | _, .var _ => rfl
  | _, .unit => rfl
  | _, .pair t₁ t₂ => by simp [eval_subst M σ v t₁, eval_subst M σ v t₂]
  | _, .fst t => by simp [eval_subst M σ v t]
  | _, .snd t => by simp [eval_subst M σ v t]

/-- Evaluation commutes with the typed Mostowski collapse for every term. -/
theorem eval_collapse {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    (v : ∀ t, α t → M t) :
    ∀ {t : NRType} (s : NRTerm α t),
      NRStructure.collapse M t (s.eval M v) =
        s.eval (NRVal (M .ur)) (fun r x ↦ NRStructure.collapse M r (v r x))
  | _, .var _ => rfl
  | _, .unit => rfl
  | _, .pair t₁ t₂ => by
    simp [eval_collapse M v t₁, eval_collapse M v t₂]
  | _, .fst t => by
    simp [← eval_collapse M v t]
  | _, .snd t => by
    simp [← eval_collapse M v t]

end NRTerm

/-! ### Delta-Zero Formulas -/

/-- `Δ₀` bounded formulas over nested relational types with free variables `α` and bound variable
context `Γ`, built from Ur-element equalities/inequalities, Boolean connectives, and bounded
quantifiers `∀ x ∈_T t` and `∃ x ∈_T t`. -/
inductive Delta0BoundedFormula (α : NRType → Type v) : List NRType → Type v where
  /-- Ur-element equality atom `t₁ =_ur t₂`. -/
  | eqUr {Γ : List NRType} : NRTermIn α Γ .ur → NRTermIn α Γ .ur → Delta0BoundedFormula α Γ
  /-- Ur-element inequality atom `t₁ ≠_ur t₂`. -/
  | neUr {Γ : List NRType} : NRTermIn α Γ .ur → NRTermIn α Γ .ur → Delta0BoundedFormula α Γ
  /-- Truth constant `⊤`. -/
  | top {Γ : List NRType} : Delta0BoundedFormula α Γ
  /-- Falsity constant `⊥`. -/
  | bot {Γ : List NRType} : Delta0BoundedFormula α Γ
  /-- Disjunction `φ ∨ ψ`. -/
  | or {Γ : List NRType} :
      Delta0BoundedFormula α Γ → Delta0BoundedFormula α Γ → Delta0BoundedFormula α Γ
  /-- Conjunction `φ ∧ ψ`. -/
  | and {Γ : List NRType} :
      Delta0BoundedFormula α Γ → Delta0BoundedFormula α Γ → Delta0BoundedFormula α Γ
  /-- Bounded universal quantification `∀ x ∈_T b, φ(x)`. -/
  | allMem {Γ : List NRType} {t : NRType} :
      NRTermIn α Γ (.set t) → Delta0BoundedFormula α (t :: Γ) → Delta0BoundedFormula α Γ
  /-- Bounded existential quantification `∃ x ∈_T b, φ(x)`. -/
  | exMem {Γ : List NRType} {t : NRType} :
      NRTermIn α Γ (.set t) → Delta0BoundedFormula α (t :: Γ) → Delta0BoundedFormula α Γ

/-- Closed-binder `Δ₀` formulas (empty bound-variable context `[]`) over free variables `α`. -/
abbrev Delta0Formula (α : NRType → Type v) : Type v := Delta0BoundedFormula α []

namespace Delta0BoundedFormula

/-- Syntactic size of a `Δ₀` formula. -/
def size {α : NRType → Type v} : ∀ {Γ : List NRType}, Delta0BoundedFormula α Γ → ℕ
  | _, .eqUr t₁ t₂ => 1 + t₁.size + t₂.size
  | _, .neUr t₁ t₂ => 1 + t₁.size + t₂.size
  | _, .top => 1
  | _, .bot => 1
  | _, .or φ ψ => 1 + φ.size + ψ.size
  | _, .and φ ψ => 1 + φ.size + ψ.size
  | _, .allMem b φ => 1 + b.size + φ.size
  | _, .exMem b φ => 1 + b.size + φ.size

@[simp] lemma size_eqUr {α : NRType → Type v} {Γ : List NRType} (t₁ t₂ : NRTermIn α Γ .ur) :
    (Delta0BoundedFormula.eqUr t₁ t₂).size = 1 + t₁.size + t₂.size := by rfl

@[simp] lemma size_neUr {α : NRType → Type v} {Γ : List NRType} (t₁ t₂ : NRTermIn α Γ .ur) :
    (Delta0BoundedFormula.neUr t₁ t₂).size = 1 + t₁.size + t₂.size := by rfl

@[simp] lemma size_top {α : NRType → Type v} {Γ : List NRType} :
    (Delta0BoundedFormula.top (α := α) (Γ := Γ)).size = 1 := by rfl

@[simp] lemma size_bot {α : NRType → Type v} {Γ : List NRType} :
    (Delta0BoundedFormula.bot (α := α) (Γ := Γ)).size = 1 := by rfl

@[simp] lemma size_or {α : NRType → Type v} {Γ : List NRType} (φ ψ : Delta0BoundedFormula α Γ) :
    (φ.or ψ).size = 1 + φ.size + ψ.size := by rfl

@[simp] lemma size_and {α : NRType → Type v} {Γ : List NRType} (φ ψ : Delta0BoundedFormula α Γ) :
    (φ.and ψ).size = 1 + φ.size + ψ.size := by rfl

@[simp] lemma size_allMem {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (t :: Γ)) :
    (Delta0BoundedFormula.allMem b φ).size = 1 + b.size + φ.size := by rfl

@[simp] lemma size_exMem {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (t :: Γ)) :
    (Delta0BoundedFormula.exMem b φ).size = 1 + b.size + φ.size := by rfl

/-- Every `Δ₀` formula has positive syntactic size. -/
theorem size_pos {α : NRType → Type v} {Γ : List NRType} (φ : Delta0BoundedFormula α Γ) :
    0 < φ.size := by
  cases φ <;> simp [size] <;> omega

/-- A `Δ₀` formula is atomic if it is an Ur-element equality or inequality. -/
def IsAtomic {α : NRType → Type v} : ∀ {Γ : List NRType}, Delta0BoundedFormula α Γ → Prop
  | _, .eqUr _ _ => True
  | _, .neUr _ _ => True
  | _, _ => False

@[simp] lemma isAtomic_eqUr {α : NRType → Type v} {Γ : List NRType}
    (t₁ t₂ : NRTermIn α Γ .ur) : (Delta0BoundedFormula.eqUr t₁ t₂).IsAtomic := trivial

@[simp] lemma isAtomic_neUr {α : NRType → Type v} {Γ : List NRType}
    (t₁ t₂ : NRTermIn α Γ .ur) : (Delta0BoundedFormula.neUr t₁ t₂).IsAtomic := trivial

@[simp] lemma not_isAtomic_top {α : NRType → Type v} {Γ : List NRType} :
    ¬ (Delta0BoundedFormula.top (α := α) (Γ := Γ)).IsAtomic := not_false

@[simp] lemma not_isAtomic_bot {α : NRType → Type v} {Γ : List NRType} :
    ¬ (Delta0BoundedFormula.bot (α := α) (Γ := Γ)).IsAtomic := not_false

@[simp] lemma not_isAtomic_or {α : NRType → Type v} {Γ : List NRType}
    (φ ψ : Delta0BoundedFormula α Γ) : ¬ (φ.or ψ).IsAtomic := not_false

@[simp] lemma not_isAtomic_and {α : NRType → Type v} {Γ : List NRType}
    (φ ψ : Delta0BoundedFormula α Γ) : ¬ (φ.and ψ).IsAtomic := not_false

@[simp] lemma not_isAtomic_allMem {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (t :: Γ)) :
    ¬ (Delta0BoundedFormula.allMem b φ).IsAtomic := not_false

@[simp] lemma not_isAtomic_exMem {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (t :: Γ)) :
    ¬ (Delta0BoundedFormula.exMem b φ).IsAtomic := not_false

/-- A `Δ₀` formula is existential-leading (`EL`) if it is atomic, an existential quantifier, or
`⊥` (equivalently, its top-level connective is not `∨`, `∧`, `∀`, or `⊤`). -/
def IsExistentialLeading {α : NRType → Type v} :
    ∀ {Γ : List NRType}, Delta0BoundedFormula α Γ → Prop
  | _, .eqUr _ _ => True
  | _, .neUr _ _ => True
  | _, .bot => True
  | _, .exMem _ _ => True
  | _, _ => False

@[simp] lemma isEL_eqUr {α : NRType → Type v} {Γ : List NRType} (t₁ t₂ : NRTermIn α Γ .ur) :
    (Delta0BoundedFormula.eqUr t₁ t₂).IsExistentialLeading := trivial

@[simp] lemma isEL_neUr {α : NRType → Type v} {Γ : List NRType} (t₁ t₂ : NRTermIn α Γ .ur) :
    (Delta0BoundedFormula.neUr t₁ t₂).IsExistentialLeading := trivial

@[simp] lemma isEL_bot {α : NRType → Type v} {Γ : List NRType} :
    (Delta0BoundedFormula.bot (α := α) (Γ := Γ)).IsExistentialLeading := trivial

@[simp] lemma isEL_exMem {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (t :: Γ)) :
    (Delta0BoundedFormula.exMem b φ).IsExistentialLeading := trivial

@[simp] lemma not_isEL_top {α : NRType → Type v} {Γ : List NRType} :
    ¬ (Delta0BoundedFormula.top (α := α) (Γ := Γ)).IsExistentialLeading := not_false

@[simp] lemma not_isEL_or {α : NRType → Type v} {Γ : List NRType}
    (φ ψ : Delta0BoundedFormula α Γ) : ¬ (φ.or ψ).IsExistentialLeading := not_false

@[simp] lemma not_isEL_and {α : NRType → Type v} {Γ : List NRType}
    (φ ψ : Delta0BoundedFormula α Γ) : ¬ (φ.and ψ).IsExistentialLeading := not_false

@[simp] lemma not_isEL_allMem {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (t :: Γ)) :
    ¬ (Delta0BoundedFormula.allMem b φ).IsExistentialLeading := not_false

/-- De Morgan negation macro `¬ φ` dualizing all connectives, quantifiers, and Ur-atoms. -/
def neg {α : NRType → Type v} :
    ∀ {Γ : List NRType}, Delta0BoundedFormula α Γ → Delta0BoundedFormula α Γ
  | _, .eqUr t₁ t₂ => .neUr t₁ t₂
  | _, .neUr t₁ t₂ => .eqUr t₁ t₂
  | _, .top => .bot
  | _, .bot => .top
  | _, .or φ ψ => .and φ.neg ψ.neg
  | _, .and φ ψ => .or φ.neg ψ.neg
  | _, .allMem b φ => .exMem b φ.neg
  | _, .exMem b φ => .allMem b φ.neg

@[simp] lemma neg_eqUr {α : NRType → Type v} {Γ : List NRType} (t₁ t₂ : NRTermIn α Γ .ur) :
    (Delta0BoundedFormula.eqUr t₁ t₂).neg = .neUr t₁ t₂ := by rfl

@[simp] lemma neg_neUr {α : NRType → Type v} {Γ : List NRType} (t₁ t₂ : NRTermIn α Γ .ur) :
    (Delta0BoundedFormula.neUr t₁ t₂).neg = .eqUr t₁ t₂ := by rfl

@[simp] lemma neg_top {α : NRType → Type v} {Γ : List NRType} :
    (Delta0BoundedFormula.top (α := α) (Γ := Γ)).neg = .bot := by rfl

@[simp] lemma neg_bot {α : NRType → Type v} {Γ : List NRType} :
    (Delta0BoundedFormula.bot (α := α) (Γ := Γ)).neg = .top := by rfl

@[simp] lemma neg_or {α : NRType → Type v} {Γ : List NRType} (φ ψ : Delta0BoundedFormula α Γ) :
    (φ.or ψ).neg = φ.neg.and ψ.neg := by rfl

@[simp] lemma neg_and {α : NRType → Type v} {Γ : List NRType} (φ ψ : Delta0BoundedFormula α Γ) :
    (φ.and ψ).neg = φ.neg.or ψ.neg := by rfl

@[simp] lemma neg_allMem {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (t :: Γ)) :
    (Delta0BoundedFormula.allMem b φ).neg = .exMem b φ.neg := by rfl

@[simp] lemma neg_exMem {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (t :: Γ)) :
    (Delta0BoundedFormula.exMem b φ).neg = .allMem b φ.neg := by rfl

/-- De Morgan negation is an involution. -/
@[simp] theorem neg_neg {α : NRType → Type v} :
    ∀ {Γ : List NRType} (φ : Delta0BoundedFormula α Γ), φ.neg.neg = φ
  | _, .eqUr _ _ => rfl
  | _, .neUr _ _ => rfl
  | _, .top => rfl
  | _, .bot => rfl
  | _, .or φ ψ => by simp [neg_neg φ, neg_neg ψ]
  | _, .and φ ψ => by simp [neg_neg φ, neg_neg ψ]
  | _, .allMem _ φ => by simp [neg_neg φ]
  | _, .exMem _ φ => by simp [neg_neg φ]

/-- De Morgan negation preserves syntactic size. -/
@[simp] theorem size_neg {α : NRType → Type v} :
    ∀ {Γ : List NRType} (φ : Delta0BoundedFormula α Γ), φ.neg.size = φ.size
  | _, .eqUr _ _ => rfl
  | _, .neUr _ _ => rfl
  | _, .top => rfl
  | _, .bot => rfl
  | _, .or φ ψ => by simp [size, size_neg φ, size_neg ψ]
  | _, .and φ ψ => by simp [size, size_neg φ, size_neg ψ]
  | _, .allMem _ φ => by simp [size, size_neg φ]
  | _, .exMem _ φ => by simp [size, size_neg φ]

/-- Implication macro `φ → ψ := ¬φ ∨ ψ`. -/
def imp {α : NRType → Type v} {Γ : List NRType}
    (φ ψ : Delta0BoundedFormula α Γ) : Delta0BoundedFormula α Γ :=
  φ.neg.or ψ

/-- Unfolding equation for `Delta0BoundedFormula.imp`. -/
lemma imp_def {α : NRType → Type v} {Γ : List NRType}
    (φ ψ : Delta0BoundedFormula α Γ) : φ.imp ψ = φ.neg.or ψ := by rfl

/-- Bi-implication macro `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff {α : NRType → Type v} {Γ : List NRType}
    (φ ψ : Delta0BoundedFormula α Γ) : Delta0BoundedFormula α Γ :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Unfolding equation for `Delta0BoundedFormula.iff`. -/
lemma iff_def {α : NRType → Type v} {Γ : List NRType}
    (φ ψ : Delta0BoundedFormula α Γ) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := by rfl

/-- Lifts a term substitution under a bound quantifier of sort `s₀`. -/
def liftTermSubst {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (σ : ∀ ⦃t⦄, α t ⊕ BVar Γ t → NRTermIn β Δ t) {s₀ : NRType} :
    ∀ ⦃t⦄, α t ⊕ BVar (s₀ :: Γ) t → NRTermIn β (s₀ :: Δ) t
  | _, .inl a => (σ (.inl a)).mapVars (fun _ x ↦ x.map id BVar.succ)
  | _, .inr .zero => .var (.inr .zero)
  | _, .inr (.succ b) => (σ (.inr b)).mapVars (fun _ x ↦ x.map id BVar.succ)

@[simp] lemma liftTermSubst_inl {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (σ : ∀ ⦃t⦄, α t ⊕ BVar Γ t → NRTermIn β Δ t) {s₀ t : NRType} (a : α t) :
    liftTermSubst σ (s₀ := s₀) (.inl a) = (σ (.inl a)).mapVars (fun _ x ↦ x.map id BVar.succ) := by
  rfl

@[simp] lemma liftTermSubst_inr_zero {α : NRType → Type v} {β : NRType → Type w}
    {Γ Δ : List NRType} (σ : ∀ ⦃t⦄, α t ⊕ BVar Γ t → NRTermIn β Δ t) {s₀ : NRType} :
    liftTermSubst σ (s₀ := s₀) (.inr .zero) = .var (.inr .zero) := by rfl

@[simp] lemma liftTermSubst_inr_succ {α : NRType → Type v} {β : NRType → Type w}
    {Γ Δ : List NRType} (σ : ∀ ⦃t⦄, α t ⊕ BVar Γ t → NRTermIn β Δ t) {s₀ t : NRType}
    (b : BVar Γ t) :
    liftTermSubst σ (s₀ := s₀) (.inr (.succ b)) =
      (σ (.inr b)).mapVars (fun _ x ↦ x.map id BVar.succ) := by rfl

/-- Simultaneous capture-free substitution of terms for both free and bound variables. -/
def substTerm {α : NRType → Type v} {β : NRType → Type w} :
    ∀ {Γ Δ : List NRType},
      (∀ ⦃t⦄, α t ⊕ BVar Γ t → NRTermIn β Δ t) →
      Delta0BoundedFormula α Γ → Delta0BoundedFormula β Δ
  | _, _, σ, .eqUr t₁ t₂ => .eqUr (t₁.subst σ) (t₂.subst σ)
  | _, _, σ, .neUr t₁ t₂ => .neUr (t₁.subst σ) (t₂.subst σ)
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, σ, .or φ ψ => .or (φ.substTerm σ) (ψ.substTerm σ)
  | _, _, σ, .and φ ψ => .and (φ.substTerm σ) (ψ.substTerm σ)
  | _, _, σ, .allMem b φ => .allMem (b.subst σ) (φ.substTerm (liftTermSubst σ))
  | _, _, σ, .exMem b φ => .exMem (b.subst σ) (φ.substTerm (liftTermSubst σ))

@[simp] lemma substTerm_eqUr {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (σ : ∀ ⦃t⦄, α t ⊕ BVar Γ t → NRTermIn β Δ t) (t₁ t₂ : NRTermIn α Γ .ur) :
    (Delta0BoundedFormula.eqUr t₁ t₂).substTerm σ = .eqUr (t₁.subst σ) (t₂.subst σ) := by rfl

@[simp] lemma substTerm_neUr {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (σ : ∀ ⦃t⦄, α t ⊕ BVar Γ t → NRTermIn β Δ t) (t₁ t₂ : NRTermIn α Γ .ur) :
    (Delta0BoundedFormula.neUr t₁ t₂).substTerm σ = .neUr (t₁.subst σ) (t₂.subst σ) := by rfl

@[simp] lemma substTerm_top {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (σ : ∀ ⦃t⦄, α t ⊕ BVar Γ t → NRTermIn β Δ t) :
    (Delta0BoundedFormula.top (α := α) (Γ := Γ)).substTerm σ = .top := by rfl

@[simp] lemma substTerm_bot {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (σ : ∀ ⦃t⦄, α t ⊕ BVar Γ t → NRTermIn β Δ t) :
    (Delta0BoundedFormula.bot (α := α) (Γ := Γ)).substTerm σ = .bot := by rfl

@[simp] lemma substTerm_or {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (σ : ∀ ⦃t⦄, α t ⊕ BVar Γ t → NRTermIn β Δ t) (φ ψ : Delta0BoundedFormula α Γ) :
    (φ.or ψ).substTerm σ = (φ.substTerm σ).or (ψ.substTerm σ) := by rfl

@[simp] lemma substTerm_and {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    (σ : ∀ ⦃t⦄, α t ⊕ BVar Γ t → NRTermIn β Δ t) (φ ψ : Delta0BoundedFormula α Γ) :
    (φ.and ψ).substTerm σ = (φ.substTerm σ).and (ψ.substTerm σ) := by rfl

@[simp] lemma substTerm_allMem {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    {t : NRType} (σ : ∀ ⦃r⦄, α r ⊕ BVar Γ r → NRTermIn β Δ r)
    (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (t :: Γ)) :
    (Delta0BoundedFormula.allMem b φ).substTerm σ =
      .allMem (b.subst σ) (φ.substTerm (liftTermSubst σ)) := by rfl

@[simp] lemma substTerm_exMem {α : NRType → Type v} {β : NRType → Type w} {Γ Δ : List NRType}
    {t : NRType} (σ : ∀ ⦃r⦄, α r ⊕ BVar Γ r → NRTermIn β Δ r)
    (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (t :: Γ)) :
    (Delta0BoundedFormula.exMem b φ).substTerm σ =
      .exMem (b.subst σ) (φ.substTerm (liftTermSubst σ)) := by rfl

/-- Capture-free substitution of free variables `α → NRTerm β` in a `Δ₀` formula. -/
def substFree {α : NRType → Type v} {β : NRType → Type w} {Γ : List NRType}
    (σ : ∀ ⦃t⦄, α t → NRTerm β t) (φ : Delta0BoundedFormula α Γ) : Delta0BoundedFormula β Γ :=
  φ.substTerm (fun _ x ↦ match x with
    | .inl a => (σ a).mapVars (fun _ y ↦ .inl y)
    | .inr b => .var (.inr b))

/-- Unfolding equation for `Delta0BoundedFormula.substFree`. -/
lemma substFree_def {α : NRType → Type v} {β : NRType → Type w} {Γ : List NRType}
    (σ : ∀ ⦃t⦄, α t → NRTerm β t) (φ : Delta0BoundedFormula α Γ) :
    φ.substFree σ = φ.substTerm (fun _ x ↦ match x with
      | .inl a => (σ a).mapVars (fun _ y ↦ .inl y)
      | .inr b => .var (.inr b)) := by rfl

/-- Single free-variable substitution `φ[u / x]` in a `Δ₀` formula. -/
def substVar {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType} {t₀ : NRType}
    (x : α t₀) (u : NRTerm α t₀) (φ : Delta0BoundedFormula α Γ) : Delta0BoundedFormula α Γ :=
  φ.substFree (NRTerm.singleSubst x u)

/-- Unfolding equation for `Delta0BoundedFormula.substVar`. -/
lemma substVar_def {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType} {t₀ : NRType}
    (x : α t₀) (u : NRTerm α t₀) (φ : Delta0BoundedFormula α Γ) :
    φ.substVar x u = φ.substFree (NRTerm.singleSubst x u) := by rfl

/-- Opens the innermost bound variable `BVar.zero` of `φ` with term `u`. -/
def open0 {α : NRType → Type v} {Γ : List NRType} {t₀ : NRType}
    (u : NRTermIn α Γ t₀) (φ : Delta0BoundedFormula α (t₀ :: Γ)) : Delta0BoundedFormula α Γ :=
  φ.substTerm (fun _ x ↦ match x with
    | .inl a => .var (.inl a)
    | .inr .zero => u
    | .inr (.succ b) => .var (.inr b))

/-- Unfolding equation for `Delta0BoundedFormula.open0`. -/
lemma open0_def {α : NRType → Type v} {Γ : List NRType} {t₀ : NRType}
    (u : NRTermIn α Γ t₀) (φ : Delta0BoundedFormula α (t₀ :: Γ)) :
    φ.open0 u = φ.substTerm (fun _ x ↦ match x with
      | .inl a => .var (.inl a)
      | .inr .zero => u
      | .inr (.succ b) => .var (.inr b)) := by rfl

/-- Weakens the bound-variable context by inserting an unused binder at depth `0`. -/
def weakenBound {α : NRType → Type v} {Γ : List NRType} {s₀ : NRType}
    (φ : Delta0BoundedFormula α Γ) : Delta0BoundedFormula α (s₀ :: Γ) :=
  φ.substTerm (fun _ x ↦ match x with
    | .inl a => .var (.inl a)
    | .inr b => .var (.inr (.succ b)))

/-- Unfolding equation for `Delta0BoundedFormula.weakenBound`. -/
lemma weakenBound_def {α : NRType → Type v} {Γ : List NRType} {s₀ : NRType}
    (φ : Delta0BoundedFormula α Γ) :
    φ.weakenBound (s₀ := s₀) = φ.substTerm (fun _ x ↦ match x with
      | .inl a => .var (.inl a)
      | .inr b => .var (.inr (.succ b))) := by rfl

/-- Weakens the bound-variable context by inserting an unused binder at depth `1` (under depth
`0`). -/
def weakenBound1 {α : NRType → Type v} {Γ : List NRType} {u s₀ : NRType}
    (φ : Delta0BoundedFormula α (u :: Γ)) : Delta0BoundedFormula α (u :: s₀ :: Γ) :=
  φ.substTerm (fun _ x ↦ match x with
    | .inl a => .var (.inl a)
    | .inr .zero => .var (.inr .zero)
    | .inr (.succ b) => .var (.inr (.succ (.succ b))))

/-- Unfolding equation for `Delta0BoundedFormula.weakenBound1`. -/
lemma weakenBound1_def {α : NRType → Type v} {Γ : List NRType} {u s₀ : NRType}
    (φ : Delta0BoundedFormula α (u :: Γ)) :
    φ.weakenBound1 (s₀ := s₀) = φ.substTerm (fun _ x ↦ match x with
      | .inl a => .var (.inl a)
      | .inr .zero => .var (.inr .zero)
      | .inr (.succ b) => .var (.inr (.succ (.succ b)))) := by rfl

/-- Shifts a term in context `Γ` into context `s₀ :: Γ`. -/
def shiftTerm {α : NRType → Type v} {Γ : List NRType} {s₀ t : NRType}
    (u : NRTermIn α Γ t) : NRTermIn α (s₀ :: Γ) t :=
  u.mapVars (fun _ x ↦ x.map id BVar.succ)

/-- Unfolding equation for `Delta0BoundedFormula.shiftTerm`. -/
lemma shiftTerm_def {α : NRType → Type v} {Γ : List NRType} {s₀ t : NRType}
    (u : NRTermIn α Γ t) :
    shiftTerm (s₀ := s₀) u = u.mapVars (fun _ x ↦ x.map id BVar.succ) := by rfl

@[simp] lemma shiftTerm_var_inl {α : NRType → Type v} {Γ : List NRType} {s₀ t : NRType}
    (a : α t) :
    shiftTerm (s₀ := s₀) (NRTerm.var (.inl a) : NRTermIn α Γ t) = .var (.inl a) := by rfl

@[simp] lemma shiftTerm_var_inr {α : NRType → Type v} {Γ : List NRType} {s₀ t : NRType}
    (b : BVar Γ t) :
    shiftTerm (s₀ := s₀) (NRTerm.var (.inr b) : NRTermIn α Γ t) = .var (.inr b.succ) := by rfl

@[simp] lemma shiftTerm_unit {α : NRType → Type v} {Γ : List NRType} {s₀ : NRType} :
    shiftTerm (s₀ := s₀) (NRTerm.unit : NRTermIn α Γ .unit) = .unit := by rfl

@[simp] lemma shiftTerm_pair {α : NRType → Type v} {Γ : List NRType} {s₀ t₁ t₂ : NRType}
    (u₁ : NRTermIn α Γ t₁) (u₂ : NRTermIn α Γ t₂) :
    shiftTerm (s₀ := s₀) (NRTerm.pair u₁ u₂) = .pair (shiftTerm u₁) (shiftTerm u₂) := by rfl

@[simp] lemma shiftTerm_fst {α : NRType → Type v} {Γ : List NRType} {s₀ t₁ t₂ : NRType}
    (u : NRTermIn α Γ (.prod t₁ t₂)) :
    shiftTerm (s₀ := s₀) u.fst = (shiftTerm u).fst := by rfl

@[simp] lemma shiftTerm_snd {α : NRType → Type v} {Γ : List NRType} {s₀ t₁ t₂ : NRType}
    (u : NRTermIn α Γ (.prod t₁ t₂)) :
    shiftTerm (s₀ := s₀) u.snd = (shiftTerm u).snd := by rfl

/-- Finite set of free variables occurring in a `Δ₀` formula. -/
def freeVars {α : NRType → Type v} [∀ t, DecidableEq (α t)] :
    ∀ {Γ : List NRType}, Delta0BoundedFormula α Γ → Finset (Σ t : NRType, α t)
  | _, .eqUr t₁ t₂ => t₁.freeVars ∪ t₂.freeVars
  | _, .neUr t₁ t₂ => t₁.freeVars ∪ t₂.freeVars
  | _, .top => ∅
  | _, .bot => ∅
  | _, .or φ ψ => φ.freeVars ∪ ψ.freeVars
  | _, .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | _, .allMem b φ => b.freeVars ∪ φ.freeVars
  | _, .exMem b φ => b.freeVars ∪ φ.freeVars

@[simp] lemma freeVars_eqUr {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType}
    (t₁ t₂ : NRTermIn α Γ .ur) :
    (Delta0BoundedFormula.eqUr t₁ t₂).freeVars = t₁.freeVars ∪ t₂.freeVars := by rfl

@[simp] lemma freeVars_neUr {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType}
    (t₁ t₂ : NRTermIn α Γ .ur) :
    (Delta0BoundedFormula.neUr t₁ t₂).freeVars = t₁.freeVars ∪ t₂.freeVars := by rfl

@[simp] lemma freeVars_top {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType} :
    (Delta0BoundedFormula.top (α := α) (Γ := Γ)).freeVars = ∅ := by rfl

@[simp] lemma freeVars_bot {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType} :
    (Delta0BoundedFormula.bot (α := α) (Γ := Γ)).freeVars = ∅ := by rfl

@[simp] lemma freeVars_or {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType}
    (φ ψ : Delta0BoundedFormula α Γ) : (φ.or ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

@[simp] lemma freeVars_and {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType}
    (φ ψ : Delta0BoundedFormula α Γ) : (φ.and ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

@[simp] lemma freeVars_allMem {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType}
    {t : NRType} (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (t :: Γ)) :
    (Delta0BoundedFormula.allMem b φ).freeVars = b.freeVars ∪ φ.freeVars := by rfl

@[simp] lemma freeVars_exMem {α : NRType → Type v} [∀ t, DecidableEq (α t)] {Γ : List NRType}
    {t : NRType} (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (t :: Γ)) :
    (Delta0BoundedFormula.exMem b φ).freeVars = b.freeVars ∪ φ.freeVars := by rfl

/-! ### Extensionality Macros and Subtype-Occurrence Quantifiers -/

/-- Equality up to extensionality `u₁ ≡_t u₂` as a `Δ₀` formula, defined by structural recursion
on the type `t`. -/
def equivExt {α : NRType → Type v} :
    ∀ (t : NRType) {Γ : List NRType},
      NRTermIn α Γ t → NRTermIn α Γ t → Delta0BoundedFormula α Γ
  | .ur, _, u₁, u₂ => .eqUr u₁ u₂
  | .unit, _, _, _ => .top
  | .prod t₁ t₂, _, u₁, u₂ =>
      (equivExt t₁ u₁.fst u₂.fst).and (equivExt t₂ u₁.snd u₂.snd)
  | .set t, _, u₁, u₂ =>
      (Delta0BoundedFormula.allMem u₁ (Delta0BoundedFormula.exMem (shiftTerm u₂)
        (equivExt t (shiftTerm (.var (.inr .zero))) (.var (.inr .zero))))).and
      (Delta0BoundedFormula.allMem u₂ (Delta0BoundedFormula.exMem (shiftTerm u₁)
        (equivExt t (shiftTerm (.var (.inr .zero))) (.var (.inr .zero)))))

@[simp] lemma equivExt_ur {α : NRType → Type v} {Γ : List NRType} (u₁ u₂ : NRTermIn α Γ .ur) :
    equivExt .ur u₁ u₂ = .eqUr u₁ u₂ := by rfl

@[simp] lemma equivExt_unit {α : NRType → Type v} {Γ : List NRType}
    (u₁ u₂ : NRTermIn α Γ .unit) : equivExt .unit u₁ u₂ = .top := by rfl

@[simp] lemma equivExt_prod {α : NRType → Type v} {Γ : List NRType} {t₁ t₂ : NRType}
    (u₁ u₂ : NRTermIn α Γ (.prod t₁ t₂)) :
    equivExt (.prod t₁ t₂) u₁ u₂ = (equivExt t₁ u₁.fst u₂.fst).and (equivExt t₂ u₁.snd u₂.snd) := by
  rfl

/-- Membership up to extensionality `u ∈̃_t s := ∃ z ∈_t s, u ≡_t z`. -/
def memExt {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (u : NRTermIn α Γ t) (s : NRTermIn α Γ (.set t)) : Delta0BoundedFormula α Γ :=
  .exMem s (equivExt t (shiftTerm u) (.var (.inr .zero)))

/-- Unfolding equation for `Delta0BoundedFormula.memExt`. -/
lemma memExt_def {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (u : NRTermIn α Γ t) (s : NRTermIn α Γ (.set t)) :
    memExt u s = .exMem s (equivExt t (shiftTerm u) (.var (.inr .zero))) := by rfl

/-- Inclusion up to extensionality `s₁ ⊆_t s₂ := ∀ z ∈_t s₁, z ∈̃_t s₂`. -/
def subsetExt {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (s₁ s₂ : NRTermIn α Γ (.set t)) : Delta0BoundedFormula α Γ :=
  .allMem s₁ (memExt (.var (.inr .zero)) (shiftTerm s₂))

/-- Unfolding equation for `Delta0BoundedFormula.subsetExt`. -/
lemma subsetExt_def {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (s₁ s₂ : NRTermIn α Γ (.set t)) :
    subsetExt s₁ s₂ = .allMem s₁ (memExt (.var (.inr .zero)) (shiftTerm s₂)) := by rfl

/-- `equivExt (.set t) s₁ s₂` is definitionally `subsetExt s₁ s₂ ∧ subsetExt s₂ s₁`. -/
@[simp] lemma equivExt_set_eq_and_subsetExt {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (s₁ s₂ : NRTermIn α Γ (.set t)) :
    equivExt (.set t) s₁ s₂ = (subsetExt s₁ s₂).and (subsetExt s₂ s₁) := by rfl

/-- Bounded universal quantification along a subtype occurrence path `∀ x ∈_p t, φ(x)`. -/
def allOcc {α : NRType → Type v} :
    ∀ {t u : NRType} {Γ : List NRType},
      SubtypeOcc t u → NRTermIn α Γ t → Delta0BoundedFormula α (u :: Γ) →
      Delta0BoundedFormula α Γ
  | _, _, _, .nil, b, φ => φ.open0 b
  | _, _, _, .mem p, b, φ => .allMem b (allOcc p (.var (.inr .zero)) φ.weakenBound1)
  | _, _, _, .fst p, b, φ => allOcc p b.fst φ
  | _, _, _, .snd p, b, φ => allOcc p b.snd φ

@[simp] lemma allOcc_nil {α : NRType → Type v} {t : NRType} {Γ : List NRType}
    (b : NRTermIn α Γ t) (φ : Delta0BoundedFormula α (t :: Γ)) :
    allOcc .nil b φ = φ.open0 b := by rfl

@[simp] lemma allOcc_mem {α : NRType → Type v} {t u : NRType} {Γ : List NRType}
    (p : SubtypeOcc t u) (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (u :: Γ)) :
    allOcc p.mem b φ = .allMem b (allOcc p (.var (.inr .zero)) φ.weakenBound1) := by rfl

@[simp] lemma allOcc_fst {α : NRType → Type v} {t₁ t₂ u : NRType} {Γ : List NRType}
    (p : SubtypeOcc t₁ u) (b : NRTermIn α Γ (.prod t₁ t₂))
    (φ : Delta0BoundedFormula α (u :: Γ)) :
    allOcc (SubtypeOcc.fst (t₂ := t₂) p) b φ = allOcc p b.fst φ := by rfl

@[simp] lemma allOcc_snd {α : NRType → Type v} {t₁ t₂ u : NRType} {Γ : List NRType}
    (p : SubtypeOcc t₂ u) (b : NRTermIn α Γ (.prod t₁ t₂))
    (φ : Delta0BoundedFormula α (u :: Γ)) :
    allOcc (SubtypeOcc.snd (t₁ := t₁) p) b φ = allOcc p b.snd φ := by rfl

/-- Bounded existential quantification along a subtype occurrence path `∃ x ∈_p t, φ(x)`. -/
def exOcc {α : NRType → Type v} :
    ∀ {t u : NRType} {Γ : List NRType},
      SubtypeOcc t u → NRTermIn α Γ t → Delta0BoundedFormula α (u :: Γ) →
      Delta0BoundedFormula α Γ
  | _, _, _, .nil, b, φ => φ.open0 b
  | _, _, _, .mem p, b, φ => .exMem b (exOcc p (.var (.inr .zero)) φ.weakenBound1)
  | _, _, _, .fst p, b, φ => exOcc p b.fst φ
  | _, _, _, .snd p, b, φ => exOcc p b.snd φ

@[simp] lemma exOcc_nil {α : NRType → Type v} {t : NRType} {Γ : List NRType}
    (b : NRTermIn α Γ t) (φ : Delta0BoundedFormula α (t :: Γ)) :
    exOcc .nil b φ = φ.open0 b := by rfl

@[simp] lemma exOcc_mem {α : NRType → Type v} {t u : NRType} {Γ : List NRType}
    (p : SubtypeOcc t u) (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (u :: Γ)) :
    exOcc p.mem b φ = .exMem b (exOcc p (.var (.inr .zero)) φ.weakenBound1) := by rfl

@[simp] lemma exOcc_fst {α : NRType → Type v} {t₁ t₂ u : NRType} {Γ : List NRType}
    (p : SubtypeOcc t₁ u) (b : NRTermIn α Γ (.prod t₁ t₂))
    (φ : Delta0BoundedFormula α (u :: Γ)) :
    exOcc (SubtypeOcc.fst (t₂ := t₂) p) b φ = exOcc p b.fst φ := by rfl

@[simp] lemma exOcc_snd {α : NRType → Type v} {t₁ t₂ u : NRType} {Γ : List NRType}
    (p : SubtypeOcc t₂ u) (b : NRTermIn α Γ (.prod t₁ t₂))
    (φ : Delta0BoundedFormula α (u :: Γ)) :
    exOcc (SubtypeOcc.snd (t₁ := t₁) p) b φ = exOcc p b.snd φ := by rfl

/-! ### Tarski Semantics and Collapse Invariance -/

/-- Combines a free-variable valuation `v` and bound-variable assignment `xs` into a valuation on
`α t ⊕ BVar Γ t`. -/
def envSum {α : NRType → Type v} {M : NRType → Type u} {Γ : List NRType}
    (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t) :
    ∀ t, α t ⊕ BVar Γ t → M t
  | t, .inl a => v t a
  | _, .inr b => xs b

/-- Unfolding equation for `Delta0BoundedFormula.envSum`. -/
lemma envSum_def {α : NRType → Type v} {M : NRType → Type u} {Γ : List NRType}
    (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t) (t : NRType) (x : α t ⊕ BVar Γ t) :
    envSum v xs t x = match x with | .inl a => v t a | .inr b => xs b := by
  cases x <;> rfl

@[simp] lemma envSum_inl {α : NRType → Type v} {M : NRType → Type u} {Γ : List NRType}
    (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t) {t : NRType} (a : α t) :
    envSum v xs t (.inl a) = v t a := by rfl

@[simp] lemma envSum_inr {α : NRType → Type v} {M : NRType → Type u} {Γ : List NRType}
    (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t) {t : NRType} (b : BVar Γ t) :
    envSum v xs t (.inr b) = xs b := by rfl

/-- Tarski satisfaction of a `Δ₀` bounded formula in any nested relational structure `M`. -/
def Realize {α : NRType → Type v} (M : NRType → Type u) [NRStructure M] :
    ∀ {Γ : List NRType},
      (∀ t, α t → M t) → (∀ ⦃t⦄, BVar Γ t → M t) → Delta0BoundedFormula α Γ → Prop
  | _, v, xs, .eqUr t₁ t₂ => t₁.eval M (envSum v xs) = t₂.eval M (envSum v xs)
  | _, v, xs, .neUr t₁ t₂ => t₁.eval M (envSum v xs) ≠ t₂.eval M (envSum v xs)
  | _, _, _, .top => True
  | _, _, _, .bot => False
  | _, v, xs, .or φ ψ => φ.Realize M v xs ∨ ψ.Realize M v xs
  | _, v, xs, .and φ ψ => φ.Realize M v xs ∧ ψ.Realize M v xs
  | _, v, xs, .allMem b φ =>
      ∀ x, NRStructure.mem x (b.eval M (envSum v xs)) → φ.Realize M v (BVar.cons x xs)
  | _, v, xs, .exMem b φ =>
      ∃ x, NRStructure.mem x (b.eval M (envSum v xs)) ∧ φ.Realize M v (BVar.cons x xs)

@[simp] lemma realize_eqUr {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t)
    (t₁ t₂ : NRTermIn α Γ .ur) :
    (Delta0BoundedFormula.eqUr t₁ t₂).Realize M v xs ↔
      t₁.eval M (envSum v xs) = t₂.eval M (envSum v xs) := Iff.rfl

@[simp] lemma realize_neUr {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t)
    (t₁ t₂ : NRTermIn α Γ .ur) :
    (Delta0BoundedFormula.neUr t₁ t₂).Realize M v xs ↔
      t₁.eval M (envSum v xs) ≠ t₂.eval M (envSum v xs) := Iff.rfl

@[simp] lemma realize_top {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t) :
    (Delta0BoundedFormula.top (α := α) (Γ := Γ)).Realize M v xs ↔ True := Iff.rfl

@[simp] lemma realize_bot {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t) :
    (Delta0BoundedFormula.bot (α := α) (Γ := Γ)).Realize M v xs ↔ False := Iff.rfl

@[simp] lemma realize_or {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t)
    (φ ψ : Delta0BoundedFormula α Γ) :
    (φ.or ψ).Realize M v xs ↔ φ.Realize M v xs ∨ ψ.Realize M v xs := Iff.rfl

@[simp] lemma realize_and {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t)
    (φ ψ : Delta0BoundedFormula α Γ) :
    (φ.and ψ).Realize M v xs ↔ φ.Realize M v xs ∧ ψ.Realize M v xs := Iff.rfl

@[simp] lemma realize_allMem {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} {t : NRType} (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r)
    (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (t :: Γ)) :
    (Delta0BoundedFormula.allMem b φ).Realize M v xs ↔
      ∀ x, NRStructure.mem x (b.eval M (envSum v xs)) → φ.Realize M v (BVar.cons x xs) := Iff.rfl

@[simp] lemma realize_exMem {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} {t : NRType} (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r)
    (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (t :: Γ)) :
    (Delta0BoundedFormula.exMem b φ).Realize M v xs ↔
      ∃ x, NRStructure.mem x (b.eval M (envSum v xs)) ∧ φ.Realize M v (BVar.cons x xs) := Iff.rfl

/-- Classical negation law for the De Morgan macro `neg`. -/
@[simp] theorem realize_neg {α : NRType → Type v} (M : NRType → Type u) [NRStructure M] :
    ∀ {Γ : List NRType} (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t)
      (φ : Delta0BoundedFormula α Γ),
      φ.neg.Realize M v xs ↔ ¬ φ.Realize M v xs
  | _, _, _, .eqUr _ _ => Iff.rfl
  | _, _, _, .neUr _ _ => not_not.symm
  | _, _, _, .top => by simp
  | _, _, _, .bot => by simp
  | _, v, xs, .or φ ψ => by simp [realize_neg M v xs φ, realize_neg M v xs ψ, not_or]
  | _, v, xs, .and φ ψ => by
    simp [realize_neg M v xs φ, realize_neg M v xs ψ]
    tauto
  | _, v, xs, .allMem b φ => by
    simp [realize_neg M v (BVar.cons _ xs) φ]
  | _, v, xs, .exMem b φ => by
    simp [realize_neg M v (BVar.cons _ xs) φ]

@[simp] theorem realize_imp {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t)
    (φ ψ : Delta0BoundedFormula α Γ) :
    (φ.imp ψ).Realize M v xs ↔ (φ.Realize M v xs → ψ.Realize M v xs) := by
  simp [imp_def, imp_iff_not_or]

@[simp] theorem realize_iff {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t)
    (φ ψ : Delta0BoundedFormula α Γ) :
    (φ.iff ψ).Realize M v xs ↔ (φ.Realize M v xs ↔ ψ.Realize M v xs) := by
  simp [iff_def, iff_iff_implies_and_implies]

/-- Evaluating a shifted term under `BVar.cons a xs` equals evaluating under `xs`. -/
@[simp] theorem eval_shiftTerm {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} {s₀ t : NRType} (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r)
    (a : M s₀) (u : NRTermIn α Γ t) :
    (shiftTerm (s₀ := s₀) u).eval M (envSum v (BVar.cons a xs)) = u.eval M (envSum v xs) := by
  rw [shiftTerm, NRTerm.eval_mapVars]
  congr 1
  funext r x
  cases x <;> rfl

/-- Substitution lemma for `Delta0BoundedFormula.substTerm`. -/
theorem realize_substTerm {α : NRType → Type v} {β : NRType → Type w}
    (M : NRType → Type u) [NRStructure M] :
    ∀ {Γ Δ : List NRType}
      (σ : ∀ ⦃t⦄, α t ⊕ BVar Γ t → NRTermIn β Δ t)
      (v : ∀ t, β t → M t) (xs : ∀ ⦃t⦄, BVar Δ t → M t)
      (φ : Delta0BoundedFormula α Γ),
      (φ.substTerm σ).Realize M v xs ↔
        φ.Realize M
          (fun _ a ↦ (σ (.inl a)).eval M (envSum v xs))
          (fun ⦃_⦄ b ↦ (σ (.inr b)).eval M (envSum v xs))
  | _, _, σ, v, xs, .eqUr t₁ t₂ => by
    simp only [substTerm, realize_eqUr, NRTerm.eval_subst]
    have hEq : (fun t (x : α t ⊕ BVar _ t) ↦ (σ x).eval M (envSum v xs)) =
        envSum (fun _ a ↦ (σ (.inl a)).eval M (envSum v xs))
          (fun ⦃_⦄ b ↦ (σ (.inr b)).eval M (envSum v xs)) := by
      funext t x; cases x <;> rfl
    rw [hEq]
  | _, _, σ, v, xs, .neUr t₁ t₂ => by
    simp only [substTerm, realize_neUr, NRTerm.eval_subst]
    have hEq : (fun t (x : α t ⊕ BVar _ t) ↦ (σ x).eval M (envSum v xs)) =
        envSum (fun _ a ↦ (σ (.inl a)).eval M (envSum v xs))
          (fun ⦃_⦄ b ↦ (σ (.inr b)).eval M (envSum v xs)) := by
      funext t x; cases x <;> rfl
    rw [hEq]
  | _, _, _, _, _, .top => Iff.rfl
  | _, _, _, _, _, .bot => Iff.rfl
  | _, _, σ, v, xs, .or φ ψ => by
    simp [substTerm, realize_substTerm M σ v xs φ, realize_substTerm M σ v xs ψ]
  | _, _, σ, v, xs, .and φ ψ => by
    simp [substTerm, realize_substTerm M σ v xs φ, realize_substTerm M σ v xs ψ]
  | _, _, σ, v, xs, .allMem b φ => by
    simp only [substTerm, realize_allMem, NRTerm.eval_subst]
    have hEqB : (fun t (x : α t ⊕ BVar _ t) ↦ (σ x).eval M (envSum v xs)) =
        envSum (fun _ a ↦ (σ (.inl a)).eval M (envSum v xs))
          (fun ⦃_⦄ b ↦ (σ (.inr b)).eval M (envSum v xs)) := by
      funext t x; cases x <;> rfl
    rw [hEqB]
    refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
    rw [realize_substTerm M (liftTermSubst σ) v (BVar.cons a xs) φ]
    have hV : (fun t (c : α t) ↦
        (liftTermSubst σ (.inl c)).eval M (envSum v (BVar.cons a xs))) =
        (fun _ c ↦ (σ (.inl c)).eval M (envSum v xs)) := by
      funext t c
      exact eval_shiftTerm M v xs a (σ (.inl c))
    have hX : (fun ⦃t⦄ (b' : BVar (_ :: _) t) ↦
        (liftTermSubst σ (.inr b')).eval M (envSum v (BVar.cons a xs))) =
        BVar.cons a (fun ⦃_⦄ b' ↦ (σ (.inr b')).eval M (envSum v xs)) := by
      funext t b'
      cases b' with
      | zero => rfl
      | succ b'' => exact eval_shiftTerm M v xs a (σ (.inr b''))
    rw [hV, hX]
  | _, _, σ, v, xs, .exMem b φ => by
    simp only [substTerm, realize_exMem, NRTerm.eval_subst]
    have hEqB : (fun t (x : α t ⊕ BVar _ t) ↦ (σ x).eval M (envSum v xs)) =
        envSum (fun _ a ↦ (σ (.inl a)).eval M (envSum v xs))
          (fun ⦃_⦄ b ↦ (σ (.inr b)).eval M (envSum v xs)) := by
      funext t x; cases x <;> rfl
    rw [hEqB]
    refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
    rw [realize_substTerm M (liftTermSubst σ) v (BVar.cons a xs) φ]
    have hV : (fun t (c : α t) ↦
        (liftTermSubst σ (.inl c)).eval M (envSum v (BVar.cons a xs))) =
        (fun _ c ↦ (σ (.inl c)).eval M (envSum v xs)) := by
      funext t c
      exact eval_shiftTerm M v xs a (σ (.inl c))
    have hX : (fun ⦃t⦄ (b' : BVar (_ :: _) t) ↦
        (liftTermSubst σ (.inr b')).eval M (envSum v (BVar.cons a xs))) =
        BVar.cons a (fun ⦃_⦄ b' ↦ (σ (.inr b')).eval M (envSum v xs)) := by
      funext t b'
      cases b' with
      | zero => rfl
      | succ b'' => exact eval_shiftTerm M v xs a (σ (.inr b''))
    rw [hV, hX]

/-- Substitution lemma for `Delta0BoundedFormula.substFree`. -/
theorem realize_substFree {α : NRType → Type v} {β : NRType → Type w}
    (M : NRType → Type u) [NRStructure M] {Γ : List NRType}
    (σ : ∀ ⦃t⦄, α t → NRTerm β t) (v : ∀ t, β t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t)
    (φ : Delta0BoundedFormula α Γ) :
    (φ.substFree σ).Realize M v xs ↔ φ.Realize M (fun _ a ↦ (σ a).eval M v) xs := by
  rw [substFree_def, realize_substTerm]
  have hV : (fun t (a : α t) ↦
      ((σ a).mapVars (fun _ y ↦ Sum.inl y)).eval M (envSum v xs)) =
      (fun _ a ↦ (σ a).eval M v) := by
    funext t a
    rw [NRTerm.eval_mapVars]
    rfl
  have hX : (fun ⦃t⦄ (b : BVar Γ t) ↦
      (NRTerm.var (Sum.inr b) : NRTermIn β Γ t).eval M (envSum v xs)) = xs := by
    funext t b; rfl
  rw [hV, hX]

/-- Opening lemma for `Delta0BoundedFormula.open0`. -/
theorem realize_open0 {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} {t₀ : NRType} (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t)
    (u : NRTermIn α Γ t₀) (φ : Delta0BoundedFormula α (t₀ :: Γ)) :
    (φ.open0 u).Realize M v xs ↔ φ.Realize M v (BVar.cons (u.eval M (envSum v xs)) xs) := by
  convert realize_substTerm M
    (fun _ x ↦ match x with
      | .inl a => .var (.inl a)
      | .inr .zero => u
      | .inr (.succ b) => .var (.inr b)) v xs φ
  · rfl
  · rfl
  · rename_i b
    cases b <;> rfl

/-- Truth of every `Δ₀` formula is invariant under the typed Mostowski collapse of any general
nested relational structure `M` into the standard nested relational structure over `M .ur`. -/
theorem realize_collapse_iff {α : NRType → Type v} (M : NRType → Type u) [NRStructure M] :
    ∀ {Γ : List NRType} (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t)
      (φ : Delta0BoundedFormula α Γ),
      φ.Realize (NRVal (M .ur))
        (fun t a ↦ NRStructure.collapse M t (v t a))
        (fun ⦃t⦄ b ↦ NRStructure.collapse M t (xs b)) ↔
      φ.Realize M v xs
  | _, v, xs, .eqUr t₁ t₂ => by
    simp only [realize_eqUr]
    have hEnv : envSum (fun t a ↦ NRStructure.collapse M t (v t a))
        (fun ⦃t⦄ b ↦ NRStructure.collapse M t (xs b)) =
        fun t x ↦ NRStructure.collapse M t (envSum v xs t x) := by
      funext t x; cases x <;> rfl
    rw [hEnv, ← NRTerm.eval_collapse M (envSum v xs) t₁,
      ← NRTerm.eval_collapse M (envSum v xs) t₂, NRStructure.collapse_ur, NRStructure.collapse_ur]
  | _, v, xs, .neUr t₁ t₂ => by
    simp only [realize_neUr]
    have hEnv : envSum (fun t a ↦ NRStructure.collapse M t (v t a))
        (fun ⦃t⦄ b ↦ NRStructure.collapse M t (xs b)) =
        fun t x ↦ NRStructure.collapse M t (envSum v xs t x) := by
      funext t x; cases x <;> rfl
    rw [hEnv, ← NRTerm.eval_collapse M (envSum v xs) t₁,
      ← NRTerm.eval_collapse M (envSum v xs) t₂, NRStructure.collapse_ur, NRStructure.collapse_ur]
  | _, _, _, .top => Iff.rfl
  | _, _, _, .bot => Iff.rfl
  | _, v, xs, .or φ ψ => by
    simp [realize_collapse_iff M v xs φ, realize_collapse_iff M v xs ψ]
  | _, v, xs, .and φ ψ => by
    simp [realize_collapse_iff M v xs φ, realize_collapse_iff M v xs ψ]
  | _, v, xs, .allMem b φ => by
    simp only [realize_allMem]
    have hEnv : envSum (fun t a ↦ NRStructure.collapse M t (v t a))
        (fun ⦃t⦄ b' ↦ NRStructure.collapse M t (xs b')) =
        fun t x ↦ NRStructure.collapse M t (envSum v xs t x) := by
      funext t x; cases x <;> rfl
    rw [hEnv, ← NRTerm.eval_collapse M (envSum v xs) b]
    constructor
    · intro h x hx
      have h' := h (NRStructure.collapse M _ x)
        ((NRStructure.mem_collapse_iff M _ _).mpr ⟨x, hx, rfl⟩)
      rw [← BVar.comp_cons (NRStructure.collapse M) x xs] at h'
      exact (realize_collapse_iff M v (BVar.cons x xs) φ).mp h'
    · intro h y hy
      rcases (NRStructure.mem_collapse_iff M _ _).mp hy with ⟨x, hx, rfl⟩
      rw [← BVar.comp_cons (NRStructure.collapse M) x xs]
      exact (realize_collapse_iff M v (BVar.cons x xs) φ).mpr (h x hx)
  | _, v, xs, .exMem b φ => by
    simp only [realize_exMem]
    have hEnv : envSum (fun t a ↦ NRStructure.collapse M t (v t a))
        (fun ⦃t⦄ b' ↦ NRStructure.collapse M t (xs b')) =
        fun t x ↦ NRStructure.collapse M t (envSum v xs t x) := by
      funext t x; cases x <;> rfl
    rw [hEnv, ← NRTerm.eval_collapse M (envSum v xs) b]
    constructor
    · rintro ⟨y, hy, hφ⟩
      rcases (NRStructure.mem_collapse_iff M _ _).mp hy with ⟨x, hx, rfl⟩
      rw [← BVar.comp_cons (NRStructure.collapse M) x xs] at hφ
      exact ⟨x, hx, (realize_collapse_iff M v (BVar.cons x xs) φ).mp hφ⟩
    · rintro ⟨x, hx, hφ⟩
      refine ⟨NRStructure.collapse M _ x,
        (NRStructure.mem_collapse_iff M _ _).mpr ⟨x, hx, rfl⟩, ?_⟩
      rw [← BVar.comp_cons (NRStructure.collapse M) x xs]
      exact (realize_collapse_iff M v (BVar.cons x xs) φ).mpr hφ

/-- In any general nested relational structure `M`, `equivExt t u₁ u₂` holds if and only if
`u₁` and `u₂` have identical Mostowski collapses. -/
theorem realize_equivExt_iff_collapse_eq {α : NRType → Type v} (M : NRType → Type u)
    [NRStructure M] :
    ∀ (t : NRType) {Γ : List NRType} (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r)
      (u₁ u₂ : NRTermIn α Γ t),
      (equivExt t u₁ u₂).Realize M v xs ↔
        NRStructure.collapse M t (u₁.eval M (envSum v xs)) =
          NRStructure.collapse M t (u₂.eval M (envSum v xs))
  | .ur, _, _, _, _, _ => by simp [equivExt]
  | .unit, _, _, _, _, _ => by simp [equivExt]
  | .prod t₁ t₂, _, v, xs, u₁, u₂ => by
    simp only [equivExt, realize_and,
      realize_equivExt_iff_collapse_eq M t₁ v xs u₁.fst u₂.fst,
      realize_equivExt_iff_collapse_eq M t₂ v xs u₁.snd u₂.snd,
      NRTerm.eval_fst, NRTerm.eval_snd, NRStructure.collapse_prod, Prod.mk.injEq]
  | .set t, _, v, xs, u₁, u₂ => by
    simp only [equivExt, realize_and, realize_allMem, realize_exMem]
    constructor
    · rintro ⟨h12, h21⟩
      ext y
      rw [NRStructure.mem_collapse_iff, NRStructure.mem_collapse_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, hz, heq⟩ := h12 x hx
        rw [eval_shiftTerm] at hz
        rw [realize_equivExt_iff_collapse_eq M t] at heq
        simp only [eval_shiftTerm, NRTerm.eval_var, envSum, BVar.cons_zero] at heq
        exact ⟨z, hz, heq.symm⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, hz, heq⟩ := h21 x hx
        rw [eval_shiftTerm] at hz
        rw [realize_equivExt_iff_collapse_eq M t] at heq
        simp only [eval_shiftTerm, NRTerm.eval_var, envSum, BVar.cons_zero] at heq
        exact ⟨z, hz, heq.symm⟩
    · intro hEq
      constructor
      · intro x hx
        have hmem : NRStructure.collapse M t x ∈
            (NRStructure.collapse M (.set t) (u₂.eval M (envSum v xs)) :
              Set (NRVal (M .ur) t)) := by
          rw [← hEq, NRStructure.mem_collapse_iff]; exact ⟨x, hx, rfl⟩
        rcases (NRStructure.mem_collapse_iff M _ _).mp hmem with ⟨z, hz, hzx⟩
        refine ⟨z, ?_, ?_⟩
        · rwa [eval_shiftTerm]
        · rw [realize_equivExt_iff_collapse_eq M t]
          simpa [eval_shiftTerm, envSum] using hzx.symm
      · intro x hx
        have hmem : NRStructure.collapse M t x ∈
            (NRStructure.collapse M (.set t) (u₁.eval M (envSum v xs)) :
              Set (NRVal (M .ur) t)) := by
          rw [hEq, NRStructure.mem_collapse_iff]; exact ⟨x, hx, rfl⟩
        rcases (NRStructure.mem_collapse_iff M _ _).mp hmem with ⟨z, hz, hzx⟩
        refine ⟨z, ?_, ?_⟩
        · rwa [eval_shiftTerm]
        · rw [realize_equivExt_iff_collapse_eq M t]
          simpa [eval_shiftTerm, envSum] using hzx.symm

/-- In any standard nested relational structure `NRVal U`, `equivExt t u₁ u₂` agrees with literal
equality `u₁ = u₂`. -/
theorem realize_equivExt_standard_iff {α : NRType → Type v} (U : Type u) (t : NRType)
    {Γ : List NRType} (v : ∀ r, α r → NRVal U r) (xs : ∀ ⦃r⦄, BVar Γ r → NRVal U r)
    (u₁ u₂ : NRTermIn α Γ t) :
    (equivExt t u₁ u₂).Realize (NRVal U) v xs ↔
      u₁.eval (NRVal U) (envSum v xs) = u₂.eval (NRVal U) (envSum v xs) := by
  rw [realize_equivExt_iff_collapse_eq (NRVal U) t v xs u₁ u₂,
    NRStructure.collapse_standard, NRStructure.collapse_standard]

/-- In any standard nested relational structure `NRVal U`, `memExt u s` agrees with `∈`. -/
theorem realize_memExt_standard_iff {α : NRType → Type v} (U : Type u) {t : NRType}
    {Γ : List NRType} (v : ∀ r, α r → NRVal U r) (xs : ∀ ⦃r⦄, BVar Γ r → NRVal U r)
    (u : NRTermIn α Γ t) (s : NRTermIn α Γ (.set t)) :
    (memExt u s).Realize (NRVal U) v xs ↔
      u.eval (NRVal U) (envSum v xs) ∈ (s.eval (NRVal U) (envSum v xs) : Set (NRVal U t)) := by
  simp only [memExt_def, realize_exMem, NRStructure.standard_mem,
    realize_equivExt_standard_iff U t, eval_shiftTerm, NRTerm.eval_var, envSum, BVar.cons_zero]
  exact ⟨fun ⟨_, hz, hEq⟩ ↦ hEq ▸ hz, fun h ↦ ⟨_, h, rfl⟩⟩

/-- In any standard nested relational structure `NRVal U`, `subsetExt s₁ s₂` agrees with `⊆`. -/
theorem realize_subsetExt_standard_iff {α : NRType → Type v} (U : Type u) {t : NRType}
    {Γ : List NRType} (v : ∀ r, α r → NRVal U r) (xs : ∀ ⦃r⦄, BVar Γ r → NRVal U r)
    (s₁ s₂ : NRTermIn α Γ (.set t)) :
    (subsetExt s₁ s₂).Realize (NRVal U) v xs ↔
      (s₁.eval (NRVal U) (envSum v xs) : Set (NRVal U t)) ⊆
        (s₂.eval (NRVal U) (envSum v xs) : Set (NRVal U t)) := by
  simp only [subsetExt_def, realize_allMem, NRStructure.standard_mem,
    realize_memExt_standard_iff U, eval_shiftTerm, NRTerm.eval_var, envSum, BVar.cons_zero]
  rfl

private def counterCarrier : NRType → Type
  | .ur => PUnit
  | .unit => PUnit
  | .prod t₁ t₂ => counterCarrier t₁ × counterCarrier t₂
  | .set .ur => Bool
  | .set (.set .ur) => Bool
  | .set _ => PUnit

private def counterMem : ∀ {t : NRType}, counterCarrier t → counterCarrier (.set t) → Prop
  | .set .ur, b, s => b = s
  | _, _, _ => False

private instance counterStructure : NRStructure counterCarrier where
  unitVal := PUnit.unit
  unit_uniq := fun _ ↦ rfl
  pair := Prod.mk
  fst := Prod.fst
  snd := Prod.snd
  fst_pair := fun _ _ ↦ rfl
  snd_pair := fun _ _ ↦ rfl
  pair_fst_snd := fun _ ↦ rfl
  toMembership := fun {_} ↦ ⟨fun s b ↦ counterMem b s⟩

/-- Non-extensional separation between primitive membership `∈` and membership up to equivalence
`∈̃`: there exists a general nested relational structure `M` and elements `x : M (Set(ur))`,
`y y' : M (Set(Set(ur)))` such that `x ∈̃ y` and `x ∈̃ y'` hold while no single `z : M (Set(ur))`
satisfies both `M.mem z y` and `M.mem z y'`. -/
theorem exists_countermodel_memExt_not_shared_mem :
    ∃ (M : NRType → Type) (_ : NRStructure M)
      (x : M (.set .ur)) (y y' : M (.set (.set .ur))),
      (∃ z, NRStructure.mem z y ∧ NRStructure.collapse M (.set .ur) x =
        NRStructure.collapse M (.set .ur) z) ∧
      (∃ z, NRStructure.mem z y' ∧ NRStructure.collapse M (.set .ur) x =
        NRStructure.collapse M (.set .ur) z) ∧
      ¬ ∃ z, NRStructure.mem z y ∧ NRStructure.mem z y' := by
  refine ⟨counterCarrier, counterStructure, false, false, true, ?_, ?_, ?_⟩
  · exact ⟨false, rfl, rfl⟩
  · refine ⟨true, rfl, ?_⟩
    apply Set.ext
    intro u
    rw [NRStructure.mem_collapse_iff counterCarrier (t := .ur) false u,
      NRStructure.mem_collapse_iff counterCarrier (t := .ur) true u]
    simp
    rfl
  · rintro ⟨z, h1, h2⟩
    have h1' : z = false := h1
    have h2' : z = true := h2
    exact Bool.false_ne_true (h1'.symm.trans h2')

end Delta0BoundedFormula

namespace Delta0Formula

/-- Satisfaction of a `Δ₀` formula (empty bound context) in a general structure `M`. -/
def Realize {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    (v : ∀ t, α t → M t) (φ : Delta0Formula α) : Prop :=
  Delta0BoundedFormula.Realize M v BVar.elimNil φ

/-- Unfolding equation for `Delta0Formula.Realize`. -/
lemma realize_def {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    (v : ∀ t, α t → M t) (φ : Delta0Formula α) :
    φ.Realize M v = Delta0BoundedFormula.Realize M v BVar.elimNil φ := by rfl

/-- General-structure entailment `φ ⊨ ψ` over all (possibly non-extensional) nested relational
structures at universe `u`. -/
def Entails {α : NRType → Type v} (φ ψ : Delta0Formula α) : Prop :=
  ∀ (M : NRType → Type u) [NRStructure M] (v : ∀ t, α t → M t),
    φ.Realize M v → ψ.Realize M v

/-- Unfolding equation for `Delta0Formula.Entails`. -/
lemma entails_def {α : NRType → Type v} (φ ψ : Delta0Formula α) :
    Entails.{u, v} φ ψ =
      ∀ (M : NRType → Type u) [NRStructure M] (v : ∀ t, α t → M t),
        φ.Realize M v → ψ.Realize M v := by rfl

/-- Characterization of `Delta0Formula.Entails`. -/
lemma entails_iff {α : NRType → Type v} (φ ψ : Delta0Formula α) :
    Entails.{u, v} φ ψ ↔
      ∀ (M : NRType → Type u) [NRStructure M] (v : ∀ t, α t → M t),
        φ.Realize M v → ψ.Realize M v := Iff.rfl

/-- Standard nested-relation entailment `φ ⊨_std ψ` over all standard nested relational structures
`NRVal U` at universe `u`. -/
def EntailsStandard {α : NRType → Type v} (φ ψ : Delta0Formula α) : Prop :=
  ∀ (U : Type u) (v : ∀ t, α t → NRVal U t),
    φ.Realize (NRVal U) v → ψ.Realize (NRVal U) v

/-- Unfolding equation for `Delta0Formula.EntailsStandard`. -/
lemma entailsStandard_def {α : NRType → Type v} (φ ψ : Delta0Formula α) :
    EntailsStandard.{u, v} φ ψ =
      ∀ (U : Type u) (v : ∀ t, α t → NRVal U t),
        φ.Realize (NRVal U) v → ψ.Realize (NRVal U) v := by rfl

/-- Characterization of `Delta0Formula.EntailsStandard`. -/
lemma entailsStandard_iff {α : NRType → Type v} (φ ψ : Delta0Formula α) :
    EntailsStandard.{u, v} φ ψ ↔
      ∀ (U : Type u) (v : ∀ t, α t → NRVal U t),
        φ.Realize (NRVal U) v → ψ.Realize (NRVal U) v := Iff.rfl

/-- For `Δ₀` formulas, entailment over all general nested relational structures is equivalent to
entailment over standard nested relations. -/
theorem entails_iff_entailsStandard {α : NRType → Type v} (φ ψ : Delta0Formula α) :
    Entails.{u, v} φ ψ ↔ EntailsStandard.{u, v} φ ψ := by
  constructor
  · intro h U v hφ
    exact h (NRVal U) v hφ
  · intro h M instM v hφ
    have he : (fun ⦃t⦄ (b : BVar [] t) ↦ NRStructure.collapse M t (BVar.elimNil b)) =
        BVar.elimNil := BVar.eq_elimNil _
    have hcol : φ.Realize (NRVal (M .ur)) (fun t a ↦ NRStructure.collapse M t (v t a)) := by
      rw [realize_def, ← he]
      exact (Delta0BoundedFormula.realize_collapse_iff M v BVar.elimNil φ).mpr hφ
    have hψcol := h (M .ur) (fun t a ↦ NRStructure.collapse M t (v t a)) hcol
    rw [realize_def, ← he] at hψcol
    exact (Delta0BoundedFormula.realize_collapse_iff M v BVar.elimNil ψ).mp hψcol

end Delta0Formula

end PaperLib.NestedRelation

end
