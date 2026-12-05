module

public import PaperLib.ModelTheory.FiniteModelTheory.NestedRelation.DeltaZero

/-!
# Extended Delta-Zero Formulas over Nested Relations

This module defines extended `Δ₀` formulas over nested relational types, augmenting plain `Δ₀`
formulas with equality, inequality, membership, and non-membership atomic formulas at every nested
relational type `T`. It provides syntactic size, De Morgan negation, the embedding from
`Delta0BoundedFormula`, Tarski semantics over general and standard nested relational structures,
and general-structure versus standard-structure entailment.

## Main definitions

- `PaperLib.NestedRelation.ExtDelta0BoundedFormula`, `PaperLib.NestedRelation.ExtDelta0Formula`:
  inductive syntax of extended `Δ₀` formulas with typed equality/inequality (`=_T`, `≠_T`) and
  primitive membership (`∈_T`, `∉_T`) atoms at arbitrary nested relational types `T`.
- `PaperLib.NestedRelation.ExtDelta0BoundedFormula.size`,
  `PaperLib.NestedRelation.ExtDelta0BoundedFormula.neg`,
  `PaperLib.NestedRelation.ExtDelta0BoundedFormula.ofDelta0`,
  `PaperLib.NestedRelation.ExtDelta0BoundedFormula.Realize`: syntactic size, De Morgan negation,
  embedding of plain `Δ₀` formulas, and Tarski satisfaction.
- `PaperLib.NestedRelation.ExtDelta0Formula.Realize`,
  `PaperLib.NestedRelation.ExtDelta0Formula.Entails`,
  `PaperLib.NestedRelation.ExtDelta0Formula.EntailsStandard`: closed-binder semantics and
  entailment.

## Main results

- `PaperLib.NestedRelation.ExtDelta0BoundedFormula.size_pos`: syntactic size is always positive.
- `PaperLib.NestedRelation.ExtDelta0BoundedFormula.realize_neg`: De Morgan negation corresponds
  to classical negation under Tarski satisfaction.
- `PaperLib.NestedRelation.ExtDelta0BoundedFormula.realize_ofDelta0_iff`: the embedding
  `ofDelta0` preserves and reflects Tarski satisfaction.

## References

- P. Buneman, S. Naqvi, V. Tannen, L. Wong, *Principles of programming with complex objects and
  collection types*, Theoretical Computer Science 149(1) (1995), 3–48,
  DOI `10.1016/0304-3975(95)00024-q`.
- L. Wong, *Normal Forms and Conservative Extension Properties for Query Languages over Collection
  Types*, Journal of Computer and System Sciences 52(3) (1996), 495–505,
  DOI `10.1006/jcss.1996.0037`.
-/

public section

universe u v

open FirstOrder.MSLanguage

namespace PaperLib.NestedRelation

/-- Extended `Δ₀` bounded formulas allowing equality and membership atomic formulas at every nested
relational type `t`. -/
inductive ExtDelta0BoundedFormula (α : NRType → Type v) : List NRType → Type v where
  /-- Typed equality atom `t₁ =_t t₂`. -/
  | eqTy {Γ : List NRType} {t : NRType} :
      NRTermIn α Γ t → NRTermIn α Γ t → ExtDelta0BoundedFormula α Γ
  /-- Typed inequality atom `t₁ ≠_t t₂`. -/
  | neTy {Γ : List NRType} {t : NRType} :
      NRTermIn α Γ t → NRTermIn α Γ t → ExtDelta0BoundedFormula α Γ
  /-- Typed membership atom `t₁ ∈_t t₂`. -/
  | memAtom {Γ : List NRType} {t : NRType} :
      NRTermIn α Γ t → NRTermIn α Γ (.set t) → ExtDelta0BoundedFormula α Γ
  /-- Typed non-membership atom `t₁ ∉_t t₂`. -/
  | notMemAtom {Γ : List NRType} {t : NRType} :
      NRTermIn α Γ t → NRTermIn α Γ (.set t) → ExtDelta0BoundedFormula α Γ
  /-- Truth constant `⊤`. -/
  | top {Γ : List NRType} : ExtDelta0BoundedFormula α Γ
  /-- Falsity constant `⊥`. -/
  | bot {Γ : List NRType} : ExtDelta0BoundedFormula α Γ
  /-- Disjunction `φ ∨ ψ`. -/
  | or {Γ : List NRType} :
      ExtDelta0BoundedFormula α Γ → ExtDelta0BoundedFormula α Γ → ExtDelta0BoundedFormula α Γ
  /-- Conjunction `φ ∧ ψ`. -/
  | and {Γ : List NRType} :
      ExtDelta0BoundedFormula α Γ → ExtDelta0BoundedFormula α Γ → ExtDelta0BoundedFormula α Γ
  /-- Bounded universal quantification `∀ x ∈_T b, φ(x)`. -/
  | allMem {Γ : List NRType} {t : NRType} :
      NRTermIn α Γ (.set t) → ExtDelta0BoundedFormula α (t :: Γ) → ExtDelta0BoundedFormula α Γ
  /-- Bounded existential quantification `∃ x ∈_T b, φ(x)`. -/
  | exMem {Γ : List NRType} {t : NRType} :
      NRTermIn α Γ (.set t) → ExtDelta0BoundedFormula α (t :: Γ) → ExtDelta0BoundedFormula α Γ

/-- Extended `Δ₀` formulas with empty bound-variable context. -/
abbrev ExtDelta0Formula (α : NRType → Type v) : Type v := ExtDelta0BoundedFormula α []

namespace ExtDelta0BoundedFormula

/-- Syntactic size of an extended `Δ₀` formula. -/
def size {α : NRType → Type v} : ∀ {Γ : List NRType}, ExtDelta0BoundedFormula α Γ → ℕ
  | _, .eqTy t₁ t₂ => 1 + t₁.size + t₂.size
  | _, .neTy t₁ t₂ => 1 + t₁.size + t₂.size
  | _, .memAtom t₁ t₂ => 1 + t₁.size + t₂.size
  | _, .notMemAtom t₁ t₂ => 1 + t₁.size + t₂.size
  | _, .top => 1
  | _, .bot => 1
  | _, .or φ ψ => 1 + φ.size + ψ.size
  | _, .and φ ψ => 1 + φ.size + ψ.size
  | _, .allMem b φ => 1 + b.size + φ.size
  | _, .exMem b φ => 1 + b.size + φ.size

@[simp] lemma size_eqTy {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (t₁ t₂ : NRTermIn α Γ t) :
    (ExtDelta0BoundedFormula.eqTy t₁ t₂).size = 1 + t₁.size + t₂.size := by rfl

@[simp] lemma size_neTy {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (t₁ t₂ : NRTermIn α Γ t) :
    (ExtDelta0BoundedFormula.neTy t₁ t₂).size = 1 + t₁.size + t₂.size := by rfl

@[simp] lemma size_memAtom {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (t₁ : NRTermIn α Γ t) (t₂ : NRTermIn α Γ (.set t)) :
    (ExtDelta0BoundedFormula.memAtom t₁ t₂).size = 1 + t₁.size + t₂.size := by rfl

@[simp] lemma size_notMemAtom {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (t₁ : NRTermIn α Γ t) (t₂ : NRTermIn α Γ (.set t)) :
    (ExtDelta0BoundedFormula.notMemAtom t₁ t₂).size = 1 + t₁.size + t₂.size := by rfl

@[simp] lemma size_top {α : NRType → Type v} {Γ : List NRType} :
    (ExtDelta0BoundedFormula.top (α := α) (Γ := Γ)).size = 1 := by rfl

@[simp] lemma size_bot {α : NRType → Type v} {Γ : List NRType} :
    (ExtDelta0BoundedFormula.bot (α := α) (Γ := Γ)).size = 1 := by rfl

@[simp] lemma size_or {α : NRType → Type v} {Γ : List NRType}
    (φ ψ : ExtDelta0BoundedFormula α Γ) : (φ.or ψ).size = 1 + φ.size + ψ.size := by rfl

@[simp] lemma size_and {α : NRType → Type v} {Γ : List NRType}
    (φ ψ : ExtDelta0BoundedFormula α Γ) : (φ.and ψ).size = 1 + φ.size + ψ.size := by rfl

@[simp] lemma size_allMem {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRTermIn α Γ (.set t)) (φ : ExtDelta0BoundedFormula α (t :: Γ)) :
    (ExtDelta0BoundedFormula.allMem b φ).size = 1 + b.size + φ.size := by rfl

@[simp] lemma size_exMem {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRTermIn α Γ (.set t)) (φ : ExtDelta0BoundedFormula α (t :: Γ)) :
    (ExtDelta0BoundedFormula.exMem b φ).size = 1 + b.size + φ.size := by rfl

/-- Every extended `Δ₀` formula has positive syntactic size. -/
theorem size_pos {α : NRType → Type v} {Γ : List NRType} (φ : ExtDelta0BoundedFormula α Γ) :
    0 < φ.size := by
  cases φ <;> simp <;> omega

/-- De Morgan negation macro on extended `Δ₀` formulas. -/
def neg {α : NRType → Type v} :
    ∀ {Γ : List NRType}, ExtDelta0BoundedFormula α Γ → ExtDelta0BoundedFormula α Γ
  | _, .eqTy t₁ t₂ => .neTy t₁ t₂
  | _, .neTy t₁ t₂ => .eqTy t₁ t₂
  | _, .memAtom t₁ t₂ => .notMemAtom t₁ t₂
  | _, .notMemAtom t₁ t₂ => .memAtom t₁ t₂
  | _, .top => .bot
  | _, .bot => .top
  | _, .or φ ψ => .and φ.neg ψ.neg
  | _, .and φ ψ => .or φ.neg ψ.neg
  | _, .allMem b φ => .exMem b φ.neg
  | _, .exMem b φ => .allMem b φ.neg

@[simp] lemma neg_eqTy {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (t₁ t₂ : NRTermIn α Γ t) : (ExtDelta0BoundedFormula.eqTy t₁ t₂).neg = .neTy t₁ t₂ := by rfl

@[simp] lemma neg_neTy {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (t₁ t₂ : NRTermIn α Γ t) : (ExtDelta0BoundedFormula.neTy t₁ t₂).neg = .eqTy t₁ t₂ := by rfl

@[simp] lemma neg_memAtom {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (t₁ : NRTermIn α Γ t) (t₂ : NRTermIn α Γ (.set t)) :
    (ExtDelta0BoundedFormula.memAtom t₁ t₂).neg = .notMemAtom t₁ t₂ := by rfl

@[simp] lemma neg_notMemAtom {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (t₁ : NRTermIn α Γ t) (t₂ : NRTermIn α Γ (.set t)) :
    (ExtDelta0BoundedFormula.notMemAtom t₁ t₂).neg = .memAtom t₁ t₂ := by rfl

@[simp] lemma neg_top {α : NRType → Type v} {Γ : List NRType} :
    (ExtDelta0BoundedFormula.top (α := α) (Γ := Γ)).neg = .bot := by rfl

@[simp] lemma neg_bot {α : NRType → Type v} {Γ : List NRType} :
    (ExtDelta0BoundedFormula.bot (α := α) (Γ := Γ)).neg = .top := by rfl

@[simp] lemma neg_or {α : NRType → Type v} {Γ : List NRType}
    (φ ψ : ExtDelta0BoundedFormula α Γ) : (φ.or ψ).neg = φ.neg.and ψ.neg := by rfl

@[simp] lemma neg_and {α : NRType → Type v} {Γ : List NRType}
    (φ ψ : ExtDelta0BoundedFormula α Γ) : (φ.and ψ).neg = φ.neg.or ψ.neg := by rfl

@[simp] lemma neg_allMem {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRTermIn α Γ (.set t)) (φ : ExtDelta0BoundedFormula α (t :: Γ)) :
    (ExtDelta0BoundedFormula.allMem b φ).neg = .exMem b φ.neg := by rfl

@[simp] lemma neg_exMem {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRTermIn α Γ (.set t)) (φ : ExtDelta0BoundedFormula α (t :: Γ)) :
    (ExtDelta0BoundedFormula.exMem b φ).neg = .allMem b φ.neg := by rfl

/-- Embedding of plain `Δ₀` formulas into extended `Δ₀` formulas. -/
def ofDelta0 {α : NRType → Type v} :
    ∀ {Γ : List NRType}, Delta0BoundedFormula α Γ → ExtDelta0BoundedFormula α Γ
  | _, .eqUr t₁ t₂ => .eqTy t₁ t₂
  | _, .neUr t₁ t₂ => .neTy t₁ t₂
  | _, .top => .top
  | _, .bot => .bot
  | _, .or φ ψ => .or (ofDelta0 φ) (ofDelta0 ψ)
  | _, .and φ ψ => .and (ofDelta0 φ) (ofDelta0 ψ)
  | _, .allMem b φ => .allMem b (ofDelta0 φ)
  | _, .exMem b φ => .exMem b (ofDelta0 φ)

@[simp] lemma ofDelta0_eqUr {α : NRType → Type v} {Γ : List NRType} (t₁ t₂ : NRTermIn α Γ .ur) :
    ofDelta0 (Delta0BoundedFormula.eqUr t₁ t₂) = .eqTy t₁ t₂ := by rfl

@[simp] lemma ofDelta0_neUr {α : NRType → Type v} {Γ : List NRType} (t₁ t₂ : NRTermIn α Γ .ur) :
    ofDelta0 (Delta0BoundedFormula.neUr t₁ t₂) = .neTy t₁ t₂ := by rfl

@[simp] lemma ofDelta0_top {α : NRType → Type v} {Γ : List NRType} :
    ofDelta0 (Delta0BoundedFormula.top (α := α) (Γ := Γ)) = .top := by rfl

@[simp] lemma ofDelta0_bot {α : NRType → Type v} {Γ : List NRType} :
    ofDelta0 (Delta0BoundedFormula.bot (α := α) (Γ := Γ)) = .bot := by rfl

@[simp] lemma ofDelta0_or {α : NRType → Type v} {Γ : List NRType}
    (φ ψ : Delta0BoundedFormula α Γ) : ofDelta0 (φ.or ψ) = (ofDelta0 φ).or (ofDelta0 ψ) := by rfl

@[simp] lemma ofDelta0_and {α : NRType → Type v} {Γ : List NRType}
    (φ ψ : Delta0BoundedFormula α Γ) : ofDelta0 (φ.and ψ) = (ofDelta0 φ).and (ofDelta0 ψ) := by rfl

@[simp] lemma ofDelta0_allMem {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (t :: Γ)) :
    ofDelta0 (Delta0BoundedFormula.allMem b φ) = .allMem b (ofDelta0 φ) := by rfl

@[simp] lemma ofDelta0_exMem {α : NRType → Type v} {Γ : List NRType} {t : NRType}
    (b : NRTermIn α Γ (.set t)) (φ : Delta0BoundedFormula α (t :: Γ)) :
    ofDelta0 (Delta0BoundedFormula.exMem b φ) = .exMem b (ofDelta0 φ) := by rfl

/-- Tarski satisfaction of an extended `Δ₀` formula in a nested relational structure `M`. -/
def Realize {α : NRType → Type v} (M : NRType → Type u) [NRStructure M] :
    ∀ {Γ : List NRType},
      (∀ t, α t → M t) → (∀ ⦃t⦄, BVar Γ t → M t) → ExtDelta0BoundedFormula α Γ → Prop
  | _, v, xs, .eqTy t₁ t₂ =>
      t₁.eval M (Delta0BoundedFormula.envSum v xs) = t₂.eval M (Delta0BoundedFormula.envSum v xs)
  | _, v, xs, .neTy t₁ t₂ =>
      t₁.eval M (Delta0BoundedFormula.envSum v xs) ≠ t₂.eval M (Delta0BoundedFormula.envSum v xs)
  | _, v, xs, .memAtom t₁ t₂ =>
      NRStructure.mem (t₁.eval M (Delta0BoundedFormula.envSum v xs))
        (t₂.eval M (Delta0BoundedFormula.envSum v xs))
  | _, v, xs, .notMemAtom t₁ t₂ =>
      ¬ NRStructure.mem (t₁.eval M (Delta0BoundedFormula.envSum v xs))
        (t₂.eval M (Delta0BoundedFormula.envSum v xs))
  | _, _, _, .top => True
  | _, _, _, .bot => False
  | _, v, xs, .or φ ψ => φ.Realize M v xs ∨ ψ.Realize M v xs
  | _, v, xs, .and φ ψ => φ.Realize M v xs ∧ ψ.Realize M v xs
  | _, v, xs, .allMem b φ =>
      ∀ x, NRStructure.mem x (b.eval M (Delta0BoundedFormula.envSum v xs)) →
        φ.Realize M v (BVar.cons x xs)
  | _, v, xs, .exMem b φ =>
      ∃ x, NRStructure.mem x (b.eval M (Delta0BoundedFormula.envSum v xs)) ∧
        φ.Realize M v (BVar.cons x xs)

@[simp] lemma realize_eqTy {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} {t : NRType} (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r)
    (t₁ t₂ : NRTermIn α Γ t) :
    (ExtDelta0BoundedFormula.eqTy t₁ t₂).Realize M v xs ↔
      t₁.eval M (Delta0BoundedFormula.envSum v xs) =
        t₂.eval M (Delta0BoundedFormula.envSum v xs) := Iff.rfl

@[simp] lemma realize_neTy {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} {t : NRType} (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r)
    (t₁ t₂ : NRTermIn α Γ t) :
    (ExtDelta0BoundedFormula.neTy t₁ t₂).Realize M v xs ↔
      t₁.eval M (Delta0BoundedFormula.envSum v xs) ≠
        t₂.eval M (Delta0BoundedFormula.envSum v xs) := Iff.rfl

@[simp] lemma realize_memAtom {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} {t : NRType} (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r)
    (t₁ : NRTermIn α Γ t) (t₂ : NRTermIn α Γ (.set t)) :
    (ExtDelta0BoundedFormula.memAtom t₁ t₂).Realize M v xs ↔
      NRStructure.mem (t₁.eval M (Delta0BoundedFormula.envSum v xs))
        (t₂.eval M (Delta0BoundedFormula.envSum v xs)) := Iff.rfl

@[simp] lemma realize_notMemAtom {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} {t : NRType} (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r)
    (t₁ : NRTermIn α Γ t) (t₂ : NRTermIn α Γ (.set t)) :
    (ExtDelta0BoundedFormula.notMemAtom t₁ t₂).Realize M v xs ↔
      ¬ NRStructure.mem (t₁.eval M (Delta0BoundedFormula.envSum v xs))
        (t₂.eval M (Delta0BoundedFormula.envSum v xs)) := Iff.rfl

@[simp] lemma realize_top {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r) :
    (ExtDelta0BoundedFormula.top (α := α) (Γ := Γ)).Realize M v xs ↔ True := Iff.rfl

@[simp] lemma realize_bot {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r) :
    (ExtDelta0BoundedFormula.bot (α := α) (Γ := Γ)).Realize M v xs ↔ False := Iff.rfl

@[simp] lemma realize_or {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r)
    (φ ψ : ExtDelta0BoundedFormula α Γ) :
    (φ.or ψ).Realize M v xs ↔ φ.Realize M v xs ∨ ψ.Realize M v xs := Iff.rfl

@[simp] lemma realize_and {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r)
    (φ ψ : ExtDelta0BoundedFormula α Γ) :
    (φ.and ψ).Realize M v xs ↔ φ.Realize M v xs ∧ ψ.Realize M v xs := Iff.rfl

@[simp] lemma realize_allMem {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} {t : NRType} (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r)
    (b : NRTermIn α Γ (.set t)) (φ : ExtDelta0BoundedFormula α (t :: Γ)) :
    (ExtDelta0BoundedFormula.allMem b φ).Realize M v xs ↔
      ∀ x, NRStructure.mem x (b.eval M (Delta0BoundedFormula.envSum v xs)) →
        φ.Realize M v (BVar.cons x xs) := Iff.rfl

@[simp] lemma realize_exMem {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    {Γ : List NRType} {t : NRType} (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r)
    (b : NRTermIn α Γ (.set t)) (φ : ExtDelta0BoundedFormula α (t :: Γ)) :
    (ExtDelta0BoundedFormula.exMem b φ).Realize M v xs ↔
      ∃ x, NRStructure.mem x (b.eval M (Delta0BoundedFormula.envSum v xs)) ∧
        φ.Realize M v (BVar.cons x xs) := Iff.rfl

/-- Classical negation law for extended `Δ₀` formulas. -/
@[simp] theorem realize_neg {α : NRType → Type v} (M : NRType → Type u) [NRStructure M] :
    ∀ {Γ : List NRType} (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t)
      (φ : ExtDelta0BoundedFormula α Γ),
      φ.neg.Realize M v xs ↔ ¬ φ.Realize M v xs
  | _, _, _, .eqTy _ _ => Iff.rfl
  | _, _, _, .neTy _ _ => not_not.symm
  | _, _, _, .memAtom _ _ => Iff.rfl
  | _, _, _, .notMemAtom _ _ => not_not.symm
  | _, _, _, .top => by simp
  | _, _, _, .bot => by simp
  | _, v, xs, .or φ ψ => by
    simp [realize_neg M v xs φ, realize_neg M v xs ψ, not_or]
  | _, v, xs, .and φ ψ => by
    simp [realize_neg M v xs φ, realize_neg M v xs ψ]
    tauto
  | _, v, xs, .allMem _ φ => by simp [realize_neg M v (BVar.cons _ xs) φ]
  | _, v, xs, .exMem _ φ => by
    simp [realize_neg M v (BVar.cons _ xs) φ]

/-- The embedding `ofDelta0` preserves and reflects Tarski satisfaction. -/
@[simp] theorem realize_ofDelta0_iff {α : NRType → Type v} (M : NRType → Type u) [NRStructure M] :
    ∀ {Γ : List NRType} (v : ∀ t, α t → M t) (xs : ∀ ⦃t⦄, BVar Γ t → M t)
      (φ : Delta0BoundedFormula α Γ),
      (ofDelta0 φ).Realize M v xs ↔ φ.Realize M v xs
  | _, _, _, .eqUr _ _ => by simp
  | _, _, _, .neUr _ _ => by simp
  | _, _, _, .top => by simp
  | _, _, _, .bot => by simp
  | _, v, xs, .or φ ψ => by
    simp [realize_ofDelta0_iff M v xs φ, realize_ofDelta0_iff M v xs ψ]
  | _, v, xs, .and φ ψ => by
    simp [realize_ofDelta0_iff M v xs φ, realize_ofDelta0_iff M v xs ψ]
  | _, v, xs, .allMem _ φ => by
    simp only [ofDelta0_allMem, realize_allMem, Delta0BoundedFormula.realize_allMem]
    exact forall_congr' fun a ↦ imp_congr_right fun _ ↦
      realize_ofDelta0_iff M v (BVar.cons a xs) φ
  | _, v, xs, .exMem _ φ => by
    simp only [ofDelta0_exMem, realize_exMem, Delta0BoundedFormula.realize_exMem]
    exact exists_congr fun a ↦ and_congr_right fun _ ↦
      realize_ofDelta0_iff M v (BVar.cons a xs) φ

end ExtDelta0BoundedFormula

namespace ExtDelta0Formula

/-- Satisfaction of an extended `Δ₀` formula (empty bound context) in `M`. -/
def Realize {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    (v : ∀ t, α t → M t) (φ : ExtDelta0Formula α) : Prop :=
  ExtDelta0BoundedFormula.Realize M v BVar.elimNil φ

/-- Unfolding equation for `ExtDelta0Formula.Realize`. -/
lemma realize_def {α : NRType → Type v} (M : NRType → Type u) [NRStructure M]
    (v : ∀ t, α t → M t) (φ : ExtDelta0Formula α) :
    φ.Realize M v = ExtDelta0BoundedFormula.Realize M v BVar.elimNil φ := by rfl

/-- General-structure entailment for extended `Δ₀` formulas. -/
def Entails {α : NRType → Type v} (φ ψ : ExtDelta0Formula α) : Prop :=
  ∀ (M : NRType → Type u) [NRStructure M] (v : ∀ t, α t → M t),
    φ.Realize M v → ψ.Realize M v

/-- Unfolding equation for `ExtDelta0Formula.Entails`. -/
lemma entails_def {α : NRType → Type v} (φ ψ : ExtDelta0Formula α) :
    Entails.{u, v} φ ψ =
      ∀ (M : NRType → Type u) [NRStructure M] (v : ∀ t, α t → M t),
        φ.Realize M v → ψ.Realize M v := by rfl

/-- Characterization of `ExtDelta0Formula.Entails`. -/
lemma entails_iff {α : NRType → Type v} (φ ψ : ExtDelta0Formula α) :
    Entails.{u, v} φ ψ ↔
      ∀ (M : NRType → Type u) [NRStructure M] (v : ∀ t, α t → M t),
        φ.Realize M v → ψ.Realize M v := Iff.rfl

/-- Standard nested-relation entailment for extended `Δ₀` formulas. -/
def EntailsStandard {α : NRType → Type v} (φ ψ : ExtDelta0Formula α) : Prop :=
  ∀ (U : Type u) (v : ∀ t, α t → NRVal U t),
    φ.Realize (NRVal U) v → ψ.Realize (NRVal U) v

/-- Unfolding equation for `ExtDelta0Formula.EntailsStandard`. -/
lemma entailsStandard_def {α : NRType → Type v} (φ ψ : ExtDelta0Formula α) :
    EntailsStandard.{u, v} φ ψ =
      ∀ (U : Type u) (v : ∀ t, α t → NRVal U t),
        φ.Realize (NRVal U) v → ψ.Realize (NRVal U) v := by rfl

/-- Characterization of `ExtDelta0Formula.EntailsStandard`. -/
lemma entailsStandard_iff {α : NRType → Type v} (φ ψ : ExtDelta0Formula α) :
    EntailsStandard.{u, v} φ ψ ↔
      ∀ (U : Type u) (v : ∀ t, α t → NRVal U t),
        φ.Realize (NRVal U) v → ψ.Realize (NRVal U) v := Iff.rfl

end ExtDelta0Formula

end PaperLib.NestedRelation

end
