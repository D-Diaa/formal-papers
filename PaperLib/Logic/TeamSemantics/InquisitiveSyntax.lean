module

public import Mathlib.ModelTheory.Syntax

/-!
# Syntax of Inquisitive First-Order Logic

Locally nameless syntax for inquisitive first-order logic ($\mathsf{InqBQ}$) over signatures
partitioning function symbols into rigid and non-rigid symbols, together with morphisms, classical
formulas, round-trip translations with standard first-order logic, and distinguished question and
dependence formulas.

## Main declarations

- `FirstOrder.Inquisitive.Signature`, `FirstOrder.Inquisitive.SigHom`: signatures partitioning
  function symbols into rigid (`true`) and non-rigid (`false`) symbols, and rigidity-preserving
  signature homomorphisms.
- `FirstOrder.Inquisitive.BoundedFormula`, `FirstOrder.Inquisitive.Formula`,
  `FirstOrder.Inquisitive.Sentence`: locally nameless bounded formulas with primitive $\bot$, $=$,
  relation atoms, $\land$, inquisitive disjunction $\lori$, $\to$, $\forall$, and inquisitive
  existential quantification $\existsi$, together with derived classical connectives (`neg`, `top`,
  `or`, `ex`, `neq`, `qmark`, `iff`) and quantifier closures (`alls`, `exsI`).
- `FirstOrder.Inquisitive.BoundedFormula.relabel`, `FirstOrder.Inquisitive.BoundedFormula.castLE`,
  `FirstOrder.Inquisitive.BoundedFormula.mapLHom`: free-variable relabeling, bound-variable scope
  weakening, and translation along first-order language homomorphisms.
- `FirstOrder.Inquisitive.BoundedFormula.IsClassical`,
  `FirstOrder.Inquisitive.BoundedFormula.ofFirstOrder`,
  `FirstOrder.Inquisitive.BoundedFormula.toFirstOrder`: syntactic characterization of classical
  formulas and round-trip translations with `FirstOrder.Language.BoundedFormula`.
- `FirstOrder.Inquisitive.mentionAll`, `FirstOrder.Inquisitive.mentionSome`,
  `FirstOrder.Inquisitive.rigiditySentence`, `FirstOrder.Inquisitive.liftTermFresh`,
  `FirstOrder.Inquisitive.lambdaTerm`, `FirstOrder.Inquisitive.muTerm`,
  `FirstOrder.Inquisitive.depAtom`, `FirstOrder.Inquisitive.depAtomMu`: mention-all, mention-some,
  rigidity, identification, and dependence formulas.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace FirstOrder.Inquisitive

open FirstOrder

universe u v u' w

/-! ### 1. Signatures with Rigid and Non-Rigid Function Symbols -/

/-- A signature for inquisitive first-order logic consists of a first-order language together
with a partition of its function symbols into rigid (`true`) and non-rigid (`false`) symbols. -/
@[ext]
structure Signature : Type (max u v + 1) where
  /-- The underlying first-order language of function and relation symbols. -/
  toLanguage : FirstOrder.Language.{u, v}
  /-- Whether an `n`-ary function symbol is rigid (`true`) or non-rigid (`false`). -/
  isRigid : ∀ {n : ℕ}, toLanguage.Functions n → Bool

/-- A rigidity-preserving signature morphism from `S₁` to `S₂`. -/
@[ext]
structure SigHom (S₁ : Signature.{u, v}) (S₂ : Signature.{u', w}) where
  /-- The underlying first-order language homomorphism. -/
  toLHom : S₁.toLanguage →ᴸ S₂.toLanguage
  /-- Rigid function symbols map to rigid function symbols. -/
  map_rigid : ∀ {n : ℕ} (f : S₁.toLanguage.Functions n),
    S₁.isRigid f = true → S₂.isRigid (toLHom.onFunction f) = true

/-! ### 2. Formulas of Inquisitive First-Order Logic -/

/-- Locally nameless bounded formulas of inquisitive first-order logic over signature `S` with
free variables indexed by `α` and `n` bound-variable slots `Fin n`. -/
inductive BoundedFormula (S : Signature.{u, v}) (α : Type u') : ℕ → Type (max u v u')
  /-- Falsum $\bot$. -/
  | falsum {n : ℕ} : BoundedFormula S α n
  /-- Identity atom $t_1 = t_2$. -/
  | equal {n : ℕ} (t₁ t₂ : S.toLanguage.Term (α ⊕ Fin n)) : BoundedFormula S α n
  /-- Predicate atom $P(t_1, \dots, t_l)$. -/
  | rel {n l : ℕ} (R : S.toLanguage.Relations l)
      (ts : Fin l → S.toLanguage.Term (α ⊕ Fin n)) : BoundedFormula S α n
  /-- Conjunction $\phi \land \psi$. -/
  | and {n : ℕ} (φ ψ : BoundedFormula S α n) : BoundedFormula S α n
  /-- Inquisitive disjunction $\phi \lori \psi$. -/
  | lorI {n : ℕ} (φ ψ : BoundedFormula S α n) : BoundedFormula S α n
  /-- Inquisitive implication $\phi \to \psi$. -/
  | imp {n : ℕ} (φ ψ : BoundedFormula S α n) : BoundedFormula S α n
  /-- Universal quantifier $\forall x\, \phi$. -/
  | all {n : ℕ} (φ : BoundedFormula S α (n + 1)) : BoundedFormula S α n
  /-- Inquisitive existential quantifier $\existsi x\, \phi$. -/
  | exI {n : ℕ} (φ : BoundedFormula S α (n + 1)) : BoundedFormula S α n

/-- Formulas of inquisitive first-order logic with free variables indexed by `α`. -/
abbrev Formula (S : Signature.{u, v}) (α : Type u') := BoundedFormula S α 0

/-- Closed sentences of inquisitive first-order logic over signature `S`. -/
abbrev Sentence (S : Signature.{u, v}) := Formula S Empty

namespace BoundedFormula

section DerivedConnectives

variable {S : Signature.{u, v}} {α : Type u'} {n : ℕ}

/-- Negation $\neg \phi := \phi \to \bot$. -/
def neg (φ : BoundedFormula S α n) : BoundedFormula S α n := φ.imp .falsum

theorem neg_def (φ : BoundedFormula S α n) : φ.neg = φ.imp .falsum := rfl

/-- Verum $\top := \neg \bot$. -/
def top : BoundedFormula S α n := neg .falsum

theorem top_def : (top : BoundedFormula S α n) = neg .falsum := rfl

/-- Classical disjunction $\phi \lor \psi := \neg(\neg \phi \land \neg \psi)$. -/
def or (φ ψ : BoundedFormula S α n) : BoundedFormula S α n := neg ((neg φ).and (neg ψ))

theorem or_def (φ ψ : BoundedFormula S α n) : φ.or ψ = neg ((neg φ).and (neg ψ)) := rfl

/-- Classical existential quantifier $\exists x\, \phi := \neg \forall x\, \neg \phi$. -/
def ex (φ : BoundedFormula S α (n + 1)) : BoundedFormula S α n := neg (all (neg φ))

theorem ex_def (φ : BoundedFormula S α (n + 1)) : φ.ex = neg (all (neg φ)) := rfl

/-- Disequality $(t_1 \neq t_2) := \neg (t_1 = t_2)$. -/
def neq (t₁ t₂ : S.toLanguage.Term (α ⊕ Fin n)) : BoundedFormula S α n := neg (equal t₁ t₂)

theorem neq_def (t₁ t₂ : S.toLanguage.Term (α ⊕ Fin n)) :
    neq (S := S) (α := α) t₁ t₂ = neg (equal t₁ t₂) := rfl

/-- Question-mark operator $?\phi := \phi \lori \neg \phi$. -/
def qmark (φ : BoundedFormula S α n) : BoundedFormula S α n := φ.lorI (neg φ)

theorem qmark_def (φ : BoundedFormula S α n) : φ.qmark = φ.lorI (neg φ) := rfl

/-- Bi-implication $\phi \leftrightarrow \psi := (\phi \to \psi) \land (\psi \to \phi)$. -/
def iff (φ ψ : BoundedFormula S α n) : BoundedFormula S α n := (φ.imp ψ).and (ψ.imp φ)

theorem iff_def (φ ψ : BoundedFormula S α n) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Iterated universal quantification closing all `n` bound variables. -/
def alls : ∀ {n : ℕ}, BoundedFormula S α n → Formula S α
  | 0, φ => φ
  | _ + 1, φ => φ.all.alls

@[simp] theorem alls_zero (φ : BoundedFormula S α 0) : φ.alls = φ := rfl

@[simp] theorem alls_succ {k : ℕ} (φ : BoundedFormula S α (k + 1)) : φ.alls = φ.all.alls := rfl

/-- Iterated inquisitive existential quantification closing all `n` bound variables. -/
def exsI : ∀ {n : ℕ}, BoundedFormula S α n → Formula S α
  | 0, φ => φ
  | _ + 1, φ => φ.exI.exsI

@[simp] theorem exsI_zero (φ : BoundedFormula S α 0) : φ.exsI = φ := rfl

@[simp] theorem exsI_succ {k : ℕ} (φ : BoundedFormula S α (k + 1)) : φ.exsI = φ.exI.exsI := rfl

end DerivedConnectives

/-! ### 3. Relabeling, Scope Weakening, and Language Homomorphisms -/

section Morphisms

/-- Relabels free variables along `g : α → β`. -/
def relabel {S : Signature.{u, v}} {α β : Type*} (g : α → β) :
    ∀ {n : ℕ}, BoundedFormula S α n → BoundedFormula S β n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (t₁.relabel (Sum.map g id)) (t₂.relabel (Sum.map g id))
  | _, .rel R ts => .rel R fun i ↦ (ts i).relabel (Sum.map g id)
  | _, .and φ ψ => .and (relabel g φ) (relabel g ψ)
  | _, .lorI φ ψ => .lorI (relabel g φ) (relabel g ψ)
  | _, .imp φ ψ => .imp (relabel g φ) (relabel g ψ)
  | _, .all φ => .all (relabel g φ)
  | _, .exI φ => .exI (relabel g φ)

@[simp, grind =] theorem relabel_falsum {S : Signature.{u, v}} {α β : Type*} (g : α → β) {n : ℕ} :
    relabel g (.falsum : BoundedFormula S α n) = .falsum := rfl

@[simp, grind =] theorem relabel_equal {S : Signature.{u, v}} {α β : Type*} (g : α → β) {n : ℕ}
    (t₁ t₂ : S.toLanguage.Term (α ⊕ Fin n)) :
    relabel g (BoundedFormula.equal t₁ t₂) =
      .equal (t₁.relabel (Sum.map g id)) (t₂.relabel (Sum.map g id)) := rfl

@[simp, grind =] theorem relabel_rel {S : Signature.{u, v}} {α β : Type*} (g : α → β) {n l : ℕ}
    (R : S.toLanguage.Relations l) (ts : Fin l → S.toLanguage.Term (α ⊕ Fin n)) :
    relabel g (BoundedFormula.rel R ts) = .rel R fun i ↦ (ts i).relabel (Sum.map g id) := rfl

@[simp, grind =] theorem relabel_and {S : Signature.{u, v}} {α β : Type*} (g : α → β) {n : ℕ}
    (φ ψ : BoundedFormula S α n) : relabel g (φ.and ψ) = (relabel g φ).and (relabel g ψ) := rfl

@[simp, grind =] theorem relabel_lorI {S : Signature.{u, v}} {α β : Type*} (g : α → β) {n : ℕ}
    (φ ψ : BoundedFormula S α n) : relabel g (φ.lorI ψ) = (relabel g φ).lorI (relabel g ψ) := rfl

@[simp, grind =] theorem relabel_imp {S : Signature.{u, v}} {α β : Type*} (g : α → β) {n : ℕ}
    (φ ψ : BoundedFormula S α n) : relabel g (φ.imp ψ) = (relabel g φ).imp (relabel g ψ) := rfl

@[simp, grind =] theorem relabel_all {S : Signature.{u, v}} {α β : Type*} (g : α → β) {n : ℕ}
    (φ : BoundedFormula S α (n + 1)) : relabel g φ.all = (relabel g φ).all := rfl

@[simp, grind =] theorem relabel_exI {S : Signature.{u, v}} {α β : Type*} (g : α → β) {n : ℕ}
    (φ : BoundedFormula S α (n + 1)) : relabel g φ.exI = (relabel g φ).exI := rfl

/-- Relabeling by the identity map leaves every formula unchanged. -/
@[simp]
theorem relabel_id {S : Signature.{u, v}} {α : Type*} {n : ℕ}
    (φ : BoundedFormula S α n) : relabel (id : α → α) φ = φ := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp
  | rel R ts => simp
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | lorI φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | all φ ih => simp [ih]
  | exI φ ih => simp [ih]

/-- Relabeling commutes with function composition. -/
theorem relabel_comp {S : Signature.{u, v}} {α β γ : Type*} (g : β → γ) (f : α → β) {n : ℕ}
    (φ : BoundedFormula S α n) : relabel (g ∘ f) φ = relabel g (relabel f φ) := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp [Language.Term.relabel_relabel, Sum.map_comp_map]
  | rel R ts => simp [Language.Term.relabel_relabel, Sum.map_comp_map]
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | lorI φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | all φ ih => simp [ih]
  | exI φ ih => simp [ih]

/-- Weakens bound-variable scope via `Fin.castLE`. -/
def castLE {S : Signature.{u, v}} {α : Type u'} :
    ∀ {m n : ℕ} (_ : m ≤ n), BoundedFormula S α m → BoundedFormula S α n
  | _, _, _, .falsum => .falsum
  | _, _, h, .equal t₁ t₂ =>
      .equal (t₁.relabel (Sum.map id (Fin.castLE h)))
        (t₂.relabel (Sum.map id (Fin.castLE h)))
  | _, _, h, .rel R ts => .rel R fun i ↦ (ts i).relabel (Sum.map id (Fin.castLE h))
  | _, _, h, .and φ ψ => .and (castLE h φ) (castLE h ψ)
  | _, _, h, .lorI φ ψ => .lorI (castLE h φ) (castLE h ψ)
  | _, _, h, .imp φ ψ => .imp (castLE h φ) (castLE h ψ)
  | _, _, h, .all φ => .all (castLE (Nat.succ_le_succ h) φ)
  | _, _, h, .exI φ => .exI (castLE (Nat.succ_le_succ h) φ)

@[simp, grind =] theorem castLE_falsum {S : Signature.{u, v}} {α : Type u'} {m n : ℕ} (h : m ≤ n) :
    castLE h (.falsum : BoundedFormula S α m) = .falsum := rfl

@[simp, grind =] theorem castLE_equal {S : Signature.{u, v}} {α : Type u'} {m n : ℕ} (h : m ≤ n)
    (t₁ t₂ : S.toLanguage.Term (α ⊕ Fin m)) :
    castLE h (BoundedFormula.equal t₁ t₂) =
      .equal (t₁.relabel (Sum.map id (Fin.castLE h)))
        (t₂.relabel (Sum.map id (Fin.castLE h))) := rfl

@[simp, grind =] theorem castLE_rel {S : Signature.{u, v}} {α : Type u'} {m n l : ℕ} (h : m ≤ n)
    (R : S.toLanguage.Relations l) (ts : Fin l → S.toLanguage.Term (α ⊕ Fin m)) :
    castLE h (BoundedFormula.rel R ts) =
      .rel R fun i ↦ (ts i).relabel (Sum.map id (Fin.castLE h)) := rfl

@[simp, grind =] theorem castLE_and {S : Signature.{u, v}} {α : Type u'} {m n : ℕ} (h : m ≤ n)
    (φ ψ : BoundedFormula S α m) : castLE h (φ.and ψ) = (castLE h φ).and (castLE h ψ) := rfl

@[simp, grind =] theorem castLE_lorI {S : Signature.{u, v}} {α : Type u'} {m n : ℕ} (h : m ≤ n)
    (φ ψ : BoundedFormula S α m) : castLE h (φ.lorI ψ) = (castLE h φ).lorI (castLE h ψ) := rfl

@[simp, grind =] theorem castLE_imp {S : Signature.{u, v}} {α : Type u'} {m n : ℕ} (h : m ≤ n)
    (φ ψ : BoundedFormula S α m) : castLE h (φ.imp ψ) = (castLE h φ).imp (castLE h ψ) := rfl

@[simp, grind =] theorem castLE_all {S : Signature.{u, v}} {α : Type u'} {m n : ℕ} (h : m ≤ n)
    (φ : BoundedFormula S α (m + 1)) : castLE h φ.all = (castLE (Nat.succ_le_succ h) φ).all := rfl

@[simp, grind =] theorem castLE_exI {S : Signature.{u, v}} {α : Type u'} {m n : ℕ} (h : m ≤ n)
    (φ : BoundedFormula S α (m + 1)) : castLE h φ.exI = (castLE (Nat.succ_le_succ h) φ).exI := rfl

/-- Weakening bound-variable scope along a reflexive inequality leaves a formula unchanged. -/
@[simp]
theorem castLE_rfl {S : Signature.{u, v}} {α : Type u'} {n : ℕ} (h : n ≤ n)
    (φ : BoundedFormula S α n) : castLE h φ = φ := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp
  | rel R ts => simp
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | lorI φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | all φ ih => simp [ih]
  | exI φ ih => simp [ih]

/-- Translates a bounded formula along a first-order language homomorphism `L₁ →ᴸ L₂`. -/
def mapLHom {S₁ : Signature.{u, v}} {S₂ : Signature.{u', w}}
    (f : S₁.toLanguage →ᴸ S₂.toLanguage) {α : Type*} :
    ∀ {n : ℕ}, BoundedFormula S₁ α n → BoundedFormula S₂ α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (f.onTerm t₁) (f.onTerm t₂)
  | _, .rel R ts => .rel (f.onRelation R) fun i ↦ f.onTerm (ts i)
  | _, .and φ ψ => .and (mapLHom f φ) (mapLHom f ψ)
  | _, .lorI φ ψ => .lorI (mapLHom f φ) (mapLHom f ψ)
  | _, .imp φ ψ => .imp (mapLHom f φ) (mapLHom f ψ)
  | _, .all φ => .all (mapLHom f φ)
  | _, .exI φ => .exI (mapLHom f φ)

@[simp, grind =] theorem mapLHom_falsum {S₁ S₂ : Signature} (f : S₁.toLanguage →ᴸ S₂.toLanguage)
    {α : Type*} {n : ℕ} : mapLHom f (.falsum : BoundedFormula S₁ α n) = .falsum := rfl

@[simp, grind =] theorem mapLHom_equal {S₁ S₂ : Signature} (f : S₁.toLanguage →ᴸ S₂.toLanguage)
    {α : Type*} {n : ℕ} (t₁ t₂ : S₁.toLanguage.Term (α ⊕ Fin n)) :
    mapLHom f (BoundedFormula.equal t₁ t₂) = .equal (f.onTerm t₁) (f.onTerm t₂) := rfl

@[simp, grind =] theorem mapLHom_rel {S₁ S₂ : Signature} (f : S₁.toLanguage →ᴸ S₂.toLanguage)
    {α : Type*} {n l : ℕ} (R : S₁.toLanguage.Relations l)
    (ts : Fin l → S₁.toLanguage.Term (α ⊕ Fin n)) :
    mapLHom f (BoundedFormula.rel R ts) = .rel (f.onRelation R) fun i ↦ f.onTerm (ts i) := rfl

@[simp, grind =] theorem mapLHom_and {S₁ S₂ : Signature} (f : S₁.toLanguage →ᴸ S₂.toLanguage)
    {α : Type*} {n : ℕ} (φ ψ : BoundedFormula S₁ α n) :
    mapLHom f (φ.and ψ) = (mapLHom f φ).and (mapLHom f ψ) := rfl

@[simp, grind =] theorem mapLHom_lorI {S₁ S₂ : Signature} (f : S₁.toLanguage →ᴸ S₂.toLanguage)
    {α : Type*} {n : ℕ} (φ ψ : BoundedFormula S₁ α n) :
    mapLHom f (φ.lorI ψ) = (mapLHom f φ).lorI (mapLHom f ψ) := rfl

@[simp, grind =] theorem mapLHom_imp {S₁ S₂ : Signature} (f : S₁.toLanguage →ᴸ S₂.toLanguage)
    {α : Type*} {n : ℕ} (φ ψ : BoundedFormula S₁ α n) :
    mapLHom f (φ.imp ψ) = (mapLHom f φ).imp (mapLHom f ψ) := rfl

@[simp, grind =] theorem mapLHom_all {S₁ S₂ : Signature} (f : S₁.toLanguage →ᴸ S₂.toLanguage)
    {α : Type*} {n : ℕ} (φ : BoundedFormula S₁ α (n + 1)) :
    mapLHom f φ.all = (mapLHom f φ).all := rfl

@[simp, grind =] theorem mapLHom_exI {S₁ S₂ : Signature} (f : S₁.toLanguage →ᴸ S₂.toLanguage)
    {α : Type*} {n : ℕ} (φ : BoundedFormula S₁ α (n + 1)) :
    mapLHom f φ.exI = (mapLHom f φ).exI := rfl

/-- Translating along the identity language homomorphism leaves every formula unchanged. -/
@[simp]
theorem mapLHom_id {S : Signature.{u, v}} {α : Type*} {n : ℕ}
    (φ : BoundedFormula S α n) :
    mapLHom (Language.LHom.id S.toLanguage) φ = φ := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp
  | rel R ts => simp
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | lorI φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | all φ ih => simp [ih]
  | exI φ ih => simp [ih]

/-- Translating along a composed language homomorphism equals sequential translation. -/
theorem mapLHom_comp {S₁ S₂ S₃ : Signature}
    (g : S₂.toLanguage →ᴸ S₃.toLanguage) (f : S₁.toLanguage →ᴸ S₂.toLanguage) {α : Type*}
    {n : ℕ} (φ : BoundedFormula S₁ α n) :
    mapLHom (g.comp f) φ = mapLHom g (mapLHom f φ) := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp [Language.LHom.comp_onTerm]
  | rel R ts => simp [Language.LHom.comp_onTerm, Language.LHom.comp_onRelation]
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | lorI φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | all φ ih => simp [ih]
  | exI φ ih => simp [ih]

end Morphisms

/-! ### 4. Classical Formulas and Embeddings with Standard First-Order Logic -/

section Classical

variable {S : Signature.{u, v}} {α : Type u'}

/-- Predicate identifying *classical formulas* of inquisitive first-order logic: formulas
containing neither $\lori$ nor $\existsi$. -/
def IsClassical : ∀ {n : ℕ}, BoundedFormula S α n → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .rel _ _ => True
  | _, .and φ ψ => IsClassical φ ∧ IsClassical ψ
  | _, .lorI _ _ => False
  | _, .imp φ ψ => IsClassical φ ∧ IsClassical ψ
  | _, .all φ => IsClassical φ
  | _, .exI _ => False

@[simp, grind =] theorem isClassical_falsum {n : ℕ} :
    IsClassical (.falsum : BoundedFormula S α n) ↔ True := Iff.rfl

@[simp, grind =] theorem isClassical_equal {n : ℕ} (t₁ t₂ : S.toLanguage.Term (α ⊕ Fin n)) :
    IsClassical (BoundedFormula.equal (S := S) (α := α) t₁ t₂) ↔ True := Iff.rfl

@[simp, grind =] theorem isClassical_rel {n l : ℕ} (R : S.toLanguage.Relations l)
    (ts : Fin l → S.toLanguage.Term (α ⊕ Fin n)) :
    IsClassical (BoundedFormula.rel (S := S) (α := α) R ts) ↔ True := Iff.rfl

@[simp, grind =] theorem isClassical_and {n : ℕ} (φ ψ : BoundedFormula S α n) :
    IsClassical (φ.and ψ) ↔ IsClassical φ ∧ IsClassical ψ := Iff.rfl

@[simp, grind =] theorem isClassical_lorI {n : ℕ} (φ ψ : BoundedFormula S α n) :
    IsClassical (φ.lorI ψ) ↔ False := Iff.rfl

@[simp, grind =] theorem isClassical_imp {n : ℕ} (φ ψ : BoundedFormula S α n) :
    IsClassical (φ.imp ψ) ↔ IsClassical φ ∧ IsClassical ψ := Iff.rfl

@[simp, grind =] theorem isClassical_all {n : ℕ} (φ : BoundedFormula S α (n + 1)) :
    IsClassical φ.all ↔ IsClassical φ := Iff.rfl

@[simp, grind =] theorem isClassical_exI {n : ℕ} (φ : BoundedFormula S α (n + 1)) :
    IsClassical φ.exI ↔ False := Iff.rfl

@[simp] theorem isClassical_neg {n : ℕ} {φ : BoundedFormula S α n} :
    IsClassical φ.neg ↔ IsClassical φ := by simp [neg_def]

@[simp] theorem isClassical_top {n : ℕ} : IsClassical (top : BoundedFormula S α n) := by
  simp [top_def, neg_def]

/-- Embedding of standard first-order bounded formulas into inquisitive first-order logic. -/
def ofFirstOrder : ∀ {n : ℕ}, S.toLanguage.BoundedFormula α n → BoundedFormula S α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .imp φ ψ => .imp (ofFirstOrder φ) (ofFirstOrder ψ)
  | _, .all φ => .all (ofFirstOrder φ)

@[simp, grind =] theorem ofFirstOrder_falsum {n : ℕ} :
    ofFirstOrder (.falsum : S.toLanguage.BoundedFormula α n) = .falsum := rfl

@[simp, grind =] theorem ofFirstOrder_bot {n : ℕ} :
    ofFirstOrder (⊥ : S.toLanguage.BoundedFormula α n) = .falsum := rfl

@[simp, grind =] theorem ofFirstOrder_equal {n : ℕ} (t₁ t₂ : S.toLanguage.Term (α ⊕ Fin n)) :
    ofFirstOrder (FirstOrder.Language.BoundedFormula.equal t₁ t₂) =
      BoundedFormula.equal t₁ t₂ := rfl

@[simp, grind =] theorem ofFirstOrder_rel {n l : ℕ} (R : S.toLanguage.Relations l)
    (ts : Fin l → S.toLanguage.Term (α ⊕ Fin n)) :
    ofFirstOrder (FirstOrder.Language.BoundedFormula.rel R ts) =
      BoundedFormula.rel R ts := rfl

@[simp, grind =] theorem ofFirstOrder_imp {n : ℕ} (φ ψ : S.toLanguage.BoundedFormula α n) :
    ofFirstOrder (φ.imp ψ) = (ofFirstOrder φ).imp (ofFirstOrder ψ) := rfl

@[simp, grind =] theorem ofFirstOrder_all {n : ℕ} (φ : S.toLanguage.BoundedFormula α (n + 1)) :
    ofFirstOrder φ.all = (ofFirstOrder φ).all := rfl

@[simp, grind =] theorem ofFirstOrder_not {n : ℕ} (φ : S.toLanguage.BoundedFormula α n) :
    ofFirstOrder φ.not = (ofFirstOrder φ).neg := rfl

/-- Every embedded standard first-order formula is classical. -/
theorem ofFirstOrder_isClassical :
    ∀ {n : ℕ} (φ : S.toLanguage.BoundedFormula α n), (ofFirstOrder (S := S) φ).IsClassical
  | _, .falsum => trivial
  | _, .equal _ _ => trivial
  | _, .rel _ _ => trivial
  | _, .imp φ ψ => ⟨ofFirstOrder_isClassical φ, ofFirstOrder_isClassical ψ⟩
  | _, .all φ => ofFirstOrder_isClassical φ

/-- Classical translation of an arbitrary inquisitive formula obtained by replacing
$\lori$ with $\lor$ and $\existsi$ with $\exists$. -/
def toFirstOrder : ∀ {n : ℕ}, BoundedFormula S α n → S.toLanguage.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .and φ ψ => (toFirstOrder φ) ⊓ (toFirstOrder ψ)
  | _, .lorI φ ψ => (toFirstOrder φ) ⊔ (toFirstOrder ψ)
  | _, .imp φ ψ => (toFirstOrder φ).imp (toFirstOrder ψ)
  | _, .all φ => (toFirstOrder φ).all
  | _, .exI φ => (toFirstOrder φ).ex

@[simp, grind =] theorem toFirstOrder_falsum {n : ℕ} :
    toFirstOrder (.falsum : BoundedFormula S α n) = .falsum := rfl

@[simp, grind =] theorem toFirstOrder_equal {n : ℕ} (t₁ t₂ : S.toLanguage.Term (α ⊕ Fin n)) :
    toFirstOrder (BoundedFormula.equal (S := S) (α := α) t₁ t₂) = .equal t₁ t₂ := rfl

@[simp, grind =] theorem toFirstOrder_rel {n l : ℕ} (R : S.toLanguage.Relations l)
    (ts : Fin l → S.toLanguage.Term (α ⊕ Fin n)) :
    toFirstOrder (BoundedFormula.rel (S := S) (α := α) R ts) = .rel R ts := rfl

@[simp, grind =] theorem toFirstOrder_and {n : ℕ} (φ ψ : BoundedFormula S α n) :
    toFirstOrder (φ.and ψ) = (toFirstOrder φ) ⊓ (toFirstOrder ψ) := rfl

@[simp, grind =] theorem toFirstOrder_lorI {n : ℕ} (φ ψ : BoundedFormula S α n) :
    toFirstOrder (φ.lorI ψ) = (toFirstOrder φ) ⊔ (toFirstOrder ψ) := rfl

@[simp, grind =] theorem toFirstOrder_imp {n : ℕ} (φ ψ : BoundedFormula S α n) :
    toFirstOrder (φ.imp ψ) = (toFirstOrder φ).imp (toFirstOrder ψ) := rfl

@[simp, grind =] theorem toFirstOrder_all {n : ℕ} (φ : BoundedFormula S α (n + 1)) :
    toFirstOrder φ.all = (toFirstOrder φ).all := rfl

@[simp, grind =] theorem toFirstOrder_exI {n : ℕ} (φ : BoundedFormula S α (n + 1)) :
    toFirstOrder φ.exI = (toFirstOrder φ).ex := rfl

/-- `toFirstOrder` is a left inverse of `ofFirstOrder`. -/
@[simp]
theorem toFirstOrder_ofFirstOrder :
    ∀ {n : ℕ} (φ : S.toLanguage.BoundedFormula α n),
      toFirstOrder (ofFirstOrder (S := S) φ) = φ
  | _, .falsum => rfl
  | _, .equal _ _ => rfl
  | _, .rel _ _ => rfl
  | _, .imp φ ψ => by simp only [ofFirstOrder_imp, toFirstOrder_imp, toFirstOrder_ofFirstOrder]
  | _, .all φ => by simp only [ofFirstOrder_all, toFirstOrder_all, toFirstOrder_ofFirstOrder]

/-- `ofFirstOrder` is injective. -/
theorem ofFirstOrder_injective {n : ℕ} :
    Function.Injective (ofFirstOrder (S := S) (α := α) (n := n)) :=
  Function.LeftInverse.injective toFirstOrder_ofFirstOrder

/-- `mapLHom` commutes with `ofFirstOrder` along any language homomorphism. -/
theorem mapLHom_ofFirstOrder {S₁ S₂ : Signature} (f : S₁.toLanguage →ᴸ S₂.toLanguage)
    {β : Type*} : ∀ {n : ℕ} (φ : S₁.toLanguage.BoundedFormula β n),
      mapLHom f (ofFirstOrder φ) = ofFirstOrder (f.onBoundedFormula φ)
  | _, .falsum => rfl
  | _, .equal _ _ => rfl
  | _, .rel _ _ => rfl
  | _, .imp φ ψ => by
      simp only [ofFirstOrder_imp, mapLHom_imp, Language.LHom.onBoundedFormula,
        mapLHom_ofFirstOrder]
  | _, .all φ => by
      simp only [ofFirstOrder_all, mapLHom_all, Language.LHom.onBoundedFormula,
        mapLHom_ofFirstOrder]

end Classical

end BoundedFormula

/-! ### 5. Distinguished Question and Dependence Formulas -/

section DistinguishedFormulas

/-- Mention-all question $\forall \overline{x}\, ?P(\overline{x})$ for an `l`-ary predicate `P`. -/
def mentionAll {S : Signature.{u, v}} {l : ℕ} (P : S.toLanguage.Relations l) : Sentence S :=
  BoundedFormula.alls
    (BoundedFormula.qmark
      (BoundedFormula.rel P fun i ↦ FirstOrder.Language.Term.var (.inr i)))

theorem mentionAll_def {S : Signature.{u, v}} {l : ℕ} (P : S.toLanguage.Relations l) :
    mentionAll P = BoundedFormula.alls (BoundedFormula.qmark
      (BoundedFormula.rel P fun i ↦ FirstOrder.Language.Term.var (.inr i))) := rfl

/-- Mention-some question $\existsi \overline{x}\, P(\overline{x})$ for an `l`-ary predicate
`P`. -/
def mentionSome {S : Signature.{u, v}} {l : ℕ} (P : S.toLanguage.Relations l) : Sentence S :=
  BoundedFormula.exsI
    (BoundedFormula.rel P fun i ↦ FirstOrder.Language.Term.var (.inr i))

theorem mentionSome_def {S : Signature.{u, v}} {l : ℕ} (P : S.toLanguage.Relations l) :
    mentionSome P = BoundedFormula.exsI
      (BoundedFormula.rel P fun i ↦ FirstOrder.Language.Term.var (.inr i)) := rfl

/-- Rigidity-of-identity sentence $\rho := \forall x \forall y\, ?(x = y)$. -/
def rigiditySentence (S : Signature.{u, v}) : Sentence S :=
  BoundedFormula.all (BoundedFormula.all (BoundedFormula.qmark
    (BoundedFormula.equal
      (FirstOrder.Language.Term.var (.inr (0 : Fin 2)))
      (FirstOrder.Language.Term.var (.inr (1 : Fin 2))))))

theorem rigiditySentence_def (S : Signature.{u, v}) :
    rigiditySentence S = BoundedFormula.all (BoundedFormula.all (BoundedFormula.qmark
      (BoundedFormula.equal
        (FirstOrder.Language.Term.var (.inr (0 : Fin 2)))
        (FirstOrder.Language.Term.var (.inr (1 : Fin 2)))))) := rfl

/-- Lifts a term with `n` bound variables to `n + 1` bound variables without touching the new
fresh variable `Fin.last n`. -/
def liftTermFresh {S : Signature.{u, v}} {α : Type u'} {n : ℕ}
    (t : S.toLanguage.Term (α ⊕ Fin n)) : S.toLanguage.Term (α ⊕ Fin (n + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

theorem liftTermFresh_def {S : Signature.{u, v}} {α : Type u'} {n : ℕ}
    (t : S.toLanguage.Term (α ⊕ Fin n)) :
    liftTermFresh t = t.relabel (Sum.map id Fin.castSucc) := rfl

/-- Existential identification question $\lambda t := \existsi x\, (x = t)$ using the fresh bound
variable `Fin.last n`. -/
def lambdaTerm {S : Signature.{u, v}} {α : Type u'} {n : ℕ}
    (t : S.toLanguage.Term (α ⊕ Fin n)) : BoundedFormula S α n :=
  BoundedFormula.exI
    (BoundedFormula.equal (FirstOrder.Language.Term.var (.inr (Fin.last n))) (liftTermFresh t))

theorem lambdaTerm_def {S : Signature.{u, v}} {α : Type u'} {n : ℕ}
    (t : S.toLanguage.Term (α ⊕ Fin n)) :
    lambdaTerm t = BoundedFormula.exI (BoundedFormula.equal
      (FirstOrder.Language.Term.var (.inr (Fin.last n))) (liftTermFresh t)) := rfl

/-- Universal identification question $\mu t := \forall x\, ?(x = t)$ using the fresh bound
variable `Fin.last n`. -/
def muTerm {S : Signature.{u, v}} {α : Type u'} {n : ℕ}
    (t : S.toLanguage.Term (α ⊕ Fin n)) : BoundedFormula S α n :=
  BoundedFormula.all
    (BoundedFormula.qmark
      (BoundedFormula.equal (FirstOrder.Language.Term.var (.inr (Fin.last n))) (liftTermFresh t)))

theorem muTerm_def {S : Signature.{u, v}} {α : Type u'} {n : ℕ}
    (t : S.toLanguage.Term (α ⊕ Fin n)) :
    muTerm t = BoundedFormula.all (BoundedFormula.qmark (BoundedFormula.equal
      (FirstOrder.Language.Term.var (.inr (Fin.last n))) (liftTermFresh t))) := rfl

/-- Dependence formula $=(\overline{t}, t') := \bigwedge_i \lambda t_i \to \lambda t'$. -/
def depAtom {S : Signature.{u, v}} {α : Type u'} {n : ℕ}
    (ts : List (S.toLanguage.Term (α ⊕ Fin n)))
    (t' : S.toLanguage.Term (α ⊕ Fin n)) : BoundedFormula S α n :=
  (ts.map lambdaTerm).foldr BoundedFormula.and BoundedFormula.top |>.imp (lambdaTerm t')

theorem depAtom_def {S : Signature.{u, v}} {α : Type u'} {n : ℕ}
    (ts : List (S.toLanguage.Term (α ⊕ Fin n)))
    (t' : S.toLanguage.Term (α ⊕ Fin n)) :
    depAtom ts t' =
      ((ts.map lambdaTerm).foldr BoundedFormula.and BoundedFormula.top).imp (lambdaTerm t') := rfl

/-- Alternative dependence formula using $\mu$ instead of $\lambda$. -/
def depAtomMu {S : Signature.{u, v}} {α : Type u'} {n : ℕ}
    (ts : List (S.toLanguage.Term (α ⊕ Fin n)))
    (t' : S.toLanguage.Term (α ⊕ Fin n)) : BoundedFormula S α n :=
  (ts.map muTerm).foldr BoundedFormula.and BoundedFormula.top |>.imp (muTerm t')

theorem depAtomMu_def {S : Signature.{u, v}} {α : Type u'} {n : ℕ}
    (ts : List (S.toLanguage.Term (α ⊕ Fin n)))
    (t' : S.toLanguage.Term (α ⊕ Fin n)) :
    depAtomMu ts t' =
      ((ts.map muTerm).foldr BoundedFormula.and BoundedFormula.top).imp (muTerm t') := rfl

end DistinguishedFormulas

end FirstOrder.Inquisitive
