module

public import PaperLib.Order.Lattice.InvolutionLattice
public import PaperLib.Topology.TopologicalSpace.Semitopology.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Syntax and Capture-Avoiding Substitution of Three-Valued Coalition Modal Fixedpoint Logic

This module formalizes the core syntax of three-valued coalition modal fixedpoint logic over
`KleeneThreeChain`, parameterized directly over a predicate signature `CoalitionLogic.Signature`,
a semitopological point space `(Point : Type v) [Semitopology Point]`, and a value domain
`Val : Type w`:

- Variable symbols (`CoalitionLogic.VarSymb`), predicate signatures (`CoalitionLogic.Signature`,
  `CoalitionLogic.Signature.empty`), and arity-preserving signature homomorphisms
  (`CoalitionLogic.Signature.Hom`, `id`, `comp`, `ofEmpty`).
- Predicate valuations (`CoalitionLogic.Valuation`, `pullback`) and context valuations
  (`CoalitionLogic.CtxValuation`).
- First-order terms (`CoalitionLogic.Term`) and primitive formulas (`CoalitionLogic.Formula`),
  depth (`depth`), free and total variables (`freeVars`, `allVars`), free fixedpoint occurrence
  (`hasFreeFVar`), closedness (`IsClosed`), fresh variable generation (`freshVar`), free variable
  renaming (`renameFree`), capture-avoiding term/value substitution (`substVarTerm`,
  `substVarVal`), and fixedpoint-variable substitution (`substFVar`).

## Main declarations

- `CoalitionLogic.VarSymb`, `CoalitionLogic.Signature`, `CoalitionLogic.Signature.empty`,
  `CoalitionLogic.Signature.Hom`, `CoalitionLogic.Valuation`, `CoalitionLogic.Valuation.pullback`,
  `CoalitionLogic.CtxValuation`: signatures, morphisms, and three-valued valuations.
- `CoalitionLogic.Term`, `CoalitionLogic.Formula`, `CoalitionLogic.freshVar`: terms, formulas, and
  fresh variable selection.
- `CoalitionLogic.Formula.depth`, `CoalitionLogic.Formula.freeVars`,
  `CoalitionLogic.Formula.allVars`, `CoalitionLogic.Formula.hasFreeFVar`,
  `CoalitionLogic.Formula.IsClosed`, `CoalitionLogic.Formula.renameFree`,
  `CoalitionLogic.Formula.substVarTerm`, `CoalitionLogic.Formula.substVarVal`,
  `CoalitionLogic.Formula.substFVar`: structural predicates and capture-avoiding substitutions.
-/

public section

namespace CoalitionLogic

open PaperLib (Semitopology)

universe u u₁ u₂ u₃ v w

/-- Countably infinite supply of first-order value variable symbols. -/
abbrev VarSymb : Type := ℕ

/-- A first-order predicate signature consisting of predicate symbols and their arities. -/
@[ext] structure Signature : Type (u + 1) where
  /-- Type of predicate symbols of the signature. -/
  PredSymb : Type u
  /-- Arity function assigning a nonnegative integer to each predicate symbol. -/
  arity : PredSymb → ℕ

namespace Signature

/-- The empty predicate signature with no predicate symbols. -/
@[expose] def empty : Signature.{0} := ⟨PEmpty, PEmpty.elim⟩

lemma empty_def : Signature.empty = ⟨PEmpty, PEmpty.elim⟩ := rfl

/-- The predicate symbol carrier of `Signature.empty` is empty. -/
instance instIsEmptyEmptyPredSymb : IsEmpty Signature.empty.PredSymb :=
  inferInstanceAs (IsEmpty PEmpty)

/-- An arity-preserving homomorphism between two predicate signatures. -/
@[ext] structure Hom (Sig₁ : Signature.{u₁}) (Sig₂ : Signature.{u₂}) : Type (max u₁ u₂) where
  /-- Underlying map on predicate symbols. -/
  toFun : Sig₁.PredSymb → Sig₂.PredSymb
  /-- Preservation of predicate arities. -/
  arity_map : ∀ P, Sig₂.arity (toFun P) = Sig₁.arity P

namespace Hom

/-- Coercion of a signature homomorphism to a function on predicate symbols. -/
instance instFunLike {Sig₁ : Signature.{u₁}} {Sig₂ : Signature.{u₂}} :
    FunLike (Hom Sig₁ Sig₂) Sig₁.PredSymb Sig₂.PredSymb where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; congr

variable {Sig : Signature.{u}} {Sig₁ : Signature.{u₁}} {Sig₂ : Signature.{u₂}}
  {Sig₃ : Signature.{u₃}}

@[simp, grind =] theorem toFun_eq_coe (h : Hom Sig₁ Sig₂) : h.toFun = ⇑h := rfl

@[simp, grind =] theorem coe_mk (f : Sig₁.PredSymb → Sig₂.PredSymb)
    (hf : ∀ P, Sig₂.arity (f P) = Sig₁.arity P) :
    ⇑(⟨f, hf⟩ : Hom Sig₁ Sig₂) = f := rfl

@[simp, grind =] theorem arity_apply (h : Hom Sig₁ Sig₂) (P : Sig₁.PredSymb) :
    Sig₂.arity (h P) = Sig₁.arity P := h.arity_map P

/-- Identity signature homomorphism on `Sig`. -/
@[expose] def id (Sig : Signature.{u₁}) : Hom Sig Sig :=
  ⟨fun P : Sig.PredSymb ↦ P, fun P ↦ (rfl : Sig.arity P = Sig.arity P)⟩

lemma id_def (Sig : Signature.{u₁}) :
    Hom.id Sig = ⟨fun P : Sig.PredSymb ↦ P, fun P ↦ (rfl : Sig.arity P = Sig.arity P)⟩ := rfl

@[simp, grind =] theorem coe_id (Sig : Signature.{u₁}) : ⇑(Hom.id Sig) = _root_.id := rfl

theorem id_apply (Sig : Signature.{u₁}) (P : Sig.PredSymb) : Hom.id Sig P = P := rfl

/-- Composition of signature homomorphisms. -/
@[expose] def comp {Sig₁ : Signature.{u₁}} {Sig₂ : Signature.{u₂}} {Sig₃ : Signature.{u₃}}
    (g : Hom Sig₂ Sig₃) (f : Hom Sig₁ Sig₂) : Hom Sig₁ Sig₃ where
  toFun := g ∘ f
  arity_map P := (g.arity_map (f P)).trans (f.arity_map P)

lemma comp_def (g : Hom Sig₂ Sig₃) (f : Hom Sig₁ Sig₂) :
    g.comp f = ⟨g ∘ f, fun P ↦ (g.arity_map (f P)).trans (f.arity_map P)⟩ := rfl

@[simp, grind =] theorem coe_comp (g : Hom Sig₂ Sig₃) (f : Hom Sig₁ Sig₂) :
    ⇑(g.comp f) = ⇑g ∘ ⇑f := rfl

theorem comp_apply (g : Hom Sig₂ Sig₃) (f : Hom Sig₁ Sig₂) (P : Sig₁.PredSymb) :
    g.comp f P = g (f P) := rfl

@[simp, grind =] theorem id_comp (f : Hom Sig₁ Sig₂) : (Hom.id Sig₂).comp f = f := by
  ext P; rfl

@[simp, grind =] theorem comp_id (f : Hom Sig₁ Sig₂) : f.comp (Hom.id Sig₁) = f := by
  ext P; rfl

theorem comp_assoc {Sig₄ : Signature.{u}} (h : Hom Sig₃ Sig₄) (g : Hom Sig₂ Sig₃)
    (f : Hom Sig₁ Sig₂) : (h.comp g).comp f = h.comp (g.comp f) := by
  ext P; rfl

/-- Unique homomorphism from the empty signature into any signature. -/
@[expose] def ofEmpty (Sig : Signature.{u₁}) : Hom Signature.empty Sig :=
  ⟨(PEmpty.elim : PEmpty → Sig.PredSymb), fun P ↦ P.elim⟩

lemma ofEmpty_def (Sig : Signature.{u₁}) :
    ofEmpty Sig = ⟨(PEmpty.elim : PEmpty → Sig.PredSymb), fun P ↦ P.elim⟩ := by rfl

end Hom

end Signature

/-- Three-valued predicate valuation assigning a `KleeneThreeChain` truth value to each predicate
symbol, stage, point, and tuple of values. -/
abbrev Valuation (Sig : Signature.{u}) (Point : Type v) (Val : Type w) : Type (max u v w) :=
  (P : Sig.PredSymb) → ℕ → Point → (Fin (Sig.arity P) → Val) → KleeneThreeChain

/-- Pullback of a valuation along a signature homomorphism. -/
def Valuation.pullback {Sig₁ : Signature.{u₁}} {Sig₂ : Signature.{u₂}} {Point : Type v}
    {Val : Type w} (h : Signature.Hom Sig₁ Sig₂) (val : Valuation Sig₂ Point Val) :
    Valuation Sig₁ Point Val :=
  fun P n (p : Point) (f : Fin (Sig₁.arity P) → Val) ↦
    val (h P) n p (fun j ↦ f (Fin.cast (h.arity_map P) j))

lemma Valuation.pullback_def {Sig₁ : Signature.{u₁}} {Sig₂ : Signature.{u₂}} {Point : Type v}
    {Val : Type w} (h : Signature.Hom Sig₁ Sig₂) (val : Valuation Sig₂ Point Val) :
    Valuation.pullback h val =
      fun P n (p : Point) (f : Fin (Sig₁.arity P) → Val) ↦
        val (h P) n p (fun j ↦ f (Fin.cast (h.arity_map P) j)) := by rfl

@[simp, grind =] theorem valuation_pullback_apply {Sig₁ : Signature.{u₁}} {Sig₂ : Signature.{u₂}}
    {Point : Type v} {Val : Type w} (h : Signature.Hom Sig₁ Sig₂)
    (val : Valuation Sig₂ Point Val) (P : Sig₁.PredSymb) (n : ℕ) (p : Point)
    (f : Fin (Sig₁.arity P) → Val) :
    Valuation.pullback h val P n p f =
      val (h P) n p (fun j ↦ f (Fin.cast (h.arity_map P) j)) := by rfl

@[simp] theorem valuation_pullback_id {Sig : Signature.{u}} {Point : Type v} {Val : Type w}
    (val : Valuation Sig Point Val) :
    Valuation.pullback (Signature.Hom.id Sig) val = val := by rfl

theorem valuation_pullback_comp {Sig₁ : Signature.{u₁}} {Sig₂ : Signature.{u₂}}
    {Sig₃ : Signature.{u}} {Point : Type v} {Val : Type w} (g : Signature.Hom Sig₂ Sig₃)
    (f : Signature.Hom Sig₁ Sig₂) (val : Valuation Sig₃ Point Val) :
    Valuation.pullback (g.comp f) val =
      Valuation.pullback f (Valuation.pullback g val) := by rfl

/-- Three-valued function from evaluation context tuples `(n, p, O, val)` into `KleeneThreeChain`,
used to interpret embedded context-valued parameters and fixedpoint iterates. -/
abbrev CtxValuation (Sig : Signature.{u}) (Point : Type v) [Semitopology Point]
    (Val : Type w) : Type (max u v w) :=
  ℕ → Point → {O : Set Point // O ∈ Semitopology.nonemptyOpens Point} →
    Valuation Sig Point Val → KleeneThreeChain

/-- First-order terms over a value carrier `Val`: either a variable symbol or a literal value. -/
inductive Term (Val : Type w) : Type w
  /-- Variable symbol term. -/ | var : VarSymb → Term Val
  /-- Literal domain value term. -/ | val : Val → Term Val
  deriving DecidableEq

namespace Term

variable {Val : Type w}

/-- Partial evaluation of a term: returns `some v` on literal values and `none` on variables. -/
@[expose] def evalOption : Term Val → Option Val
  | .var _ => none
  | .val v => some v

lemma evalOption_def : (Term.evalOption : Term Val → Option Val) =
    fun t ↦ match t with | .var _ => none | .val v => some v := by rfl

@[simp, grind =] lemma evalOption_var (a : VarSymb) :
    (Term.var a : Term Val).evalOption = none := by rfl

@[simp, grind =] lemma evalOption_val (v : Val) : (Term.val v).evalOption = some v := by rfl

lemma isSome_evalOption_var (a : VarSymb) :
    (Term.var a : Term Val).evalOption.isSome = false := by rfl

lemma isSome_evalOption_val (v : Val) : (Term.val v).evalOption.isSome = true := by rfl

theorem isSome_evalOption_iff (t : Term Val) : t.evalOption.isSome = true ↔ ∃ v, t = .val v := by
  cases t with
  | var _ => simp
  | val v => exact ⟨fun _ ↦ ⟨v, rfl⟩, fun _ ↦ rfl⟩

/-- Finite set of free variable symbols appearing in a term. -/
@[expose] def freeVars : Term Val → Finset VarSymb
  | .var a => {a}
  | .val _ => ∅

lemma freeVars_def : (Term.freeVars : Term Val → Finset VarSymb) =
    fun t ↦ match t with | .var a => {a} | .val _ => ∅ := by rfl

@[simp, grind =] lemma freeVars_var (a : VarSymb) :
    (Term.var a : Term Val).freeVars = {a} := by rfl

@[simp, grind =] lemma freeVars_val (v : Val) : (Term.val v).freeVars = ∅ := by rfl

/-- Rename occurrences of variable `a` to `b` in a term. -/
@[expose] def renameFree (t : Term Val) (a b : VarSymb) : Term Val :=
  match t with
  | .var x => if x = a then .var b else .var x
  | .val v => .val v

lemma renameFree_def : (Term.renameFree : Term Val → VarSymb → VarSymb → Term Val) =
    fun t a b ↦ match t with | .var x => if x = a then .var b else .var x | .val v => .val v := by
  rfl

@[simp, grind =] lemma renameFree_var (x a b : VarSymb) :
    (Term.var x : Term Val).renameFree a b = if x = a then .var b else .var x := by rfl

@[simp, grind =] lemma renameFree_val (v : Val) (a b : VarSymb) :
    (Term.val v).renameFree a b = .val v := by rfl

@[simp] lemma renameFree_self (a : VarSymb) (t : Term Val) : t.renameFree a a = t := by
  cases t with
  | var _ => simp only [renameFree_var]; split_ifs <;> simp_all
  | val _ => rfl

theorem renameFree_eq_self_of_notMem {a b : VarSymb} {t : Term Val} (ha : a ∉ t.freeVars) :
    t.renameFree a b = t := by
  cases t <;> simp_all [Ne.symm]

/-- Substitute a term `s` for variable `a` in a term `t`. -/
@[expose] def substVar (t : Term Val) (a : VarSymb) (s : Term Val) : Term Val :=
  match t with
  | .var x => if x = a then s else .var x
  | .val v => .val v

lemma substVar_def : (Term.substVar : Term Val → VarSymb → Term Val → Term Val) =
    fun t a s ↦ match t with | .var x => if x = a then s else .var x | .val v => .val v := by rfl

@[simp, grind =] lemma substVar_var (x a : VarSymb) (s : Term Val) :
    (Term.var x : Term Val).substVar a s = if x = a then s else .var x := by rfl

@[simp, grind =] lemma substVar_val (v : Val) (a : VarSymb) (s : Term Val) :
    (Term.val v).substVar a s = .val v := by rfl

theorem substVar_eq_self_of_notMem {a : VarSymb} {s t : Term Val} (ha : a ∉ t.freeVars) :
    t.substVar a s = t := by
  cases t <;> simp_all [Ne.symm]

@[simp] lemma substVar_self_var (a : VarSymb) (t : Term Val) :
    t.substVar a (.var a) = t := by
  cases t with
  | var _ => simp only [substVar_var]; split_ifs <;> simp_all
  | val _ => rfl

theorem freeVars_substVar_subset (a : VarSymb) (s t : Term Val) :
    (t.substVar a s).freeVars ⊆ t.freeVars.erase a ∪ s.freeVars := by
  cases t with
  | val _ => simp
  | var x => by_cases h : x = a <;> simp [h, Ne.symm]

@[simp] theorem freeVars_substVar_val (a : VarSymb) (v : Val) (t : Term Val) :
    (t.substVar a (.val v)).freeVars = t.freeVars.erase a := by
  cases t with
  | val _ => simp
  | var x => by_cases h : x = a <;> simp [h, Finset.erase_eq_of_notMem, Ne.symm]

theorem substVar_var_substVar_val_fresh {a a' : VarSymb} {t : Term Val}
    (ha' : a' ∉ t.freeVars) (v : Val) :
    (t.substVar a (.var a')).substVar a' (.val v) = t.substVar a (.val v) := by
  cases t with
  | val _ => rfl
  | var _ => simp_all [freeVars_var, substVar_var]; split_ifs <;> simp [Ne.symm ha']

theorem renameFree_substVar_fresh {a a' : VarSymb} {t s : Term Val} (ha' : a' ∉ t.freeVars) :
    (t.renameFree a a').substVar a' s = t.substVar a s := by
  cases t with
  | val _ => rfl
  | var _ =>
    simp_all [freeVars_var, renameFree_var, substVar_var]; split_ifs <;> simp [Ne.symm ha']

theorem substVar_substVar_val_of_notMem {a b : VarSymb} {t s : Term Val}
    (hb : b ∉ t.freeVars) (v : Val) :
    (t.substVar a s).substVar b (.val v) = t.substVar a (s.substVar b (.val v)) := by
  cases t with
  | val _ => rfl
  | var x =>
    have hbx : b ≠ x := fun h ↦ hb (h ▸ Finset.mem_singleton_self _)
    by_cases hxa : x = a <;> simp [hxa, hbx.symm]

end Term

/-- Syntax of three-valued coalition modal fixedpoint formulas over signature `Sig`,
semitopological point space `Point`, and value domain `Val`. -/
inductive Formula (Sig : Signature.{u}) (Point : Type v) [Semitopology Point] (Val : Type w) :
    Type (max u v w)
  /-- Undefined/crash middle truth value constant. -/ | tvB : Formula Sig Point Val
  /-- Term equality atomic formula. -/ | eq : Term Val → Term Val → Formula Sig Point Val
  /-- Predicate symbol application. -/
  | pred : (P : Sig.PredSymb) → (Fin (Sig.arity P) → Term Val) → Formula Sig Point Val
  /-- Kleene strong negation. -/ | neg : Formula Sig Point Val → Formula Sig Point Val
  /-- Truth assertion modality ("definitely true"). -/
  | modT : Formula Sig Point Val → Formula Sig Point Val
  /-- Spatial existential modality. -/ | someone : Formula Sig Point Val → Formula Sig Point Val
  /-- Existential quorum modality. -/ | quorum : Formula Sig Point Val → Formula Sig Point Val
  /-- First-order existential quantification. -/
  | exists : VarSymb → Formula Sig Point Val → Formula Sig Point Val
  /-- Kleene strong disjunction. -/
  | disj : Formula Sig Point Val → Formula Sig Point Val → Formula Sig Point Val
  /-- Strict past temporal modality ("yesterday"). -/
  | yesterday : Formula Sig Point Val → Formula Sig Point Val
  /-- Next-stage temporal modality ("tomorrow"). -/
  | tomorrow : Formula Sig Point Val → Formula Sig Point Val
  /-- Bound fixedpoint recursion variable. -/ | fvar : Formula Sig Point Val
  /-- Least fixedpoint binder. -/ | mu : Formula Sig Point Val → Formula Sig Point Val
  /-- Embedded context-valued semantical parameter. -/
  | ctxVal : CtxValuation Sig Point Val → Formula Sig Point Val

/-- Compute a fresh variable symbol strictly larger than every element of `s`. -/
@[expose] def freshVar (s : Finset VarSymb) : VarSymb := s.sup (· + 1)

lemma freshVar_def (s : Finset VarSymb) : freshVar s = s.sup (· + 1) := by rfl

theorem lt_freshVar_of_mem {s : Finset VarSymb} {x : VarSymb} (hx : x ∈ s) : x < freshVar s :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Finset.le_sup (f := (· + 1)) hx)

theorem notMem_freshVar (s : Finset VarSymb) : freshVar s ∉ s :=
  fun h ↦ Nat.lt_irrefl _ (lt_freshVar_of_mem h)

private lemma erase_eq_empty_iff_subset_singleton {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} : s.erase a = ∅ ↔ s ⊆ {a} :=
  (Finset.erase_eq_empty_iff s a).trans Finset.subset_singleton_iff.symm

namespace Formula

variable {Sig : Signature.{u}} {Point : Type v} [Semitopology Point] {Val : Type w}

/-- Syntactic nesting depth of a formula, invariant under variable renaming. -/
def depth : Formula Sig Point Val → ℕ
  | .tvB | .eq _ _ | .pred _ _ | .fvar | .ctxVal _ => 0
  | .neg φ | .modT φ | .someone φ | .quorum φ | .exists _ φ
  | .yesterday φ | .tomorrow φ | .mu φ => φ.depth + 1
  | .disj φ ψ => max φ.depth ψ.depth + 1

/-- Finite set of free variable symbols in a formula. -/
def freeVars : Formula Sig Point Val → Finset VarSymb
  | .tvB | .fvar | .ctxVal _ => ∅
  | .eq t₁ t₂ => t₁.freeVars ∪ t₂.freeVars
  | .pred P args => Finset.univ.biUnion fun j : Fin (Sig.arity P) ↦ (args j).freeVars
  | .neg φ | .modT φ | .someone φ | .quorum φ | .yesterday φ | .tomorrow φ
  | .mu φ => φ.freeVars
  | .exists a φ => φ.freeVars.erase a
  | .disj φ ψ => φ.freeVars ∪ ψ.freeVars

/-- Finite set of all variable symbols (free or bound) appearing in a formula. -/
def allVars : Formula Sig Point Val → Finset VarSymb
  | .tvB | .fvar | .ctxVal _ => ∅
  | .eq t₁ t₂ => t₁.freeVars ∪ t₂.freeVars
  | .pred P args => Finset.univ.biUnion fun j : Fin (Sig.arity P) ↦ (args j).freeVars
  | .neg φ | .modT φ | .someone φ | .quorum φ | .yesterday φ | .tomorrow φ
  | .mu φ => φ.allVars
  | .exists a φ => insert a φ.allVars
  | .disj φ ψ => φ.allVars ∪ ψ.allVars

/-- Boolean indicator of whether the fixedpoint variable `.fvar` occurs free in a formula. -/
def hasFreeFVar : Formula Sig Point Val → Bool
  | .tvB | .eq _ _ | .pred _ _ | .mu _ | .ctxVal _ => false
  | .neg φ | .modT φ | .someone φ | .quorum φ | .exists _ φ
  | .yesterday φ | .tomorrow φ => φ.hasFreeFVar
  | .disj φ ψ => φ.hasFreeFVar || ψ.hasFreeFVar
  | .fvar => true

/-- A formula is **closed** when it has neither free value variables nor free `.fvar`. -/
def IsClosed (φ : Formula Sig Point Val) : Prop := φ.freeVars = ∅ ∧ φ.hasFreeFVar = false

section BasicAccessors

variable (φ ψ : Formula Sig Point Val) (a : VarSymb) (t₁ t₂ : Term Val) (P : Sig.PredSymb)
  (args : Fin (Sig.arity P) → Term Val) (κ : CtxValuation Sig Point Val)

@[simp, grind =] lemma depth_tvB : (tvB : Formula Sig Point Val).depth = 0 := by rfl

@[simp, grind =] lemma depth_eq : (eq t₁ t₂ : Formula Sig Point Val).depth = 0 := by rfl

@[simp, grind =] lemma depth_pred : (pred P args : Formula Sig Point Val).depth = 0 := by rfl

@[simp, grind =] lemma depth_neg : φ.neg.depth = φ.depth + 1 := by rfl

@[simp, grind =] lemma depth_modT : φ.modT.depth = φ.depth + 1 := by rfl

@[simp, grind =] lemma depth_someone : φ.someone.depth = φ.depth + 1 := by rfl

@[simp, grind =] lemma depth_quorum : φ.quorum.depth = φ.depth + 1 := by rfl

@[simp, grind =] lemma depth_exists : (Formula.exists a φ).depth = φ.depth + 1 := by rfl

@[simp, grind =] lemma depth_disj : (φ.disj ψ).depth = max φ.depth ψ.depth + 1 := by rfl

@[simp, grind =] lemma depth_yesterday : φ.yesterday.depth = φ.depth + 1 := by rfl

@[simp, grind =] lemma depth_tomorrow : φ.tomorrow.depth = φ.depth + 1 := by rfl

@[simp, grind =] lemma depth_fvar : (fvar : Formula Sig Point Val).depth = 0 := by rfl

@[simp, grind =] lemma depth_mu : φ.mu.depth = φ.depth + 1 := by rfl

@[simp, grind =] lemma depth_ctxVal : (ctxVal κ).depth = 0 := by rfl

@[simp, grind =] lemma freeVars_tvB : (tvB : Formula Sig Point Val).freeVars = ∅ := by rfl

@[simp, grind =] lemma freeVars_eq :
    (eq t₁ t₂ : Formula Sig Point Val).freeVars = t₁.freeVars ∪ t₂.freeVars := by rfl

@[simp, grind =] lemma freeVars_pred : (pred P args : Formula Sig Point Val).freeVars =
    Finset.univ.biUnion fun j : Fin (Sig.arity P) ↦ (args j).freeVars := by rfl

@[simp, grind =] lemma freeVars_neg : φ.neg.freeVars = φ.freeVars := by rfl

@[simp, grind =] lemma freeVars_modT : φ.modT.freeVars = φ.freeVars := by rfl

@[simp, grind =] lemma freeVars_someone : φ.someone.freeVars = φ.freeVars := by rfl

@[simp, grind =] lemma freeVars_quorum : φ.quorum.freeVars = φ.freeVars := by rfl

@[simp, grind =] lemma freeVars_exists :
    (Formula.exists a φ).freeVars = φ.freeVars.erase a := by rfl

@[simp, grind =] lemma freeVars_disj :
    (φ.disj ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

@[simp, grind =] lemma freeVars_yesterday : φ.yesterday.freeVars = φ.freeVars := by rfl

@[simp, grind =] lemma freeVars_tomorrow : φ.tomorrow.freeVars = φ.freeVars := by rfl

@[simp, grind =] lemma freeVars_fvar : (fvar : Formula Sig Point Val).freeVars = ∅ := by rfl

@[simp, grind =] lemma freeVars_mu : φ.mu.freeVars = φ.freeVars := by rfl

@[simp, grind =] lemma freeVars_ctxVal : (ctxVal κ).freeVars = ∅ := by rfl

@[simp, grind =] lemma allVars_tvB : (tvB : Formula Sig Point Val).allVars = ∅ := by rfl

@[simp, grind =] lemma allVars_eq :
    (eq t₁ t₂ : Formula Sig Point Val).allVars = t₁.freeVars ∪ t₂.freeVars := by rfl

@[simp, grind =] lemma allVars_pred : (pred P args : Formula Sig Point Val).allVars =
    Finset.univ.biUnion fun j : Fin (Sig.arity P) ↦ (args j).freeVars := by rfl

@[simp, grind =] lemma allVars_neg : φ.neg.allVars = φ.allVars := by rfl

@[simp, grind =] lemma allVars_modT : φ.modT.allVars = φ.allVars := by rfl

@[simp, grind =] lemma allVars_someone : φ.someone.allVars = φ.allVars := by rfl

@[simp, grind =] lemma allVars_quorum : φ.quorum.allVars = φ.allVars := by rfl

@[simp, grind =] lemma allVars_exists :
    (Formula.exists a φ).allVars = insert a φ.allVars := by rfl

@[simp, grind =] lemma allVars_disj :
    (φ.disj ψ).allVars = φ.allVars ∪ ψ.allVars := by rfl

@[simp, grind =] lemma allVars_yesterday : φ.yesterday.allVars = φ.allVars := by rfl

@[simp, grind =] lemma allVars_tomorrow : φ.tomorrow.allVars = φ.allVars := by rfl

@[simp, grind =] lemma allVars_fvar : (fvar : Formula Sig Point Val).allVars = ∅ := by rfl

@[simp, grind =] lemma allVars_mu : φ.mu.allVars = φ.allVars := by rfl

@[simp, grind =] lemma allVars_ctxVal : (ctxVal κ).allVars = ∅ := by rfl

theorem freeVars_subset_allVars : φ.freeVars ⊆ φ.allVars := by
  induction φ with
  | «exists» _ _ ih => exact (Finset.erase_subset _ _).trans (ih.trans (Finset.subset_insert _ _))
  | disj _ _ ih₁ ih₂ => exact Finset.union_subset_union ih₁ ih₂
  | _ => simp [*]

@[simp, grind =] lemma hasFreeFVar_tvB :
    (tvB : Formula Sig Point Val).hasFreeFVar = false := by rfl

@[simp, grind =] lemma hasFreeFVar_eq :
    (eq t₁ t₂ : Formula Sig Point Val).hasFreeFVar = false := by rfl

@[simp, grind =] lemma hasFreeFVar_pred :
    (pred P args : Formula Sig Point Val).hasFreeFVar = false := by rfl

@[simp, grind =] lemma hasFreeFVar_neg : φ.neg.hasFreeFVar = φ.hasFreeFVar := by rfl

@[simp, grind =] lemma hasFreeFVar_modT : φ.modT.hasFreeFVar = φ.hasFreeFVar := by rfl

@[simp, grind =] lemma hasFreeFVar_someone : φ.someone.hasFreeFVar = φ.hasFreeFVar := by rfl

@[simp, grind =] lemma hasFreeFVar_quorum : φ.quorum.hasFreeFVar = φ.hasFreeFVar := by rfl

@[simp, grind =] lemma hasFreeFVar_exists :
    (Formula.exists a φ).hasFreeFVar = φ.hasFreeFVar := by rfl

@[simp, grind =] lemma hasFreeFVar_disj :
    (φ.disj ψ).hasFreeFVar = (φ.hasFreeFVar || ψ.hasFreeFVar) := by rfl

@[simp, grind =] lemma hasFreeFVar_yesterday : φ.yesterday.hasFreeFVar = φ.hasFreeFVar := by rfl

@[simp, grind =] lemma hasFreeFVar_tomorrow : φ.tomorrow.hasFreeFVar = φ.hasFreeFVar := by rfl

@[simp, grind =] lemma hasFreeFVar_fvar :
    (fvar : Formula Sig Point Val).hasFreeFVar = true := by rfl

@[simp, grind =] lemma hasFreeFVar_mu : φ.mu.hasFreeFVar = false := by rfl

@[simp, grind =] lemma hasFreeFVar_ctxVal : (ctxVal κ).hasFreeFVar = false := by rfl

lemma isClosed_def : φ.IsClosed = (φ.freeVars = ∅ ∧ φ.hasFreeFVar = false) := by rfl

@[grind =] theorem isClosed_iff :
    φ.IsClosed ↔ φ.freeVars = ∅ ∧ φ.hasFreeFVar = false := by rfl

@[simp] lemma isClosed_tvB : (tvB : Formula Sig Point Val).IsClosed := by simp [isClosed_iff]

@[simp] theorem isClosed_eq :
    (eq t₁ t₂ : Formula Sig Point Val).IsClosed ↔ t₁.freeVars = ∅ ∧ t₂.freeVars = ∅ := by
  simp [isClosed_iff, Finset.union_eq_empty]

@[simp] theorem isClosed_pred :
    (pred P args : Formula Sig Point Val).IsClosed ↔ ∀ j, (args j).freeVars = ∅ := by
  simp only [isClosed_iff, freeVars_pred, hasFreeFVar_pred, and_true,
    Finset.eq_empty_iff_forall_notMem, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
  exact ⟨fun h j x hx ↦ h x j hx, fun h x j hx ↦ h j x hx⟩

@[simp] lemma isClosed_neg : φ.neg.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]

@[simp] lemma isClosed_modT : φ.modT.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]

@[simp] lemma isClosed_someone : φ.someone.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]

@[simp] lemma isClosed_quorum : φ.quorum.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]

@[simp] lemma isClosed_exists :
    (Formula.exists a φ).IsClosed ↔ φ.freeVars ⊆ {a} ∧ φ.hasFreeFVar = false := by
  simp [isClosed_iff, erase_eq_empty_iff_subset_singleton]

@[simp] lemma isClosed_disj : (φ.disj ψ).IsClosed ↔ φ.IsClosed ∧ ψ.IsClosed := by
  simp [isClosed_iff]; tauto

@[simp] lemma isClosed_yesterday : φ.yesterday.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]

@[simp] lemma isClosed_tomorrow : φ.tomorrow.IsClosed ↔ φ.IsClosed := by simp [isClosed_iff]

@[simp] lemma not_isClosed_fvar : ¬ (fvar : Formula Sig Point Val).IsClosed := by
  simp [isClosed_iff]

@[simp] lemma isClosed_mu : φ.mu.IsClosed ↔ φ.freeVars = ∅ := by simp [isClosed_iff]

@[simp] lemma isClosed_ctxVal : (ctxVal κ).IsClosed := by simp [isClosed_iff]

end BasicAccessors

/-- Rename free occurrences of `a` to `b` in a formula without renaming binders. -/
def renameFree (a b : VarSymb) : Formula Sig Point Val → Formula Sig Point Val
  | .tvB => .tvB
  | .eq t₁ t₂ => .eq (t₁.renameFree a b) (t₂.renameFree a b)
  | .pred P args => .pred P (fun j ↦ (args j).renameFree a b)
  | .neg ψ => .neg (renameFree a b ψ)
  | .modT ψ => .modT (renameFree a b ψ)
  | .someone ψ => .someone (renameFree a b ψ)
  | .quorum ψ => .quorum (renameFree a b ψ)
  | .exists y ψ => if y = a then .exists y ψ else .exists y (renameFree a b ψ)
  | .disj ψ₁ ψ₂ => .disj (renameFree a b ψ₁) (renameFree a b ψ₂)
  | .yesterday ψ => .yesterday (renameFree a b ψ)
  | .tomorrow ψ => .tomorrow (renameFree a b ψ)
  | .fvar => .fvar
  | .mu ψ => .mu (renameFree a b ψ)
  | .ctxVal κ => .ctxVal κ

section RenameFreeAPI

variable (φ ψ : Formula Sig Point Val) (a b y : VarSymb) (t₁ t₂ : Term Val) (P : Sig.PredSymb)
  (args : Fin (Sig.arity P) → Term Val) (κ : CtxValuation Sig Point Val)

@[simp, grind =] lemma renameFree_tvB :
    (tvB : Formula Sig Point Val).renameFree a b = .tvB := by rfl

@[simp, grind =] lemma renameFree_eq : (eq t₁ t₂ : Formula Sig Point Val).renameFree a b =
    .eq (t₁.renameFree a b) (t₂.renameFree a b) := by rfl

@[simp, grind =] lemma renameFree_pred : (pred P args : Formula Sig Point Val).renameFree a b =
    .pred P (fun j ↦ (args j).renameFree a b) := by rfl

@[simp, grind =] lemma renameFree_neg :
    φ.neg.renameFree a b = (φ.renameFree a b).neg := by rfl

@[simp, grind =] lemma renameFree_modT :
    φ.modT.renameFree a b = (φ.renameFree a b).modT := by rfl

@[simp, grind =] lemma renameFree_someone :
    φ.someone.renameFree a b = (φ.renameFree a b).someone := by rfl

@[simp, grind =] lemma renameFree_quorum :
    φ.quorum.renameFree a b = (φ.renameFree a b).quorum := by rfl

@[simp, grind =] lemma renameFree_exists : (Formula.exists y φ).renameFree a b =
    if y = a then .exists y φ else .exists y (φ.renameFree a b) := by rfl

@[simp, grind =] lemma renameFree_disj :
    (φ.disj ψ).renameFree a b = (φ.renameFree a b).disj (ψ.renameFree a b) := by rfl

@[simp, grind =] lemma renameFree_yesterday :
    φ.yesterday.renameFree a b = (φ.renameFree a b).yesterday := by rfl

@[simp, grind =] lemma renameFree_tomorrow :
    φ.tomorrow.renameFree a b = (φ.renameFree a b).tomorrow := by rfl

@[simp, grind =] lemma renameFree_fvar :
    (fvar : Formula Sig Point Val).renameFree a b = .fvar := by rfl

@[simp, grind =] lemma renameFree_mu :
    φ.mu.renameFree a b = (φ.renameFree a b).mu := by rfl

@[simp, grind =] lemma renameFree_ctxVal : (ctxVal κ).renameFree a b = .ctxVal κ := by rfl

@[simp, grind =] theorem depth_renameFree : (φ.renameFree a b).depth = φ.depth := by
  induction φ with
  | «exists» _ _ ih => simp only [renameFree_exists]; split_ifs <;> simp [ih]
  | _ => simp [*]

private lemma term_freeVars_renameFree_subset (t : Term Val) (a b : VarSymb) :
    (t.renameFree a b).freeVars ⊆ insert b (t.freeVars.erase a) := by
  cases t with
  | var _ => simp only [Term.renameFree_var, Term.freeVars_var]; split_ifs with h <;> simp [h]
  | val _ => simp

private lemma mem_insert_erase_mono {x a b : VarSymb} {s t : Finset VarSymb} (hst : s ⊆ t)
    (hx : x ∈ insert b (s.erase a)) : x ∈ insert b (t.erase a) :=
  (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ Finset.mem_insert_self _ _)
    fun h ↦ Finset.mem_insert_of_mem (Finset.erase_subset_erase a hst h)

private lemma union_insert_erase {a b : VarSymb} {s₁ s₂ t₁ t₂ : Finset VarSymb}
    (h₁ : s₁ ⊆ insert b (t₁.erase a)) (h₂ : s₂ ⊆ insert b (t₂.erase a)) :
    s₁ ∪ s₂ ⊆ insert b ((t₁ ∪ t₂).erase a) :=
  Finset.union_subset (h₁.trans fun _ ↦ mem_insert_erase_mono Finset.subset_union_left)
    (h₂.trans fun _ ↦ mem_insert_erase_mono Finset.subset_union_right)

private lemma biUnion_renameFree_subset {ι : Type*} (s : Finset ι) (f : ι → Term Val)
    (a b : VarSymb) : (s.biUnion fun j ↦ ((f j).renameFree a b).freeVars) ⊆
      insert b ((s.biUnion fun j ↦ (f j).freeVars).erase a) := by
  intro x hx; obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
  exact mem_insert_erase_mono (Finset.subset_biUnion_of_mem _ hj)
    (term_freeVars_renameFree_subset (f j) a b hxj)

@[simp, grind =] theorem hasFreeFVar_renameFree :
    (φ.renameFree a b).hasFreeFVar = φ.hasFreeFVar := by
  induction φ with
  | «exists» _ _ ih => simp only [renameFree_exists]; split_ifs <;> simp [ih]
  | _ => simp [*]

theorem freeVars_renameFree_subset :
    (φ.renameFree a b).freeVars ⊆ insert b (φ.freeVars.erase a) := by
  induction φ with
  | eq t₁ t₂ =>
    exact union_insert_erase (term_freeVars_renameFree_subset t₁ a b)
      (term_freeVars_renameFree_subset t₂ a b)
  | pred _ args => exact biUnion_renameFree_subset Finset.univ args a b
  | «exists» y ψ ih =>
    simp only [renameFree_exists]; split_ifs with hy
    · subst hy; simp only [freeVars_exists, Finset.erase_idem]; exact Finset.subset_insert _ _
    · intro x hx; simp only [freeVars_exists, Finset.mem_erase] at hx
      rcases Finset.mem_insert.mp (ih hx.2) with rfl | h <;> simp_all [Finset.mem_erase]
  | disj _ _ ih₁ ih₂ => exact union_insert_erase ih₁ ih₂
  | _ => simp [*]

theorem allVars_renameFree_subset : (φ.renameFree a b).allVars ⊆ insert b φ.allVars := by
  induction φ with
  | eq t₁ t₂ =>
    exact (freeVars_renameFree_subset (eq t₁ t₂ : Formula Sig Point Val) a b).trans
      (Finset.insert_subset_insert b (Finset.erase_subset a _))
  | pred P args =>
    exact (freeVars_renameFree_subset (pred P args : Formula Sig Point Val) a b).trans
      (Finset.insert_subset_insert b (Finset.erase_subset a _))
  | «exists» _ _ ih =>
    simp only [renameFree_exists]; split_ifs
    · exact Finset.subset_insert _ _
    · exact Finset.insert_subset (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (ih.trans (Finset.insert_subset_insert b (Finset.subset_insert _ _)))
  | disj _ _ ih₁ ih₂ =>
    exact Finset.union_subset
      (ih₁.trans (Finset.insert_subset_insert b Finset.subset_union_left))
      (ih₂.trans (Finset.insert_subset_insert b Finset.subset_union_right))
  | _ => simp [*]

end RenameFreeAPI

theorem renameFree_eq_self_of_notMem {φ : Formula Sig Point Val} {a b : VarSymb}
    (ha : a ∉ φ.freeVars) : φ.renameFree a b = φ := by
  induction φ with
  | eq _ _ =>
    simp only [freeVars_eq, Finset.mem_union, not_or] at ha
    simp [Term.renameFree_eq_self_of_notMem ha.1, Term.renameFree_eq_self_of_notMem ha.2]
  | pred P _ =>
    simp only [freeVars_pred, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at ha
    exact congrArg (pred P) (funext fun j ↦ Term.renameFree_eq_self_of_notMem (ha j))
  | «exists» _ _ ih =>
    simp only [renameFree_exists]
    split_ifs with h <;> [rfl; simp [ih (by simp_all [Ne.symm h])]]
  | disj _ _ ih₁ ih₂ =>
    simp only [freeVars_disj, Finset.mem_union, not_or] at ha; simp [ih₁ ha.1, ih₂ ha.2]
  | _ => simp_all

/-- Capture-avoiding substitution of term `t` for free occurrences of `a` in a formula. -/
def substVarTerm (a : VarSymb) (t : Term Val) (φ : Formula Sig Point Val) :
    Formula Sig Point Val :=
  match φ with
  | .tvB => .tvB
  | .eq t₁ t₂ => .eq (t₁.substVar a t) (t₂.substVar a t)
  | .pred P args => .pred P (fun j ↦ (args j).substVar a t)
  | .neg ψ => .neg (substVarTerm a t ψ)
  | .modT ψ => .modT (substVarTerm a t ψ)
  | .someone ψ => .someone (substVarTerm a t ψ)
  | .quorum ψ => .quorum (substVarTerm a t ψ)
  | .exists y ψ =>
    if y = a then .exists y ψ
    else if y ∈ t.freeVars then
      let y' := freshVar (insert a (insert y (t.freeVars ∪ ψ.allVars)))
      .exists y' (substVarTerm a t (ψ.renameFree y y'))
    else .exists y (substVarTerm a t ψ)
  | .disj ψ₁ ψ₂ => .disj (substVarTerm a t ψ₁) (substVarTerm a t ψ₂)
  | .yesterday ψ => .yesterday (substVarTerm a t ψ)
  | .tomorrow ψ => .tomorrow (substVarTerm a t ψ)
  | .fvar => .fvar
  | .mu ψ => .mu (substVarTerm a t ψ)
  | .ctxVal κ => .ctxVal κ
termination_by φ.depth
decreasing_by all_goals (simp only [depth, depth_renameFree]; omega)

section SubstVarTermAPI

variable (a : VarSymb) (t t₁ t₂ : Term Val) (P : Sig.PredSymb)
  (args : Fin (Sig.arity P) → Term Val) (φ ψ : Formula Sig Point Val)
  (κ : CtxValuation Sig Point Val)

lemma substVarTerm_tvB : (tvB : Formula Sig Point Val).substVarTerm a t = .tvB := by
  rw [substVarTerm]

lemma substVarTerm_eq : (eq t₁ t₂ : Formula Sig Point Val).substVarTerm a t =
    .eq (t₁.substVar a t) (t₂.substVar a t) := by rw [substVarTerm]

lemma substVarTerm_pred : (pred P args : Formula Sig Point Val).substVarTerm a t =
    .pred P (fun j ↦ (args j).substVar a t) := by rw [substVarTerm]

lemma substVarTerm_neg :
    φ.neg.substVarTerm a t = (φ.substVarTerm a t).neg := by rw [substVarTerm]

lemma substVarTerm_modT :
    φ.modT.substVarTerm a t = (φ.substVarTerm a t).modT := by rw [substVarTerm]

lemma substVarTerm_someone :
    φ.someone.substVarTerm a t = (φ.substVarTerm a t).someone := by rw [substVarTerm]

lemma substVarTerm_quorum :
    φ.quorum.substVarTerm a t = (φ.substVarTerm a t).quorum := by rw [substVarTerm]

lemma substVarTerm_exists (y : VarSymb) (ψ : Formula Sig Point Val) :
    (Formula.exists y ψ).substVarTerm a t =
      if y = a then .exists y ψ
      else if y ∈ t.freeVars then
        let y' := freshVar (insert a (insert y (t.freeVars ∪ ψ.allVars)))
        .exists y' ((ψ.renameFree y y').substVarTerm a t)
      else .exists y (ψ.substVarTerm a t) := by
  rw [substVarTerm]

lemma substVarTerm_exists_self :
    (Formula.exists a φ).substVarTerm a t = .exists a φ := by rw [substVarTerm]; simp

lemma substVarTerm_exists_of_notMem {a y : VarSymb} {t : Term Val} (φ : Formula Sig Point Val)
    (hya : y ≠ a) (hy : y ∉ t.freeVars) :
    (Formula.exists y φ).substVarTerm a t = .exists y (φ.substVarTerm a t) := by
  rw [substVarTerm]; simp [hya, hy]

lemma substVarTerm_exists_of_mem {a y : VarSymb} {t : Term Val} (φ : Formula Sig Point Val)
    (hya : y ≠ a) (hy : y ∈ t.freeVars) :
    (Formula.exists y φ).substVarTerm a t =
      let y' := freshVar (insert a (insert y (t.freeVars ∪ φ.allVars)))
      .exists y' ((φ.renameFree y y').substVarTerm a t) := by
  rw [substVarTerm]; simp [hya, hy]

lemma substVarTerm_disj : (φ.disj ψ).substVarTerm a t =
    (φ.substVarTerm a t).disj (ψ.substVarTerm a t) := by rw [substVarTerm]

lemma substVarTerm_yesterday :
    φ.yesterday.substVarTerm a t = (φ.substVarTerm a t).yesterday := by rw [substVarTerm]

lemma substVarTerm_tomorrow :
    φ.tomorrow.substVarTerm a t = (φ.substVarTerm a t).tomorrow := by rw [substVarTerm]

lemma substVarTerm_fvar :
    (fvar : Formula Sig Point Val).substVarTerm a t = .fvar := by rw [substVarTerm]

lemma substVarTerm_mu :
    φ.mu.substVarTerm a t = (φ.substVarTerm a t).mu := by rw [substVarTerm]

lemma substVarTerm_ctxVal : (ctxVal κ).substVarTerm a t = .ctxVal κ := by rw [substVarTerm]

end SubstVarTermAPI

@[simp, grind =] theorem depth_substVarTerm (a : VarSymb) (t : Term Val)
    (φ : Formula Sig Point Val) : (φ.substVarTerm a t).depth = φ.depth := by
  match φ with
  | .tvB | .fvar | .ctxVal _ => rw [substVarTerm]
  | .eq _ _ | .pred _ _ => rw [substVarTerm]; simp
  | .neg ψ | .modT ψ | .someone ψ | .quorum ψ | .yesterday ψ | .tomorrow ψ | .mu ψ =>
    rw [substVarTerm]; simp [depth_substVarTerm a t ψ]
  | .exists y ψ => rw [substVarTerm]; split_ifs <;>
    [rfl; simp [depth_substVarTerm a t (ψ.renameFree y _)]; simp [depth_substVarTerm a t ψ]]
  | .disj ψ₁ ψ₂ => rw [substVarTerm]; simp [depth_substVarTerm a t ψ₁, depth_substVarTerm a t ψ₂]
termination_by φ.depth
decreasing_by all_goals (simp only [depth, depth_renameFree]; omega)

private lemma mem_union_erase_mono {x a : VarSymb} {s t u : Finset VarSymb} (hst : s ⊆ t)
    (hx : x ∈ s.erase a ∪ u) : x ∈ t.erase a ∪ u :=
  (Finset.mem_union.mp hx).elim
    (fun h ↦ Finset.mem_union_left _ (Finset.erase_subset_erase a hst h))
    (Finset.mem_union_right _)

private lemma union_erase_union {a : VarSymb} {s₁ s₂ t₁ t₂ u : Finset VarSymb}
    (h₁ : s₁ ⊆ t₁.erase a ∪ u) (h₂ : s₂ ⊆ t₂.erase a ∪ u) :
    s₁ ∪ s₂ ⊆ (t₁ ∪ t₂).erase a ∪ u :=
  Finset.union_subset (fun _ h ↦ mem_union_erase_mono Finset.subset_union_left (h₁ h))
    (fun _ h ↦ mem_union_erase_mono Finset.subset_union_right (h₂ h))

theorem freeVars_substVarTerm_subset (a : VarSymb) (t : Term Val) (φ : Formula Sig Point Val) :
    (φ.substVarTerm a t).freeVars ⊆ φ.freeVars.erase a ∪ t.freeVars := by
  match φ with
  | .tvB | .fvar | .ctxVal _ => rw [substVarTerm]; simp
  | .eq t₁ t₂ =>
    rw [substVarTerm_eq, freeVars_eq, freeVars_eq]
    exact union_erase_union (Term.freeVars_substVar_subset a t t₁)
      (Term.freeVars_substVar_subset a t t₂)
  | .pred P args =>
    rw [substVarTerm_pred, freeVars_pred, freeVars_pred]
    exact Finset.biUnion_subset.mpr fun j _ _ hx ↦ mem_union_erase_mono
      (Finset.subset_biUnion_of_mem _ (Finset.mem_univ j))
      (Term.freeVars_substVar_subset a t (args j) hx)
  | .neg ψ | .modT ψ | .someone ψ | .quorum ψ | .yesterday ψ | .tomorrow ψ | .mu ψ =>
    rw [substVarTerm]; exact freeVars_substVarTerm_subset a t ψ
  | .exists y ψ =>
    rw [substVarTerm]; split_ifs with hya hy
    · subst hya; simp
    · intro x hx; obtain ⟨hxy', hx'⟩ := Finset.mem_erase.mp hx
      rcases Finset.mem_union.mp (freeVars_substVarTerm_subset a t _ hx') with h | h
      · obtain ⟨hxa, hxr⟩ := Finset.mem_erase.mp h
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨hxa, (Finset.mem_insert.mp (freeVars_renameFree_subset ψ y _ hxr)).resolve_left hxy'⟩)
      · exact Finset.mem_union_right _ h
    · intro x hx; obtain ⟨hxy, hx'⟩ := Finset.mem_erase.mp hx
      rcases Finset.mem_union.mp (freeVars_substVarTerm_subset a t ψ hx') with h | h <;>
        simp_all [Finset.mem_erase]
  | .disj ψ₁ ψ₂ =>
    rw [substVarTerm_disj, freeVars_disj, freeVars_disj]
    exact union_erase_union (freeVars_substVarTerm_subset a t ψ₁)
      (freeVars_substVarTerm_subset a t ψ₂)
termination_by φ.depth
decreasing_by all_goals (simp only [depth, depth_renameFree]; omega)

@[simp, grind =] theorem hasFreeFVar_substVarTerm (a : VarSymb) (t : Term Val)
    (φ : Formula Sig Point Val) : (φ.substVarTerm a t).hasFreeFVar = φ.hasFreeFVar := by
  match φ with
  | .tvB | .fvar | .ctxVal _ => rw [substVarTerm]
  | .eq _ _ | .pred _ _ | .mu _ => rw [substVarTerm]; simp
  | .neg ψ | .modT ψ | .someone ψ | .quorum ψ | .yesterday ψ | .tomorrow ψ =>
    rw [substVarTerm]; simp [hasFreeFVar_substVarTerm a t ψ]
  | .exists y ψ => rw [substVarTerm]; split_ifs <;>
    [rfl; simp [hasFreeFVar_substVarTerm a t (ψ.renameFree y _)];
      simp [hasFreeFVar_substVarTerm a t ψ]]
  | .disj ψ₁ ψ₂ =>
    rw [substVarTerm]; simp [hasFreeFVar_substVarTerm a t ψ₁, hasFreeFVar_substVarTerm a t ψ₂]
termination_by φ.depth
decreasing_by all_goals (simp only [depth, depth_renameFree]; omega)

@[simp] theorem substVarTerm_self_var (a : VarSymb) (φ : Formula Sig Point Val) :
    φ.substVarTerm a (.var a) = φ := by
  match φ with
  | .tvB | .fvar | .ctxVal _ => rw [substVarTerm]
  | .eq t₁ t₂ => rw [substVarTerm_eq, Term.substVar_self_var, Term.substVar_self_var]
  | .pred P args =>
    rw [substVarTerm_pred]; exact congrArg (pred P) (funext fun j ↦ Term.substVar_self_var a _)
  | .neg ψ | .modT ψ | .someone ψ | .quorum ψ | .yesterday ψ | .tomorrow ψ | .mu ψ =>
    rw [substVarTerm]; simp [substVarTerm_self_var a ψ]
  | .exists y ψ =>
    by_cases h : y = a
    · subst h; exact substVarTerm_exists_self _ (.var _) ψ
    · rw [substVarTerm_exists_of_notMem ψ h (by simp [h]), substVarTerm_self_var a ψ]
  | .disj ψ₁ ψ₂ =>
    rw [substVarTerm_disj, substVarTerm_self_var a ψ₁, substVarTerm_self_var a ψ₂]
termination_by φ.depth
decreasing_by all_goals (simp only [depth]; omega)

/-- Capture-free substitution of a literal value `v` for free occurrences of `a`. -/
abbrev substVarVal (a : VarSymb) (v : Val) (φ : Formula Sig Point Val) : Formula Sig Point Val :=
  φ.substVarTerm a (.val v)

section SubstVarValAPI

variable (a : VarSymb) (v : Val) (t₁ t₂ : Term Val) (P : Sig.PredSymb)
  (args : Fin (Sig.arity P) → Term Val) (φ ψ : Formula Sig Point Val)
  (κ : CtxValuation Sig Point Val)

@[simp] lemma substVarVal_tvB :
    (tvB : Formula Sig Point Val).substVarVal a v = .tvB := substVarTerm_tvB a _

@[simp] lemma substVarVal_eq : (eq t₁ t₂ : Formula Sig Point Val).substVarVal a v =
    .eq (t₁.substVar a (.val v)) (t₂.substVar a (.val v)) := substVarTerm_eq a (.val v) t₁ t₂

@[simp] lemma substVarVal_pred : (pred P args : Formula Sig Point Val).substVarVal a v =
    .pred P (fun j ↦ (args j).substVar a (.val v)) := substVarTerm_pred a (.val v) P args

@[simp] lemma substVarVal_neg :
    φ.neg.substVarVal a v = (φ.substVarVal a v).neg := substVarTerm_neg a (.val v) φ

@[simp] lemma substVarVal_modT :
    φ.modT.substVarVal a v = (φ.substVarVal a v).modT := substVarTerm_modT a (.val v) φ

@[simp] lemma substVarVal_someone :
    φ.someone.substVarVal a v = (φ.substVarVal a v).someone := substVarTerm_someone a (.val v) φ

@[simp] lemma substVarVal_quorum :
    φ.quorum.substVarVal a v = (φ.substVarVal a v).quorum := substVarTerm_quorum a (.val v) φ

@[simp] lemma substVarVal_exists (y : VarSymb) : (Formula.exists y φ).substVarVal a v =
    if y = a then .exists y φ else .exists y (φ.substVarVal a v) := by
  split_ifs with h
  · subst h; exact substVarTerm_exists_self _ (.val v) φ
  · exact substVarTerm_exists_of_notMem φ h (by simp)

lemma substVarVal_exists_self : (Formula.exists a φ).substVarVal a v = .exists a φ := by simp

lemma substVarVal_exists_ne {y : VarSymb} (hya : y ≠ a) :
    (Formula.exists y φ).substVarVal a v = .exists y (φ.substVarVal a v) := by simp [hya]

@[simp] lemma substVarVal_disj : (φ.disj ψ).substVarVal a v =
    (φ.substVarVal a v).disj (ψ.substVarVal a v) := substVarTerm_disj a (.val v) φ ψ

@[simp] lemma substVarVal_yesterday : φ.yesterday.substVarVal a v =
    (φ.substVarVal a v).yesterday := substVarTerm_yesterday a (.val v) φ

@[simp] lemma substVarVal_tomorrow : φ.tomorrow.substVarVal a v =
    (φ.substVarVal a v).tomorrow := substVarTerm_tomorrow a (.val v) φ

@[simp] lemma substVarVal_fvar :
    (fvar : Formula Sig Point Val).substVarVal a v = .fvar := substVarTerm_fvar a (.val v)

@[simp] lemma substVarVal_mu :
    φ.mu.substVarVal a v = (φ.substVarVal a v).mu := substVarTerm_mu a (.val v) φ

@[simp] lemma substVarVal_ctxVal :
    (ctxVal κ).substVarVal a v = .ctxVal κ := substVarTerm_ctxVal a (.val v) κ

end SubstVarValAPI

@[simp, grind =] theorem freeVars_substVarVal (a : VarSymb) (v : Val)
    (φ : Formula Sig Point Val) : (φ.substVarVal a v).freeVars = φ.freeVars.erase a := by
  induction φ with
  | eq _ _ | disj _ _ _ _ => ext x; simp [*, Finset.mem_erase]; tauto
  | pred _ _ => ext x; simp [Finset.mem_erase]
  | «exists» _ _ ih =>
    simp only [substVarVal_exists]; split_ifs with h
    · subst h; simp
    · ext z; simp [ih, Finset.mem_erase]; tauto
  | _ => simp [*]

theorem hasFreeFVar_substVarVal (a : VarSymb) (v : Val) (φ : Formula Sig Point Val) :
    (φ.substVarVal a v).hasFreeFVar = φ.hasFreeFVar := hasFreeFVar_substVarTerm a (.val v) φ

theorem isClosed_substVarVal_of_freeVars_subset {a : VarSymb} {v : Val}
    {φ : Formula Sig Point Val} (hfree : φ.freeVars ⊆ {a}) (hfvar : φ.hasFreeFVar = false) :
    (φ.substVarVal a v).IsClosed := by
  refine ⟨Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_, by simpa using hfvar⟩
  rw [freeVars_substVarVal, Finset.mem_erase] at hx
  exact hx.1 (Finset.mem_singleton.mp (hfree hx.2))

theorem substVarVal_eq_self_of_notMem {a : VarSymb} {φ : Formula Sig Point Val}
    (ha : a ∉ φ.freeVars) (v : Val) : φ.substVarVal a v = φ := by
  induction φ with
  | eq _ _ =>
    simp only [freeVars_eq, Finset.mem_union, not_or] at ha
    simp [Term.substVar_eq_self_of_notMem ha.1, Term.substVar_eq_self_of_notMem ha.2]
  | pred P _ =>
    simp only [freeVars_pred, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at ha
    rw [substVarVal_pred]; congr 1; funext j; exact Term.substVar_eq_self_of_notMem (ha j)
  | «exists» _ _ ih =>
    simp only [substVarVal_exists]
    split_ifs with h <;> [rfl; simp [ih (by simp_all [Ne.symm h])]]
  | disj _ _ ih₁ ih₂ =>
    simp only [freeVars_disj, Finset.mem_union, not_or] at ha; simp [ih₁ ha.1, ih₂ ha.2]
  | _ => simp_all

theorem substVarTerm_var_eq_renameFree_of_notMem_allVars {a a' : VarSymb}
    {φ : Formula Sig Point Val} (ha' : a' ∉ φ.allVars) :
    φ.substVarTerm a (.var a') = φ.renameFree a a' := by
  match φ with
  | .tvB | .eq _ _ | .pred _ _ | .fvar | .ctxVal _ => rw [substVarTerm]; rfl
  | .neg ψ | .modT ψ | .someone ψ | .quorum ψ | .yesterday ψ | .tomorrow ψ | .mu ψ =>
    have hψ : a' ∉ ψ.allVars := by simpa using ha'
    rw [substVarTerm, substVarTerm_var_eq_renameFree_of_notMem_allVars hψ]; rfl
  | .exists _ ψ =>
    simp only [allVars_exists, Finset.mem_insert, not_or] at ha'; rw [renameFree_exists]
    split_ifs with h
    · subst h; exact substVarTerm_exists_self _ (.var a') ψ
    · rw [substVarTerm_exists_of_notMem ψ h (by simp [Ne.symm ha'.1]),
        substVarTerm_var_eq_renameFree_of_notMem_allVars ha'.2]
  | .disj ψ₁ ψ₂ =>
    simp only [allVars_disj, Finset.mem_union, not_or] at ha'
    rw [substVarTerm_disj, renameFree_disj,
      substVarTerm_var_eq_renameFree_of_notMem_allVars ha'.1,
      substVarTerm_var_eq_renameFree_of_notMem_allVars ha'.2]

theorem substVarTerm_substVarVal_fresh {a a' : VarSymb} {φ : Formula Sig Point Val}
    (ha' : a' ∉ φ.allVars) (v : Val) :
    (φ.substVarTerm a (.var a')).substVarVal a' v = φ.substVarVal a v := by
  rw [substVarTerm_var_eq_renameFree_of_notMem_allVars ha']; induction φ with
  | eq _ _ =>
    simp [Term.renameFree_substVar_fresh (fun h ↦ ha' (Finset.mem_union_left _ h)),
      Term.renameFree_substVar_fresh (fun h ↦ ha' (Finset.mem_union_right _ h))]
  | pred _ _ =>
    simp only [renameFree_pred, substVarVal_pred]; congr 1; funext j
    exact Term.renameFree_substVar_fresh fun h ↦
      ha' (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩)
  | «exists» _ ψ ih =>
    simp only [allVars_exists, Finset.mem_insert, not_or] at ha'
    rw [renameFree_exists]
    split_ifs with h
    · subst h; rw [substVarVal_exists_self, substVarVal_exists_ne a' v ψ (Ne.symm ha'.1),
        substVarVal_eq_self_of_notMem fun hm ↦ ha'.2 (freeVars_subset_allVars ψ hm)]
    · rw [substVarVal_exists_ne a' v _ (Ne.symm ha'.1), substVarVal_exists_ne a v ψ h, ih ha'.2]
  | disj _ _ ih₁ ih₂ =>
    simp only [allVars_disj, Finset.mem_union, not_or] at ha'; simp [ih₁ ha'.1, ih₂ ha'.2]
  | _ => simp_all

theorem freeVars_substVarTerm_var_subset (a a' : VarSymb) (φ : Formula Sig Point Val) :
    (φ.substVarTerm a (.var a')).freeVars ⊆ insert a' (φ.freeVars.erase a) :=
  (freeVars_substVarTerm_subset a (.var a') φ).trans (by simp [Finset.union_singleton])

theorem notMem_freeVars_substVarTerm_var {a a' : VarSymb} {φ : Formula Sig Point Val}
    (hne : a ≠ a') (ha' : a' ∉ φ.allVars) : a ∉ (φ.substVarTerm a (.var a')).freeVars := by
  rw [substVarTerm_var_eq_renameFree_of_notMem_allVars ha']; intro ha
  rcases Finset.mem_insert.mp (freeVars_renameFree_subset φ a a' ha) with rfl | h
  exacts [hne rfl, (Finset.mem_erase.mp h).1 rfl]

theorem substVarTerm_substVarVal_of_disjoint {a b : VarSymb} {t : Term Val}
    {φ : Formula Sig Point Val} (hb : b ∉ φ.allVars)
    (hdisj : Disjoint φ.allVars t.freeVars) (v : Val) :
    (φ.substVarTerm a t).substVarVal b v = φ.substVarTerm a (t.substVar b (.val v)) := by
  match φ with
  | .tvB | .fvar | .ctxVal _ => rw [substVarTerm, substVarTerm]; simp
  | .eq t₁ t₂ =>
    simp only [allVars_eq, Finset.mem_union, not_or] at hb
    rw [substVarTerm_eq, substVarTerm_eq, substVarVal_eq,
      Term.substVar_substVar_val_of_notMem hb.1 v, Term.substVar_substVar_val_of_notMem hb.2 v]
  | .pred P args =>
    simp only [allVars_pred, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hb
    rw [substVarTerm_pred, substVarTerm_pred, substVarVal_pred]
    exact congrArg (pred P) (funext fun j ↦ Term.substVar_substVar_val_of_notMem (hb j) v)
  | .neg ψ | .modT ψ | .someone ψ | .quorum ψ | .yesterday ψ | .tomorrow ψ | .mu ψ =>
    rw [substVarTerm, substVarTerm, substVarVal, substVarTerm]; congr 1
    exact substVarTerm_substVarVal_of_disjoint (a := a) (by simpa using hb) (by simpa using hdisj) v
  | .exists y ψ =>
    simp only [allVars_exists, Finset.mem_insert, not_or] at hb
    have hdisj' := Finset.disjoint_insert_left.mp hdisj
    have hy_t' : y ∉ (t.substVar b (.val v)).freeVars := fun hy ↦
      hdisj'.1 (Finset.erase_subset b t.freeVars (Term.freeVars_substVar_val b v t ▸ hy))
    by_cases hya : y = a
    · subst hya
      rw [substVarTerm_exists_self, substVarTerm_exists_self,
        substVarVal_exists_ne b v ψ (Ne.symm hb.1),
        substVarVal_eq_self_of_notMem fun h ↦ hb.2 (freeVars_subset_allVars ψ h)]
    · rw [substVarTerm_exists_of_notMem ψ hya hdisj'.1,
        substVarTerm_exists_of_notMem ψ hya hy_t', substVarVal_exists_ne b v _ (Ne.symm hb.1),
        substVarTerm_substVarVal_of_disjoint hb.2 hdisj'.2 v]
  | .disj ψ₁ ψ₂ =>
    simp only [allVars_disj, Finset.mem_union, not_or] at hb
    rw [substVarTerm_disj, substVarTerm_disj, substVarVal_disj,
      substVarTerm_substVarVal_of_disjoint hb.1 (hdisj.mono_left Finset.subset_union_left) v,
      substVarTerm_substVarVal_of_disjoint hb.2 (hdisj.mono_left Finset.subset_union_right) v]
termination_by φ.depth
decreasing_by all_goals (simp only [depth]; omega)

/-- Substitute `.ctxVal κ` for free occurrences of `.fvar`, stopping at inner `.mu` binders. -/
def substFVar (κ : CtxValuation Sig Point Val) :
    Formula Sig Point Val → Formula Sig Point Val
  | .tvB => .tvB
  | .eq t₁ t₂ => .eq t₁ t₂
  | .pred P args => .pred P args
  | .neg φ => .neg (substFVar κ φ)
  | .modT φ => .modT (substFVar κ φ)
  | .someone φ => .someone (substFVar κ φ)
  | .quorum φ => .quorum (substFVar κ φ)
  | .exists a φ => .exists a (substFVar κ φ)
  | .disj φ ψ => .disj (substFVar κ φ) (substFVar κ ψ)
  | .yesterday φ => .yesterday (substFVar κ φ)
  | .tomorrow φ => .tomorrow (substFVar κ φ)
  | .fvar => .ctxVal κ
  | .mu φ => .mu φ
  | .ctxVal κ' => .ctxVal κ'

section SubstFVarAPI

variable (κ : CtxValuation Sig Point Val) (φ ψ : Formula Sig Point Val) (a : VarSymb)
  (t₁ t₂ : Term Val) (P : Sig.PredSymb) (args : Fin (Sig.arity P) → Term Val)

@[simp, grind =] lemma substFVar_tvB : (tvB : Formula Sig Point Val).substFVar κ = .tvB := by rfl

@[simp, grind =] lemma substFVar_eq :
    (eq t₁ t₂ : Formula Sig Point Val).substFVar κ = .eq t₁ t₂ := by rfl

@[simp, grind =] lemma substFVar_pred :
    (pred P args : Formula Sig Point Val).substFVar κ = .pred P args := by rfl

@[simp, grind =] lemma substFVar_neg :
    φ.neg.substFVar κ = (φ.substFVar κ).neg := by rfl

@[simp, grind =] lemma substFVar_modT :
    φ.modT.substFVar κ = (φ.substFVar κ).modT := by rfl

@[simp, grind =] lemma substFVar_someone :
    φ.someone.substFVar κ = (φ.substFVar κ).someone := by rfl

@[simp, grind =] lemma substFVar_quorum :
    φ.quorum.substFVar κ = (φ.substFVar κ).quorum := by rfl

@[simp, grind =] lemma substFVar_exists :
    (Formula.exists a φ).substFVar κ = .exists a (φ.substFVar κ) := by rfl

@[simp, grind =] lemma substFVar_disj :
    (φ.disj ψ).substFVar κ = (φ.substFVar κ).disj (ψ.substFVar κ) := by rfl

@[simp, grind =] lemma substFVar_yesterday :
    φ.yesterday.substFVar κ = (φ.substFVar κ).yesterday := by rfl

@[simp, grind =] lemma substFVar_tomorrow :
    φ.tomorrow.substFVar κ = (φ.substFVar κ).tomorrow := by rfl

@[simp, grind =] lemma substFVar_fvar :
    (fvar : Formula Sig Point Val).substFVar κ = .ctxVal κ := by rfl

@[simp, grind =] lemma substFVar_mu : φ.mu.substFVar κ = .mu φ := by rfl

@[simp, grind =] lemma substFVar_ctxVal (κ' : CtxValuation Sig Point Val) :
    (ctxVal κ').substFVar κ = .ctxVal κ' := by rfl

@[simp, grind =] theorem depth_substFVar : (φ.substFVar κ).depth = φ.depth := by
  induction φ <;> simp [*]

@[simp, grind =] theorem freeVars_substFVar : (φ.substFVar κ).freeVars = φ.freeVars := by
  induction φ <;> simp [*]

@[simp, grind =] theorem allVars_substFVar : (φ.substFVar κ).allVars = φ.allVars := by
  induction φ <;> simp [*]

@[simp, grind =] theorem hasFreeFVar_substFVar_eq_false :
    (φ.substFVar κ).hasFreeFVar = false := by induction φ <;> simp [*]

theorem renameFree_substFVar (b : VarSymb) :
    (φ.substFVar κ).renameFree a b = (φ.renameFree a b).substFVar κ := by
  induction φ with
  | «exists» _ _ ih => simp only [substFVar_exists, renameFree_exists]; split_ifs <;> simp [ih]
  | _ => simp [*]

end SubstFVarAPI

theorem substVarTerm_substFVar (κ : CtxValuation Sig Point Val) (a : VarSymb)
    (t : Term Val) (φ : Formula Sig Point Val) :
    (φ.substFVar κ).substVarTerm a t = (φ.substVarTerm a t).substFVar κ := by
  match φ with
  | .tvB | .eq _ _ | .pred _ _ | .ctxVal _ | .fvar | .mu _ =>
    rw [substFVar]; simp [substVarTerm_tvB, substVarTerm_eq, substVarTerm_pred,
      substVarTerm_ctxVal, substVarTerm_fvar, substVarTerm_mu]
  | .neg ψ | .modT ψ | .someone ψ | .quorum ψ | .yesterday ψ | .tomorrow ψ =>
    rw [substFVar]; simp [substVarTerm_neg, substVarTerm_modT, substVarTerm_someone,
      substVarTerm_quorum, substVarTerm_yesterday, substVarTerm_tomorrow,
      substVarTerm_substFVar κ a t ψ]
  | .exists y ψ =>
    rw [substFVar_exists, substVarTerm, substVarTerm]; split_ifs
    · rw [substFVar_exists]
    · simp only [allVars_substFVar, substFVar_exists, renameFree_substFVar]
      exact congrArg (Formula.exists _) (substVarTerm_substFVar κ a t _)
    · rw [substFVar_exists, substVarTerm_substFVar κ a t ψ]
  | .disj ψ₁ ψ₂ => simp only [substFVar_disj, substVarTerm_disj,
      substVarTerm_substFVar κ a t ψ₁, substVarTerm_substFVar κ a t ψ₂]
termination_by φ.depth
decreasing_by all_goals (simp only [depth, depth_renameFree]; omega)

theorem substVarVal_substFVar (κ : CtxValuation Sig Point Val) (a : VarSymb) (v : Val)
    (φ : Formula Sig Point Val) :
    (φ.substFVar κ).substVarVal a v = (φ.substVarVal a v).substFVar κ :=
  substVarTerm_substFVar κ a (.val v) φ

end Formula

end CoalitionLogic
