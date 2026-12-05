/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.ModelTheory.Syntax
import TauCeti.ModelTheory.Term.Substitution

/-!
# Quantified Modal Syntax, De Bruijn Substitution, and Universal Closure

Locally nameless syntax of first-order quantified modal logic over an arbitrary first-order
language `L : FirstOrder.Language.{u, v}` and free-variable type `α : Type u'` under standard
Lean axioms (`PaperLib.QuantifiedModal.BoundedFormula`, `Formula`, `Sentence`), derived
connectives (`top`, `neg`, `or`, `and`, `biimp`, `ex`, `dia`, `bigAnd`, `bigOr`), free-variable
supports (`freeVarSet`, `freeVarFinset`), structural operations (`mapTermRel`, `castLE`, `liftAt`,
`relabel`, `permBound`, `subst`, `substFree`), de Bruijn bound substitution (`substBound`,
`substIdx`, `substLast`), opening (`openVar`), abstraction (`abstractIdx`, `abstractVar`), and
universal closures (`alls`, `univCloseList`).

## Main definitions

- `PaperLib.QuantifiedModal.BoundedFormula`, `Formula`, `Sentence`, `top`, `neg`, `or`, `and`,
  `biimp`, `ex`, `dia`, `bigAnd`, `bigOr`
- `PaperLib.QuantifiedModal.BoundedFormula.freeVarSet`, `freeVarFinset`, `mapTermRel`, `castLE`,
  `liftAt`, `relabel`, `permBound`, `subst`, `substFree`, `substBound`, `substIdx`, `substLast`,
  `openVar`, `abstractVar`, `alls`, `univCloseList`

## Main results

- `PaperLib.QuantifiedModal.BoundedFormula.bot_ne_top`, `neg_inj`, `box_inj`, `dia_inj`,
  `all_inj`, `ex_inj`, `or_inj`, `and_inj`, `biimp_inj`, `freeVarSet_finite`,
  `mem_freeVarFinset_iff`
- `PaperLib.QuantifiedModal.BoundedFormula.castLE_rfl`, `castLE_castLE`, `relabel_id`,
  `relabel_relabel`, `permBound_one`, `permBound_mul`, `subst_var`, `subst_subst`, `substBound_id`,
  `substBound_substBound`, `substLast_eq_substBound`, `substIdx_liftAt_one`,
  `substIdx_liftAt_one_succ`, `substLast_liftAt_one_top`, `openVar_abstractVar`,
  `abstractVar_openVar`, `substLast_abstractVar_eq_substFree`, `relabel_abstractVar_of_injOn`

## References

- G. E. Hughes and M. J. Cresswell, *A New Introduction to Modal Logic*, Routledge, 1996,
  doi:10.4324/9780203028100.
- M. Fitting and R. L. Mendelsohn, *First-Order Modal Logic*, Kluwer Academic Publishers, 1998.
- D. M. Gabbay, V. Shehtman, and D. Skvortsov, *Quantification in Nonclassical Logic*, Vol. 1,
  Studies in Logic and the Foundations of Mathematics, Vol. 153, Elsevier, 2009.

## Tags

quantified modal logic, locally nameless syntax, de Bruijn indices, substitution, universal closure
-/

public section

universe u u' v v' w u₂ v₂

namespace PaperLib

namespace QuantifiedModal

open FirstOrder
open FirstOrder.Language

/-! ### 1. Quantified Modal Bounded Formulas and Derived Connectives -/

/-- Locally nameless quantified modal bounded formulas over a first-order language `L` with free
variables indexed by `α` and `n` in-scope bound variables indexed by `Fin n`. -/
inductive BoundedFormula (L : Language.{u, v}) (α : Type u') : ℕ → Type max u v u' where
  /-- Syntactic falsum `⊥`. -/ | falsum {n : ℕ} : BoundedFormula L α n
  /-- Atomic relational formula `R(ts 0, ..., ts (l - 1))`. -/
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) : BoundedFormula L α n
  /-- Classical implication `φ → ψ`. -/ | imp {n : ℕ} (φ ψ : BoundedFormula L α n) :
      BoundedFormula L α n
  /-- Universal quantification `∀ φ`, binding index `Fin.last n`. -/
  | all {n : ℕ} (φ : BoundedFormula L α (n + 1)) : BoundedFormula L α n
  /-- Modal necessity `□ φ`. -/ | box {n : ℕ} (φ : BoundedFormula L α n) : BoundedFormula L α n

/-- Quantified modal formulas over `L` with free variables in `α` and no open bound variables. -/
abbrev Formula (L : Language.{u, v}) (α : Type u') := BoundedFormula L α 0

/-- Quantified modal sentences over `L` with no free or bound variables. -/
abbrev Sentence (L : Language.{u, v}) := Formula L Empty

/-- Bound-variable term `v_i := Term.var (.inr i)` at bound depth `n`. -/
@[expose] def bvar {L : Language.{u, v}} {α : Type u'} {n : ℕ} (i : Fin n) :
    L.Term (α ⊕ Fin n) := Term.var (.inr i)

/-- Free-variable term `Term.var (.inl x)` at bound depth `n`. -/
@[expose] def fvar {L : Language.{u, v}} {α : Type u'} {n : ℕ} (x : α) :
    L.Term (α ⊕ Fin n) := Term.var (.inl x)

namespace BoundedFormula

section Connectives

variable {L : Language.{u, v}} {α : Type u'} {n : ℕ}

instance instInhabited : Inhabited (BoundedFormula L α n) := ⟨falsum⟩
instance instBot : Bot (BoundedFormula L α n) := ⟨falsum⟩
@[grind =] lemma bot_def : (⊥ : BoundedFormula L α n) = falsum := rfl

/-- Derived verum `⊤ := ⊥ → ⊥`. -/
@[expose] def top : BoundedFormula L α n := falsum.imp falsum
@[grind =] lemma top_def : (top : BoundedFormula L α n) = falsum.imp falsum := rfl
/-- Derived classical negation `¬φ := φ → ⊥`. -/
@[expose] def neg (φ : BoundedFormula L α n) : BoundedFormula L α n := φ.imp falsum
@[grind =] lemma neg_def (φ : BoundedFormula L α n) : φ.neg = φ.imp falsum := rfl
/-- Derived classical disjunction `φ ∨ ψ := ¬φ → ψ`. -/
@[expose] def or (φ ψ : BoundedFormula L α n) : BoundedFormula L α n := φ.neg.imp ψ
@[grind =] lemma or_def (φ ψ : BoundedFormula L α n) : φ.or ψ = φ.neg.imp ψ := rfl
/-- Derived classical conjunction `φ ∧ ψ := ¬(φ → ¬ψ)`. -/
@[expose] def and (φ ψ : BoundedFormula L α n) : BoundedFormula L α n := (φ.imp ψ.neg).neg
@[grind =] lemma and_def (φ ψ : BoundedFormula L α n) : φ.and ψ = (φ.imp ψ.neg).neg := rfl
/-- Derived material biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def biimp (φ ψ : BoundedFormula L α n) : BoundedFormula L α n :=
  (φ.imp ψ).and (ψ.imp φ)
@[grind =] lemma biimp_def (φ ψ : BoundedFormula L α n) :
    φ.biimp ψ = (φ.imp ψ).and (ψ.imp φ) := rfl
/-- Derived existential quantifier `∃ φ := ¬∀¬φ`. -/
@[expose] def ex (φ : BoundedFormula L α (n + 1)) : BoundedFormula L α n := φ.neg.all.neg
@[grind =] lemma ex_def (φ : BoundedFormula L α (n + 1)) : φ.ex = φ.neg.all.neg := rfl
/-- Derived possibility modality `◇ φ := ¬□¬φ`. -/
@[expose] def dia (φ : BoundedFormula L α n) : BoundedFormula L α n := φ.neg.box.neg
@[grind =] lemma dia_def (φ : BoundedFormula L α n) : φ.dia = φ.neg.box.neg := rfl

/-- Right-associated finite conjunction `φ₁ ∧ (φ₂ ∧ ... ∧ ⊤)` of a list of formulas. -/
@[expose] def bigAnd : List (BoundedFormula L α n) → BoundedFormula L α n
  | [] => top | φ :: fs => φ.and (bigAnd fs)
@[simp, grind =] lemma bigAnd_nil : bigAnd ([] : List (BoundedFormula L α n)) = top := rfl
@[simp, grind =] lemma bigAnd_cons (φ : BoundedFormula L α n)
    (fs : List (BoundedFormula L α n)) : bigAnd (φ :: fs) = φ.and (bigAnd fs) := rfl

/-- Right-associated finite disjunction `φ₁ ∨ (φ₂ ∨ ... ∨ ⊥)` of a list of formulas. -/
@[expose] def bigOr : List (BoundedFormula L α n) → BoundedFormula L α n
  | [] => falsum | φ :: fs => φ.or (bigOr fs)
@[simp, grind =] lemma bigOr_nil : bigOr ([] : List (BoundedFormula L α n)) = falsum := rfl
@[simp, grind =] lemma bigOr_cons (φ : BoundedFormula L α n)
    (fs : List (BoundedFormula L α n)) : bigOr (φ :: fs) = φ.or (bigOr fs) := rfl

theorem falsum_ne_top : (falsum : BoundedFormula L α n) ≠ top := nofun
theorem bot_ne_top : (⊥ : BoundedFormula L α n) ≠ top := nofun
instance instNontrivial : Nontrivial (BoundedFormula L α n) := ⟨⟨⊥, top, bot_ne_top⟩⟩

@[simp, grind =] theorem neg_inj {φ ψ : BoundedFormula L α n} : φ.neg = ψ.neg ↔ φ = ψ :=
  ⟨fun h ↦ (imp.inj h).1, congrArg neg⟩
@[grind =] theorem box_inj {φ ψ : BoundedFormula L α n} : φ.box = ψ.box ↔ φ = ψ :=
  ⟨fun h ↦ box.inj h, congrArg box⟩
@[simp, grind =] theorem dia_inj {φ ψ : BoundedFormula L α n} : φ.dia = ψ.dia ↔ φ = ψ := by
  simp [dia_def]
@[grind =] theorem all_inj {φ ψ : BoundedFormula L α (n + 1)} : φ.all = ψ.all ↔ φ = ψ :=
  ⟨fun h ↦ all.inj h, congrArg all⟩
@[simp, grind =] theorem ex_inj {φ ψ : BoundedFormula L α (n + 1)} : φ.ex = ψ.ex ↔ φ = ψ := by
  simp [ex_def]
@[simp, grind =] theorem or_inj {φ₁ φ₂ ψ₁ ψ₂ : BoundedFormula L α n} :
    φ₁.or φ₂ = ψ₁.or ψ₂ ↔ φ₁ = ψ₁ ∧ φ₂ = ψ₂ := by simp [or_def, imp.injEq, neg_inj]
@[simp, grind =] theorem and_inj {φ₁ φ₂ ψ₁ ψ₂ : BoundedFormula L α n} :
    φ₁.and φ₂ = ψ₁.and ψ₂ ↔ φ₁ = ψ₁ ∧ φ₂ = ψ₂ := by simp [and_def, neg_inj, imp.injEq]
@[simp, grind =] theorem biimp_inj {φ₁ φ₂ ψ₁ ψ₂ : BoundedFormula L α n} :
    φ₁.biimp φ₂ = ψ₁.biimp ψ₂ ↔ φ₁ = ψ₁ ∧ φ₂ = ψ₂ := by simp [biimp_def, imp.injEq]; tauto

end Connectives

/-! ### 2. Free-Variable Supports (`freeVarSet` and `freeVarFinset`) -/

section Supports

variable {L : Language.{u, v}} {α : Type u'}

/-- Set of variables occurring in a first-order term `t : L.Term γ`. -/
@[expose] def termVarSet {γ : Type*} : L.Term γ → Set γ
  | .var x => {x}
  | .func _ ts => ⋃ i, termVarSet (ts i)

@[simp, grind =] lemma termVarSet_var {γ : Type*} (x : γ) :
    termVarSet (Term.var x : L.Term γ) = {x} := rfl
@[simp, grind =] lemma termVarSet_func {γ : Type*} {l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term γ) : termVarSet (Term.func f ts) = ⋃ i, termVarSet (ts i) := rfl

private lemma finite_iUnion_fin {β : Type*} {l : ℕ} {s : Fin l → Set β}
    (h : ∀ i, (s i).Finite) : (⋃ i, s i).Finite := by
  classical
  exact ((Finset.univ.biUnion fun i ↦ (h i).toFinset).finite_toSet).subset
    fun _ hx ↦ by simpa using hx

theorem termVarSet_finite {γ : Type*} (t : L.Term γ) : (termVarSet t).Finite := by
  induction t with
  | var x => exact Set.finite_singleton x | func _ _ ih => exact finite_iUnion_fin ih

/-- Free variables occurring in a term `t : L.Term (α ⊕ γ)`. -/
@[expose] def termVarSetLeft {γ : Type*} (t : L.Term (α ⊕ γ)) : Set α :=
  {a : α | Sum.inl a ∈ termVarSet t}

@[simp, grind =] lemma mem_termVarSetLeft_iff {γ : Type*} {t : L.Term (α ⊕ γ)} {a : α} :
    a ∈ termVarSetLeft t ↔ Sum.inl a ∈ termVarSet t := Iff.rfl
@[simp, grind =] lemma termVarSetLeft_var_inl {γ : Type*} (a : α) :
    termVarSetLeft (Term.var (.inl a) : L.Term (α ⊕ γ)) = {a} := by ext b; simp [eq_comm]
@[simp, grind =] lemma termVarSetLeft_var_inr {γ : Type*} (i : γ) :
    termVarSetLeft (Term.var (.inr i) : L.Term (α ⊕ γ)) = ∅ := by ext b; simp
@[simp, grind =] lemma termVarSetLeft_func {γ : Type*} {l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term (α ⊕ γ)) :
    termVarSetLeft (Term.func f ts) = ⋃ i, termVarSetLeft (ts i) := by ext b; simp

theorem termVarSetLeft_finite {γ : Type*} (t : L.Term (α ⊕ γ)) : (termVarSetLeft t).Finite :=
  (termVarSet_finite t).preimage Sum.inl_injective.injOn

lemma mem_termVarSet_iff_mem_varFinset {γ : Type*} [DecidableEq γ] (t : L.Term γ) (x : γ) :
    x ∈ termVarSet t ↔ x ∈ t.varFinset := by
  induction t with | var _ => simp | func _ _ ih => simp [ih]

lemma mem_termVarSetLeft_iff_mem_varFinsetLeft {γ : Type*} [DecidableEq α]
    (t : L.Term (α ⊕ γ)) (a : α) : a ∈ termVarSetLeft t ↔ a ∈ t.varFinsetLeft := by
  induction t with | var x => cases x <;> simp | func _ _ ih => simp [ih]

/-- Set of free variables occurring in `φ : BoundedFormula L α n` (for arbitrary `α`). -/
@[expose] def freeVarSet : ∀ {n : ℕ}, BoundedFormula L α n → Set α
  | _, falsum => ∅
  | _, rel _R ts => ⋃ i, termVarSetLeft (ts i)
  | _, imp φ ψ => φ.freeVarSet ∪ ψ.freeVarSet
  | _, all φ | _, box φ => φ.freeVarSet

section
variable {n : ℕ}
@[simp, grind =] theorem freeVarSet_falsum : (falsum : BoundedFormula L α n).freeVarSet = ∅ := rfl
@[simp, grind =] theorem freeVarSet_bot : (⊥ : BoundedFormula L α n).freeVarSet = ∅ := rfl
@[simp, grind =] theorem freeVarSet_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) : (rel R ts).freeVarSet = ⋃ i, termVarSetLeft (ts i) := rfl
@[simp, grind =] theorem freeVarSet_imp (φ ψ : BoundedFormula L α n) :
    (φ.imp ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := rfl
@[simp, grind =] theorem freeVarSet_all (φ : BoundedFormula L α (n + 1)) :
    φ.all.freeVarSet = φ.freeVarSet := rfl
@[simp, grind =] theorem freeVarSet_box (φ : BoundedFormula L α n) :
    φ.box.freeVarSet = φ.freeVarSet := rfl
theorem freeVarSet_top : (top : BoundedFormula L α n).freeVarSet = ∅ := by simp [top_def]
theorem freeVarSet_neg (φ : BoundedFormula L α n) : φ.neg.freeVarSet = φ.freeVarSet := by
  simp [neg_def]
theorem freeVarSet_or (φ ψ : BoundedFormula L α n) :
    (φ.or ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := by simp [or_def, freeVarSet_neg]
theorem freeVarSet_and (φ ψ : BoundedFormula L α n) :
    (φ.and ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := by simp [and_def, freeVarSet_neg]
theorem freeVarSet_biimp (φ ψ : BoundedFormula L α n) :
    (φ.biimp ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := by
  ext a; simp [biimp_def, freeVarSet_and]
theorem freeVarSet_ex (φ : BoundedFormula L α (n + 1)) : φ.ex.freeVarSet = φ.freeVarSet := by
  simp [ex_def, freeVarSet_neg]
theorem freeVarSet_dia (φ : BoundedFormula L α n) : φ.dia.freeVarSet = φ.freeVarSet := by
  simp [dia_def, freeVarSet_neg]
theorem freeVarSet_bigAnd (fs : List (BoundedFormula L α n)) :
    (bigAnd fs).freeVarSet = ⋃ φ ∈ fs, φ.freeVarSet := by
  induction fs with | nil => simp [freeVarSet_top] | cons _ _ ih => simp [freeVarSet_and, ih]
theorem freeVarSet_bigOr (fs : List (BoundedFormula L α n)) :
    (bigOr fs).freeVarSet = ⋃ φ ∈ fs, φ.freeVarSet := by
  induction fs with | nil => simp | cons _ _ ih => simp [freeVarSet_or, ih]
end
attribute [simp, grind =] freeVarSet_top freeVarSet_neg freeVarSet_or freeVarSet_and
  freeVarSet_biimp freeVarSet_ex freeVarSet_dia freeVarSet_bigAnd freeVarSet_bigOr

theorem freeVarSet_finite {n : ℕ} (φ : BoundedFormula L α n) : φ.freeVarSet.Finite := by
  induction φ with
  | falsum => simp
  | rel _ ts => exact finite_iUnion_fin fun i ↦ termVarSetLeft_finite (ts i)
  | imp _ _ ih₁ ih₂ => exact ih₁.union ih₂ | all _ ih => exact ih | box _ ih => exact ih

/-- Finite set of free variables occurring in `φ : BoundedFormula L α n` when `[DecidableEq α]`. -/
@[expose] def freeVarFinset [DecidableEq α] : ∀ {n : ℕ}, BoundedFormula L α n → Finset α
  | _, falsum => ∅
  | _, rel _R ts => Finset.univ.biUnion fun i ↦ (ts i).varFinsetLeft
  | _, imp φ ψ => φ.freeVarFinset ∪ ψ.freeVarFinset
  | _, all φ | _, box φ => φ.freeVarFinset

section
variable [DecidableEq α] {n : ℕ}
@[simp, grind =] theorem freeVarFinset_falsum :
    (falsum : BoundedFormula L α n).freeVarFinset = ∅ := rfl
@[simp, grind =] theorem freeVarFinset_bot :
    (⊥ : BoundedFormula L α n).freeVarFinset = ∅ := rfl
@[simp, grind =] theorem freeVarFinset_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).freeVarFinset = Finset.univ.biUnion fun i ↦ (ts i).varFinsetLeft := rfl
@[simp, grind =] theorem freeVarFinset_imp (φ ψ : BoundedFormula L α n) :
    (φ.imp ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl
@[simp, grind =] theorem freeVarFinset_all (φ : BoundedFormula L α (n + 1)) :
    φ.all.freeVarFinset = φ.freeVarFinset := rfl
@[simp, grind =] theorem freeVarFinset_box (φ : BoundedFormula L α n) :
    φ.box.freeVarFinset = φ.freeVarFinset := rfl
theorem freeVarFinset_top : (top : BoundedFormula L α n).freeVarFinset = ∅ := by simp [top_def]
theorem freeVarFinset_neg (φ : BoundedFormula L α n) :
    φ.neg.freeVarFinset = φ.freeVarFinset := by simp [neg_def]
theorem freeVarFinset_or (φ ψ : BoundedFormula L α n) :
    (φ.or ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  simp [or_def, freeVarFinset_neg]
theorem freeVarFinset_and (φ ψ : BoundedFormula L α n) :
    (φ.and ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  simp [and_def, freeVarFinset_neg]
theorem freeVarFinset_biimp (φ ψ : BoundedFormula L α n) :
    (φ.biimp ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  simp [biimp_def, freeVarFinset_and, Finset.union_comm ψ.freeVarFinset]
theorem freeVarFinset_ex (φ : BoundedFormula L α (n + 1)) :
    φ.ex.freeVarFinset = φ.freeVarFinset := by simp [ex_def, freeVarFinset_neg]
theorem freeVarFinset_dia (φ : BoundedFormula L α n) :
    φ.dia.freeVarFinset = φ.freeVarFinset := by simp [dia_def, freeVarFinset_neg]

@[simp, grind =] theorem mem_freeVarFinset_iff (φ : BoundedFormula L α n) (x : α) :
    x ∈ φ.freeVarFinset ↔ x ∈ φ.freeVarSet := by
  induction φ with
  | falsum => simp
  | rel _ ts =>
    simp only [freeVarFinset_rel, Finset.mem_biUnion, Finset.mem_univ, true_and, freeVarSet_rel,
      Set.mem_iUnion, ← mem_termVarSetLeft_iff_mem_varFinsetLeft, mem_termVarSetLeft_iff]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂] | all _ ih => simp [ih] | box _ ih => simp [ih]

@[grind =] theorem mem_freeVarFinset_bigAnd {fs : List (BoundedFormula L α n)} {x : α} :
    x ∈ (bigAnd fs).freeVarFinset ↔ ∃ φ ∈ fs, x ∈ φ.freeVarFinset := by
  simp [mem_freeVarFinset_iff]
@[grind =] theorem mem_freeVarFinset_bigOr {fs : List (BoundedFormula L α n)} {x : α} :
    x ∈ (bigOr fs).freeVarFinset ↔ ∃ φ ∈ fs, x ∈ φ.freeVarFinset := by
  simp [mem_freeVarFinset_iff]
end
attribute [simp, grind =] freeVarFinset_top freeVarFinset_neg freeVarFinset_or
  freeVarFinset_and freeVarFinset_biimp freeVarFinset_ex freeVarFinset_dia

end Supports

/-! ### 3. Structural Operations: `mapTermRel`, `castLE`, `liftAt`, `relabel`, `permBound` -/

section MapTermRel

variable {L : Language.{u, v}} {L' : Language.{u₂, v₂}} {α : Type u'} {β : Type v'}

/-- Maps quantified modal bounded formulas along operations on terms, relation symbols, and
quantifier-body arity adjustments. -/
@[expose] def mapTermRel {g : ℕ → ℕ}
    (ft : ∀ n, L.Term (α ⊕ Fin n) → L'.Term (β ⊕ Fin (g n)))
    (fr : ∀ n, L.Relations n → L'.Relations n)
    (h : ∀ n, BoundedFormula L' β (g (n + 1)) → BoundedFormula L' β (g n + 1)) :
    ∀ {n : ℕ}, BoundedFormula L α n → BoundedFormula L' β (g n)
  | _, falsum => falsum
  | _, rel R ts => rel (fr _ R) fun i ↦ ft _ (ts i)
  | _, imp φ₁ φ₂ => (φ₁.mapTermRel ft fr h).imp (φ₂.mapTermRel ft fr h)
  | n, all φ => (h n (φ.mapTermRel ft fr h)).all
  | _, box φ => (φ.mapTermRel ft fr h).box

end MapTermRel

section CastLELiftAt

variable {L : Language.{u, v}} {α : Type u'} {k m n : ℕ}

/-- Weakens bound-variable scope of `BoundedFormula L α m` to `BoundedFormula L α n` for
`m ≤ n`. -/
@[expose] def castLE : ∀ {m n : ℕ} (_h : m ≤ n), BoundedFormula L α m → BoundedFormula L α n
  | _, _, _, falsum => falsum
  | _, _, h, rel R ts => rel R (Term.relabel (Sum.map id (Fin.castLE h)) ∘ ts)
  | _, _, h, imp φ₁ φ₂ => (φ₁.castLE h).imp (φ₂.castLE h)
  | _, _, h, all φ => (φ.castLE (Nat.add_le_add_right h 1)).all
  | _, _, h, box φ => (φ.castLE h).box

section
variable (h : m ≤ n) (φ ψ : BoundedFormula L α m)
theorem castLE_falsum : (falsum : BoundedFormula L α m).castLE h = falsum := rfl
theorem castLE_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin m)) :
    (rel R ts).castLE h = rel R (Term.relabel (Sum.map id (Fin.castLE h)) ∘ ts) := rfl
theorem castLE_imp : (φ.imp ψ).castLE h = (φ.castLE h).imp (ψ.castLE h) := rfl
theorem castLE_all (θ : BoundedFormula L α (m + 1)) :
    θ.all.castLE h = (θ.castLE (Nat.add_le_add_right h 1)).all := rfl
theorem castLE_box : φ.box.castLE h = (φ.castLE h).box := rfl
theorem castLE_top : (top : BoundedFormula L α m).castLE h = top := rfl
theorem castLE_neg : φ.neg.castLE h = (φ.castLE h).neg := rfl
theorem castLE_or : (φ.or ψ).castLE h = (φ.castLE h).or (ψ.castLE h) := rfl
theorem castLE_and : (φ.and ψ).castLE h = (φ.castLE h).and (ψ.castLE h) := rfl
theorem castLE_biimp : (φ.biimp ψ).castLE h = (φ.castLE h).biimp (ψ.castLE h) := rfl
theorem castLE_dia : φ.dia.castLE h = (φ.castLE h).dia := rfl
theorem castLE_bigAnd (fs : List (BoundedFormula L α m)) :
    (bigAnd fs).castLE h = bigAnd (fs.map (castLE h)) := by
  induction fs with | nil => rfl | cons _ _ ih => simp [castLE_and, ih]
theorem castLE_bigOr (fs : List (BoundedFormula L α m)) :
    (bigOr fs).castLE h = bigOr (fs.map (castLE h)) := by
  induction fs with | nil => rfl | cons _ _ ih => simp [castLE_or, ih]
end
attribute [simp, grind =] castLE_falsum castLE_rel castLE_imp castLE_all castLE_box castLE_top
  castLE_neg castLE_or castLE_and castLE_biimp castLE_dia castLE_bigAnd castLE_bigOr

@[simp, grind =] theorem castLE_rfl (h : n ≤ n) (φ : BoundedFormula L α n) : φ.castLE h = φ := by
  induction φ with
  | falsum => rfl | rel => simp
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂] | all _ ih | box _ ih => simp [ih]

@[simp, grind =] theorem castLE_castLE :
    ∀ {k m n : ℕ} (km : k ≤ m) (mn : m ≤ n) (φ : BoundedFormula L α k),
      (φ.castLE km).castLE mn = φ.castLE (km.trans mn)
  | _, _, _, _, _, falsum => rfl
  | _, _, _, _, _, rel _ _ => by
    simp only [castLE_rel, Function.comp_def, Term.relabel_relabel]
    congr 1; funext i; congr 1; ext z; cases z <;> rfl
  | _, _, _, km, mn, imp φ₁ φ₂ => by simp [castLE_castLE km mn φ₁, castLE_castLE km mn φ₂]
  | _, _, _, km, mn, all φ => by
    simp [castLE_castLE (Nat.add_le_add_right km 1) (Nat.add_le_add_right mn 1) φ]
  | _, _, _, km, mn, box φ => by simp [castLE_castLE km mn φ]

private lemma termVarSetLeft_relabel_sumMap_id {β γ : Type*} (g : β → γ)
    (t : L.Term (α ⊕ β)) : termVarSetLeft (t.relabel (Sum.map id g)) = termVarSetLeft t := by
  induction t with | var x => cases x <;> simp | func _ _ ih => simp [ih]

@[simp, grind =] theorem freeVarSet_castLE :
    ∀ {m n : ℕ} (h : m ≤ n) (φ : BoundedFormula L α m), (φ.castLE h).freeVarSet = φ.freeVarSet
  | _, _, _, falsum => rfl | _, _, _, rel _ _ => by simp [termVarSetLeft_relabel_sumMap_id]
  | _, _, h, imp φ₁ φ₂ => by simp [freeVarSet_castLE h φ₁, freeVarSet_castLE h φ₂]
  | _, _, h, all φ => by simp [freeVarSet_castLE (Nat.add_le_add_right h 1) φ]
  | _, _, h, box φ => by simp [freeVarSet_castLE h φ]

@[simp, grind =] theorem freeVarFinset_castLE [DecidableEq α] (h : m ≤ n)
    (φ : BoundedFormula L α m) : (φ.castLE h).freeVarFinset = φ.freeVarFinset := by ext a; simp

/-- Raises all bound-variable indices greater than or equal to `m` by `n'`. -/
@[expose] def liftAt :
    ∀ {n : ℕ} (n' _m : ℕ), BoundedFormula L α n → BoundedFormula L α (n + n') :=
  fun {_} n' m φ ↦
    φ.mapTermRel (fun _ t ↦ t.liftAt n' m) (fun _ ↦ id) fun _ ↦
      castLE (by rw [add_assoc, add_comm 1, add_assoc])

section
variable (n' m : ℕ) (φ ψ : BoundedFormula L α n)
theorem liftAt_falsum : (falsum : BoundedFormula L α n).liftAt n' m = falsum := rfl
theorem liftAt_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).liftAt n' m = rel R (fun i ↦ (ts i).liftAt n' m) := rfl
theorem liftAt_imp : (φ.imp ψ).liftAt n' m = (φ.liftAt n' m).imp (ψ.liftAt n' m) := rfl
theorem liftAt_all (θ : BoundedFormula L α (n + 1)) :
    θ.all.liftAt n' m =
      ((θ.liftAt n' m).castLE (by rw [add_assoc, add_comm 1, add_assoc])).all := rfl
theorem liftAt_box : φ.box.liftAt n' m = (φ.liftAt n' m).box := rfl
theorem liftAt_top : (top : BoundedFormula L α n).liftAt n' m = top := rfl
theorem liftAt_neg : φ.neg.liftAt n' m = (φ.liftAt n' m).neg := rfl
theorem liftAt_or : (φ.or ψ).liftAt n' m = (φ.liftAt n' m).or (ψ.liftAt n' m) := rfl
theorem liftAt_and : (φ.and ψ).liftAt n' m = (φ.liftAt n' m).and (ψ.liftAt n' m) := rfl
theorem liftAt_biimp : (φ.biimp ψ).liftAt n' m = (φ.liftAt n' m).biimp (ψ.liftAt n' m) := rfl
theorem liftAt_dia : φ.dia.liftAt n' m = (φ.liftAt n' m).dia := rfl
theorem liftAt_bigAnd (fs : List (BoundedFormula L α n)) :
    (bigAnd fs).liftAt n' m = bigAnd (fs.map (liftAt n' m)) := by
  induction fs with | nil => rfl | cons _ _ ih => simp [liftAt_and, ih]
theorem liftAt_bigOr (fs : List (BoundedFormula L α n)) :
    (bigOr fs).liftAt n' m = bigOr (fs.map (liftAt n' m)) := by
  induction fs with | nil => rfl | cons _ _ ih => simp [liftAt_or, ih]
end
attribute [simp, grind =] liftAt_falsum liftAt_rel liftAt_imp liftAt_all liftAt_box liftAt_top
  liftAt_neg liftAt_or liftAt_and liftAt_biimp liftAt_dia liftAt_bigAnd liftAt_bigOr

theorem liftAt_one_all (m : ℕ) (φ : BoundedFormula L α (n + 1)) :
    φ.all.liftAt 1 m = (φ.liftAt 1 m).all := by simp
theorem liftAt_one_ex (m : ℕ) (φ : BoundedFormula L α (n + 1)) :
    φ.ex.liftAt 1 m = (φ.liftAt 1 m).ex := by simp [ex_def]

private lemma term_liftAt_zero (m : ℕ) (t : L.Term (α ⊕ Fin n)) : t.liftAt 0 m = t := by
  have hf : (fun i : Fin n ↦ if (i : ℕ) < m then Fin.castAdd 0 i else Fin.addNat i 0) = id := by
    funext i; split_ifs <;> rfl
  rw [Term.liftAt, hf, Sum.map_id_id, Term.relabel_id]

@[simp, grind =] theorem liftAt_zero (m : ℕ) (φ : BoundedFormula L α n) :
    φ.liftAt 0 m = φ := by
  induction φ with
  | falsum => rfl | rel => simp [term_liftAt_zero]
  | imp _ _ h₁ h₂ => simp [h₁, h₂] | all _ h | box _ h => simp [h]

@[simp, grind =] theorem freeVarSet_liftAt (n' m : ℕ) (φ : BoundedFormula L α n) :
    (φ.liftAt n' m).freeVarSet = φ.freeVarSet := by
  induction φ with
  | falsum => rfl | rel => simp [Term.liftAt, termVarSetLeft_relabel_sumMap_id]
  | imp _ _ h₁ h₂ => simp [h₁, h₂] | all _ h | box _ h => simp [h]

@[simp, grind =] theorem freeVarFinset_liftAt [DecidableEq α] (n' m : ℕ)
    (φ : BoundedFormula L α n) : (φ.liftAt n' m).freeVarFinset = φ.freeVarFinset := by ext a; simp

end CastLELiftAt

section RelabelPermSubst

variable {L : Language.{u, v}} {α : Type u'} {β : Type v'} {γ : Type*} {n : ℕ}

/-- Relabels free variables of `φ : BoundedFormula L α n` along `g : α → β`. -/
@[expose] def relabel (g : α → β) : ∀ {n : ℕ}, BoundedFormula L α n → BoundedFormula L β n
  | _, φ => φ.mapTermRel (fun _ t ↦ t.relabel (Sum.map g id)) (fun _ ↦ id) fun _ ↦ id

section
variable (g : α → β) (φ ψ : BoundedFormula L α n)
theorem relabel_falsum : (falsum : BoundedFormula L α n).relabel g = falsum := rfl
theorem relabel_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).relabel g = rel R (fun i ↦ (ts i).relabel (Sum.map g id)) := rfl
theorem relabel_imp : (φ.imp ψ).relabel g = (φ.relabel g).imp (ψ.relabel g) := rfl
theorem relabel_all (θ : BoundedFormula L α (n + 1)) : θ.all.relabel g = (θ.relabel g).all := rfl
theorem relabel_box : φ.box.relabel g = (φ.relabel g).box := rfl
theorem relabel_top : (top : BoundedFormula L α n).relabel g = top := rfl
theorem relabel_neg : φ.neg.relabel g = (φ.relabel g).neg := rfl
theorem relabel_or : (φ.or ψ).relabel g = (φ.relabel g).or (ψ.relabel g) := rfl
theorem relabel_and : (φ.and ψ).relabel g = (φ.relabel g).and (ψ.relabel g) := rfl
theorem relabel_biimp : (φ.biimp ψ).relabel g = (φ.relabel g).biimp (ψ.relabel g) := rfl
theorem relabel_ex (θ : BoundedFormula L α (n + 1)) : θ.ex.relabel g = (θ.relabel g).ex := rfl
theorem relabel_dia : φ.dia.relabel g = (φ.relabel g).dia := rfl
theorem relabel_bigAnd (fs : List (BoundedFormula L α n)) :
    (bigAnd fs).relabel g = bigAnd (fs.map (relabel g)) := by
  induction fs with | nil => rfl | cons _ _ ih => simp [relabel_and, ih]
theorem relabel_bigOr (fs : List (BoundedFormula L α n)) :
    (bigOr fs).relabel g = bigOr (fs.map (relabel g)) := by
  induction fs with | nil => rfl | cons _ _ ih => simp [relabel_or, ih]
end
attribute [simp, grind =] relabel_falsum relabel_rel relabel_imp relabel_all relabel_box
  relabel_top relabel_neg relabel_or relabel_and relabel_biimp relabel_ex relabel_dia
  relabel_bigAnd relabel_bigOr

@[simp, grind =] theorem relabel_id (φ : BoundedFormula L α n) : φ.relabel id = φ := by
  induction φ with
  | falsum => rfl | rel => simp [Term.relabel_id]
  | imp _ _ h₁ h₂ => simp [h₁, h₂] | all _ h | box _ h => simp [h]

@[simp, grind =] theorem relabel_relabel (f : α → β) (g : β → γ) (φ : BoundedFormula L α n) :
    (φ.relabel f).relabel g = φ.relabel (g ∘ f) := by
  induction φ with
  | falsum => rfl | rel => simp [Term.relabel_relabel, Sum.map_comp_map]
  | imp _ _ h₁ h₂ => simp [h₁, h₂] | all _ h | box _ h => simp [h]

private lemma termVarSetLeft_relabel_sumMap {δ : Type*} (g : α → β) (t : L.Term (α ⊕ δ)) :
    termVarSetLeft (t.relabel (Sum.map g id)) = g '' termVarSetLeft t := by
  induction t with
  | var x => rcases x with a | i <;> simp
  | func _ _ ih => simp only [Term.relabel, termVarSetLeft_func, Set.image_iUnion, ih]

@[simp, grind =] theorem freeVarSet_relabel (g : α → β) (φ : BoundedFormula L α n) :
    (φ.relabel g).freeVarSet = g '' φ.freeVarSet := by
  induction φ with
  | falsum => simp
  | rel => simp [termVarSetLeft_relabel_sumMap, Set.image_iUnion]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂, Set.image_union] | all _ ih | box _ ih => simp [ih]

@[simp, grind =] theorem freeVarFinset_relabel [DecidableEq α] [DecidableEq β] (g : α → β)
    (φ : BoundedFormula L α n) :
    (φ.relabel g).freeVarFinset = φ.freeVarFinset.image g := by ext b; simp

/-- Extends a permutation `π : Equiv.Perm (Fin n)` to `Equiv.Perm (Fin (n + 1))` by fixing
`Fin.last n` and acting by `π` on `Fin.castSucc`. -/
@[expose] def extendPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i ↦ (π i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i ↦ (π.symm i).castSucc)
  left_inv i := Fin.lastCases (by simp) (fun _ ↦ by simp) i
  right_inv i := Fin.lastCases (by simp) (fun _ ↦ by simp) i

@[simp, grind =] theorem extendPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPerm π i.castSucc = (π i).castSucc := by simp [extendPerm]
@[simp, grind =] theorem extendPerm_last {n : ℕ} (π : Equiv.Perm (Fin n)) :
    extendPerm π (Fin.last n) = Fin.last n := by simp [extendPerm]
@[simp, grind =] theorem extendPerm_one {n : ℕ} : extendPerm (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
@[simp, grind =] theorem extendPerm_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    extendPerm (π₂ * π₁) = extendPerm π₂ * extendPerm π₁ := by
  ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Permutes bound-variable indices of `φ : BoundedFormula L α n` along `π : Equiv.Perm (Fin n)`. -/
@[expose] def permBound :
    ∀ {n : ℕ}, Equiv.Perm (Fin n) → BoundedFormula L α n → BoundedFormula L α n
  | _, _, falsum => falsum
  | _, π, rel R ts => rel R (fun i ↦ (ts i).relabel (Sum.map id π))
  | _, π, imp φ ψ => (φ.permBound π).imp (ψ.permBound π)
  | _, π, all φ => (φ.permBound (extendPerm π)).all
  | _, π, box φ => (φ.permBound π).box

section
variable (π : Equiv.Perm (Fin n)) (φ ψ : BoundedFormula L α n)
theorem permBound_falsum : (falsum : BoundedFormula L α n).permBound π = falsum := rfl
theorem permBound_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).permBound π = rel R (fun i ↦ (ts i).relabel (Sum.map id π)) := rfl
theorem permBound_imp : (φ.imp ψ).permBound π = (φ.permBound π).imp (ψ.permBound π) := rfl
theorem permBound_all (θ : BoundedFormula L α (n + 1)) :
    θ.all.permBound π = (θ.permBound (extendPerm π)).all := rfl
theorem permBound_box : φ.box.permBound π = (φ.permBound π).box := rfl
theorem permBound_top : (top : BoundedFormula L α n).permBound π = top := rfl
theorem permBound_neg : φ.neg.permBound π = (φ.permBound π).neg := rfl
theorem permBound_or : (φ.or ψ).permBound π = (φ.permBound π).or (ψ.permBound π) := rfl
theorem permBound_and : (φ.and ψ).permBound π = (φ.permBound π).and (ψ.permBound π) := rfl
theorem permBound_biimp : (φ.biimp ψ).permBound π = (φ.permBound π).biimp (ψ.permBound π) := rfl
theorem permBound_ex (θ : BoundedFormula L α (n + 1)) :
    θ.ex.permBound π = (θ.permBound (extendPerm π)).ex := rfl
theorem permBound_dia : φ.dia.permBound π = (φ.permBound π).dia := rfl
theorem permBound_bigAnd (fs : List (BoundedFormula L α n)) :
    (bigAnd fs).permBound π = bigAnd (fs.map (permBound π)) := by
  induction fs with | nil => rfl | cons _ _ ih => simp [permBound_and, ih]
theorem permBound_bigOr (fs : List (BoundedFormula L α n)) :
    (bigOr fs).permBound π = bigOr (fs.map (permBound π)) := by
  induction fs with | nil => rfl | cons _ _ ih => simp [permBound_or, ih]
end
attribute [simp, grind =] permBound_falsum permBound_rel permBound_imp permBound_all permBound_box
  permBound_top permBound_neg permBound_or permBound_and permBound_biimp permBound_ex permBound_dia
  permBound_bigAnd permBound_bigOr

@[simp, grind =] theorem permBound_one : ∀ {n : ℕ} (φ : BoundedFormula L α n), φ.permBound 1 = φ
  | _, falsum => rfl | _, rel _ _ => by simp [Term.relabel_id]
  | _, imp φ ψ => by simp [permBound_one φ, permBound_one ψ]
  | _, all φ | _, box φ => by simp [permBound_one φ]

@[simp, grind =] theorem permBound_mul :
    ∀ {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (φ : BoundedFormula L α n),
      φ.permBound (π₂ * π₁) = (φ.permBound π₁).permBound π₂
  | _, _, _, falsum => rfl
  | _, _, _, rel _ _ => by
    simp only [permBound_rel, Term.relabel_relabel]
    congr 1; funext i; congr 1; ext z; cases z <;> rfl
  | _, π₁, π₂, imp φ ψ => by simp [permBound_mul π₁ π₂ φ, permBound_mul π₁ π₂ ψ]
  | _, π₁, π₂, all φ => by simp [permBound_mul (extendPerm π₁) (extendPerm π₂) φ]
  | _, π₁, π₂, box φ => by simp [permBound_mul π₁ π₂ φ]

@[simp, grind =] theorem freeVarSet_permBound :
    ∀ {n : ℕ} (π : Equiv.Perm (Fin n)) (φ : BoundedFormula L α n),
      (φ.permBound π).freeVarSet = φ.freeVarSet
  | _, _, falsum => rfl | _, _, rel _ _ => by simp [termVarSetLeft_relabel_sumMap_id]
  | _, π, imp φ ψ => by simp [freeVarSet_permBound π φ, freeVarSet_permBound π ψ]
  | _, π, all φ => by simp [freeVarSet_permBound (extendPerm π) φ]
  | _, π, box φ => by simp [freeVarSet_permBound π φ]

@[simp, grind =] theorem freeVarFinset_permBound [DecidableEq α] (π : Equiv.Perm (Fin n))
    (φ : BoundedFormula L α n) : (φ.permBound π).freeVarFinset = φ.freeVarFinset := by ext a; simp

/-- Substitutes the free variables of `φ : BoundedFormula L α n` with terms along
`f : α → L.Term β`, leaving bound variables unchanged. -/
@[expose] def subst {n : ℕ} (φ : BoundedFormula L α n) (f : α → L.Term β) :
    BoundedFormula L β n :=
  φ.mapTermRel (fun _ t ↦ t.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr)))
    (fun _ ↦ id) fun _ ↦ id

section
variable (f : α → L.Term β) (φ ψ : BoundedFormula L α n)
theorem subst_falsum : (falsum : BoundedFormula L α n).subst f = falsum := rfl
theorem subst_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).subst f =
      rel R (fun i ↦ (ts i).subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr))) :=
  rfl
theorem subst_imp : (φ.imp ψ).subst f = (φ.subst f).imp (ψ.subst f) := rfl
theorem subst_all (θ : BoundedFormula L α (n + 1)) : θ.all.subst f = (θ.subst f).all := rfl
theorem subst_box : φ.box.subst f = (φ.subst f).box := rfl
theorem subst_top : (top : BoundedFormula L α n).subst f = top := rfl
theorem subst_neg : φ.neg.subst f = (φ.subst f).neg := rfl
theorem subst_or : (φ.or ψ).subst f = (φ.subst f).or (ψ.subst f) := rfl
theorem subst_and : (φ.and ψ).subst f = (φ.subst f).and (ψ.subst f) := rfl
theorem subst_biimp : (φ.biimp ψ).subst f = (φ.subst f).biimp (ψ.subst f) := rfl
theorem subst_ex (θ : BoundedFormula L α (n + 1)) : θ.ex.subst f = (θ.subst f).ex := rfl
theorem subst_dia : φ.dia.subst f = (φ.subst f).dia := rfl
theorem subst_bigAnd (fs : List (BoundedFormula L α n)) :
    (bigAnd fs).subst f = bigAnd (fs.map (fun ψ ↦ ψ.subst f)) := by
  induction fs with | nil => rfl | cons _ _ ih => simp [subst_and, ih]
theorem subst_bigOr (fs : List (BoundedFormula L α n)) :
    (bigOr fs).subst f = bigOr (fs.map (fun ψ ↦ ψ.subst f)) := by
  induction fs with | nil => rfl | cons _ _ ih => simp [subst_or, ih]
end
attribute [simp, grind =] subst_falsum subst_rel subst_imp subst_all subst_box subst_top subst_neg
  subst_or subst_and subst_biimp subst_ex subst_dia subst_bigAnd subst_bigOr

@[simp, grind =] theorem subst_var : ∀ {n : ℕ} (φ : BoundedFormula L α n), φ.subst Term.var = φ
  | _, falsum => rfl
  | m, rel _ _ => by
    simp only [subst_rel]; congr 1; funext i
    rw [show Sum.elim (Term.relabel (Sum.inl : α → α ⊕ Fin m) ∘ (Term.var : α → L.Term α))
      (Term.var ∘ Sum.inr) = Term.var from funext fun z ↦ by cases z <;> rfl, Term.subst_var]
  | _, imp φ₁ φ₂ => by simp [subst_var φ₁, subst_var φ₂]
  | _, all φ | _, box φ => by simp [subst_var φ]

@[simp, grind =] theorem subst_subst (φ : BoundedFormula L α n) (f : α → L.Term β)
    (g : β → L.Term γ) : (φ.subst f).subst g = φ.subst (fun a ↦ (f a).subst g) := by
  induction φ with
  | falsum => rfl
  | rel =>
    simp only [subst_rel, Term.subst_subst]; congr 1; funext i; congr 1; ext z
    cases z with | inl _ => simp [Term.subst_relabel, Term.relabel_subst]; rfl | inr _ => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂] | all _ ih | box _ ih => simp [ih]

theorem relabel_eq_subst (g : α → β) (φ : BoundedFormula L α n) :
    φ.relabel g = φ.subst (Term.var ∘ g) := by
  induction φ with
  | falsum => rfl
  | rel =>
    simp only [relabel_rel, subst_rel, Term.relabel_eq_subst]
    congr 1; funext i; congr 1; ext z; cases z <;> rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂] | all _ ih | box _ ih => simp [ih]

theorem relabel_subst (φ : BoundedFormula L α n) (f : α → L.Term β) (g : β → γ) :
    (φ.subst f).relabel g = φ.subst (fun a ↦ (f a).relabel g) := by
  simp [relabel_eq_subst, Term.relabel_eq_subst]

theorem subst_relabel (g : α → β) (φ : BoundedFormula L α n) (f : β → L.Term γ) :
    (φ.relabel g).subst f = φ.subst (f ∘ g) := by simp [relabel_eq_subst]; rfl

private lemma termVarSetLeft_relabel_inl {β γ : Type*} (t : L.Term β) :
    termVarSetLeft (t.relabel (Sum.inl : β → β ⊕ γ)) = termVarSet t := by
  induction t with | var _ => ext; simp | func _ _ ih => ext; simp [ih]

private lemma termVarSetLeft_subst_sumElim {m : ℕ} (f : α → L.Term β) (t : L.Term (α ⊕ Fin m)) :
    termVarSetLeft (t.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr))) =
      ⋃ a ∈ termVarSetLeft t, termVarSet (f a) := by
  induction t with
  | var x => rcases x with a | i <;> simp [termVarSetLeft_relabel_inl]
  | func _ _ ih =>
    ext b; simp only [Term.subst, termVarSetLeft_func, Set.mem_iUnion, ih]
    exact ⟨fun ⟨i, a, ha, hb⟩ ↦ ⟨a, ⟨i, ha⟩, hb⟩, fun ⟨a, ⟨i, ha⟩, hb⟩ ↦ ⟨i, a, ha, hb⟩⟩

@[simp, grind =] theorem freeVarSet_subst (φ : BoundedFormula L α n) (f : α → L.Term β) :
    (φ.subst f).freeVarSet = ⋃ a ∈ φ.freeVarSet, termVarSet (f a) := by
  induction φ with
  | falsum => simp
  | rel _ ts =>
    ext b; simp only [subst_rel, freeVarSet_rel, Set.mem_iUnion, termVarSetLeft_subst_sumElim]
    exact ⟨fun ⟨i, a, ha, hb⟩ ↦ ⟨a, ⟨i, ha⟩, hb⟩, fun ⟨a, ⟨i, ha⟩, hb⟩ ↦ ⟨i, a, ha, hb⟩⟩
  | imp _ _ ih₁ ih₂ =>
    rw [subst_imp, freeVarSet_imp, freeVarSet_imp, ih₁, ih₂, ← Set.biUnion_union]
  | all _ ih | box _ ih => simp [ih]

@[simp, grind =] theorem freeVarFinset_subst [DecidableEq α] [DecidableEq β]
    (φ : BoundedFormula L α n) (f : α → L.Term β) :
    (φ.subst f).freeVarFinset = φ.freeVarFinset.biUnion fun a ↦ (f a).varFinset := by
  ext b; simp [mem_termVarSet_iff_mem_varFinset]

private lemma term_subst_congr_left {m : ℕ} {f g : α → L.Term β}
    (t : L.Term (α ⊕ Fin m)) (ht : ∀ a ∈ termVarSetLeft t, f a = g a) :
    t.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr)) =
      t.subst (Sum.elim (Term.relabel Sum.inl ∘ g) (Term.var ∘ Sum.inr)) := by
  induction t with
  | var x => cases x with | inl a => simp [ht a (by simp)] | inr => rfl
  | func _ _ ih =>
    simp only [Term.subst]; congr 1; funext i
    exact ih i fun a ha ↦ ht a (by simp only [termVarSetLeft_func, Set.mem_iUnion]; exact ⟨i, ha⟩)

theorem subst_congr_set {φ : BoundedFormula L α n} {f g : α → L.Term β}
    (h : ∀ a ∈ φ.freeVarSet, f a = g a) : φ.subst f = φ.subst g := by
  induction φ with
  | falsum => rfl
  | rel _ ts =>
    simp only [subst_rel]; congr 1; funext i
    exact term_subst_congr_left (ts i) fun a ha ↦
      h a (by simp only [freeVarSet_rel, Set.mem_iUnion]; exact ⟨i, ha⟩)
  | imp _ _ ih₁ ih₂ =>
    simp only [subst_imp]; rw [ih₁ fun a ha ↦ h a (Or.inl ha), ih₂ fun a ha ↦ h a (Or.inr ha)]
  | all _ ih => simp only [subst_all, ih h] | box _ ih => simp only [subst_box, ih h]

theorem subst_congr [DecidableEq α] {φ : BoundedFormula L α n} {f g : α → L.Term β}
    (h : ∀ a ∈ φ.freeVarFinset, f a = g a) : φ.subst f = φ.subst g :=
  subst_congr_set fun a ha ↦ h a ((mem_freeVarFinset_iff φ a).mpr ha)

theorem relabel_congr_set {φ : BoundedFormula L α n} {g₁ g₂ : α → β}
    (h : ∀ a ∈ φ.freeVarSet, g₁ a = g₂ a) : φ.relabel g₁ = φ.relabel g₂ := by
  simp only [relabel_eq_subst]; exact subst_congr_set fun a ha ↦ congrArg Term.var (h a ha)

theorem relabel_congr [DecidableEq α] {φ : BoundedFormula L α n} {g₁ g₂ : α → β}
    (h : ∀ a ∈ φ.freeVarFinset, g₁ a = g₂ a) : φ.relabel g₁ = φ.relabel g₂ :=
  relabel_congr_set fun a ha ↦ h a ((mem_freeVarFinset_iff φ a).mpr ha)

/-- Substitutes a single free variable `x : α` with a term `t : L.Term α` inside `φ`. -/
@[expose] def substFree [DecidableEq α] (x : α) (t : L.Term α) {n : ℕ}
    (φ : BoundedFormula L α n) : BoundedFormula L α n :=
  φ.subst fun y ↦ if y = x then t else Term.var y

section
variable [DecidableEq α] (x : α) (t : L.Term α)
@[grind =] lemma substFree_def (φ : BoundedFormula L α n) :
    φ.substFree x t = φ.subst fun y ↦ if y = x then t else Term.var y := rfl
@[simp, grind =] theorem substFree_falsum :
    (falsum : BoundedFormula L α n).substFree x t = falsum := rfl
@[simp, grind =] theorem substFree_imp (φ ψ : BoundedFormula L α n) :
    (φ.imp ψ).substFree x t = (φ.substFree x t).imp (ψ.substFree x t) := rfl
@[simp, grind =] theorem substFree_all (φ : BoundedFormula L α (n + 1)) :
    φ.all.substFree x t = (φ.substFree x t).all := rfl
@[simp, grind =] theorem substFree_box (φ : BoundedFormula L α n) :
    φ.box.substFree x t = (φ.substFree x t).box := rfl
end

theorem substFree_of_notMem_freeVarSet [DecidableEq α] (x : α) (t : L.Term α)
    {φ : BoundedFormula L α n} (hx : x ∉ φ.freeVarSet) : φ.substFree x t = φ := by
  rw [substFree_def]; conv_rhs => rw [← subst_var φ]
  refine subst_congr_set fun y hy ↦ ?_; simp [show y ≠ x from fun h ↦ hx (h ▸ hy)]

end RelabelPermSubst

/-! ### 4. De Bruijn Bound Substitution, Opening, Abstraction, and Universal Closures -/

section DeBruijn

variable {L : Language.{u, v}} {α : Type u'}

/-- Variable substitution map keeping free variables in `α` fixed and substituting `ρ i` for
each bound variable `i : Fin n`. -/
@[expose] def substBoundVar {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m)) :
    α ⊕ Fin n → L.Term (α ⊕ Fin m)
  | .inl a => Term.var (.inl a)
  | .inr i => ρ i

/-- Applies `substBoundVar ρ` to a term over `α ⊕ Fin n`. -/
@[expose] def termSubstBound {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m))
    (t : L.Term (α ⊕ Fin n)) : L.Term (α ⊕ Fin m) := t.subst (substBoundVar ρ)

section
variable {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m))
@[simp, grind =] theorem termSubstBound_var_inl (a : α) :
    termSubstBound ρ (Term.var (.inl a) : L.Term (α ⊕ Fin n)) = Term.var (.inl a) := rfl
@[simp, grind =] theorem termSubstBound_var_inr (i : Fin n) :
    termSubstBound ρ (Term.var (.inr i) : L.Term (α ⊕ Fin n)) = ρ i := rfl
@[simp, grind =] theorem termSubstBound_func {l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    termSubstBound ρ (Term.func f ts) = Term.func f fun i ↦ termSubstBound ρ (ts i) := rfl
end

/-- Simultaneous de Bruijn bound-variable substitution replacing bound variables `i : Fin n` by
terms `ρ i : L.Term (α ⊕ Fin m)`, leaving free variables in `α` fixed. -/
@[expose] def substBound {m : ℕ} :
    ∀ {n : ℕ}, (Fin n → L.Term (α ⊕ Fin m)) → BoundedFormula L α n → BoundedFormula L α m
  | _, _, falsum => falsum
  | _, ρ, rel R ts => rel R fun i ↦ termSubstBound ρ (ts i)
  | _, ρ, imp φ₁ φ₂ => (φ₁.substBound ρ).imp (φ₂.substBound ρ)
  | n, ρ, all φ =>
      (φ.substBound (Fin.snoc (fun i : Fin n ↦ (ρ i).relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last m))))).all
  | _, ρ, box φ => (φ.substBound ρ).box

section
variable {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m)) (φ₁ φ₂ : BoundedFormula L α n)
theorem substBound_falsum : (falsum : BoundedFormula L α n).substBound ρ = falsum := rfl
theorem substBound_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).substBound ρ = rel R fun i ↦ termSubstBound ρ (ts i) := rfl
theorem substBound_imp : (φ₁.imp φ₂).substBound ρ = (φ₁.substBound ρ).imp (φ₂.substBound ρ) := rfl
theorem substBound_all (θ : BoundedFormula L α (n + 1)) :
    θ.all.substBound ρ = (θ.substBound (Fin.snoc
      (fun i : Fin n ↦ (ρ i).relabel (Sum.map id Fin.castSucc))
      (Term.var (.inr (Fin.last m))))).all := rfl
theorem substBound_box : φ₁.box.substBound ρ = (φ₁.substBound ρ).box := rfl
theorem substBound_top : (top : BoundedFormula L α n).substBound ρ = top := rfl
theorem substBound_neg : φ₁.neg.substBound ρ = (φ₁.substBound ρ).neg := rfl
theorem substBound_or : (φ₁.or φ₂).substBound ρ = (φ₁.substBound ρ).or (φ₂.substBound ρ) := rfl
theorem substBound_and : (φ₁.and φ₂).substBound ρ = (φ₁.substBound ρ).and (φ₂.substBound ρ) := rfl
theorem substBound_biimp :
    (φ₁.biimp φ₂).substBound ρ = (φ₁.substBound ρ).biimp (φ₂.substBound ρ) := rfl
theorem substBound_dia : φ₁.dia.substBound ρ = (φ₁.substBound ρ).dia := rfl
theorem substBound_ex (θ : BoundedFormula L α (n + 1)) :
    θ.ex.substBound ρ = (θ.substBound (Fin.snoc
      (fun i : Fin n ↦ (ρ i).relabel (Sum.map id Fin.castSucc))
      (Term.var (.inr (Fin.last m))))).ex := rfl
end
attribute [simp, grind =] substBound_falsum substBound_rel substBound_imp substBound_all
  substBound_box substBound_top substBound_neg substBound_or substBound_and substBound_biimp
  substBound_dia substBound_ex

private lemma substBound_snoc_id (k : ℕ) :
    Fin.snoc
      (fun i : Fin k ↦ (Term.var (.inr i) : L.Term (α ⊕ Fin k)).relabel (Sum.map id Fin.castSucc))
      (Term.var (.inr (Fin.last k))) = fun i : Fin (k + 1) ↦ Term.var (.inr i) := by
  funext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp [Term.relabel]) i

@[simp, grind =] theorem substBound_id :
    ∀ {n : ℕ} (φ : BoundedFormula L α n),
      φ.substBound (fun i : Fin n ↦ Term.var (.inr i)) = φ
  | _, falsum => rfl
  | k, rel _ _ => by
    simp only [substBound_rel, termSubstBound]; congr 1; funext i
    rw [show substBoundVar (fun j : Fin k ↦ (Term.var (.inr j) : L.Term (α ⊕ Fin k))) =
      Term.var from funext fun z ↦ by cases z <;> rfl, Term.subst_var]
  | _, imp φ₁ φ₂ => by simp [substBound_id φ₁, substBound_id φ₂]
  | k, all φ => by simp only [substBound_all]; rw [substBound_snoc_id, substBound_id]
  | _, box φ => by simp [substBound_id φ]

private lemma substBound_snoc_comp {a b c : ℕ} (ρ : Fin a → L.Term (α ⊕ Fin b))
    (τ : Fin b → L.Term (α ⊕ Fin c)) :
    (fun i : Fin (a + 1) ↦ termSubstBound (Fin.snoc (fun j : Fin b ↦ (τ j).relabel
        (Sum.map id Fin.castSucc)) (Term.var (.inr (Fin.last c))))
      ((Fin.snoc (fun j : Fin a ↦ (ρ j).relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last b))) : Fin (a + 1) → L.Term (α ⊕ Fin (b + 1))) i)) =
      Fin.snoc (fun i : Fin a ↦ (termSubstBound τ (ρ i)).relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last c))) := by
  funext i
  refine Fin.lastCases (by simp [termSubstBound, Term.subst, substBoundVar]) (fun _ ↦ ?_) i
  simp only [Fin.snoc_castSucc, termSubstBound, Term.relabel_subst, Term.subst_relabel]
  congr 1; ext z; cases z <;> simp [substBoundVar]

theorem substBound_substBound :
    ∀ {n m k : ℕ} (φ : BoundedFormula L α n) (ρ : Fin n → L.Term (α ⊕ Fin m))
      (τ : Fin m → L.Term (α ⊕ Fin k)),
      (φ.substBound ρ).substBound τ = φ.substBound (fun i ↦ termSubstBound τ (ρ i))
  | _, _, _, falsum, _, _ => rfl
  | _, _, _, rel _ _, _, _ => by
    simp only [substBound_rel, termSubstBound, Term.subst_subst]
    congr 1; funext i; congr 1; ext z; cases z <;> rfl
  | _, _, _, imp φ₁ φ₂, ρ, τ => by
    simp [substBound_substBound φ₁ ρ τ, substBound_substBound φ₂ ρ τ]
  | _, _, _, all φ, ρ, τ => by
    simp only [substBound_all]; rw [substBound_substBound φ _ _, substBound_snoc_comp]
  | _, _, _, box φ, ρ, τ => by simp [substBound_substBound φ ρ τ]

/-- Variable substitution map replacing bound variable `k ≤ n` by `u : L.Term (α ⊕ Fin k)` and
decrementing bound variables `> k` by `1`, keeping free variables in `α` unchanged. -/
@[expose] def substIdxVar {k n : ℕ} (hk : k ≤ n) (u : L.Term (α ⊕ Fin k)) :
    α ⊕ Fin (n + 1) → L.Term (α ⊕ Fin n)
  | .inl a => Term.var (.inl a)
  | .inr i =>
    if _ : i.val < k then Term.var (.inr ⟨i.val, by omega⟩)
    else if _ : i.val = k then u.relabel (Sum.map id (Fin.castLE hk))
    else Term.var (.inr ⟨i.val - 1, by omega⟩)

/-- Substitutes `u : L.Term (α ⊕ Fin k)` for bound variable `k ≤ n` inside a bounded modal formula
`φ : BoundedFormula L α (n + 1)`. -/
@[expose] def substIdx {k : ℕ} :
    ∀ {n : ℕ}, k ≤ n → BoundedFormula L α (n + 1) → L.Term (α ⊕ Fin k) → BoundedFormula L α n
  | _, _, falsum, _ => falsum
  | _, hk, rel R ts, u => rel R fun i ↦ (ts i).subst (substIdxVar hk u)
  | _, hk, imp φ₁ φ₂, u => (φ₁.substIdx hk u).imp (φ₂.substIdx hk u)
  | _, hk, all φ, u => (φ.substIdx (hk.trans (Nat.le_succ _)) u).all
  | _, hk, box φ, u => (φ.substIdx hk u).box

section SingleIndexLemmas

variable {k n : ℕ}

section
variable (hk : k ≤ n) (u : L.Term (α ⊕ Fin k))
@[simp, grind =] theorem substIdx_falsum :
    (falsum : BoundedFormula L α (n + 1)).substIdx hk u = falsum := by simp [substIdx]
@[simp, grind =] theorem substIdx_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin (n + 1))) :
    (rel R ts).substIdx hk u = rel R fun i ↦ (ts i).subst (substIdxVar hk u) := by simp [substIdx]
@[simp, grind =] theorem substIdx_imp (φ₁ φ₂ : BoundedFormula L α (n + 1)) :
    (φ₁.imp φ₂).substIdx hk u = (φ₁.substIdx hk u).imp (φ₂.substIdx hk u) := by simp [substIdx]
@[simp, grind =] theorem substIdx_all (φ : BoundedFormula L α (n + 1 + 1)) :
    φ.all.substIdx hk u = (φ.substIdx (hk.trans (Nat.le_succ _)) u).all := by simp [substIdx]
@[simp, grind =] theorem substIdx_box (φ : BoundedFormula L α (n + 1)) :
    φ.box.substIdx hk u = (φ.substIdx hk u).box := by simp [substIdx]
end

/-- Substitutes `u : L.Term (α ⊕ Fin k)` for the outermost bound variable `Fin.last k` in
`φ : BoundedFormula L α (k + 1)`. -/
@[expose] def substLast {k : ℕ} (φ : BoundedFormula L α (k + 1)) (u : L.Term (α ⊕ Fin k)) :
    BoundedFormula L α k := φ.substIdx le_rfl u

section
variable (u : L.Term (α ⊕ Fin k)) (φ₁ φ₂ : BoundedFormula L α (k + 1))
@[grind =] lemma substLast_def : φ₁.substLast u = φ₁.substIdx le_rfl u := rfl
@[simp, grind =] theorem substLast_falsum :
    (falsum : BoundedFormula L α (k + 1)).substLast u = falsum := by simp [substLast_def]
@[simp, grind =] theorem substLast_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin (k + 1))) : (rel R ts).substLast u =
      rel R fun i ↦ (ts i).subst (substIdxVar le_rfl u) := by simp [substLast_def]
@[simp, grind =] theorem substLast_imp :
    (φ₁.imp φ₂).substLast u = (φ₁.substLast u).imp (φ₂.substLast u) := by simp [substLast_def]
@[simp, grind =] theorem substLast_all (θ : BoundedFormula L α (k + 1 + 1)) :
    θ.all.substLast u = (θ.substIdx (Nat.le_succ k) u).all := by simp [substLast_def]
@[simp, grind =] theorem substLast_box :
    φ₁.box.substLast u = (φ₁.substLast u).box := by simp [substLast_def]
theorem substLast_top : (top : BoundedFormula L α (k + 1)).substLast u = top := by simp [top_def]
theorem substLast_neg :
    φ₁.neg.substLast u = (φ₁.substLast u).neg := by simp [neg_def, substLast_def]
theorem substLast_or :
    (φ₁.or φ₂).substLast u = (φ₁.substLast u).or (φ₂.substLast u) := by
  simp [or_def, neg_def, substLast_def]
theorem substLast_and :
    (φ₁.and φ₂).substLast u = (φ₁.substLast u).and (φ₂.substLast u) := by
  simp [and_def, neg_def, substLast_def]
theorem substLast_biimp : (φ₁.biimp φ₂).substLast u =
    (φ₁.substLast u).biimp (φ₂.substLast u) := by simp [biimp_def, and_def, neg_def, substLast_def]
theorem substLast_dia :
    φ₁.dia.substLast u = (φ₁.substLast u).dia := by simp [dia_def, neg_def, substLast_def]
theorem substLast_ex (θ : BoundedFormula L α (k + 1 + 1)) :
    θ.ex.substLast u = (θ.substIdx (Nat.le_succ k) u).ex := by simp [ex_def, substLast_def, neg_def]
end
attribute [simp, grind =] substLast_top substLast_neg substLast_or substLast_and substLast_biimp
  substLast_dia substLast_ex

private lemma substIdxVar_succ_eq_snoc (hk : k ≤ n) (u : L.Term (α ⊕ Fin k)) :
    (fun i : Fin (n + 2) ↦ substIdxVar (hk.trans (Nat.le_succ n)) u (.inr i)) =
      Fin.snoc (fun i : Fin (n + 1) ↦ (substIdxVar hk u (.inr i)).relabel
        (Sum.map id Fin.castSucc)) (Term.var (.inr (Fin.last n))) := by
  funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last, substIdxVar, Fin.val_last, show ¬ (n + 1 < k) by omega,
      show ¬ (n + 1 = k) by omega, ↓reduceDIte]
    exact congrArg (Term.var ∘ Sum.inr) (Fin.ext (by simp))
  · simp only [Fin.snoc_castSucc, substIdxVar]; rcases lt_trichotomy j.val k with hlt | heq | _
    · simp [hlt, Term.relabel]
    · simp only [Fin.val_castSucc, heq, lt_irrefl, ↓reduceDIte, Term.relabel_relabel]
      congr 1; funext z; rcases z with _ | _ <;> rfl
    · simp [Fin.val_castSucc, show ¬ (j.val < k) by omega,
        show ¬ (j.val = k) by omega, Term.relabel]

private lemma substIdx_eq_substBound_aux {k : ℕ} :
    ∀ {n : ℕ} (hk : k ≤ n) (ψ : BoundedFormula L α (n + 1)) (u : L.Term (α ⊕ Fin k)),
      ψ.substIdx hk u = ψ.substBound (fun i : Fin (n + 1) ↦ substIdxVar hk u (.inr i))
  | _, _, falsum, _ => by simp
  | _, hk, rel _ _, u => by
    simp only [substIdx_rel, substBound_rel, termSubstBound]
    congr 1; funext i; congr 1; ext z; cases z <;> rfl
  | _, hk, imp ψ₁ ψ₂, u => by
    simp [substIdx_eq_substBound_aux hk ψ₁ u, substIdx_eq_substBound_aux hk ψ₂ u]
  | _, hk, all ψ, u => by
    simp only [substIdx_all, substBound_all]
    rw [substIdx_eq_substBound_aux (hk.trans (Nat.le_succ _)) ψ u, substIdxVar_succ_eq_snoc hk u]
  | _, hk, box ψ, u => by simp [substIdx_eq_substBound_aux hk ψ u]

theorem substLast_eq_substBound (φ : BoundedFormula L α (k + 1)) (u : L.Term (α ⊕ Fin k)) :
    φ.substLast u = φ.substBound (Fin.snoc (fun i : Fin k ↦ Term.var (.inr i)) u) := by
  rw [substLast_def, substIdx_eq_substBound_aux le_rfl φ u]; congr 1; funext i
  exact Fin.lastCases (by simp [substIdxVar, Term.relabel_id])
    (fun j ↦ by simp [substIdxVar, j.isLt]) i

/-- Opens the outermost bound variable of `φ : BoundedFormula L α (n + 1)` as `x : α`. -/
@[expose] def openVar (x : α) {n : ℕ} (φ : BoundedFormula L α (n + 1)) : BoundedFormula L α n :=
  φ.substLast (Term.var (.inl x))

section
variable (x : α) (φ ψ : BoundedFormula L α (n + 1))
@[grind =] lemma openVar_def : φ.openVar x = φ.substLast (Term.var (.inl x)) := rfl
theorem openVar_falsum : (falsum : BoundedFormula L α (n + 1)).openVar x = falsum := by
  simp [openVar_def]
theorem openVar_imp : (φ.imp ψ).openVar x = (φ.openVar x).imp (ψ.openVar x) := by simp [openVar_def]
theorem openVar_box : φ.box.openVar x = (φ.openVar x).box := by simp [openVar_def]
theorem openVar_top : (top : BoundedFormula L α (n + 1)).openVar x = top := by simp [openVar_def]
theorem openVar_neg : φ.neg.openVar x = (φ.openVar x).neg := by simp [openVar_def]
theorem openVar_or : (φ.or ψ).openVar x = (φ.openVar x).or (ψ.openVar x) := by simp [openVar_def]
theorem openVar_and : (φ.and ψ).openVar x = (φ.openVar x).and (ψ.openVar x) := by simp [openVar_def]
theorem openVar_biimp : (φ.biimp ψ).openVar x = (φ.openVar x).biimp (ψ.openVar x) := by
  simp [openVar_def]
theorem openVar_dia : φ.dia.openVar x = (φ.openVar x).dia := by simp [openVar_def]
end
attribute [simp, grind =] openVar_falsum openVar_imp openVar_box openVar_top openVar_neg
  openVar_or openVar_and openVar_biimp openVar_dia

/-- Variable relabeling map abstracting free variable `x : α` at bound index `k ≤ n` and
lifting bound indices `≥ k` by `1`. -/
@[expose] def abstractIdxVar [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α) :
    α ⊕ Fin n → α ⊕ Fin (n + 1)
  | .inl a => if a = x then .inr ⟨k, Nat.lt_succ_of_le hk⟩ else .inl a
  | .inr i =>
    if hlt : i.val < k then .inr ⟨i.val, Nat.lt_succ_of_lt (lt_of_lt_of_le hlt hk)⟩
    else .inr i.succ

/-- Abstracts free variable `x : α` at bound index `k ≤ n` inside `φ : BoundedFormula L α n`. -/
@[expose] def abstractIdx [DecidableEq α] {k : ℕ} :
    ∀ {n : ℕ}, k ≤ n → α → BoundedFormula L α n → BoundedFormula L α (n + 1)
  | _, _, _, falsum => falsum
  | _, hk, x, rel R ts => rel R fun i ↦ (ts i).relabel (abstractIdxVar hk x)
  | _, hk, x, imp φ₁ φ₂ => (φ₁.abstractIdx hk x).imp (φ₂.abstractIdx hk x)
  | _, hk, x, all φ => (φ.abstractIdx (hk.trans (Nat.le_succ _)) x).all
  | _, hk, x, box φ => (φ.abstractIdx hk x).box

/-- Abstracts free variable `x : α` to the outermost bound slot `Fin.last n` in
`φ : BoundedFormula L α n`. -/
@[expose] def abstractVar [DecidableEq α] (x : α) :
    ∀ {n : ℕ}, BoundedFormula L α n → BoundedFormula L α (n + 1)
  | _, φ => φ.abstractIdx le_rfl x

section
variable [DecidableEq α] (x : α) (φ ψ : BoundedFormula L α n)
@[grind =] lemma abstractVar_def : φ.abstractVar x = φ.abstractIdx le_rfl x := rfl
theorem abstractVar_falsum : (falsum : BoundedFormula L α n).abstractVar x = falsum := rfl
theorem abstractVar_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).abstractVar x = rel R fun i ↦ (ts i).relabel (abstractIdxVar le_rfl x) := rfl
theorem abstractVar_imp : (φ.imp ψ).abstractVar x = (φ.abstractVar x).imp (ψ.abstractVar x) := rfl
theorem abstractVar_all (θ : BoundedFormula L α (n + 1)) :
    θ.all.abstractVar x = (θ.abstractIdx (Nat.le_succ n) x).all := rfl
theorem abstractVar_box : φ.box.abstractVar x = (φ.abstractVar x).box := rfl
theorem abstractVar_top : (top : BoundedFormula L α n).abstractVar x = top := rfl
theorem abstractVar_neg : φ.neg.abstractVar x = (φ.abstractVar x).neg := rfl
theorem abstractVar_or : (φ.or ψ).abstractVar x = (φ.abstractVar x).or (ψ.abstractVar x) := rfl
theorem abstractVar_and : (φ.and ψ).abstractVar x = (φ.abstractVar x).and (ψ.abstractVar x) := rfl
theorem abstractVar_biimp :
    (φ.biimp ψ).abstractVar x = (φ.abstractVar x).biimp (ψ.abstractVar x) := rfl
theorem abstractVar_dia : φ.dia.abstractVar x = (φ.abstractVar x).dia := rfl
end
attribute [simp, grind =] abstractVar_falsum abstractVar_rel abstractVar_imp abstractVar_all
  abstractVar_box abstractVar_top abstractVar_neg abstractVar_or abstractVar_and
  abstractVar_biimp abstractVar_dia

private lemma substIdxVar_abstractIdxVar [DecidableEq α] (hk : k ≤ n) (x : α) (z : α ⊕ Fin n) :
    substIdxVar (L := L) hk (Term.var (.inl x)) (abstractIdxVar hk x z) = Term.var z := by
  rcases z with a | i
  · by_cases hax : a = x
    · subst hax; simp [abstractIdxVar, substIdxVar, Term.relabel]
    · simp [abstractIdxVar, hax, substIdxVar]
  · by_cases hlt : i.val < k
    · simp [abstractIdxVar, hlt, substIdxVar]
    · simp [abstractIdxVar, hlt, substIdxVar, show ¬ (i.val + 1 < k) by omega,
        show ¬ (i.val + 1 = k) by omega]

private lemma substIdx_abstractIdx [DecidableEq α] {k : ℕ} :
    ∀ {n : ℕ} (hk : k ≤ n) (x : α) (φ : BoundedFormula L α n),
      (φ.abstractIdx hk x).substIdx hk (Term.var (.inl x)) = φ
  | _, _, _, falsum => by simp [abstractIdx]
  | _, hk, x, rel _ _ => by
    simp only [abstractIdx, substIdx_rel]; congr 1; funext i; rw [Term.subst_relabel]
    rw [show substIdxVar hk (Term.var (.inl x)) ∘ abstractIdxVar hk x = Term.var from
      funext (substIdxVar_abstractIdxVar hk x), Term.subst_var]
  | _, hk, x, imp φ₁ φ₂ => by
    simp [abstractIdx, substIdx_abstractIdx hk x φ₁, substIdx_abstractIdx hk x φ₂]
  | _, hk, x, all φ => by simp [abstractIdx, substIdx_abstractIdx (hk.trans (Nat.le_succ _)) x φ]
  | _, hk, x, box φ => by simp [abstractIdx, substIdx_abstractIdx hk x φ]

@[simp, grind =] theorem openVar_abstractVar [DecidableEq α] (x : α)
    (φ : BoundedFormula L α n) : (φ.abstractVar x).openVar x = φ := substIdx_abstractIdx le_rfl x φ

private lemma abstractIdxVar_substIdxVar [DecidableEq α] (hk : k ≤ n) (x : α)
    (z : α ⊕ Fin (n + 1)) (hz : ∀ a, z = .inl a → a ≠ x) :
    (substIdxVar (L := L) hk (Term.var (.inl x)) z).relabel (abstractIdxVar hk x) = Term.var z := by
  rcases z with a | i
  · simp [substIdxVar, Term.relabel, abstractIdxVar, hz a rfl]
  · simp only [substIdxVar]; rcases lt_trichotomy i.val k with hlt | heq | _
    · simp [hlt, Term.relabel, abstractIdxVar]
    · simp only [heq, lt_irrefl, ↓reduceDIte, Term.relabel, Sum.map_inl, id_eq, abstractIdxVar,
        ↓reduceIte]
      exact congrArg (fun j ↦ Term.var (Sum.inr j)) (Fin.ext heq.symm)
    · simp only [show ¬ (i.val < k) by omega, show ¬ (i.val = k) by omega, ↓reduceDIte,
        Term.relabel, abstractIdxVar, show ¬ (i.val - 1 < k) by omega]
      exact congrArg (fun j ↦ Term.var (Sum.inr j)) (Fin.ext (by simp; omega))

private lemma term_abstractIdx_substIdx [DecidableEq α] (hk : k ≤ n) (x : α)
    (t : L.Term (α ⊕ Fin (n + 1))) (ht : x ∉ termVarSetLeft t) :
    (t.subst (substIdxVar (L := L) hk (Term.var (.inl x)))).relabel (abstractIdxVar hk x) = t := by
  induction t with
  | var z => exact abstractIdxVar_substIdxVar hk x z fun a hza hax ↦ ht (by subst hza hax; simp)
  | func _ _ ih =>
    simp only [Term.subst, Term.relabel]; congr 1; funext j
    exact ih j fun hm ↦ ht (by simp only [termVarSetLeft_func, Set.mem_iUnion]; exact ⟨j, hm⟩)

private lemma abstractIdx_substIdx [DecidableEq α] {k : ℕ} (x : α) :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : BoundedFormula L α (n + 1)),
      x ∉ φ.freeVarSet → (φ.substIdx hk (Term.var (.inl x))).abstractIdx hk x = φ
  | _, _, falsum, _ => by simp [abstractIdx]
  | _, hk, rel _ ts, hx => by
    simp only [substIdx_rel, abstractIdx]; congr 1; funext i
    exact term_abstractIdx_substIdx hk x (ts i)
      fun hm ↦ hx (by simp only [freeVarSet_rel, Set.mem_iUnion]; exact ⟨i, hm⟩)
  | _, hk, imp φ₁ φ₂, hx => by
    simp [abstractIdx, abstractIdx_substIdx x hk φ₁ fun h ↦ hx (Or.inl h),
      abstractIdx_substIdx x hk φ₂ fun h ↦ hx (Or.inr h)]
  | _, hk, all φ, hx => by
    simp [abstractIdx, abstractIdx_substIdx x (hk.trans (Nat.le_succ _)) φ hx]
  | _, hk, box φ, hx => by simp [abstractIdx, abstractIdx_substIdx x hk φ hx]

theorem abstractVar_openVar_of_notMem_freeVarSet [DecidableEq α] (x : α)
    (φ : BoundedFormula L α (n + 1)) (hx : x ∉ φ.freeVarSet) :
    (φ.openVar x).abstractVar x = φ := abstractIdx_substIdx x le_rfl φ hx
theorem abstractVar_openVar [DecidableEq α] (x : α) (φ : BoundedFormula L α (n + 1))
    (hx : x ∉ φ.freeVarFinset) : (φ.openVar x).abstractVar x = φ :=
  abstractVar_openVar_of_notMem_freeVarSet x φ fun h ↦ hx ((mem_freeVarFinset_iff φ x).mpr h)

private lemma termVarSetLeft_relabel_abstractIdxVar [DecidableEq α] (hk : k ≤ n) (x : α)
    (t : L.Term (α ⊕ Fin n)) :
    termVarSetLeft (t.relabel (abstractIdxVar hk x)) = termVarSetLeft t \ {x} := by
  induction t with
  | var z =>
    rcases z with a | i
    · by_cases hax : a = x
      · subst hax; simp [abstractIdxVar]
      · ext b; simp only [Term.relabel, abstractIdxVar, hax, ↓reduceIte, termVarSetLeft_var_inl,
          Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ ⟨h, h ▸ hax⟩, fun h ↦ h.1⟩
    · simp only [Term.relabel, abstractIdxVar]; split_ifs <;> simp
  | func _ _ ih => ext b; simp [ih]

private lemma freeVarSet_abstractIdx [DecidableEq α] {k : ℕ} (x : α) :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : BoundedFormula L α n),
      (φ.abstractIdx hk x).freeVarSet = φ.freeVarSet \ {x}
  | _, _, falsum => by simp [abstractIdx]
  | _, hk, rel _ _ => by ext b; simp [abstractIdx, termVarSetLeft_relabel_abstractIdxVar]
  | _, hk, imp φ₁ φ₂ => by
    simp only [abstractIdx, freeVarSet_imp]
    rw [freeVarSet_abstractIdx x hk φ₁, freeVarSet_abstractIdx x hk φ₂, Set.union_sdiff_distrib]
  | _, hk, all φ => by
    simpa only [abstractIdx, freeVarSet_all] using
      freeVarSet_abstractIdx x (hk.trans (Nat.le_succ _)) φ
  | _, hk, box φ => by simpa only [abstractIdx, freeVarSet_box] using freeVarSet_abstractIdx x hk φ

@[simp, grind =] theorem freeVarSet_abstractVar [DecidableEq α] (x : α)
    (φ : BoundedFormula L α n) : (φ.abstractVar x).freeVarSet = φ.freeVarSet \ {x} :=
  freeVarSet_abstractIdx x le_rfl φ
@[simp, grind =] theorem freeVarFinset_abstractVar [DecidableEq α] (x : α)
    (φ : BoundedFormula L α n) : (φ.abstractVar x).freeVarFinset = φ.freeVarFinset.erase x := by
  ext a; simp [and_comm]
theorem notMem_freeVarSet_abstractVar [DecidableEq α] (x : α) (φ : BoundedFormula L α n) :
    x ∉ (φ.abstractVar x).freeVarSet := by simp

private lemma termVarSetLeft_subst_substIdxVar (hk : k ≤ n)
    (u : L.Term (α ⊕ Fin k)) (t : L.Term (α ⊕ Fin (n + 1))) :
    termVarSetLeft (t.subst (substIdxVar hk u)) ⊆ termVarSetLeft t ∪ termVarSetLeft u := by
  induction t with
  | var z =>
    rcases z with a | i
    · intro b hb; simp only [Term.subst, substIdxVar, mem_termVarSetLeft_iff, termVarSet_var,
        Set.mem_singleton_iff, Sum.inl.injEq] at hb; subst hb; exact Or.inl rfl
    · simp only [Term.subst, substIdxVar]; split_ifs
      · simp
      · intro b hb; rw [termVarSetLeft_relabel_sumMap_id] at hb; exact Or.inr hb
      · simp
  | func _ _ ih =>
    intro b hb; simp only [Term.subst, termVarSetLeft_func, Set.mem_iUnion] at hb
    rcases hb with ⟨j, hj⟩
    exact (ih j hj).imp_left fun h ↦ by
      simp only [termVarSetLeft_func, Set.mem_iUnion]; exact ⟨j, h⟩

private lemma freeVarSet_substIdx_subset {k : ℕ} :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : BoundedFormula L α (n + 1)) (u : L.Term (α ⊕ Fin k)),
      (φ.substIdx hk u).freeVarSet ⊆ φ.freeVarSet ∪ termVarSetLeft u
  | _, _, falsum, _ => by simp
  | _, hk, rel _ ts, u => fun b hb ↦ by
    simp only [substIdx_rel, freeVarSet_rel, Set.mem_iUnion] at hb; rcases hb with ⟨i, hi⟩
    exact (termVarSetLeft_subst_substIdxVar hk u (ts i) hi).imp_left fun h ↦ by
      simp only [freeVarSet_rel, Set.mem_iUnion]; exact ⟨i, h⟩
  | _, hk, imp φ₁ φ₂, u => fun b hb ↦ by
    simp only [substIdx_imp, freeVarSet_imp, Set.mem_union] at hb
    exact hb.elim (fun h ↦ (freeVarSet_substIdx_subset hk φ₁ u h).imp_left Or.inl)
      fun h ↦ (freeVarSet_substIdx_subset hk φ₂ u h).imp_left Or.inr
  | _, hk, all φ, u => by
    simpa only [substIdx_all, freeVarSet_all] using
      freeVarSet_substIdx_subset (hk.trans (Nat.le_succ _)) φ u
  | _, hk, box φ, u => by
    simpa only [substIdx_box, freeVarSet_box] using freeVarSet_substIdx_subset hk φ u

theorem freeVarSet_openVar (x : α) (φ : BoundedFormula L α (n + 1)) :
    (φ.openVar x).freeVarSet ⊆ insert x φ.freeVarSet := fun _ ha ↦
  (freeVarSet_substIdx_subset le_rfl φ (Term.var (.inl x)) ha).elim Or.inr fun h ↦ by
    simp only [termVarSetLeft_var_inl, Set.mem_singleton_iff] at h; exact Or.inl h

private lemma term_abstractIdx_zero_eq_liftAt [DecidableEq α] (x : α) {m : ℕ}
    (t : L.Term (α ⊕ Fin m)) (ht : x ∉ termVarSetLeft t) :
    t.relabel (abstractIdxVar (Nat.zero_le m) x) = t.liftAt 1 0 := by
  induction t with
  | var z =>
    rcases z with a | i
    · simp [Term.relabel, abstractIdxVar, show a ≠ x from fun h ↦ ht (by simp [h]), Term.liftAt]
    · simp [Term.relabel, abstractIdxVar, Term.liftAt]
  | func _ _ ih =>
    simp only [Term.relabel, Term.liftAt]; congr 1; funext j
    exact ih j fun hm ↦ ht (by simp only [termVarSetLeft_func, Set.mem_iUnion]; exact ⟨j, hm⟩)

private lemma abstractIdx_zero_eq_liftAt [DecidableEq α] (x : α) :
    ∀ {n : ℕ} (φ : BoundedFormula L α n),
      x ∉ φ.freeVarSet → φ.abstractIdx (Nat.zero_le n) x = φ.liftAt 1 0
  | _, falsum, _ => by simp [abstractIdx]
  | _, rel _ ts, hx => by
    simp only [abstractIdx, liftAt_rel]; congr 1; funext i
    exact term_abstractIdx_zero_eq_liftAt x (ts i)
      fun hm ↦ hx (by simp only [freeVarSet_rel, Set.mem_iUnion]; exact ⟨i, hm⟩)
  | _, imp φ₁ φ₂, hx => by
    simp [abstractIdx, abstractIdx_zero_eq_liftAt x φ₁ (fun h ↦ hx (Or.inl h)),
      abstractIdx_zero_eq_liftAt x φ₂ (fun h ↦ hx (Or.inr h))]
  | _, all φ, hx | _, box φ, hx => by simp [abstractIdx, abstractIdx_zero_eq_liftAt x φ hx]

theorem abstractVar_liftAt_one_zero_of_notMem [DecidableEq α] (x : α) (φ : Formula L α)
    (hx : x ∉ φ.freeVarSet) : φ.abstractVar x = φ.liftAt 1 0 := abstractIdx_zero_eq_liftAt x φ hx
theorem abstractVar_liftAt_one_zero [DecidableEq α] (x : α) (φ : Formula L α)
    (hx : x ∉ φ.freeVarFinset) : φ.abstractVar x = φ.liftAt 1 0 :=
  abstractVar_liftAt_one_zero_of_notMem x φ fun h ↦ hx ((mem_freeVarFinset_iff φ x).mpr h)

@[simp, grind =] theorem substIdx_liftAt_one {k : ℕ} :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : BoundedFormula L α n) (u : L.Term (α ⊕ Fin k)),
      (φ.liftAt 1 k).substIdx hk u = φ
  | _, _, falsum, _ => by simp
  | n, hk, rel _ _, u => by
    simp only [liftAt_rel, substIdx_rel, Term.liftAt, Term.subst_relabel]; congr 1; funext i
    have hf : substIdxVar (L := L) hk u ∘
        Sum.map id (fun j : Fin n ↦ if (j : ℕ) < k then Fin.castAdd 1 j else Fin.addNat j 1) =
        Term.var := by
      ext z; rcases z with a | j
      · rfl
      · simp only [Function.comp_apply, Sum.map_inr]; split_ifs with hij
        · simp [substIdxVar, hij]
        · simp [substIdxVar, show ¬ (j.val + 1 < k) by omega, show ¬ (j.val + 1 = k) by omega]
    rw [hf, Term.subst_var]
  | _, hk, imp φ₁ φ₂, u => by simp [substIdx_liftAt_one hk φ₁ u, substIdx_liftAt_one hk φ₂ u]
  | _, hk, all φ, u => by simp [substIdx_liftAt_one (hk.trans (Nat.le_succ _)) φ u]
  | _, hk, box φ, u => by simp [substIdx_liftAt_one hk φ u]

@[simp, grind =] theorem substLast_liftAt_one_zero (φ : Formula L α)
    (t : L.Term (α ⊕ Fin 0)) : (φ.liftAt 1 0).substLast t = φ := substIdx_liftAt_one le_rfl φ t

private lemma substIdx_liftAt_one_ge {k n : ℕ} (hk : k ≤ n) :
    ∀ {m : ℕ} (hnm : n ≤ m) (φ : BoundedFormula L α (m + 1)) (u : L.Term (α ⊕ Fin k)),
      (φ.liftAt 1 (n + 1)).substIdx (hk.trans (hnm.trans (Nat.le_succ m))) u =
        (φ.substIdx (hk.trans hnm) u).liftAt 1 n
  | _, _, falsum, _ => by simp
  | _, hnm, rel _ _, u => by
    simp only [liftAt_rel, substIdx_rel, Term.liftAt, Term.subst_relabel, Term.relabel_subst]
    congr 1; funext j; congr 1; ext z; rcases z with a | i
    · rfl
    · simp only [Function.comp_apply, Sum.map_inr, substIdxVar]; by_cases hin1 : i.val < n + 1
      · simp only [hin1, ↓reduceIte, Fin.val_castAdd]; split_ifs
        · simp [Term.relabel, show i.val < n by omega]
        · rw [Term.relabel_relabel]; congr 1; ext x; rcases x with _ | r
          · rfl
          · simp [Fin.ext_iff, show (r : ℕ) < n by omega]
        · simp [Term.relabel, show i.val - 1 < n by omega]
      · simp only [hin1, ↓reduceIte, show ¬ (i.val + 1 < k) by omega,
          show ¬ (i.val + 1 = k) by omega, ↓reduceDIte, show ¬ (i.val < k) by omega,
          show ¬ (i.val = k) by omega, Term.relabel, Sum.map_inr, Fin.addNat,
          show ¬ (i.val - 1 < n) by omega, ↓reduceIte]
        exact congrArg (Term.var ∘ Sum.inr) (Fin.ext (by dsimp; omega))
  | _, hnm, imp φ₁ φ₂, u => by
    simp [substIdx_liftAt_one_ge hk hnm φ₁ u, substIdx_liftAt_one_ge hk hnm φ₂ u]
  | m, hnm, all φ, u => by
    simp only [liftAt_one_all, substIdx_all]
    exact congrArg all (substIdx_liftAt_one_ge hk (hnm.trans (Nat.le_succ m)) φ u)
  | _, hnm, box φ, u => by simp [substIdx_liftAt_one_ge hk hnm φ u]

theorem substIdx_liftAt_one_succ (hk : k ≤ n) (φ : BoundedFormula L α (n + 1))
    (u : L.Term (α ⊕ Fin k)) : (φ.liftAt 1 (n + 1)).substIdx (hk.trans (Nat.le_succ n)) u =
      (φ.substIdx hk u).liftAt 1 n := substIdx_liftAt_one_ge hk le_rfl φ u

private lemma substIdx_liftAt_one_top_ge {n : ℕ} :
    ∀ {m : ℕ} (hnm : n ≤ m) (θ : BoundedFormula L α (m + 1)),
      (θ.liftAt 1 n).substIdx (Nat.succ_le_succ hnm) (Term.var (.inr (Fin.last n))) = θ
  | _, _, falsum => by simp
  | _, _, rel _ ts => by
    simp only [liftAt_rel, substIdx_rel, Term.liftAt, Term.subst_relabel]; congr 1; funext j
    conv_rhs => rw [← Term.subst_var (ts j)]
    congr 1; ext z; rcases z with a | i
    · rfl
    · simp only [Function.comp_apply, Sum.map_inr]; split_ifs with hin
      · simp [substIdxVar, show i.val < n + 1 by omega]
      · simp only [substIdxVar, Fin.val_addNat, show ¬ (i.val + 1 < n + 1) by omega, ↓reduceDIte]
        split_ifs
        · simp only [Term.relabel, Sum.map_inr]
          exact congrArg (Term.var ∘ Sum.inr) (Fin.ext (by simp [Fin.last]; omega))
        · exact congrArg (Term.var ∘ Sum.inr) (Fin.ext (by simp))
  | _, hnm, imp θ₁ θ₂ => by
    simp [substIdx_liftAt_one_top_ge hnm θ₁, substIdx_liftAt_one_top_ge hnm θ₂]
  | m, hnm, all θ => by
    simp only [liftAt_one_all, substIdx_all]
    exact congrArg all (substIdx_liftAt_one_top_ge (hnm.trans (Nat.le_succ m)) θ)
  | _, hnm, box θ => by simp [substIdx_liftAt_one_top_ge hnm θ]

@[simp, grind =] theorem substLast_liftAt_one_top (θ : BoundedFormula L α (n + 1)) :
    (θ.liftAt 1 n).substLast (Term.var (.inr (Fin.last n))) = θ :=
  substIdx_liftAt_one_top_ge le_rfl θ

private lemma substIdx_abstractIdx_eq_substFree [DecidableEq α] (x : α) (t : L.Term α) :
    ∀ {k n : ℕ} (hk : k ≤ n) (φ : BoundedFormula L α n),
      (φ.abstractIdx hk x).substIdx hk (t.relabel Sum.inl) = φ.substFree x t
  | _, _, _, falsum => by simp [abstractIdx]
  | k, _, hk, rel _ _ => by
    simp only [abstractIdx, substIdx_rel, substFree_def, subst_rel]
    congr 1; funext i; rw [Term.subst_relabel]; congr 1; ext z; rcases z with a | j
    · by_cases hax : a = x
      · subst hax; simp [abstractIdxVar, substIdxVar, Term.relabel_relabel]; rfl
      · simp [abstractIdxVar, hax, substIdxVar]
    · simp only [Function.comp_apply, abstractIdxVar]; split_ifs with hlt
      · simp [substIdxVar, hlt]
      · simp [substIdxVar, show ¬ (j.val + 1 < k) by omega, show ¬ (j.val + 1 = k) by omega]
  | _, _, hk, imp φ₁ φ₂ => by
    simp [abstractIdx, substIdx_abstractIdx_eq_substFree x t hk φ₁,
      substIdx_abstractIdx_eq_substFree x t hk φ₂]
  | _, _, hk, all φ => by
    simp [abstractIdx, substIdx_abstractIdx_eq_substFree x t (hk.trans (Nat.le_succ _)) φ]
  | _, _, hk, box φ => by simp [abstractIdx, substIdx_abstractIdx_eq_substFree x t hk φ]

theorem substLast_abstractVar_eq_substFree [DecidableEq α] (x : α) (t : L.Term α)
    (φ : Formula L α) : (φ.abstractVar x).substLast (t.relabel Sum.inl) = φ.substFree x t :=
  substIdx_abstractIdx_eq_substFree x t le_rfl φ

end SingleIndexLemmas

/-! #### Relabeling Coherence for Structural Operations and De Bruijn Abstraction -/

section RelabelCoherence

variable {β : Type v'}

@[simp, grind =] theorem relabel_castLE (g : α → β) :
    ∀ {m n : ℕ} (h : m ≤ n) (φ : BoundedFormula L α m),
      (φ.castLE h).relabel g = (φ.relabel g).castLE h
  | _, _, _, falsum => rfl
  | _, _, _, rel _ _ => by
    simp only [castLE_rel, relabel_rel, Function.comp_def, Term.relabel_relabel]
    congr 1; funext i; congr 1; ext z; cases z <;> rfl
  | _, _, h, imp φ₁ φ₂ => by simp [relabel_castLE g h φ₁, relabel_castLE g h φ₂]
  | _, _, h, all φ => by simp [relabel_castLE g (Nat.add_le_add_right h 1) φ]
  | _, _, h, box φ => by simp [relabel_castLE g h φ]

@[simp, grind =] theorem relabel_liftAt (g : α → β) (n' m : ℕ) :
    ∀ {n : ℕ} (φ : BoundedFormula L α n), (φ.liftAt n' m).relabel g = (φ.relabel g).liftAt n' m
  | _, falsum => rfl
  | _, rel _ _ => by
    simp only [liftAt_rel, relabel_rel, Term.liftAt, Term.relabel_relabel]
    congr 1; funext i; congr 1; ext z; cases z <;> rfl
  | _, imp φ₁ φ₂ => by simp [relabel_liftAt g n' m φ₁, relabel_liftAt g n' m φ₂]
  | _, all φ => by simp [relabel_liftAt g n' m φ] | _, box φ => by simp [relabel_liftAt g n' m φ]

@[simp, grind =] theorem relabel_permBound (g : α → β) :
    ∀ {n : ℕ} (π : Equiv.Perm (Fin n)) (φ : BoundedFormula L α n),
      (φ.permBound π).relabel g = (φ.relabel g).permBound π
  | _, _, falsum => rfl
  | _, _, rel _ _ => by
    simp only [permBound_rel, relabel_rel, Term.relabel_relabel]
    congr 1; funext i; congr 1; ext z; cases z <;> rfl
  | _, π, imp φ₁ φ₂ => by simp [relabel_permBound g π φ₁, relabel_permBound g π φ₂]
  | _, π, all φ => by simp [relabel_permBound g (extendPerm π) φ]
  | _, π, box φ => by simp [relabel_permBound g π φ]

@[simp, grind =] theorem relabel_substBound (g : α → β) :
    ∀ {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m)) (φ : BoundedFormula L α n),
      (φ.substBound ρ).relabel g =
        (φ.relabel g).substBound (fun i ↦ (ρ i).relabel (Sum.map g id))
  | _, _, _, falsum => rfl
  | _, _, _, rel _ _ => by
    simp only [substBound_rel, relabel_rel, termSubstBound, Term.relabel_subst, Term.subst_relabel]
    congr 1; funext i; congr 1; ext z; cases z <;> rfl
  | _, _, ρ, imp φ₁ φ₂ => by simp [relabel_substBound g ρ φ₁, relabel_substBound g ρ φ₂]
  | _, _, ρ, all φ => by
    simp only [substBound_all, relabel_all]; rw [relabel_substBound g _ φ]
    congr 2; funext i; refine Fin.lastCases (by simp) (fun _ ↦ ?_) i
    simp only [Fin.snoc_castSucc, Term.relabel_relabel]; congr 1; ext z; cases z <;> rfl
  | _, _, ρ, box φ => by simp [relabel_substBound g ρ φ]

@[simp, grind =] theorem relabel_substLast (g : α → β) {k : ℕ}
    (φ : BoundedFormula L α (k + 1)) (u : L.Term (α ⊕ Fin k)) :
    (φ.substLast u).relabel g = (φ.relabel g).substLast (u.relabel (Sum.map g id)) := by
  simp only [substLast_eq_substBound, relabel_substBound]
  congr 1; funext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i

@[simp, grind =] theorem relabel_openVar (g : α → β) {n : ℕ} (x : α)
    (φ : BoundedFormula L α (n + 1)) :
    (φ.openVar x).relabel g = (φ.relabel g).openVar (g x) := by simp [openVar_def]

private lemma term_relabel_abstractIdxVar_of_injOn [DecidableEq α] [DecidableEq β]
    {g : α → β} {k n : ℕ} (hk : k ≤ n) (x : α) (t : L.Term (α ⊕ Fin n))
    (hinj : ∀ a ∈ termVarSetLeft t, g a = g x → a = x) :
    (t.relabel (abstractIdxVar hk x)).relabel (Sum.map g id) =
      (t.relabel (Sum.map g id)).relabel (abstractIdxVar hk (g x)) := by
  induction t with
  | var z =>
    rcases z with a | i
    · by_cases hax : a = x
      · subst hax; simp [abstractIdxVar]
      · simp [abstractIdxVar, hax, show g a ≠ g x from fun heq ↦ hax (hinj a (by simp) heq)]
    · simp only [Term.relabel, Sum.map_inr, id_eq, abstractIdxVar]; split_ifs <;> rfl
  | func _ _ ih =>
    simp only [Term.relabel]; congr 1; funext j; exact ih j fun a ha ↦
      hinj a (by simp only [termVarSetLeft_func, Set.mem_iUnion]; exact ⟨j, ha⟩)

private lemma relabel_abstractIdx_of_injOn [DecidableEq α] [DecidableEq β]
    {g : α → β} {k : ℕ} (x : α) :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : BoundedFormula L α n),
      (∀ a ∈ φ.freeVarSet, g a = g x → a = x) →
      (φ.abstractIdx hk x).relabel g = (φ.relabel g).abstractIdx hk (g x)
  | _, _, falsum, _ => by simp [abstractIdx]
  | _, hk, rel _ ts, hinj => by
    simp only [abstractIdx, relabel_rel]; congr 1; funext i
    exact term_relabel_abstractIdxVar_of_injOn hk x (ts i) fun a ha ↦
      hinj a (by simp only [freeVarSet_rel, Set.mem_iUnion]; exact ⟨i, ha⟩)
  | _, hk, imp φ₁ φ₂, hinj => by
    simp [abstractIdx, relabel_abstractIdx_of_injOn x hk φ₁ fun a ha ↦ hinj a (Or.inl ha),
      relabel_abstractIdx_of_injOn x hk φ₂ fun a ha ↦ hinj a (Or.inr ha)]
  | _, hk, all φ, hinj => by
    simp [abstractIdx, relabel_abstractIdx_of_injOn x (hk.trans (Nat.le_succ _)) φ hinj]
  | _, hk, box φ, hinj => by simp [abstractIdx, relabel_abstractIdx_of_injOn x hk φ hinj]

theorem relabel_abstractVar_of_injOn [DecidableEq α] [DecidableEq β]
    {g : α → β} (x : α) {n : ℕ} (φ : BoundedFormula L α n)
    (hinj : Set.InjOn g (insert x φ.freeVarSet)) :
    (φ.abstractVar x).relabel g = (φ.relabel g).abstractVar (g x) :=
  relabel_abstractIdx_of_injOn x le_rfl φ fun _ ha heq ↦
    hinj (Set.mem_insert_of_mem x ha) (Set.mem_insert x _) heq

end RelabelCoherence

/-! #### Universal Closures (`alls` and `univCloseList`) -/

/-- Places universal quantifiers on all `n` in-scope bound variables of `φ`. -/
@[expose] def alls : ∀ {n : ℕ}, BoundedFormula L α n → Formula L α
  | 0, φ => φ | _ + 1, φ => φ.all.alls
@[simp, grind =] theorem alls_zero (φ : Formula L α) : φ.alls = φ := rfl
@[simp, grind =] theorem alls_succ {n : ℕ} (φ : BoundedFormula L α (n + 1)) :
    φ.alls = φ.all.alls := rfl
@[simp, grind =] theorem freeVarSet_alls :
    ∀ {n : ℕ} (φ : BoundedFormula L α n), φ.alls.freeVarSet = φ.freeVarSet
  | 0, _ => rfl | _ + 1, φ => freeVarSet_alls φ.all
@[simp, grind =] theorem freeVarFinset_alls [DecidableEq α] :
    ∀ {n : ℕ} (φ : BoundedFormula L α n), φ.alls.freeVarFinset = φ.freeVarFinset
  | 0, _ => rfl | _ + 1, φ => freeVarFinset_alls φ.all
theorem relabel_alls {β : Type v'} (g : α → β) :
    ∀ {n : ℕ} (φ : BoundedFormula L α n), (φ.relabel g).alls = φ.alls.relabel g
  | 0, _ => rfl | _ + 1, φ => relabel_alls g φ.all
theorem subst_alls {β : Type v'} :
    ∀ {n : ℕ} (φ : BoundedFormula L α n) (f : α → L.Term β), (φ.subst f).alls = φ.alls.subst f
  | 0, _, _ => rfl | _ + 1, φ, f => subst_alls φ.all f

/-- Universally closes `φ : Formula L α` over a list of free variables `xs : List α`,
abstracting and quantifying each variable from right to left. -/
@[expose] def univCloseList [DecidableEq α] (φ : Formula L α) : List α → Formula L α
  | [] => φ | x :: xs => ((φ.univCloseList xs).abstractVar x).all
@[simp, grind =] theorem univCloseList_nil [DecidableEq α] (φ : Formula L α) :
    φ.univCloseList [] = φ := rfl
@[simp, grind =] theorem univCloseList_cons [DecidableEq α] (φ : Formula L α) (x : α)
    (xs : List α) : φ.univCloseList (x :: xs) = ((φ.univCloseList xs).abstractVar x).all := rfl
@[simp, grind =] theorem freeVarSet_univCloseList [DecidableEq α] (φ : Formula L α)
    (xs : List α) : (φ.univCloseList xs).freeVarSet = φ.freeVarSet \ {x | x ∈ xs} := by
  induction xs with | nil => simp | cons x xs ih =>
    ext a; simp only [univCloseList_cons, freeVarSet_all, freeVarSet_abstractVar, ih,
      Set.mem_sdiff, Set.mem_ofPred_eq, List.mem_cons, Set.mem_singleton_iff, not_or]; tauto

end DeBruijn
end BoundedFormula
end QuantifiedModal
end PaperLib
