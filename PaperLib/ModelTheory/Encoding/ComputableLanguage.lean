module

public import Mathlib.Computability.RE
public import PaperLib.ModelTheory.Syntax.BoundedOperations

import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Reduce
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.RE

/-!
# Effective Gödel Numbering of Computable First-Order Languages

This module defines computable first-order languages (`PaperLib.FirstOrder.ComputableLanguage`)
and constructs an injective, primitive recursive Gödel numbering of terms, bounded formulas,
formulas, and sentences under standard Lean axioms, together with computable well-formedness
predicates and primitive recursive code-level unary bound-variable substitution.

## Main definitions

* `PaperLib.FirstOrder.ComputableLanguage`: typeclass equipping a `FirstOrder.Language.{0, 0}` with
  injective natural-number encodings of function and relation symbols whose arity-code ranges are
  computable predicates.
* `PaperLib.FirstOrder.Language.varCode`, `PaperLib.FirstOrder.Language.funcCode`,
  `PaperLib.FirstOrder.Language.falsumCode`, `PaperLib.FirstOrder.Language.equalCode`,
  `PaperLib.FirstOrder.Language.relCode`, `PaperLib.FirstOrder.Language.impCode`,
  `PaperLib.FirstOrder.Language.allCode`, `PaperLib.FirstOrder.Language.notCode`,
  `PaperLib.FirstOrder.Language.orCode`, `PaperLib.FirstOrder.Language.andCode`,
  `PaperLib.FirstOrder.Language.exCode`: primitive recursive Gödel code constructors.
* `PaperLib.FirstOrder.Language.encodeTerm`, `PaperLib.FirstOrder.Language.encodeBoundedFormula`,
  `PaperLib.FirstOrder.Language.encodeFormula`, `PaperLib.FirstOrder.Language.encodeSentence`:
  injective Gödel encodings of first-order syntax.
* `PaperLib.FirstOrder.Language.isTermCode`, `PaperLib.FirstOrder.Language.isBoundedFormulaCode`,
  `PaperLib.FirstOrder.Language.isSentenceCode`: well-formedness predicates on Gödel codes.
* `PaperLib.FirstOrder.Language.substTerm1Code`, `PaperLib.FirstOrder.Language.substBound1Code`:
  primitive recursive code-level instantiation of a unary bounded formula at a closed-term code.

## Main results

* `PaperLib.FirstOrder.Language.encodeTerm_injective`,
  `PaperLib.FirstOrder.Language.encodeBoundedFormula_injective`,
  `PaperLib.FirstOrder.Language.encodeSentence_injective`: injectivity of Gödel encodings.
* `PaperLib.FirstOrder.Language.computablePred_isTermCode`,
  `PaperLib.FirstOrder.Language.computablePred_isBoundedFormulaCode`,
  `PaperLib.FirstOrder.Language.computablePred_isSentenceCode`: computability of well-formedness.
* `PaperLib.FirstOrder.Language.primrec₂_substBound1Code`,
  `PaperLib.FirstOrder.Language.substBound1Code_encodeFormula1`: primitive recursiveness and
  exact agreement of `substBound1Code` with `BoundedFormula.substBound`.

## References

* K. Gödel, *Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I*,
  Monatsh. Math. Phys. **38** (1931), 173–198.
* H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Academic Press, 2001, §3.4.
* A. S. Troelstra and H. Schwichtenberg, *Basic Proof Theory*, 2nd ed., Cambridge Univ. Press,
  2000, §1.4.
-/

public section

namespace PaperLib.FirstOrder

/-- A first-order language `L : FirstOrder.Language.{0, 0}` is computable if its function and
relation symbols at each arity admit injective `ℕ`-encodings with computable `(arity, code)`
ranges. -/
class ComputableLanguage (L : _root_.FirstOrder.Language.{0, 0}) where
  /-- Natural-number code of a `k`-ary function symbol. -/
  encodeFunc : ∀ {k : ℕ}, L.Functions k → ℕ
  /-- Injectivity of `encodeFunc` at each arity `k`. -/
  encodeFunc_injective : ∀ {k : ℕ}, Function.Injective (@encodeFunc k)
  /-- Natural-number code of a `k`-ary relation symbol. -/
  encodeRel : ∀ {k : ℕ}, L.Relations k → ℕ
  /-- Injectivity of `encodeRel` at each arity `k`. -/
  encodeRel_injective : ∀ {k : ℕ}, Function.Injective (@encodeRel k)
  /-- Computability of the set of valid `(arity, encodeFunc f)` pairs. -/
  computablePred_funcRange :
    ComputablePred fun p : ℕ × ℕ ↦ ∃ f : L.Functions p.1, encodeFunc f = p.2
  /-- Computability of the set of valid `(arity, encodeRel r)` pairs. -/
  computablePred_relRange :
    ComputablePred fun p : ℕ × ℕ ↦ ∃ r : L.Relations p.1, encodeRel r = p.2

namespace Language

open _root_.FirstOrder _root_.FirstOrder.Language

/-- Predicate recognizing valid `(arity, code)` pairs of function symbols in `L`. -/
@[expose]
def funcRange (L : _root_.FirstOrder.Language.{0, 0}) [ComputableLanguage L] (p : ℕ × ℕ) : Prop :=
  ∃ f : L.Functions p.1, ComputableLanguage.encodeFunc f = p.2

/-- Predicate recognizing valid `(arity, code)` pairs of relation symbols in `L`. -/
@[expose]
def relRange (L : _root_.FirstOrder.Language.{0, 0}) [ComputableLanguage L] (p : ℕ × ℕ) : Prop :=
  ∃ r : L.Relations p.1, ComputableLanguage.encodeRel r = p.2

/-- `funcRange L` is a computable predicate on `ℕ × ℕ`. -/
theorem computablePred_funcRange (L : _root_.FirstOrder.Language.{0, 0}) [ComputableLanguage L] :
    ComputablePred (funcRange L) :=
  ComputableLanguage.computablePred_funcRange

/-- `relRange L` is a computable predicate on `ℕ × ℕ`. -/
theorem computablePred_relRange (L : _root_.FirstOrder.Language.{0, 0}) [ComputableLanguage L] :
    ComputablePred (relRange L) :=
  ComputableLanguage.computablePred_relRange

/-! ### 1. Primitive Recursive Code Constructors -/

/-- Gödel code constructor for a variable with encoded index `v`. -/
@[expose]
def varCode (v : ℕ) : ℕ := Nat.pair 0 v

/-- Gödel code constructor for a `k`-ary function application with symbol code `c` and encoded
argument list `argsCode`. -/
@[expose]
def funcCode (k c argsCode : ℕ) : ℕ := Nat.pair 1 (Nat.pair (Nat.pair k c) argsCode)

/-- Gödel code of `⊥` (`falsum`). -/
@[expose]
def falsumCode : ℕ := Nat.pair 0 0

/-- Gödel code constructor for an equality formula `t₁ = t₂`. -/
@[expose]
def equalCode (c₁ c₂ : ℕ) : ℕ := Nat.pair 1 (Nat.pair c₁ c₂)

/-- Gödel code constructor for a `k`-ary relational atom with symbol code `c` and encoded argument
list `argsCode`. -/
@[expose]
def relCode (k c argsCode : ℕ) : ℕ := Nat.pair 2 (Nat.pair (Nat.pair k c) argsCode)

/-- Gödel code constructor for implication `φ₁ ⟹ φ₂`. -/
@[expose]
def impCode (c₁ c₂ : ℕ) : ℕ := Nat.pair 3 (Nat.pair c₁ c₂)

/-- Gödel code constructor for universal quantification `∀' φ`. -/
@[expose]
def allCode (c : ℕ) : ℕ := Nat.pair 4 c

/-- Gödel code constructor for negation `∼φ` (`φ ⟹ ⊥`). -/
@[expose]
def notCode (c : ℕ) : ℕ := impCode c falsumCode

/-- Gödel code constructor for disjunction `φ₁ ⊔ φ₂` (`∼φ₁ ⟹ φ₂`). -/
@[expose]
def orCode (c₁ c₂ : ℕ) : ℕ := impCode (notCode c₁) c₂

/-- Gödel code constructor for conjunction `φ₁ ⊓ φ₂` (`∼(φ₁ ⟹ ∼φ₂)`). -/
@[expose]
def andCode (c₁ c₂ : ℕ) : ℕ := notCode (impCode c₁ (notCode c₂))

/-- Gödel code constructor for existential quantification `∃' φ` (`∼(∀' ∼φ)`). -/
@[expose]
def exCode (c : ℕ) : ℕ := notCode (allCode (notCode c))

/-- `varCode` is primitive recursive. -/
theorem primrec_varCode : Primrec varCode :=
  Primrec₂.natPair.comp (Primrec.const 0) Primrec.id

/-- `funcCode` is primitive recursive on `(ℕ × ℕ) × ℕ`. -/
theorem primrec_funcCode : Primrec fun p : (ℕ × ℕ) × ℕ ↦ funcCode p.1.1 p.1.2 p.2 :=
  Primrec₂.natPair.comp (Primrec.const 1)
    (Primrec₂.natPair.comp
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      Primrec.snd)

/-- `equalCode` is binary primitive recursive. -/
theorem primrec₂_equalCode : Primrec₂ equalCode :=
  (Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)).to₂

/-- `relCode` is primitive recursive on `(ℕ × ℕ) × ℕ`. -/
theorem primrec_relCode : Primrec fun p : (ℕ × ℕ) × ℕ ↦ relCode p.1.1 p.1.2 p.2 :=
  Primrec₂.natPair.comp (Primrec.const 2)
    (Primrec₂.natPair.comp
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      Primrec.snd)

/-- `impCode` is binary primitive recursive. -/
theorem primrec₂_impCode : Primrec₂ impCode :=
  (Primrec₂.natPair.comp (Primrec.const 3) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)).to₂

/-- `allCode` is primitive recursive. -/
theorem primrec_allCode : Primrec allCode :=
  Primrec₂.natPair.comp (Primrec.const 4) Primrec.id

/-- `notCode` is primitive recursive. -/
theorem primrec_notCode : Primrec notCode :=
  primrec₂_impCode.comp Primrec.id (Primrec.const falsumCode)

/-- `orCode` is binary primitive recursive. -/
theorem primrec₂_orCode : Primrec₂ orCode :=
  (primrec₂_impCode.comp (primrec_notCode.comp Primrec.fst) Primrec.snd).to₂

/-- `andCode` is binary primitive recursive. -/
theorem primrec₂_andCode : Primrec₂ andCode :=
  (primrec_notCode.comp
    (primrec₂_impCode.comp Primrec.fst (primrec_notCode.comp Primrec.snd))).to₂

/-- `exCode` is primitive recursive. -/
theorem primrec_exCode : Primrec exCode :=
  primrec_notCode.comp (primrec_allCode.comp primrec_notCode)

@[simp] theorem unpair_varCode (v : ℕ) : (varCode v).unpair = (0, v) := Nat.unpair_pair 0 v

@[simp] theorem unpair_funcCode (k c args : ℕ) :
    (funcCode k c args).unpair = (1, Nat.pair (Nat.pair k c) args) := Nat.unpair_pair _ _

@[simp] theorem unpair_falsumCode : falsumCode.unpair = (0, 0) := Nat.unpair_pair 0 0

@[simp] theorem unpair_equalCode (c₁ c₂ : ℕ) :
    (equalCode c₁ c₂).unpair = (1, Nat.pair c₁ c₂) := Nat.unpair_pair _ _

@[simp] theorem unpair_relCode (k c args : ℕ) :
    (relCode k c args).unpair = (2, Nat.pair (Nat.pair k c) args) := Nat.unpair_pair _ _

@[simp] theorem unpair_impCode (c₁ c₂ : ℕ) :
    (impCode c₁ c₂).unpair = (3, Nat.pair c₁ c₂) := Nat.unpair_pair _ _

@[simp] theorem unpair_allCode (c : ℕ) : (allCode c).unpair = (4, c) := Nat.unpair_pair 4 c

theorem pair_zero_eq_varCode (v : ℕ) : Nat.pair 0 v = varCode v := rfl

theorem pair_one_eq_funcCode (k c args : ℕ) :
    Nat.pair 1 (Nat.pair (Nat.pair k c) args) = funcCode k c args := rfl

theorem pair_zero_zero_eq_falsumCode : Nat.pair 0 0 = falsumCode := rfl

theorem pair_one_eq_equalCode (c₁ c₂ : ℕ) :
    Nat.pair 1 (Nat.pair c₁ c₂) = equalCode c₁ c₂ := rfl

theorem pair_two_eq_relCode (k c args : ℕ) :
    Nat.pair 2 (Nat.pair (Nat.pair k c) args) = relCode k c args := rfl

theorem pair_three_eq_impCode (c₁ c₂ : ℕ) :
    Nat.pair 3 (Nat.pair c₁ c₂) = impCode c₁ c₂ := rfl

theorem pair_four_eq_allCode (c : ℕ) : Nat.pair 4 c = allCode c := rfl

/-! ### 2. Term and Formula Encodings and Injectivity -/

/-- Gödel encoding of a first-order term `t : L.Term α` into `ℕ`. -/
@[expose]
def encodeTerm {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] : L.Term α → ℕ
  | .var a => varCode (Encodable.encode a)
  | .func (l := k) f ts =>
    funcCode k (ComputableLanguage.encodeFunc f)
      (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i)))

@[simp]
theorem encodeTerm_var {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] (a : α) :
    encodeTerm (Term.var a : L.Term α) = varCode (Encodable.encode a) := rfl

@[simp]
theorem encodeTerm_func {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term α) :
    encodeTerm (Term.func f ts) =
      funcCode k (ComputableLanguage.encodeFunc f)
        (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i))) := rfl

/-- `encodeTerm` is injective on `L.Term α`. -/
theorem encodeTerm_injective {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] : Function.Injective (encodeTerm (L := L) (α := α)) := by
  intro t₁
  induction t₁ with
  | var a₁ =>
    rintro (a₂ | ⟨f₂, ts₂⟩) h
    · exact congrArg Term.var (Encodable.encode_injective (by
        have h' := congrArg (fun n ↦ n.unpair.2) h
        simpa [varCode] using h'))
    · have h' := congrArg (fun n ↦ n.unpair.1) h
      simp [encodeTerm, varCode, funcCode] at h'
  | @func k₁ f₁ ts₁ ih =>
    rintro (a₂ | @⟨k₂, f₂, ts₂⟩) h
    · have h' := congrArg (fun n ↦ n.unpair.1) h
      simp [encodeTerm, varCode, funcCode] at h'
    · have hp := congrArg (fun n ↦ n.unpair.2) h
      simp only [encodeTerm, funcCode, Nat.unpair_pair] at hp
      have hkc := congrArg (fun n ↦ n.unpair.1) hp
      have hargs := congrArg (fun n ↦ n.unpair.2) hp
      simp only [Nat.unpair_pair] at hkc hargs
      have hk : k₁ = k₂ := by
        have := congrArg (fun n ↦ n.unpair.1) hkc
        simpa using this
      subst hk
      have hf : f₁ = f₂ := ComputableLanguage.encodeFunc_injective (by
        have := congrArg (fun n ↦ n.unpair.2) hkc
        simpa using this)
      subst hf
      have hlist := List.ofFn_injective (Encodable.encode_injective hargs)
      exact congrArg (Term.func f₁) (funext fun i ↦ ih i (congrFun hlist i))

/-- Gödel encoding of a bounded formula `φ : L.BoundedFormula α k` into `ℕ`. -/
@[expose]
def encodeBoundedFormula {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] : ∀ {k : ℕ}, L.BoundedFormula α k → ℕ
  | _, .falsum => falsumCode
  | _, .equal t₁ t₂ => equalCode (encodeTerm t₁) (encodeTerm t₂)
  | _, .rel (l := l) R ts =>
    relCode l (ComputableLanguage.encodeRel R)
      (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i)))
  | _, .imp φ₁ φ₂ => impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
  | _, .all φ => allCode (encodeBoundedFormula φ)

@[simp]
theorem encodeBoundedFormula_falsum {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} :
    encodeBoundedFormula (⊥ : L.BoundedFormula α k) = falsumCode := rfl

@[simp]
theorem encodeBoundedFormula_bdEqual {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    encodeBoundedFormula (t₁.bdEqual t₂) = equalCode (encodeTerm t₁) (encodeTerm t₂) := rfl

theorem encodeBoundedFormula_raw_rel {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin k)) :
    encodeBoundedFormula (_root_.FirstOrder.Language.BoundedFormula.rel R ts) =
      relCode l (ComputableLanguage.encodeRel R)
        (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i))) := rfl

@[simp]
theorem encodeBoundedFormula_rel {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin k)) :
    encodeBoundedFormula (Relations.boundedFormula R ts) =
      relCode l (ComputableLanguage.encodeRel R)
        (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i))) := rfl

@[simp]
theorem encodeBoundedFormula_imp {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} (φ₁ φ₂ : L.BoundedFormula α k) :
    encodeBoundedFormula (φ₁.imp φ₂) =
      impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂) := rfl

@[simp]
theorem encodeBoundedFormula_all {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} (φ : L.BoundedFormula α (k + 1)) :
    encodeBoundedFormula φ.all = allCode (encodeBoundedFormula φ) := rfl

@[simp]
theorem encodeBoundedFormula_not {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} (φ : L.BoundedFormula α k) :
    encodeBoundedFormula (∼φ) = notCode (encodeBoundedFormula φ) := rfl

@[simp]
theorem encodeBoundedFormula_sup {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} (φ₁ φ₂ : L.BoundedFormula α k) :
    encodeBoundedFormula (φ₁ ⊔ φ₂) =
      orCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂) := rfl

@[simp]
theorem encodeBoundedFormula_inf {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} (φ₁ φ₂ : L.BoundedFormula α k) :
    encodeBoundedFormula (φ₁ ⊓ φ₂) =
      andCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂) := rfl

@[simp]
theorem encodeBoundedFormula_ex {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} (φ : L.BoundedFormula α (k + 1)) :
    encodeBoundedFormula (∃' φ) = exCode (encodeBoundedFormula φ) := rfl

/-- `encodeBoundedFormula` is injective on `L.BoundedFormula α k` at each fixed `(α, k)`. -/
theorem encodeBoundedFormula_injective {L : _root_.FirstOrder.Language.{0, 0}}
    [ComputableLanguage L] {α : Type*} [Encodable α] {k : ℕ} :
    Function.Injective (encodeBoundedFormula (L := L) (α := α) (k := k)) := by
  intro φ₁
  induction φ₁ with
  | falsum =>
    rintro (_ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩) h
    · rfl
    all_goals
      have htag := congrArg (fun n ↦ n.unpair.1) h
      simp [encodeBoundedFormula, falsumCode, equalCode, relCode, impCode, allCode] at htag
  | equal t₁ u₁ =>
    rintro (_ | ⟨t₂, u₂⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩) h
    · have htag := congrArg (fun n ↦ n.unpair.1) h
      simp [encodeBoundedFormula, falsumCode, equalCode] at htag
    · have hp := congrArg (fun n ↦ n.unpair.2) h
      simp only [encodeBoundedFormula, equalCode, Nat.unpair_pair] at hp
      exact congrArg₂ _root_.FirstOrder.Language.BoundedFormula.equal
        (encodeTerm_injective (by simpa using congrArg (fun n ↦ n.unpair.1) hp))
        (encodeTerm_injective (by simpa using congrArg (fun n ↦ n.unpair.2) hp))
    all_goals
      have htag := congrArg (fun n ↦ n.unpair.1) h
      simp [encodeBoundedFormula, equalCode, relCode, impCode, allCode] at htag
  | @rel _ l₁ R₁ ts₁ =>
    rintro (_ | ⟨_, _⟩ | @⟨_, l₂, R₂, ts₂⟩ | ⟨_, _⟩ | ⟨_⟩) h
    · have htag := congrArg (fun n ↦ n.unpair.1) h
      simp [encodeBoundedFormula, falsumCode, relCode] at htag
    · have htag := congrArg (fun n ↦ n.unpair.1) h
      simp [encodeBoundedFormula, equalCode, relCode] at htag
    · have hp := congrArg (fun n ↦ n.unpair.2) h
      simp only [encodeBoundedFormula, relCode, Nat.unpair_pair] at hp
      have hkc := congrArg (fun n ↦ n.unpair.1) hp
      have hargs := congrArg (fun n ↦ n.unpair.2) hp
      simp only [Nat.unpair_pair] at hkc hargs
      have hl : l₁ = l₂ := by simpa using congrArg (fun n ↦ n.unpair.1) hkc
      subst hl
      have hR : R₁ = R₂ := ComputableLanguage.encodeRel_injective
        (by simpa using congrArg (fun n ↦ n.unpair.2) hkc)
      subst hR
      have hlist := List.ofFn_injective (Encodable.encode_injective hargs)
      exact congrArg (_root_.FirstOrder.Language.BoundedFormula.rel R₁)
        (funext fun i ↦ encodeTerm_injective (congrFun hlist i))
    all_goals
      have htag := congrArg (fun n ↦ n.unpair.1) h
      simp [encodeBoundedFormula, relCode, impCode, allCode] at htag
  | imp ψ₁ χ₁ ih₁ ih₂ =>
    rintro (_ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨ψ₂, χ₂⟩ | ⟨_⟩) h
    · have htag := congrArg (fun n ↦ n.unpair.1) h
      simp [encodeBoundedFormula, falsumCode, impCode] at htag
    · have htag := congrArg (fun n ↦ n.unpair.1) h
      simp [encodeBoundedFormula, equalCode, impCode] at htag
    · have htag := congrArg (fun n ↦ n.unpair.1) h
      simp [encodeBoundedFormula, relCode, impCode] at htag
    · have hp := congrArg (fun n ↦ n.unpair.2) h
      simp only [encodeBoundedFormula, impCode, Nat.unpair_pair] at hp
      exact congrArg₂ _root_.FirstOrder.Language.BoundedFormula.imp
        (ih₁ (by simpa using congrArg (fun n ↦ n.unpair.1) hp))
        (ih₂ (by simpa using congrArg (fun n ↦ n.unpair.2) hp))
    · have htag := congrArg (fun n ↦ n.unpair.1) h
      simp [encodeBoundedFormula, impCode, allCode] at htag
  | all ψ₁ ih =>
    rintro (_ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨ψ₂⟩) h
    · have htag := congrArg (fun n ↦ n.unpair.1) h
      simp [encodeBoundedFormula, falsumCode, allCode] at htag
    · have htag := congrArg (fun n ↦ n.unpair.1) h
      simp [encodeBoundedFormula, equalCode, allCode] at htag
    · have htag := congrArg (fun n ↦ n.unpair.1) h
      simp [encodeBoundedFormula, relCode, allCode] at htag
    · have htag := congrArg (fun n ↦ n.unpair.1) h
      simp [encodeBoundedFormula, impCode, allCode] at htag
    · have hp := congrArg (fun n ↦ n.unpair.2) h
      simp only [encodeBoundedFormula, allCode, Nat.unpair_pair] at hp
      exact congrArg _root_.FirstOrder.Language.BoundedFormula.all (ih hp)

/-- Gödel encoding of a formula `φ : L.Formula α` into `ℕ`. -/
@[expose]
def encodeFormula {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] (φ : L.Formula α) : ℕ :=
  encodeBoundedFormula φ

/-- `encodeFormula` is injective on `L.Formula α`. -/
theorem encodeFormula_injective {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] : Function.Injective (encodeFormula (L := L) (α := α)) :=
  encodeBoundedFormula_injective

/-- Gödel encoding of a sentence `A : L.Sentence` into `ℕ`. -/
@[expose]
def encodeSentence {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    (A : L.Sentence) : ℕ :=
  encodeFormula A

/-- `encodeSentence` is injective on `L.Sentence`. -/
theorem encodeSentence_injective {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L] :
    Function.Injective (encodeSentence (L := L)) :=
  encodeBoundedFormula_injective

/-! ### 3. Computable Well-Formedness Predicates via Dynamic-Programming Tables -/

private lemma lt_pair_of_pos_left {a b : ℕ} (ha : 0 < a) : b < Nat.pair a b := by
  rw [Nat.pair]; split_ifs with h
  · have hb : 1 < b := by omega
    have hmul : b * 1 < b * b := Nat.mul_lt_mul_of_pos_left hb (by omega)
    omega
  · have hpos : 0 < a * a + a := Nat.add_pos_right (a * a) ha; omega

theorem lt_impCode_left (c₁ c₂ : ℕ) : c₁ < impCode c₁ c₂ :=
  lt_of_le_of_lt (Nat.left_le_pair c₁ c₂) (lt_pair_of_pos_left (by decide))

theorem lt_impCode_right (c₁ c₂ : ℕ) : c₂ < impCode c₁ c₂ :=
  lt_of_le_of_lt (Nat.right_le_pair c₁ c₂) (lt_pair_of_pos_left (by decide))

theorem lt_allCode (c : ℕ) : c < allCode c := lt_pair_of_pos_left (by decide)

private lemma mem_ofNat_list_lt {x args : ℕ} (hx : x ∈ Denumerable.ofNat (List ℕ) args) :
    x < args := by
  generalize hl : Denumerable.ofNat (List ℕ) args = l at hx
  have hargs : Encodable.encode l = args := by rw [← hl, Denumerable.encode_ofNat]
  subst hargs
  clear hl
  induction l with
  | nil => cases hx
  | cons a as ih =>
    have henc : Encodable.encode (a :: as) = Nat.pair a (Encodable.encode as) + 1 := rfl
    rw [henc]
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact Nat.lt_succ_of_le (Nat.left_le_pair x _)
    · exact Nat.lt_succ_of_le ((ih hxs).le.trans (Nat.right_le_pair a _))

private def listAllBool (bs : List Bool) : Bool :=
  bs.foldr (· && ·) true

private lemma primrec_listAllBool : Primrec listAllBool :=
  Primrec.list_foldr Primrec.id (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private lemma computable_list_all {α : Type*} [Primcodable α] {f : α → List ℕ}
    (hf : Computable f) {p : α × ℕ → Bool} (hp : Computable p) :
    Computable fun a : α ↦ (f a).all (fun x ↦ p (a, x)) := by
  have hcomp : Computable fun a : α ↦ listAllBool ((f a).map (fun x ↦ p (a, x))) :=
    primrec_listAllBool.to_comp.comp
      (Computable.list_map hf (hp.comp (Computable.fst.pair Computable.snd)).to₂)
  refine hcomp.of_eq fun a ↦ ?_
  dsimp only [listAllBool]
  generalize f a = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (p (a, x) && List.foldr (· && ·) true (List.map (fun y ↦ p (a, y)) xs)) =
      (p (a, x) && xs.all (fun y ↦ p (a, y)))
    rw [ih]

private lemma computable_nat_rec {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f : α → ℕ} {g : α → σ} {h : α → ℕ × σ → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a : α ↦
      Nat.rec (motive := fun _ ↦ σ) (g a) (fun k acc ↦ h a (k, acc)) (f a) := by
  have hfold : Computable fun a : α ↦
      (List.range (f a)).foldl (fun acc k ↦ h a (k, acc)) (g a) :=
    Computable.list_foldl (Primrec.list_range.to_comp.comp hf) hg
      (hh.comp Computable.fst ((Computable.snd.comp Computable.snd).pair
        (Computable.fst.comp Computable.snd))).to₂
  refine hfold.of_eq fun a ↦ ?_
  generalize f a = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

/-- Predicate asserting that `c` is the Gödel code of some term `t : L.Term (Empty ⊕ Fin k)`. -/
def isTermCode (L : _root_.FirstOrder.Language.{0, 0}) [ComputableLanguage L] (k c : ℕ) : Prop :=
  ∃ t : L.Term (Empty ⊕ Fin k), encodeTerm t = c

/-- Characterization of `isTermCode`. -/
theorem isTermCode_iff {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    (k c : ℕ) :
    isTermCode L k c ↔ ∃ t : L.Term (Empty ⊕ Fin k), encodeTerm t = c :=
  Iff.rfl

private def termStepBool (isF : ℕ × ℕ → Bool) (k : ℕ) (tbl : List Bool) : Bool :=
  let m := tbl.length
  let tag := m.unpair.1
  let pay := m.unpair.2
  if tag = 0 then
    decide (pay % 2 = 1 ∧ pay / 2 < k)
  else if tag = 1 then
    let kc := pay.unpair.1
    let args := pay.unpair.2
    let ar := kc.unpair.1
    let fc := kc.unpair.2
    let l := Denumerable.ofNat (List ℕ) args
    isF (ar, fc) && decide (l.length = ar) && l.all (fun ci ↦ tbl.getD ci false)
  else false

private lemma computable_termTable (L : _root_.FirstOrder.Language.{0, 0}) [ComputableLanguage L] :
    ∃ tblFn : ℕ × ℕ → List Bool, Computable tblFn ∧
      ∀ k n : ℕ, (tblFn (k, n)).length = n ∧
        ∀ m < n, (tblFn (k, n)).getD m false = true ↔ isTermCode L k m := by
  obtain ⟨isF, hisF, hisF_eq⟩ :=
    ComputablePred.computable_iff.mp (computablePred_funcRange L)
  have hisF_iff (ar fc : ℕ) : isF (ar, fc) = true ↔ funcRange L (ar, fc) :=
    Iff.of_eq (congrFun hisF_eq (ar, fc)).symm
  let step : ℕ → List Bool → List Bool := fun k tbl ↦ tbl ++ [termStepBool isF k tbl]
  let tblFn : ℕ × ℕ → List Bool := fun p ↦ Nat.rec [] (fun _ acc ↦ step p.1 acc) p.2
  have hStepComp : Computable fun q : ℕ × List Bool ↦ termStepBool isF q.1 q.2 := by
    have hm : Primrec fun q : ℕ × List Bool ↦ q.2.length := Primrec.list_length.comp Primrec.snd
    have htag : Primrec fun q : ℕ × List Bool ↦ q.2.length.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have hpay : Primrec fun q : ℕ × List Bool ↦ q.2.length.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have hkc : Primrec fun q : ℕ × List Bool ↦ q.2.length.unpair.2.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp hpay)
    have hargs : Primrec fun q : ℕ × List Bool ↦ q.2.length.unpair.2.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp hpay)
    have har : Primrec fun q : ℕ × List Bool ↦ q.2.length.unpair.2.unpair.1.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp hkc)
    have hfc : Primrec fun q : ℕ × List Bool ↦ q.2.length.unpair.2.unpair.1.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp hkc)
    have hl : Primrec fun q : ℕ × List Bool ↦
        Denumerable.ofNat (List ℕ) q.2.length.unpair.2.unpair.2 :=
      (Primrec.ofNat (List ℕ)).comp hargs
    have hbr0 : Primrec fun q : ℕ × List Bool ↦
        decide (q.2.length.unpair.2 % 2 = 1 ∧ q.2.length.unpair.2 / 2 < q.1) :=
      (Primrec.and.comp
        (Primrec.eq.decide.comp (Primrec.nat_mod.comp hpay (Primrec.const 2)) (Primrec.const 1))
        (Primrec.nat_lt.decide.comp (Primrec.nat_div.comp hpay (Primrec.const 2))
          Primrec.fst)).of_eq fun q ↦ by simp [Bool.decide_and]
    have hall : Computable fun q : ℕ × List Bool ↦
        (Denumerable.ofNat (List ℕ) q.2.length.unpair.2.unpair.2).all
          (fun ci ↦ q.2.getD ci false) :=
      computable_list_all hl.to_comp
        (((Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp)
    have hbr1 : Computable fun q : ℕ × List Bool ↦
        isF (q.2.length.unpair.2.unpair.1.unpair.1, q.2.length.unpair.2.unpair.1.unpair.2) &&
          decide ((Denumerable.ofNat (List ℕ) q.2.length.unpair.2.unpair.2).length =
            q.2.length.unpair.2.unpair.1.unpair.1) &&
          (Denumerable.ofNat (List ℕ) q.2.length.unpair.2.unpair.2).all
            (fun ci ↦ q.2.getD ci false) :=
      Primrec.and.to_comp.comp
        (Primrec.and.to_comp.comp (hisF.comp (har.to_comp.pair hfc.to_comp))
          (Primrec.eq.decide.comp (Primrec.list_length.comp hl) har).to_comp)
        hall
    exact (Computable.cond (Primrec.eq.decide.comp htag (Primrec.const 0)).to_comp hbr0.to_comp
      (Computable.cond (Primrec.eq.decide.comp htag (Primrec.const 1)).to_comp hbr1
        (Computable.const false))).of_eq fun q ↦ by
      dsimp only [termStepBool]
      by_cases h0 : q.2.length.unpair.1 = 0
      · simp [h0]
      · by_cases h1 : q.2.length.unpair.1 = 1 <;> simp [h0, h1]
  have htbl : Computable tblFn :=
    computable_nat_rec Computable.snd (Computable.const [])
      (Primrec.list_concat.to_comp.comp
        (Computable.snd.comp Computable.snd)
        (hStepComp.comp ((Computable.fst.comp Computable.fst).pair
          (Computable.snd.comp Computable.snd)))).to₂
  refine ⟨tblFn, htbl, fun k n ↦ ?_⟩
  induction n with
  | zero => exact ⟨rfl, fun _ hm ↦ (Nat.not_lt_zero _ hm).elim⟩
  | succ n ih =>
    obtain ⟨hlen, hspec⟩ := ih
    refine ⟨by simp [tblFn, step, hlen], fun m hm ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
    · have hlt' : m < (tblFn (k, n)).length := by rw [hlen]; exact hlt
      have hget : (tblFn (k, n + 1)).getD m false = (tblFn (k, n)).getD m false := by
        change (tblFn (k, n) ++ [termStepBool isF k (tblFn (k, n))]).getD m false = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt',
          ← List.getD_eq_getElem?_getD]
      rw [hget]
      exact hspec m hlt
    · have hget : (tblFn (k, m + 1)).getD m false = termStepBool isF k (tblFn (k, m)) := by
        have haux : ∀ (l : List Bool) (x : Bool), (l ++ [x]).getD l.length false = x :=
          fun l x ↦ by simp [List.getD_eq_getElem?_getD]
        change (tblFn (k, m) ++ [termStepBool isF k (tblFn (k, m))]).getD m false = _
        simpa only [hlen] using haux (tblFn (k, m)) (termStepBool isF k (tblFn (k, m)))
      rw [hget]
      dsimp only [termStepBool]
      rw [hlen]
      split_ifs with h0 h1
      · simp only [decide_eq_true_eq, isTermCode]
        constructor
        · rintro ⟨hmod, hdiv⟩
          refine ⟨Term.var (Sum.inr ⟨m.unpair.2 / 2, hdiv⟩), ?_⟩
          rw [encodeTerm_var, varCode, Encodable.encode_inr]
          have hpair : Nat.pair 0 (2 * (m.unpair.2 / 2) + 1) = m := by
            have hv : 2 * (m.unpair.2 / 2) + 1 = m.unpair.2 := by omega
            rw [hv, ← h0, Nat.pair_unpair]
          exact hpair
        · rintro ⟨t, ht⟩
          cases t with
          | var x =>
            rcases x with e | i
            · exact e.elim
            · rw [encodeTerm_var, varCode, Encodable.encode_inr] at ht
              have hv0 := congrArg (fun z ↦ z.unpair.2) ht
              simp only [Nat.unpair_pair] at hv0
              have hv : 2 * i.val + 1 = m.unpair.2 := hv0
              have hi := i.isLt
              omega
          | func f ts =>
            have htag := congrArg (fun z ↦ z.unpair.1) ht
            simp [encodeTerm, funcCode, h0] at htag
      · simp only [Bool.and_eq_true, hisF_iff, decide_eq_true_eq, List.all_eq_true, isTermCode]
        constructor
        · rintro ⟨⟨⟨f, hf⟩, hlen_l⟩, hall_l⟩
          let l := Denumerable.ofNat (List ℕ) m.unpair.2.unpair.2
          have hci_lt : ∀ ci ∈ l, ci < m := fun ci hci ↦ by
            have h1' : ci < m.unpair.2.unpair.2 := mem_ofNat_list_lt hci
            have h2' : m.unpair.2.unpair.2 ≤ m.unpair.2 := by
              simpa only [Nat.pair_unpair] using
                Nat.right_le_pair m.unpair.2.unpair.1 m.unpair.2.unpair.2
            have h3' : m.unpair.2 < m := by
              conv_rhs => rw [← Nat.pair_unpair m, h1]
              exact lt_pair_of_pos_left Nat.one_pos
            omega
          choose ts hts using fun i : Fin m.unpair.2.unpair.1.unpair.1 ↦
            let hmem : l[i.val]'(hlen_l.symm ▸ i.isLt) ∈ l := List.getElem_mem _
            (hspec _ (hci_lt _ hmem)).mp (hall_l _ hmem)
          refine ⟨Term.func f ts, ?_⟩
          rw [encodeTerm_func, hf]
          have hlist : (List.ofFn fun i ↦ encodeTerm (ts i)) = l :=
            List.ext_getElem (by simp [l, hlen_l]) fun i hi _ ↦ by
              simp [hts ⟨i, by simpa using hi⟩]
          rw [hlist, Denumerable.encode_ofNat]
          dsimp only [funcCode]
          rw [Nat.pair_unpair, Nat.pair_unpair, ← h1, Nat.pair_unpair]
        · rintro ⟨t, ht⟩
          cases t with
          | var x =>
            have htag := congrArg (fun z ↦ z.unpair.1) ht
            simp [encodeTerm, varCode, h1] at htag
          | @func ar f ts =>
            rw [encodeTerm_func, funcCode] at ht
            have hpay : Nat.pair (Nat.pair ar (ComputableLanguage.encodeFunc f))
                (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i))) = m.unpair.2 := by
              simpa using congrArg (fun z ↦ z.unpair.2) ht
            have hkc : Nat.pair ar (ComputableLanguage.encodeFunc f) = m.unpair.2.unpair.1 := by
              simpa using congrArg (fun z ↦ z.unpair.1) hpay
            have hargs : Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i)) =
                m.unpair.2.unpair.2 := by
              simpa using congrArg (fun z ↦ z.unpair.2) hpay
            have har : ar = m.unpair.2.unpair.1.unpair.1 := by
              simpa using congrArg (fun z ↦ z.unpair.1) hkc
            have hfc : ComputableLanguage.encodeFunc f = m.unpair.2.unpair.1.unpair.2 := by
              simpa using congrArg (fun z ↦ z.unpair.2) hkc
            subst har
            refine ⟨⟨⟨f, hfc⟩, ?_⟩, ?_⟩
            · rw [← hargs, Denumerable.ofNat_encode, List.length_ofFn]
            · intro ci hci
              have hci_lt : ci < m := by
                have h1' : ci < m.unpair.2.unpair.2 := mem_ofNat_list_lt hci
                have h2' : m.unpair.2.unpair.2 ≤ m.unpair.2 := by
                  simpa only [Nat.pair_unpair] using
                    Nat.right_le_pair m.unpair.2.unpair.1 m.unpair.2.unpair.2
                have h3' : m.unpair.2 < m := by
                  conv_rhs => rw [← Nat.pair_unpair m, h1]
                  exact lt_pair_of_pos_left Nat.one_pos
                omega
              rw [hspec ci hci_lt]
              rw [← hargs, Denumerable.ofNat_encode, List.mem_ofFn] at hci
              obtain ⟨i, rfl⟩ := hci
              exact ⟨ts i, rfl⟩
      · simp only [false_iff, isTermCode, not_exists]
        rintro (x | ⟨f, ts⟩) ht
        · have htag := congrArg (fun z ↦ z.unpair.1) ht
          simp [encodeTerm, varCode] at htag
          exact h0 htag.symm
        · have htag := congrArg (fun z ↦ z.unpair.1) ht
          simp [encodeTerm, funcCode] at htag
          exact h1 htag.symm

/-- `isTermCode L` is a computable predicate on `(k, c) : ℕ × ℕ`. -/
theorem computablePred_isTermCode (L : _root_.FirstOrder.Language.{0, 0}) [ComputableLanguage L] :
    ComputablePred fun p : ℕ × ℕ ↦ isTermCode L p.1 p.2 := by
  classical
  obtain ⟨tblFn, htbl, hspec⟩ := computable_termTable L
  have hfn : Computable fun p : ℕ × ℕ ↦ (tblFn (p.1, p.2 + 1)).getD p.2 false :=
    (Primrec.list_getD false).to_comp.comp
      (htbl.comp (Computable.fst.pair (Computable.succ.comp Computable.snd))) Computable.snd
  exact (Computable.computablePred (p := fun p : ℕ × ℕ ↦
      (tblFn (p.1, p.2 + 1)).getD p.2 false = true) hfn).of_eq
    fun p ↦ (hspec p.1 (p.2 + 1)).2 p.2 (Nat.lt_succ_self p.2)

/-- Predicate asserting that `c` is the Gödel code of some `φ : L.BoundedFormula Empty k`. -/
def isBoundedFormulaCode (L : _root_.FirstOrder.Language.{0, 0}) [ComputableLanguage L]
    (k c : ℕ) : Prop :=
  ∃ φ : L.BoundedFormula Empty k, encodeBoundedFormula φ = c

/-- Characterization of `isBoundedFormulaCode`. -/
theorem isBoundedFormulaCode_iff {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    (k c : ℕ) :
    isBoundedFormulaCode L k c ↔ ∃ φ : L.BoundedFormula Empty k, encodeBoundedFormula φ = c :=
  Iff.rfl

private def formStepBool (isT isR : ℕ × ℕ → Bool) (tbl : List (List Bool)) (k : ℕ) : Bool :=
  let m := tbl.length
  let tag := m.unpair.1
  let pay := m.unpair.2
  if tag = 0 then decide (pay = 0)
  else if tag = 1 then isT (k, pay.unpair.1) && isT (k, pay.unpair.2)
  else if tag = 2 then
    let kc := pay.unpair.1
    let args := pay.unpair.2
    let ar := kc.unpair.1
    let rc := kc.unpair.2
    let l := Denumerable.ofNat (List ℕ) args
    isR (ar, rc) && decide (l.length = ar) && l.all (fun ci ↦ isT (k, ci))
  else if tag = 3 then
    (tbl.getD pay.unpair.1 []).getD k false && (tbl.getD pay.unpair.2 []).getD k false
  else if tag = 4 then
    (tbl.getD pay []).getD (k + 1) false
  else false

private lemma computable_formTable (L : _root_.FirstOrder.Language.{0, 0}) [ComputableLanguage L] :
    ∃ tblFn : ℕ × ℕ → List (List Bool), Computable tblFn ∧
      ∀ K n : ℕ, (tblFn (K, n)).length = n ∧
        ∀ m < n, ((tblFn (K, n)).getD m []).length = K + 1 ∧
          ∀ k ≤ K, ((tblFn (K, n)).getD m []).getD k false = true ↔
            isBoundedFormulaCode L k m := by
  obtain ⟨isT, hisT, hisT_eq⟩ :=
    ComputablePred.computable_iff.mp (computablePred_isTermCode L)
  obtain ⟨isR, hisR, hisR_eq⟩ :=
    ComputablePred.computable_iff.mp (computablePred_relRange L)
  have hisT_iff (k c : ℕ) : isT (k, c) = true ↔ isTermCode L k c :=
    Iff.of_eq (congrFun hisT_eq (k, c)).symm
  have hisR_iff (ar rc : ℕ) : isR (ar, rc) = true ↔ relRange L (ar, rc) :=
    Iff.of_eq (congrFun hisR_eq (ar, rc)).symm
  have hCell : Computable fun q : List (List Bool) × ℕ ↦ formStepBool isT isR q.1 q.2 := by
    have hm : Primrec fun q : List (List Bool) × ℕ ↦ q.1.length :=
      Primrec.list_length.comp Primrec.fst
    have htag : Primrec fun q : List (List Bool) × ℕ ↦ q.1.length.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have hpay : Primrec fun q : List (List Bool) × ℕ ↦ q.1.length.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have hkc := Primrec.fst.comp (Primrec.unpair.comp hpay)
    have hargs := Primrec.snd.comp (Primrec.unpair.comp hpay)
    have har := Primrec.fst.comp (Primrec.unpair.comp hkc)
    have hrc := Primrec.snd.comp (Primrec.unpair.comp hkc)
    have hl := (Primrec.ofNat (List ℕ)).comp hargs
    have hallT : Computable fun q : List (List Bool) × ℕ ↦
        (Denumerable.ofNat (List ℕ) q.1.length.unpair.2.unpair.2).all
          (fun ci ↦ isT (q.2, ci)) :=
      computable_list_all hl.to_comp
        (hisT.comp ((Computable.snd.comp Computable.fst).pair Computable.snd))
    have hbr1 : Computable fun q : List (List Bool) × ℕ ↦
        isT (q.2, q.1.length.unpair.2.unpair.1) && isT (q.2, q.1.length.unpair.2.unpair.2) :=
      Primrec.and.to_comp.comp
        (hisT.comp (Computable.snd.pair (Primrec.fst.comp (Primrec.unpair.comp hpay)).to_comp))
        (hisT.comp (Computable.snd.pair (Primrec.snd.comp (Primrec.unpair.comp hpay)).to_comp))
    have hbr2 : Computable fun q : List (List Bool) × ℕ ↦
        isR (q.1.length.unpair.2.unpair.1.unpair.1, q.1.length.unpair.2.unpair.1.unpair.2) &&
          decide ((Denumerable.ofNat (List ℕ) q.1.length.unpair.2.unpair.2).length =
            q.1.length.unpair.2.unpair.1.unpair.1) &&
          (Denumerable.ofNat (List ℕ) q.1.length.unpair.2.unpair.2).all
            (fun ci ↦ isT (q.2, ci)) :=
      Primrec.and.to_comp.comp
        (Primrec.and.to_comp.comp (hisR.comp (har.to_comp.pair hrc.to_comp))
          (Primrec.eq.decide.comp (Primrec.list_length.comp hl) har).to_comp)
        hallT
    have hbr3 : Primrec fun q : List (List Bool) × ℕ ↦
        (q.1.getD q.1.length.unpair.2.unpair.1 []).getD q.2 false &&
          (q.1.getD q.1.length.unpair.2.unpair.2 []).getD q.2 false :=
      Primrec.and.comp
        ((Primrec.list_getD false).comp
          ((Primrec.list_getD []).comp Primrec.fst
            (Primrec.fst.comp (Primrec.unpair.comp hpay))) Primrec.snd)
        ((Primrec.list_getD false).comp
          ((Primrec.list_getD []).comp Primrec.fst
            (Primrec.snd.comp (Primrec.unpair.comp hpay))) Primrec.snd)
    have hbr4 : Primrec fun q : List (List Bool) × ℕ ↦
        (q.1.getD q.1.length.unpair.2 []).getD (q.2 + 1) false :=
      (Primrec.list_getD false).comp
        ((Primrec.list_getD []).comp Primrec.fst hpay)
        (Primrec.succ.comp Primrec.snd)
    exact (Computable.cond (Primrec.eq.decide.comp htag (Primrec.const 0)).to_comp
      (Primrec.eq.decide.comp hpay (Primrec.const 0)).to_comp
      (Computable.cond (Primrec.eq.decide.comp htag (Primrec.const 1)).to_comp hbr1
        (Computable.cond (Primrec.eq.decide.comp htag (Primrec.const 2)).to_comp hbr2
          (Computable.cond (Primrec.eq.decide.comp htag (Primrec.const 3)).to_comp hbr3.to_comp
            (Computable.cond (Primrec.eq.decide.comp htag (Primrec.const 4)).to_comp hbr4.to_comp
              (Computable.const false)))))).of_eq fun q ↦ by
      dsimp only [formStepBool]
      by_cases h0 : q.1.length.unpair.1 = 0
      · simp [h0]
      · by_cases h1 : q.1.length.unpair.1 = 1
        · simp [h1]
        · by_cases h2 : q.1.length.unpair.1 = 2
          · simp [h2]
          · by_cases h3 : q.1.length.unpair.1 = 3
            · simp [h3]
            · by_cases h4 : q.1.length.unpair.1 = 4
              · simp [h4]
              · simp [h0, h1, h2, h3, h4]
  let rowFn : ℕ × List (List Bool) → List Bool := fun q ↦
    (List.range (q.1 + 1)).map (fun k ↦ formStepBool isT isR q.2 k)
  have hRow : Computable rowFn :=
    Computable.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)).to_comp
      (hCell.comp ((Computable.snd.comp Computable.fst).pair Computable.snd)).to₂
  let recRows (W : ℕ) : ℕ → List (List Bool) :=
    Nat.rec (motive := fun _ ↦ List (List Bool)) [] (fun _ acc ↦ acc ++ [rowFn (W, acc)])
  let tblFixed : ℕ × ℕ → List (List Bool) := fun p ↦ recRows (p.1 + p.2) p.2
  have hTblFixed : Computable tblFixed :=
    computable_nat_rec Computable.snd (Computable.const [])
      (Primrec.list_concat.to_comp.comp
        (Computable.snd.comp Computable.snd)
        (hRow.comp
          ((Primrec.nat_add.to_comp.comp
            (Computable.fst.comp Computable.fst)
            (Computable.snd.comp Computable.fst)).pair
            (Computable.snd.comp Computable.snd)))).to₂
  have hFixedSpec : ∀ W s : ℕ, s ≤ W →
      (recRows W s).length = s ∧
      ∀ m < s,
        ((recRows W s).getD m []).length = W + 1 ∧
        ∀ k ≤ W - m,
          ((recRows W s).getD m []).getD k false = true ↔
            isBoundedFormulaCode L k m := by
    intro W s hsW
    induction s with
    | zero => exact ⟨rfl, fun _ hm ↦ (Nat.not_lt_zero _ hm).elim⟩
    | succ s ih =>
      obtain ⟨hlen, hspec⟩ := ih (Nat.le_of_succ_le hsW)
      let prev := recRows W s
      have hlen_prev : prev.length = s := hlen
      have hrec_succ : recRows W (s + 1) = prev ++ [rowFn (W, prev)] := rfl
      rw [hrec_succ]
      refine ⟨by simp [hlen_prev], fun m hm ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
      · have hlt' : m < prev.length := by rw [hlen_prev]; exact hlt
        have hget : (prev ++ [rowFn (W, prev)]).getD m [] = prev.getD m [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt',
            ← List.getD_eq_getElem?_getD]
        rw [hget]
        exact hspec m hlt
      · have hget : (prev ++ [rowFn (W, prev)]).getD m [] = rowFn (W, prev) := by
          rw [← hlen_prev]
          simp [List.getD_eq_getElem?_getD]
        rw [hget]
        refine ⟨by simp [rowFn], fun k hkW ↦ ?_⟩
        have hk_lt : k < W + 1 := by omega
        have hk_get : (rowFn (W, prev)).getD k false = formStepBool isT isR prev k := by
          simp [rowFn, List.getD_eq_getElem?_getD, hk_lt]
        rw [hk_get]
        dsimp only [formStepBool]
        rw [hlen_prev]
        split_ifs with h0 h1 h2 h3 h4
        · simp only [decide_eq_true_eq, isBoundedFormulaCode]
          refine ⟨fun hp0 ↦ ⟨⊥, ?_⟩, fun ⟨φ, hφ⟩ ↦ ?_⟩
          · rw [encodeBoundedFormula_falsum, falsumCode, ← Nat.pair_unpair m, h0, hp0]
          · cases φ with
            | falsum =>
              simpa [encodeBoundedFormula, falsumCode] using
                congrArg (fun z ↦ z.unpair.2) hφ.symm
            | _ =>
              have htag := congrArg (fun z ↦ z.unpair.1) hφ
              simp [encodeBoundedFormula, equalCode, relCode, impCode, allCode, h0] at htag
        · simp only [Bool.and_eq_true, hisT_iff, isBoundedFormulaCode, isTermCode]
          constructor
          · rintro ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
            refine ⟨t₁.bdEqual t₂, ?_⟩
            rw [encodeBoundedFormula_bdEqual, equalCode, ht₁, ht₂, Nat.pair_unpair, ← h1,
              Nat.pair_unpair]
          · rintro ⟨φ, hφ⟩
            cases φ with
            | equal t₁ t₂ =>
              dsimp only [encodeBoundedFormula, equalCode] at hφ
              have hp := congrArg (fun z ↦ z.unpair.2) hφ
              simp only [Nat.unpair_pair] at hp
              exact ⟨⟨t₁, by simpa using congrArg (fun z ↦ z.unpair.1) hp⟩,
                ⟨t₂, by simpa using congrArg (fun z ↦ z.unpair.2) hp⟩⟩
            | _ =>
              have htag := congrArg (fun z ↦ z.unpair.1) hφ
              simp [encodeBoundedFormula, falsumCode, relCode, impCode, allCode, h1] at htag
        · simp only [Bool.and_eq_true, hisR_iff, decide_eq_true_eq, List.all_eq_true, hisT_iff,
            isBoundedFormulaCode, isTermCode]
          constructor
          · rintro ⟨⟨⟨R, hR⟩, hlen_l⟩, hall_l⟩
            let ar := m.unpair.2.unpair.1.unpair.1
            let l := Denumerable.ofNat (List ℕ) m.unpair.2.unpair.2
            have hmem : ∀ i : Fin ar, l[i.val]'(by rw [hlen_l]; exact i.isLt) ∈ l :=
              fun i ↦ List.getElem_mem (by rw [hlen_l]; exact i.isLt)
            choose ts hts using fun i : Fin ar ↦ hall_l _ (hmem i)
            refine ⟨Relations.boundedFormula R ts, ?_⟩
            rw [encodeBoundedFormula_rel, hR]
            have hlist : (List.ofFn fun i ↦ encodeTerm (ts i)) = l :=
              List.ext_getElem (by rw [List.length_ofFn, hlen_l]) fun i hi₁ _ ↦ by
                rw [List.getElem_ofFn, hts ⟨i, by simpa using hi₁⟩]
            rw [hlist, Denumerable.encode_ofNat]
            dsimp only [relCode]
            rw [Nat.pair_unpair, Nat.pair_unpair, ← h2, Nat.pair_unpair]
          · rintro ⟨φ, hφ⟩
            cases φ with
            | @rel _ ar R ts =>
              dsimp only [encodeBoundedFormula, relCode] at hφ
              have hpay := congrArg (fun z ↦ z.unpair.2) hφ
              simp only [Nat.unpair_pair] at hpay
              have hkc := congrArg (fun z ↦ z.unpair.1) hpay
              have hargs := congrArg (fun z ↦ z.unpair.2) hpay
              simp only [Nat.unpair_pair] at hkc hargs
              have har : ar = m.unpair.2.unpair.1.unpair.1 := by
                simpa using congrArg (fun z ↦ z.unpair.1) hkc
              have hrc : ComputableLanguage.encodeRel R = m.unpair.2.unpair.1.unpair.2 := by
                simpa using congrArg (fun z ↦ z.unpair.2) hkc
              subst har
              refine ⟨⟨⟨R, hrc⟩, ?_⟩, ?_⟩
              · rw [← hargs, Denumerable.ofNat_encode, List.length_ofFn]
              · intro ci hci
                rw [← hargs, Denumerable.ofNat_encode, List.mem_ofFn] at hci
                obtain ⟨i, rfl⟩ := hci
                exact ⟨ts i, rfl⟩
            | _ =>
              have htag := congrArg (fun z ↦ z.unpair.1) hφ
              simp [encodeBoundedFormula, falsumCode, equalCode, impCode, allCode, h2] at htag
        · have hc1_lt : m.unpair.2.unpair.1 < m := by
            have hpay_lt : m.unpair.2 < m := by
              conv_rhs => rw [← Nat.pair_unpair m, h3]
              exact lt_pair_of_pos_left (by decide)
            have hle : m.unpair.2.unpair.1 ≤ m.unpair.2 := by
              simpa only [Nat.pair_unpair] using
                Nat.left_le_pair m.unpair.2.unpair.1 m.unpair.2.unpair.2
            exact lt_of_le_of_lt hle hpay_lt
          have hc2_lt : m.unpair.2.unpair.2 < m := by
            have hpay_lt : m.unpair.2 < m := by
              conv_rhs => rw [← Nat.pair_unpair m, h3]
              exact lt_pair_of_pos_left (by decide)
            have hle : m.unpair.2.unpair.2 ≤ m.unpair.2 := by
              simpa only [Nat.pair_unpair] using
                Nat.right_le_pair m.unpair.2.unpair.1 m.unpair.2.unpair.2
            exact lt_of_le_of_lt hle hpay_lt
          rw [Bool.and_eq_true,
            (hspec _ hc1_lt).2 k (by omega),
            (hspec _ hc2_lt).2 k (by omega)]
          simp only [isBoundedFormulaCode]
          constructor
          · rintro ⟨⟨φ₁, hφ₁⟩, ⟨φ₂, hφ₂⟩⟩
            refine ⟨φ₁.imp φ₂, ?_⟩
            rw [encodeBoundedFormula_imp, impCode, hφ₁, hφ₂, Nat.pair_unpair, ← h3,
              Nat.pair_unpair]
          · rintro ⟨φ, hφ⟩
            cases φ with
            | imp φ₁ φ₂ =>
              rw [encodeBoundedFormula_imp, impCode] at hφ
              have hp := congrArg (fun z ↦ z.unpair.2) hφ
              simp only [Nat.unpair_pair] at hp
              exact ⟨⟨φ₁, by simpa using congrArg (fun z ↦ z.unpair.1) hp⟩,
                ⟨φ₂, by simpa using congrArg (fun z ↦ z.unpair.2) hp⟩⟩
            | _ =>
              have htag := congrArg (fun z ↦ z.unpair.1) hφ
              simp [encodeBoundedFormula, falsumCode, equalCode, relCode, allCode, h3] at htag
        · have hc_lt : m.unpair.2 < m := by
            conv_rhs => rw [← Nat.pair_unpair m, h4]
            exact lt_pair_of_pos_left (by decide)
          rw [(hspec _ hc_lt).2 (k + 1) (by omega)]
          simp only [isBoundedFormulaCode]
          constructor
          · rintro ⟨φ₀, hφ₀⟩
            refine ⟨φ₀.all, ?_⟩
            rw [encodeBoundedFormula_all, allCode, hφ₀, ← h4, Nat.pair_unpair]
          · rintro ⟨φ, hφ⟩
            cases φ with
            | all φ₀ =>
              rw [encodeBoundedFormula_all, allCode] at hφ
              exact ⟨φ₀, by simpa using congrArg (fun z ↦ z.unpair.2) hφ⟩
            | _ =>
              have htag := congrArg (fun z ↦ z.unpair.1) hφ
              simp [encodeBoundedFormula, falsumCode, equalCode, relCode, impCode, h4] at htag
        · simp only [false_iff, isBoundedFormulaCode, not_exists]
          rintro (_ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩) hφ
          · exact h0 (by simpa [encodeBoundedFormula, falsumCode] using
              (congrArg (fun z ↦ z.unpair.1) hφ).symm)
          · exact h1 (by simpa [encodeBoundedFormula, equalCode] using
              (congrArg (fun z ↦ z.unpair.1) hφ).symm)
          · exact h2 (by simpa [encodeBoundedFormula, relCode] using
              (congrArg (fun z ↦ z.unpair.1) hφ).symm)
          · exact h3 (by simpa [encodeBoundedFormula, impCode] using
              (congrArg (fun z ↦ z.unpair.1) hφ).symm)
          · exact h4 (by simpa [encodeBoundedFormula, allCode] using
              (congrArg (fun z ↦ z.unpair.1) hφ).symm)
  let tblOut : ℕ × ℕ → List (List Bool) := fun p ↦
    (tblFixed p).map (fun row ↦ row.take (p.1 + 1))
  have hTblOut : Computable tblOut :=
    Computable.list_map hTblFixed
      (Primrec.list_take.to_comp.comp
        (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)).to_comp Computable.snd).to₂
  refine ⟨tblOut, hTblOut, fun K n ↦ ?_⟩
  obtain ⟨hlen, hspec⟩ := hFixedSpec (K + n) n (Nat.le_add_left n K)
  have htbl_eq : tblFixed (K, n) = recRows (K + n) n := rfl
  refine ⟨by simp [tblOut, htbl_eq, hlen], fun m hm ↦ ?_⟩
  have hm_len : m < (tblFixed (K, n)).length := by rw [htbl_eq, hlen]; exact hm
  obtain ⟨hrow_len, hrow_spec⟩ := hspec m hm
  have hget_map : (tblOut (K, n)).getD m [] = ((tblFixed (K, n)).getD m []).take (K + 1) := by
    simp [tblOut, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_len]
  rw [hget_map]
  refine ⟨by rw [List.length_take, htbl_eq, hrow_len]; omega, fun k hkK ↦ ?_⟩
  have hk_take : (((tblFixed (K, n)).getD m []).take (K + 1)).getD k false =
      ((tblFixed (K, n)).getD m []).getD k false := by
    have hk_lt1 : k < K + 1 := Nat.lt_succ_of_le hkK
    simp [List.getD_eq_getElem?_getD, hk_lt1]
  rw [hk_take, htbl_eq]
  exact hrow_spec k (by omega)

/-- `isBoundedFormulaCode L` is a computable predicate on `(k, c) : ℕ × ℕ`. -/
theorem computablePred_isBoundedFormulaCode (L : _root_.FirstOrder.Language.{0, 0})
    [ComputableLanguage L] :
    ComputablePred fun p : ℕ × ℕ ↦ isBoundedFormulaCode L p.1 p.2 := by
  classical
  obtain ⟨tblFn, htbl, hspec⟩ := computable_formTable L
  have hfn : Computable fun p : ℕ × ℕ ↦
      ((tblFn (p.1, p.2 + 1)).getD p.2 []).getD p.1 false :=
    (Primrec.list_getD false).to_comp.comp
      ((Primrec.list_getD []).to_comp.comp
        (htbl.comp (Computable.fst.pair (Computable.succ.comp Computable.snd))) Computable.snd)
      Computable.fst
  exact (Computable.computablePred (p := fun p : ℕ × ℕ ↦
      ((tblFn (p.1, p.2 + 1)).getD p.2 []).getD p.1 false = true) hfn).of_eq
    fun p ↦ (hspec p.1 (p.2 + 1)).2 p.2 (Nat.lt_succ_self p.2) |>.2 p.1 le_rfl

/-- Predicate asserting that `c` is the Gödel code of some sentence `A : L.Sentence`. -/
def isSentenceCode (L : _root_.FirstOrder.Language.{0, 0}) [ComputableLanguage L] (c : ℕ) : Prop :=
  ∃ A : L.Sentence, encodeSentence A = c

/-- Characterization of `isSentenceCode`. -/
theorem isSentenceCode_iff {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    (c : ℕ) :
    isSentenceCode L c ↔ ∃ A : L.Sentence, encodeSentence A = c :=
  Iff.rfl

/-- `isSentenceCode L` is a computable predicate on `ℕ`. -/
theorem computablePred_isSentenceCode (L : _root_.FirstOrder.Language.{0, 0})
    [ComputableLanguage L] :
    ComputablePred (isSentenceCode L) :=
  (ComputablePred.computable_of_manyOneReducible
    (ManyOneReducible.mk _ ((Computable.const 0).pair Computable.id))
    (computablePred_isBoundedFormulaCode L)).of_eq fun _ ↦ Iff.rfl

/-! ### 4. Primitive Recursive Code-Level Bound-Variable Instantiation -/

private def substTerm1Step (tCode : ℕ) (tbl : List ℕ) : ℕ :=
  let m := tbl.length
  let tag := m.unpair.1
  let pay := m.unpair.2
  if tag = 0 then
    if pay = 1 then tCode
    else if pay % 2 = 1 then varCode (pay - 2)
    else m
  else if tag = 1 then
    let kc := pay.unpair.1
    let args := pay.unpair.2
    funcCode kc.unpair.1 kc.unpair.2
      (Encodable.encode ((Denumerable.ofNat (List ℕ) args).map fun ci ↦ tbl.getD ci 0))
  else m

private def substTerm1Table (tCode n : ℕ) : List ℕ :=
  Nat.rec [] (fun _ acc ↦ acc ++ [substTerm1Step tCode acc]) n

/-- Code-level substitution of a closed-term code `tCode` for bound variable `0` (shifting higher
bound variables `j + 1 ↦ j`) inside a term code `sCode`. -/
def substTerm1Code (tCode sCode : ℕ) : ℕ :=
  (substTerm1Table tCode (sCode + 1)).getD sCode 0

private lemma primrec₂_substTerm1Table : Primrec₂ substTerm1Table := by
  have hStep : Primrec fun q : ℕ × List ℕ ↦ substTerm1Step q.1 q.2 := by
    let mOf : ℕ × List ℕ → ℕ := fun q ↦ q.2.length
    have hm : Primrec mOf := Primrec.list_length.comp Primrec.snd
    have htag := Primrec.fst.comp (Primrec.unpair.comp hm)
    have hpay := Primrec.snd.comp (Primrec.unpair.comp hm)
    have hkc := Primrec.fst.comp (Primrec.unpair.comp hpay)
    have hargs := Primrec.snd.comp (Primrec.unpair.comp hpay)
    have hbr0 := Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp hpay (Primrec.const 1)) Primrec.fst
        (Primrec.ite
          (Primrec.eq.comp (Primrec.nat_mod.comp hpay (Primrec.const 2)) (Primrec.const 1))
          (primrec_varCode.comp (Primrec.nat_sub.comp hpay (Primrec.const 2))) hm))
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
        (primrec_funcCode.comp
          (((Primrec.fst.comp (Primrec.unpair.comp hkc)).pair
            (Primrec.snd.comp (Primrec.unpair.comp hkc))).pair
            (Primrec.encode.comp
              (Primrec.list_map ((Primrec.ofNat (List ℕ)).comp hargs)
                ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂))))
        hm)
    exact hbr0.of_eq fun ⟨_, _⟩ ↦ rfl
  exact (Primrec.nat_rec' Primrec.snd (Primrec.const [])
    (Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd)
      (hStep.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd)))).to₂).to₂

/-- `substTerm1Code` is binary primitive recursive. -/
theorem primrec₂_substTerm1Code : Primrec₂ substTerm1Code :=
  ((Primrec.list_getD 0).comp
    (primrec₂_substTerm1Table.comp Primrec.fst (Primrec.succ.comp Primrec.snd)) Primrec.snd).to₂

private lemma substTerm1Table_spec (tCode n : ℕ) :
    (substTerm1Table tCode n).length = n ∧
      ∀ m < n, (substTerm1Table tCode n).getD m 0 = substTerm1Code tCode m := by
  have hprefix : ∀ a b : ℕ, a ≤ b →
      ∀ m < a, (substTerm1Table tCode b).getD m 0 = (substTerm1Table tCode a).getD m 0 := by
    have hlen_all : ∀ k : ℕ, (substTerm1Table tCode k).length = k := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => change (substTerm1Table tCode k ++ [_]).length = k + 1; simp [ih]
    intro a b hab
    induction hab with
    | refl => intro _ _; rfl
    | @step b' hab ih =>
      intro m hm
      have hmb' : m < (substTerm1Table tCode b').length := by
        rw [hlen_all]; exact lt_of_lt_of_le hm hab
      change (substTerm1Table tCode b' ++ [_]).getD m 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hmb', ← List.getD_eq_getElem?_getD]
      exact ih m hm
  refine ⟨by
    induction n with
    | zero => rfl
    | succ n ih => change (substTerm1Table tCode n ++ [_]).length = n + 1; simp [ih],
    fun m hm ↦ hprefix (m + 1) n hm m (Nat.lt_succ_self m)⟩

private lemma substTerm1Code_step (tCode m : ℕ) :
    substTerm1Code tCode m =
      if m.unpair.1 = 0 then
        if m.unpair.2 = 1 then tCode
        else if m.unpair.2 % 2 = 1 then varCode (m.unpair.2 - 2)
        else m
      else if m.unpair.1 = 1 then
        funcCode m.unpair.2.unpair.1.unpair.1 m.unpair.2.unpair.1.unpair.2
          (Encodable.encode ((Denumerable.ofNat (List ℕ) m.unpair.2.unpair.2).map fun ci ↦
            substTerm1Code tCode ci))
      else m := by
  obtain ⟨hlen, hspec⟩ := substTerm1Table_spec tCode m
  have hget : substTerm1Code tCode m = substTerm1Step tCode (substTerm1Table tCode m) := by
    change (substTerm1Table tCode m ++ [substTerm1Step tCode (substTerm1Table tCode m)]).getD m 0 =
      _
    simp [List.getD_eq_getElem?_getD, hlen]
  rw [hget]
  dsimp only [substTerm1Step]
  rw [hlen]
  split_ifs with h0 _ _ h1
  · rfl
  · rfl
  · rfl
  · congr 2
    refine List.map_congr_left fun ci hci ↦ hspec ci ?_
    have h1' : ci < m.unpair.2.unpair.2 := mem_ofNat_list_lt hci
    have h2' : m.unpair.2.unpair.2 ≤ m.unpair.2 := by
      simpa only [Nat.pair_unpair] using Nat.right_le_pair m.unpair.2.unpair.1 m.unpair.2.unpair.2
    have h3' : m.unpair.2 < m := by
      conv_rhs => rw [← Nat.pair_unpair m, h1]
      exact lt_pair_of_pos_left Nat.one_pos
    omega
  · rfl

private def substForm1Step (tCode : ℕ) (tbl : List ℕ) : ℕ :=
  let m := tbl.length
  let tag := m.unpair.1
  let pay := m.unpair.2
  if tag = 0 then falsumCode
  else if tag = 1 then
    equalCode (substTerm1Code tCode pay.unpair.1) (substTerm1Code tCode pay.unpair.2)
  else if tag = 2 then
    relCode pay.unpair.1.unpair.1 pay.unpair.1.unpair.2
      (Encodable.encode ((Denumerable.ofNat (List ℕ) pay.unpair.2).map (substTerm1Code tCode)))
  else if tag = 3 then
    impCode (tbl.getD pay.unpair.1 0) (tbl.getD pay.unpair.2 0)
  else if tag = 4 then
    allCode (tbl.getD pay 0)
  else m

private def substForm1Table (tCode n : ℕ) : List ℕ :=
  Nat.rec [] (fun _ acc ↦ acc ++ [substForm1Step tCode acc]) n

/-- Code-level instantiation of a unary bounded formula code `bCode` at a closed-term code
`tCode`. -/
def substBound1Code (bCode tCode : ℕ) : ℕ :=
  (substForm1Table tCode (bCode + 1)).getD bCode 0

private lemma primrec₂_substForm1Table : Primrec₂ substForm1Table := by
  have hStep : Primrec fun q : ℕ × List ℕ ↦ substForm1Step q.1 q.2 := by
    let mOf : ℕ × List ℕ → ℕ := fun q ↦ q.2.length
    have hm : Primrec mOf := Primrec.list_length.comp Primrec.snd
    have htag := Primrec.fst.comp (Primrec.unpair.comp hm)
    have hpay := Primrec.snd.comp (Primrec.unpair.comp hm)
    have hkc := Primrec.fst.comp (Primrec.unpair.comp hpay)
    have hargs := Primrec.snd.comp (Primrec.unpair.comp hpay)
    have hbr1 := primrec₂_equalCode.comp
      (primrec₂_substTerm1Code.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp hpay)))
      (primrec₂_substTerm1Code.comp Primrec.fst (Primrec.snd.comp (Primrec.unpair.comp hpay)))
    have hmap := Primrec.list_map ((Primrec.ofNat (List ℕ)).comp hargs)
      (primrec₂_substTerm1Code.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    have hbr2 := primrec_relCode.comp
      (((Primrec.fst.comp (Primrec.unpair.comp hkc)).pair
        (Primrec.snd.comp (Primrec.unpair.comp hkc))).pair
        (Primrec.encode.comp hmap))
    have hbr3 := primrec₂_impCode.comp
      ((Primrec.list_getD 0).comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hpay)))
      ((Primrec.list_getD 0).comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hpay)))
    have hbr4 := primrec_allCode.comp ((Primrec.list_getD 0).comp Primrec.snd hpay)
    exact (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (Primrec.const falsumCode)
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hbr1
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hbr2
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hbr3
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hbr4 hm))))).of_eq
      fun ⟨_, _⟩ ↦ rfl
  exact (Primrec.nat_rec' Primrec.snd (Primrec.const [])
    (Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd)
      (hStep.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd)))).to₂).to₂

/-- `substBound1Code` is binary primitive recursive. -/
theorem primrec₂_substBound1Code : Primrec₂ substBound1Code :=
  ((Primrec.list_getD 0).comp
    (primrec₂_substForm1Table.comp Primrec.snd (Primrec.succ.comp Primrec.fst)) Primrec.fst).to₂

private lemma substBound1Code_step (m tCode : ℕ) :
    substBound1Code m tCode =
      if m.unpair.1 = 0 then falsumCode
      else if m.unpair.1 = 1 then
        equalCode (substTerm1Code tCode m.unpair.2.unpair.1)
          (substTerm1Code tCode m.unpair.2.unpair.2)
      else if m.unpair.1 = 2 then
        relCode m.unpair.2.unpair.1.unpair.1 m.unpair.2.unpair.1.unpair.2
          (Encodable.encode
            ((Denumerable.ofNat (List ℕ) m.unpair.2.unpair.2).map (substTerm1Code tCode)))
      else if m.unpair.1 = 3 then
        impCode (substBound1Code m.unpair.2.unpair.1 tCode)
          (substBound1Code m.unpair.2.unpair.2 tCode)
      else if m.unpair.1 = 4 then
        allCode (substBound1Code m.unpair.2 tCode)
      else m := by
  have hlen_all : ∀ k : ℕ, (substForm1Table tCode k).length = k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => change (substForm1Table tCode k ++ [_]).length = k + 1; simp [ih]
  have hprefix : ∀ a b : ℕ, a ≤ b →
      ∀ i < a, (substForm1Table tCode b).getD i 0 = (substForm1Table tCode a).getD i 0 := by
    intro a b hab
    induction hab with
    | refl => intro _ _; rfl
    | @step b' hab ih =>
      intro i hi
      have hib' : i < (substForm1Table tCode b').length := by
        rw [hlen_all]; exact lt_of_lt_of_le hi hab
      change (substForm1Table tCode b' ++ [_]).getD i 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hib', ← List.getD_eq_getElem?_getD]
      exact ih i hi
  have hget : substBound1Code m tCode = substForm1Step tCode (substForm1Table tCode m) := by
    change (substForm1Table tCode m ++ [substForm1Step tCode (substForm1Table tCode m)]).getD m 0 =
      _
    simp [List.getD_eq_getElem?_getD, hlen_all m]
  rw [hget]
  dsimp only [substForm1Step]
  rw [hlen_all m]
  split_ifs with h0 h1 h2 h3 h4
  · rfl
  · rfl
  · rfl
  · have hc1 : m.unpair.2.unpair.1 < m := by
      have hp : m.unpair.2 < m := by
        conv_rhs => rw [← Nat.pair_unpair m, h3]
        exact lt_pair_of_pos_left (by decide)
      have hle : m.unpair.2.unpair.1 ≤ m.unpair.2 := by
        simpa only [Nat.pair_unpair] using
          Nat.left_le_pair m.unpair.2.unpair.1 m.unpair.2.unpair.2
      exact lt_of_le_of_lt hle hp
    have hc2 : m.unpair.2.unpair.2 < m := by
      have hp : m.unpair.2 < m := by
        conv_rhs => rw [← Nat.pair_unpair m, h3]
        exact lt_pair_of_pos_left (by decide)
      have hle : m.unpair.2.unpair.2 ≤ m.unpair.2 := by
        simpa only [Nat.pair_unpair] using
          Nat.right_le_pair m.unpair.2.unpair.1 m.unpair.2.unpair.2
      exact lt_of_le_of_lt hle hp
    rw [hprefix (m.unpair.2.unpair.1 + 1) m hc1 _ (Nat.lt_succ_self _),
      hprefix (m.unpair.2.unpair.2 + 1) m hc2 _ (Nat.lt_succ_self _)]
    rfl
  · have hc : m.unpair.2 < m := by
      conv_rhs => rw [← Nat.pair_unpair m, h4]
      exact lt_pair_of_pos_left (by decide)
    rw [hprefix (m.unpair.2 + 1) m hc _ (Nat.lt_succ_self _)]
    rfl
  · rfl

private lemma encodeTerm_relabel_empty {L : _root_.FirstOrder.Language.{0, 0}}
    [ComputableLanguage L] {β : Type*} [Encodable β] (t : L.Term Empty) (g : Empty → β) :
    encodeTerm (t.relabel g) = encodeTerm t := by
  induction t with
  | var e => exact e.elim
  | func f ts ih => simp only [Term.relabel, encodeTerm_func, ih]

private lemma zero_lt_one_add (d : ℕ) : 0 < 1 + d := by omega

private lemma substTerm1Code_eq_encodeTerm {L : _root_.FirstOrder.Language.{0, 0}}
    [ComputableLanguage L] {d : ℕ} (t : L.Term Empty) (s : L.Term (Empty ⊕ Fin (1 + d)))
    (σ : Fin (1 + d) → L.Term (Empty ⊕ Fin d))
    (hσ0 : σ ⟨0, zero_lt_one_add d⟩ = t.relabel Empty.elim)
    (hσS : ∀ (i : Fin (1 + d)) (hi : 0 < i.val),
      σ i = Term.var (Sum.inr ⟨i.val - 1, by omega⟩)) :
    substTerm1Code (encodeTerm t) (encodeTerm s) =
      encodeTerm (s.subst (Sum.elim (fun e : Empty ↦ e.elim) σ)) := by
  induction s with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · rw [encodeTerm_var, substTerm1Code_step]
      dsimp only [varCode]
      simp only [Nat.unpair_pair, ↓reduceIte, Encodable.encode_inr]
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · have hi_eq : i = ⟨0, zero_lt_one_add d⟩ := Fin.ext hi0
        subst hi_eq
        have henc0 : Encodable.encode (⟨0, zero_lt_one_add d⟩ : Fin (1 + d)) = 0 := rfl
        rw [henc0]
        simp only [Nat.mul_zero, Nat.zero_add, ↓reduceIte, Term.subst, Sum.elim_inr, hσ0,
          encodeTerm_relabel_empty]
      · have hne1 : 2 * (Encodable.encode i) + 1 ≠ 1 := by
          change 2 * i.val + 1 ≠ 1
          omega
        have hmod : (2 * (Encodable.encode i) + 1) % 2 = 1 := by
          change (2 * i.val + 1) % 2 = 1
          omega
        simp only [hne1, ↓reduceIte, hmod, Term.subst, Sum.elim_inr, hσS i hipos, encodeTerm_var,
          varCode, Encodable.encode_inr]
        congr 1
        change (2 * i.val + 1) - 2 = 2 * (i.val - 1) + 1
        omega
  | func f ts ih =>
    rw [encodeTerm_func, substTerm1Code_step]
    dsimp only [funcCode]
    simp only [Nat.unpair_pair, Nat.one_ne_zero, ↓reduceIte, Denumerable.ofNat_encode,
      List.map_ofFn]
    simp only [Term.subst, encodeTerm_func, funcCode, Function.comp_def, ih]

private lemma substBound1Code_eq_aux {L : _root_.FirstOrder.Language.{0, 0}} [ComputableLanguage L]
    (t : L.Term Empty) :
    ∀ {m d : ℕ} (hm : m = 1 + d) (φ : L.BoundedFormula Empty m)
      (σ : Fin m → L.Term (Empty ⊕ Fin d))
      (_ : ∀ i : Fin m, i.val = 0 → σ i = t.relabel Empty.elim)
      (_ : ∀ (i : Fin m) (hi : 0 < i.val), σ i = Term.var (Sum.inr ⟨i.val - 1, by omega⟩)),
      substBound1Code (encodeBoundedFormula φ) (encodeTerm t) =
        encodeBoundedFormula (BoundedFormula.substBound φ σ) := by
  intro m d hm φ
  induction φ generalizing d with
  | falsum =>
    intro σ _ _
    change substBound1Code (encodeBoundedFormula ⊥) (encodeTerm t) =
      encodeBoundedFormula (BoundedFormula.substBound ⊥ σ)
    rw [BoundedFormula.substBound_falsum, encodeBoundedFormula_falsum, substBound1Code_step]
    simp [falsumCode]
  | equal t₁ t₂ =>
    intro σ h0 hS; subst hm
    have hfun : (Sum.elim (fun e : Empty ↦ e.elim) σ :
        Empty ⊕ Fin (1 + d) → L.Term (Empty ⊕ Fin d)) =
        Sum.elim (fun a ↦ Term.var (Sum.inl a)) σ :=
      funext fun | .inl e => e.elim | .inr _ => rfl
    change substBound1Code (encodeBoundedFormula (t₁.bdEqual t₂)) (encodeTerm t) =
      encodeBoundedFormula (BoundedFormula.substBound (t₁.bdEqual t₂) σ)
    rw [BoundedFormula.substBound_equal, encodeBoundedFormula_bdEqual,
      encodeBoundedFormula_bdEqual, substBound1Code_step]
    dsimp only [equalCode]
    simp only [Nat.unpair_pair, Nat.one_ne_zero, ↓reduceIte]
    rw [substTerm1Code_eq_encodeTerm t t₁ σ (h0 _ rfl) hS,
      substTerm1Code_eq_encodeTerm t t₂ σ (h0 _ rfl) hS, hfun]
  | rel R ts =>
    intro σ h0 hS; subst hm
    have hfun : (Sum.elim (fun e : Empty ↦ e.elim) σ :
        Empty ⊕ Fin (1 + d) → L.Term (Empty ⊕ Fin d)) =
        Sum.elim (fun a ↦ Term.var (Sum.inl a)) σ :=
      funext fun | .inl e => e.elim | .inr _ => rfl
    rw [BoundedFormula.substBound_raw_rel, encodeBoundedFormula_raw_rel,
      encodeBoundedFormula_raw_rel, substBound1Code_step]
    dsimp only [relCode]
    simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      Denumerable.ofNat_encode, List.map_ofFn, Function.comp_def]
    congr 3
    refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    simp only [List.getElem_ofFn]
    rw [substTerm1Code_eq_encodeTerm t (ts ⟨i, by simpa using hi₁⟩) σ (h0 _ rfl) hS, hfun]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro σ h0 hS
    rw [encodeBoundedFormula_imp, substBound1Code_step]
    dsimp only [impCode]
    simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      (by decide : (3 : ℕ) ≠ 2), ↓reduceIte, BoundedFormula.substBound_imp,
      encodeBoundedFormula_imp, impCode]
    rw [ih₁ hm σ h0 hS, ih₂ hm σ h0 hS]
  | @all k' φ₀ ih =>
    intro σ h0 hS
    rw [encodeBoundedFormula_all, substBound1Code_step]
    dsimp only [allCode]
    simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      (by decide : (4 : ℕ) ≠ 2), (by decide : (4 : ℕ) ≠ 3), ↓reduceIte,
      BoundedFormula.substBound_all, encodeBoundedFormula_all, allCode]
    congr 1
    refine ih (d := d + 1) (by omega) (BoundedFormula.liftBoundSubst σ) ?_ ?_
    · intro i hi0
      have hi_cast : i = (⟨0, by omega⟩ : Fin k').castSucc := Fin.ext hi0
      rw [hi_cast, BoundedFormula.liftBoundSubst_castSucc, h0 _ rfl, Term.relabel_relabel]
      exact congrArg (fun f : Empty → Empty ⊕ Fin (d + 1) ↦ t.relabel f) (funext fun e ↦ e.elim)
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · intro _
        rw [BoundedFormula.liftBoundSubst_last]
        congr 2; ext; simp [hm]
      · intro hipos
        have hjpos : 0 < j.val := by simpa using hipos
        rw [BoundedFormula.liftBoundSubst_castSucc, hS j hjpos, Term.relabel]; rfl

/-- `substBound1Code` computes the exact sentence Gödel code of instantiating any unary bounded
formula `B : L.BoundedFormula Empty 1` at any closed term `t : L.Term Empty`. -/
@[simp]
theorem substBound1Code_encodeFormula1 {L : _root_.FirstOrder.Language.{0, 0}}
    [ComputableLanguage L] (B : L.BoundedFormula Empty 1) (t : L.Term Empty) :
    substBound1Code (encodeBoundedFormula B) (encodeTerm t) =
      encodeSentence (BoundedFormula.substBound B ![t.relabel Empty.elim]) :=
  substBound1Code_eq_aux t (d := 0) rfl B ![t.relabel Empty.elim]
    (fun i hi ↦ by
      have : i = 0 := Fin.ext hi
      subst this
      rfl)
    (fun i hi ↦ by have := i.isLt; omega)

end Language

end PaperLib.FirstOrder
