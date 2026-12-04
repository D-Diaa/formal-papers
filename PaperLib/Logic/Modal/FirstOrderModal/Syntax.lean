module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Finite.Basic

/-!
# One-Variable First-Order Modal Logic: Syntax, Closures, and Depth

This module defines the syntax of the one-variable fragment $\mathsf{FOM}^1$ of first-order
modal logic over an arbitrary universe-polymorphic predicate-symbol type `P : Type u` under
standard Lean axioms:
- Primitive inductive formulas `FirstOrderModal.Formula` with unary predicate atoms
  `atom p` (representing $p(x)$), truth `top`, negation `neg`, conjunction `and`,
  existential quantification `ex` (representing $\exists x\, \varphi$), and modal possibility
  `dia` (representing $\Diamond \varphi$), with `DecidableEq`, `Repr`, `Inhabited`, and
  `Nontrivial` instances.
- Derived extensional, quantifier, and modal connectives (`bot`, `or`, `imp`, `iff`, `all`,
  `box`, `conjList`, `disjList`, `finsetConj`, `finsetDisj`).
- Atomic predicate signatures `sigSet` and `sig`, single negation `singleNeg`, structural
  subformulas `subformulas`, single-negation closure `singleNegClosure`, formula subclosure
  `subClosure`, closure cardinality `closureSize`, and quantifier/modal subclosures
  `subExClosure` and `subDiaClosure`.
- Modal nesting depth `modalDepth`, syntactic domain-sentence closedness `IsDomainSentence`
  (every atom occurs in the scope of $\exists$), world-closedness `IsWorldClosed` (every atom
  occurs in the scope of $\Diamond$), functorial atom renaming `mapAtoms`, and non-vacuity
  witnesses.

## Main declarations

- `FirstOrderModal.Formula`: primitive inductive formula type of $\mathsf{FOM}^1$.
- `FirstOrderModal.Formula.bot`, `FirstOrderModal.Formula.or`,
  `FirstOrderModal.Formula.imp`, `FirstOrderModal.Formula.iff`,
  `FirstOrderModal.Formula.all`, `FirstOrderModal.Formula.box`,
  `FirstOrderModal.Formula.conjList`, `FirstOrderModal.Formula.disjList`,
  `FirstOrderModal.Formula.finsetConj`, `FirstOrderModal.Formula.finsetDisj`: derived
  connectives and finite conjunctions/disjunctions.
- `FirstOrderModal.Formula.sigSet`, `FirstOrderModal.Formula.sig`,
  `FirstOrderModal.Formula.mem_sigSet_iff_mem_sig`, `FirstOrderModal.Formula.sigSet_finite`:
  predicate signatures.
- `FirstOrderModal.Formula.singleNeg`, `FirstOrderModal.Formula.subformulas`,
  `FirstOrderModal.Formula.singleNegClosure`, `FirstOrderModal.Formula.subClosure`,
  `FirstOrderModal.Formula.closureSize`, `FirstOrderModal.Formula.subExClosure`,
  `FirstOrderModal.Formula.subDiaClosure`: subformula and single-negation closures.
- `FirstOrderModal.Formula.modalDepth`, `FirstOrderModal.Formula.IsDomainSentence`,
  `FirstOrderModal.Formula.IsWorldClosed`, `FirstOrderModal.Formula.mapAtoms`: modal depth,
  syntactic closedness, and atom renaming.
-/

@[expose] public section

universe u v w

namespace FirstOrderModal

/-- Formulas of the one-variable fragment $\mathsf{FOM}^1$ of first-order modal logic over a
predicate-symbol type `P : Type u`, written in bimodal notation where `.atom p` denotes $p(x)$,
`.ex φ` denotes $\exists x\, \varphi$, and `.dia φ` denotes $\Diamond \varphi$. -/
inductive Formula (P : Type u) : Type u where
  /-- Unary predicate atom $p(x)$ for $p : P$. -/
  | atom (p : P) : Formula P
  /-- Verum $\top$. -/
  | top : Formula P
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : Formula P) : Formula P
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : Formula P) : Formula P
  /-- First-order existential quantification $\exists x\, \varphi$. -/
  | ex (φ : Formula P) : Formula P
  /-- Modal possibility $\Diamond \varphi$. -/
  | dia (φ : Formula P) : Formula P
  deriving DecidableEq, Repr

namespace Formula

section Connectives

variable {P : Type u}

/-- Default formula $\top$. -/
instance instInhabited : Inhabited (Formula P) := ⟨.top⟩

/-- Every formula type `Formula P` is nontrivial ($\top \ne \neg \top$). -/
instance instNontrivial : Nontrivial (Formula P) :=
  ⟨⟨.top, .neg .top, nofun⟩⟩

/-- Derived falsum $\bot \coloneqq \neg \top$. -/
def bot : Formula P := .neg .top

/-- Definitional expansion of `Formula.bot`. -/
lemma bot_def : (bot : Formula P) = .neg .top := rfl

/-- Derived disjunction $\varphi \lor \psi \coloneqq \neg(\neg \varphi \land \neg \psi)$. -/
def or (φ ψ : Formula P) : Formula P := .neg (.and (.neg φ) (.neg ψ))

/-- Definitional expansion of `Formula.or`. -/
lemma or_def (φ ψ : Formula P) : φ.or ψ = .neg (.and (.neg φ) (.neg ψ)) := rfl

/-- Derived material implication $\varphi \to \psi \coloneqq \neg(\varphi \land \neg \psi)$. -/
def imp (φ ψ : Formula P) : Formula P := .neg (.and φ (.neg ψ))

/-- Definitional expansion of `Formula.imp`. -/
lemma imp_def (φ ψ : Formula P) : φ.imp ψ = .neg (.and φ (.neg ψ)) := rfl

/-- Derived material biconditional
$\varphi \leftrightarrow \psi \coloneqq (\varphi \to \psi) \land (\psi \to \varphi)$. -/
def iff (φ ψ : Formula P) : Formula P := .and (φ.imp ψ) (ψ.imp φ)

/-- Definitional expansion of `Formula.iff`. -/
lemma iff_def (φ ψ : Formula P) : φ.iff ψ = .and (φ.imp ψ) (ψ.imp φ) := rfl

/-- Derived universal quantification $\forall x\, \varphi \coloneqq \neg \exists x\, \neg \varphi$.
-/
def all (φ : Formula P) : Formula P := .neg (.ex (.neg φ))

/-- Definitional expansion of `Formula.all`. -/
lemma all_def (φ : Formula P) : φ.all = .neg (.ex (.neg φ)) := rfl

/-- Derived necessity modality $\Box \varphi \coloneqq \neg \Diamond \neg \varphi$. -/
def box (φ : Formula P) : Formula P := .neg (.dia (.neg φ))

/-- Definitional expansion of `Formula.box`. -/
lemma box_def (φ : Formula P) : φ.box = .neg (.dia (.neg φ)) := rfl

/-- Finite conjunction $\bigwedge_{\varphi \in l} \varphi$ of a list of formulas, defaulting to
$\top$ on `[]`. -/
def conjList (l : List (Formula P)) : Formula P := l.foldr .and .top

/-- Definitional expansion of `Formula.conjList`. -/
lemma conjList_def (l : List (Formula P)) : conjList l = l.foldr .and .top := rfl

/-- Empty list conjunction `Formula.conjList []` equals $\top$. -/
@[simp, grind =]
theorem conjList_nil : conjList ([] : List (Formula P)) = .top := rfl

/-- Cons clause for `Formula.conjList`. -/
@[simp, grind =]
theorem conjList_cons (φ : Formula P) (l : List (Formula P)) :
    conjList (φ :: l) = .and φ (conjList l) := rfl

/-- Finite disjunction $\bigvee_{\varphi \in l} \varphi$ of a list of formulas, defaulting to
$\bot$ on `[]`. -/
def disjList (l : List (Formula P)) : Formula P := l.foldr .or .bot

/-- Definitional expansion of `Formula.disjList`. -/
lemma disjList_def (l : List (Formula P)) : disjList l = l.foldr .or .bot := rfl

/-- Empty list disjunction `Formula.disjList []` equals $\bot$. -/
@[simp, grind =]
theorem disjList_nil : disjList ([] : List (Formula P)) = bot := rfl

/-- Cons clause for `Formula.disjList`. -/
@[simp, grind =]
theorem disjList_cons (φ : Formula P) (l : List (Formula P)) :
    disjList (φ :: l) = or φ (disjList l) := rfl

/-- Conjunction $\bigwedge_{\varphi \in S} \varphi$ of a finite set of formulas via its canonical
list fold. -/
noncomputable def finsetConj (S : Finset (Formula P)) : Formula P :=
  S.toList.foldr .and .top

/-- Definitional expansion of `Formula.finsetConj`. -/
lemma finsetConj_def (S : Finset (Formula P)) :
    finsetConj S = S.toList.foldr .and .top := rfl

/-- `finsetConj S` equals `conjList S.toList`. -/
theorem finsetConj_eq_conjList (S : Finset (Formula P)) :
    finsetConj S = conjList S.toList := rfl

/-- Empty finite-set conjunction equals $\top$. -/
@[simp, grind =]
theorem finsetConj_empty : finsetConj (∅ : Finset (Formula P)) = .top := by
  simp [finsetConj_def]

/-- Disjunction $\bigvee_{\varphi \in S} \varphi$ of a finite set of formulas via its canonical
list fold. -/
noncomputable def finsetDisj (S : Finset (Formula P)) : Formula P :=
  S.toList.foldr .or .bot

/-- Definitional expansion of `Formula.finsetDisj`. -/
lemma finsetDisj_def (S : Finset (Formula P)) :
    finsetDisj S = S.toList.foldr .or .bot := rfl

/-- `finsetDisj S` equals `disjList S.toList`. -/
theorem finsetDisj_eq_disjList (S : Finset (Formula P)) :
    finsetDisj S = disjList S.toList := rfl

/-- Empty finite-set disjunction equals $\bot$. -/
@[simp, grind =]
theorem finsetDisj_empty : finsetDisj (∅ : Finset (Formula P)) = bot := by
  simp [finsetDisj_def]

end Connectives

section Signatures

variable {P : Type u}

/-- Set $\mathrm{sig}(\varphi) \subseteq P$ of predicate symbols occurring in `φ`. -/
def sigSet : Formula P → Set P
  | .atom p => {p}
  | .top => ∅
  | .neg φ => φ.sigSet
  | .and φ ψ => φ.sigSet ∪ ψ.sigSet
  | .ex φ => φ.sigSet
  | .dia φ => φ.sigSet

/-- Definitional expansion of `Formula.sigSet`. -/
lemma sigSet_def (φ : Formula P) :
    φ.sigSet = match φ with
      | .atom p => {p}
      | .top => ∅
      | .neg ψ => ψ.sigSet
      | .and ψ χ => ψ.sigSet ∪ χ.sigSet
      | .ex ψ => ψ.sigSet
      | .dia ψ => ψ.sigSet := by
  cases φ <;> rfl

/-- Signature set of an atom `.atom p` is `{p}`. -/
@[simp, grind =]
theorem sigSet_atom (p : P) : (atom p).sigSet = {p} := rfl

/-- Signature set of `.top` is empty. -/
@[simp, grind =]
theorem sigSet_top : (top : Formula P).sigSet = ∅ := rfl

/-- Signature set of `.neg φ` equals `φ.sigSet`. -/
@[simp, grind =]
theorem sigSet_neg (φ : Formula P) : φ.neg.sigSet = φ.sigSet := rfl

/-- Signature set of `.and φ ψ` equals `φ.sigSet ∪ ψ.sigSet`. -/
@[simp, grind =]
theorem sigSet_and (φ ψ : Formula P) : (φ.and ψ).sigSet = φ.sigSet ∪ ψ.sigSet := rfl

/-- Signature set of `.ex φ` equals `φ.sigSet`. -/
@[simp, grind =]
theorem sigSet_ex (φ : Formula P) : φ.ex.sigSet = φ.sigSet := rfl

/-- Signature set of `.dia φ` equals `φ.sigSet`. -/
@[simp, grind =]
theorem sigSet_dia (φ : Formula P) : φ.dia.sigSet = φ.sigSet := rfl

/-- Signature set of `bot` is empty. -/
@[simp, grind =]
theorem sigSet_bot : (bot : Formula P).sigSet = ∅ := rfl

/-- Signature set of `φ.or ψ` equals `φ.sigSet ∪ ψ.sigSet`. -/
@[simp, grind =]
theorem sigSet_or (φ ψ : Formula P) : (φ.or ψ).sigSet = φ.sigSet ∪ ψ.sigSet := rfl

/-- Signature set of `φ.imp ψ` equals `φ.sigSet ∪ ψ.sigSet`. -/
@[simp, grind =]
theorem sigSet_imp (φ ψ : Formula P) : (φ.imp ψ).sigSet = φ.sigSet ∪ ψ.sigSet := rfl

/-- Signature set of `φ.iff ψ` equals `φ.sigSet ∪ ψ.sigSet`. -/
@[simp, grind =]
theorem sigSet_iff (φ ψ : Formula P) : (φ.iff ψ).sigSet = φ.sigSet ∪ ψ.sigSet := by
  simp [iff_def, Set.union_comm]

/-- Signature set of `φ.all` equals `φ.sigSet`. -/
@[simp, grind =]
theorem sigSet_all (φ : Formula P) : φ.all.sigSet = φ.sigSet := rfl

/-- Signature set of `φ.box` equals `φ.sigSet`. -/
@[simp, grind =]
theorem sigSet_box (φ : Formula P) : φ.box.sigSet = φ.sigSet := rfl

/-- Membership in `(conjList l).sigSet` characterizes occurrence in a member of `l`. -/
@[simp, grind =]
theorem mem_sigSet_conjList_iff {l : List (Formula P)} {p : P} :
    p ∈ (conjList l).sigSet ↔ ∃ φ ∈ l, p ∈ φ.sigSet := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

/-- Membership in `(disjList l).sigSet` characterizes occurrence in a member of `l`. -/
@[simp, grind =]
theorem mem_sigSet_disjList_iff {l : List (Formula P)} {p : P} :
    p ∈ (disjList l).sigSet ↔ ∃ φ ∈ l, p ∈ φ.sigSet := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

/-- Membership in `(finsetConj S).sigSet` characterizes occurrence in a member of `S`. -/
@[simp, grind =]
theorem mem_sigSet_finsetConj_iff {S : Finset (Formula P)} {p : P} :
    p ∈ (finsetConj S).sigSet ↔ ∃ φ ∈ S, p ∈ φ.sigSet := by
  simp [finsetConj_eq_conjList, Finset.mem_toList]

/-- Membership in `(finsetDisj S).sigSet` characterizes occurrence in a member of `S`. -/
@[simp, grind =]
theorem mem_sigSet_finsetDisj_iff {S : Finset (Formula P)} {p : P} :
    p ∈ (finsetDisj S).sigSet ↔ ∃ φ ∈ S, p ∈ φ.sigSet := by
  simp [finsetDisj_eq_disjList, Finset.mem_toList]

/-- Finite set `φ.sig : Finset P` of predicate symbols occurring in `φ`. -/
def sig [DecidableEq P] : Formula P → Finset P
  | .atom p => {p}
  | .top => ∅
  | .neg φ => φ.sig
  | .and φ ψ => φ.sig ∪ ψ.sig
  | .ex φ => φ.sig
  | .dia φ => φ.sig

/-- Definitional expansion of `Formula.sig`. -/
lemma sig_def [DecidableEq P] (φ : Formula P) :
    φ.sig = match φ with
      | .atom p => {p}
      | .top => ∅
      | .neg ψ => ψ.sig
      | .and ψ χ => ψ.sig ∪ χ.sig
      | .ex ψ => ψ.sig
      | .dia ψ => ψ.sig := by
  cases φ <;> rfl

/-- Signature finset of `.top` is empty. -/
@[simp, grind =]
theorem sig_top [DecidableEq P] : (top : Formula P).sig = ∅ := rfl

/-- Signature finset of `.atom p` is `{p}`. -/
@[simp, grind =]
theorem sig_atom [DecidableEq P] (p : P) : (atom p).sig = {p} := rfl

/-- Signature finset of `.neg φ` equals `φ.sig`. -/
@[simp, grind =]
theorem sig_neg [DecidableEq P] (φ : Formula P) : φ.neg.sig = φ.sig := rfl

/-- Signature finset of `.and φ ψ` equals `φ.sig ∪ ψ.sig`. -/
@[simp, grind =]
theorem sig_and [DecidableEq P] (φ ψ : Formula P) : (φ.and ψ).sig = φ.sig ∪ ψ.sig := rfl

/-- Signature finset of `bot` is empty. -/
@[simp, grind =]
theorem sig_bot [DecidableEq P] : (bot : Formula P).sig = ∅ := rfl

/-- Signature finset of `φ.or ψ` equals `φ.sig ∪ ψ.sig`. -/
@[simp, grind =]
theorem sig_or [DecidableEq P] (φ ψ : Formula P) : (φ.or ψ).sig = φ.sig ∪ ψ.sig := rfl

/-- Signature finset of `φ.imp ψ` equals `φ.sig ∪ ψ.sig`. -/
@[simp, grind =]
theorem sig_imp [DecidableEq P] (φ ψ : Formula P) : (φ.imp ψ).sig = φ.sig ∪ ψ.sig := rfl

/-- Signature finset of `φ.iff ψ` equals `φ.sig ∪ ψ.sig`. -/
@[simp, grind =]
theorem sig_iff [DecidableEq P] (φ ψ : Formula P) : (φ.iff ψ).sig = φ.sig ∪ ψ.sig := by
  simp [iff_def, Finset.union_comm]

/-- Signature finset of `.ex φ` equals `φ.sig`. -/
@[simp, grind =]
theorem sig_ex [DecidableEq P] (φ : Formula P) : φ.ex.sig = φ.sig := rfl

/-- Signature finset of `φ.all` equals `φ.sig`. -/
@[simp, grind =]
theorem sig_all [DecidableEq P] (φ : Formula P) : φ.all.sig = φ.sig := rfl

/-- Signature finset of `.dia φ` equals `φ.sig`. -/
@[simp, grind =]
theorem sig_dia [DecidableEq P] (φ : Formula P) : φ.dia.sig = φ.sig := rfl

/-- Signature finset of `φ.box` equals `φ.sig`. -/
@[simp, grind =]
theorem sig_box [DecidableEq P] (φ : Formula P) : φ.box.sig = φ.sig := rfl

/-- Signature finset of `conjList l`. -/
@[simp, grind =]
theorem sig_conjList [DecidableEq P] (l : List (Formula P)) :
    (conjList l).sig = l.foldr (fun φ acc ↦ φ.sig ∪ acc) ∅ := by
  induction l with
  | nil => rfl
  | cons φ tl ih => simp [ih]

/-- Signature finset of `disjList l`. -/
@[simp, grind =]
theorem sig_disjList [DecidableEq P] (l : List (Formula P)) :
    (disjList l).sig = l.foldr (fun φ acc ↦ φ.sig ∪ acc) ∅ := by
  induction l with
  | nil => rfl
  | cons φ tl ih => simp [ih]

/-- Coercion of `φ.sig` to `Set P` equals `φ.sigSet`. -/
@[simp, grind =]
theorem coe_sig [DecidableEq P] (φ : Formula P) : (φ.sig : Set P) = φ.sigSet := by
  induction φ with
  | atom p => simp
  | top => simp
  | neg φ ih => simp [ih]
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex φ ih => simp [ih]
  | dia φ ih => simp [ih]

/-- Equivalence between membership in `φ.sigSet` and membership in `φ.sig`. -/
theorem mem_sigSet_iff_mem_sig [DecidableEq P] {φ : Formula P} {p : P} :
    p ∈ φ.sigSet ↔ p ∈ φ.sig := by
  rw [← coe_sig]
  rfl

/-- Membership in `(conjList l).sig` characterizes occurrence in a member of `l`. -/
theorem mem_sig_conjList_iff [DecidableEq P] {l : List (Formula P)} {p : P} :
    p ∈ (conjList l).sig ↔ ∃ φ ∈ l, p ∈ φ.sig := by
  simp only [← mem_sigSet_iff_mem_sig, mem_sigSet_conjList_iff]

/-- Membership in `(disjList l).sig` characterizes occurrence in a member of `l`. -/
theorem mem_sig_disjList_iff [DecidableEq P] {l : List (Formula P)} {p : P} :
    p ∈ (disjList l).sig ↔ ∃ φ ∈ l, p ∈ φ.sig := by
  simp only [← mem_sigSet_iff_mem_sig, mem_sigSet_disjList_iff]

/-- Membership in `(finsetConj S).sig` characterizes occurrence in a member of `S`. -/
@[simp, grind =]
theorem mem_sig_finsetConj_iff [DecidableEq P] {S : Finset (Formula P)} {p : P} :
    p ∈ (finsetConj S).sig ↔ ∃ φ ∈ S, p ∈ φ.sig := by
  simp only [← mem_sigSet_iff_mem_sig, mem_sigSet_finsetConj_iff]

/-- Membership in `(finsetDisj S).sig` characterizes occurrence in a member of `S`. -/
@[simp, grind =]
theorem mem_sig_finsetDisj_iff [DecidableEq P] {S : Finset (Formula P)} {p : P} :
    p ∈ (finsetDisj S).sig ↔ ∃ φ ∈ S, p ∈ φ.sig := by
  simp only [← mem_sigSet_iff_mem_sig, mem_sigSet_finsetDisj_iff]

/-- Every formula uses only finitely many predicate symbols (`φ.sigSet.Finite`). -/
theorem sigSet_finite (φ : Formula P) : φ.sigSet.Finite := by
  classical
  rw [← coe_sig]
  exact Finset.finite_toSet φ.sig

end Signatures

section SubformulasAndClosure

variable {P : Type u}

/-- Single negation $\sim \varphi$: strips one leading negation if present, else prepends $\neg$. -/
def singleNeg : Formula P → Formula P
  | .neg χ => χ
  | χ => .neg χ

/-- Definitional expansion of `Formula.singleNeg`. -/
lemma singleNeg_def (φ : Formula P) :
    φ.singleNeg = match φ with | .neg χ => χ | χ => .neg χ := by
  cases φ <;> rfl

/-- Single negation of `.neg χ` is `χ`. -/
@[simp, grind =]
theorem singleNeg_neg (χ : Formula P) : (neg χ).singleNeg = χ := rfl

/-- If `φ` is not a negation, then `φ.singleNeg = .neg φ`. -/
theorem singleNeg_of_not_neg {φ : Formula P} (h : ∀ χ, φ ≠ .neg χ) :
    φ.singleNeg = .neg φ := by
  cases φ with
  | neg χ => exact absurd rfl (h χ)
  | atom _ | top | and _ _ | ex _ | dia _ => rfl

/-- Double single-negation returns `φ` whenever `φ` is not a double negation. -/
theorem singleNeg_singleNeg_of_not_neg_neg {φ : Formula P} (h : ∀ χ, φ ≠ .neg (.neg χ)) :
    φ.singleNeg.singleNeg = φ := by
  cases φ with
  | neg χ =>
    cases χ with
    | neg ρ => exact absurd rfl (h ρ)
    | atom _ | top | and _ _ | ex _ | dia _ => rfl
  | atom _ | top | and _ _ | ex _ | dia _ => rfl

/-- Single negation preserves the signature set `sigSet`. -/
@[simp, grind =]
theorem sigSet_singleNeg (φ : Formula P) : φ.singleNeg.sigSet = φ.sigSet := by
  cases φ <;> rfl

/-- Single negation preserves the signature finset `sig`. -/
@[simp, grind =]
theorem sig_singleNeg [DecidableEq P] (φ : Formula P) : φ.singleNeg.sig = φ.sig := by
  cases φ <;> rfl

/-- Finite set of structural subformulas of `φ`. -/
def subformulas [DecidableEq P] : Formula P → Finset (Formula P)
  | .atom p => {.atom p}
  | .top => {.top}
  | .neg φ => insert (.neg φ) φ.subformulas
  | .and φ ψ => insert (.and φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .ex φ => insert (.ex φ) φ.subformulas
  | .dia φ => insert (.dia φ) φ.subformulas

/-- Definitional expansion of `Formula.subformulas`. -/
lemma subformulas_def [DecidableEq P] (φ : Formula P) :
    φ.subformulas = match φ with
      | .atom p => {.atom p}
      | .top => {.top}
      | .neg ψ => insert (.neg ψ) ψ.subformulas
      | .and ψ χ => insert (.and ψ χ) (ψ.subformulas ∪ χ.subformulas)
      | .ex ψ => insert (.ex ψ) ψ.subformulas
      | .dia ψ => insert (.dia ψ) ψ.subformulas := by
  cases φ <;> rfl

/-- Structural subformulas of `.atom p`. -/
@[simp, grind =]
theorem subformulas_atom [DecidableEq P] (p : P) :
    (atom p).subformulas = {.atom p} := rfl

/-- Structural subformulas of `.top`. -/
@[simp, grind =]
theorem subformulas_top [DecidableEq P] :
    (top : Formula P).subformulas = {.top} := rfl

/-- Structural subformulas of `.neg φ`. -/
@[simp, grind =]
theorem subformulas_neg [DecidableEq P] (φ : Formula P) :
    φ.neg.subformulas = insert (.neg φ) φ.subformulas := rfl

/-- Structural subformulas of `.and φ ψ`. -/
@[simp, grind =]
theorem subformulas_and [DecidableEq P] (φ ψ : Formula P) :
    (φ.and ψ).subformulas = insert (.and φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

/-- Structural subformulas of `.ex φ`. -/
@[simp, grind =]
theorem subformulas_ex [DecidableEq P] (φ : Formula P) :
    φ.ex.subformulas = insert (.ex φ) φ.subformulas := rfl

/-- Structural subformulas of `.dia φ`. -/
@[simp, grind =]
theorem subformulas_dia [DecidableEq P] (φ : Formula P) :
    φ.dia.subformulas = insert (.dia φ) φ.subformulas := rfl

/-- Every formula belongs to its own structural subformula set. -/
theorem mem_subformulas_self [DecidableEq P] (φ : Formula P) : φ ∈ φ.subformulas := by
  cases φ <;> simp

/-- Every structural subformula set is nonempty. -/
theorem subformulas_nonempty [DecidableEq P] (φ : Formula P) : φ.subformulas.Nonempty :=
  ⟨φ, mem_subformulas_self φ⟩

/-- Transitivity of structural subformula membership: `χ ∈ ψ.subformulas` and
`ψ ∈ φ.subformulas` imply `χ ∈ φ.subformulas`. -/
theorem subformulas_trans [DecidableEq P] {χ ψ φ : Formula P}
    (hχψ : χ ∈ ψ.subformulas) (hψφ : ψ ∈ φ.subformulas) : χ ∈ φ.subformulas := by
  induction φ with
  | atom p =>
    simp only [subformulas_atom, Finset.mem_singleton] at hψφ
    subst hψφ
    exact hχψ
  | top =>
    simp only [subformulas_top, Finset.mem_singleton] at hψφ
    subst hψφ
    exact hχψ
  | neg ρ ih =>
    simp only [subformulas_neg, Finset.mem_insert] at hψφ ⊢
    rcases hψφ with rfl | hmem
    · simpa using hχψ
    · exact Or.inr (ih hmem)
  | and ρ₁ ρ₂ ih₁ ih₂ =>
    simp only [subformulas_and, Finset.mem_insert, Finset.mem_union] at hψφ ⊢
    rcases hψφ with rfl | h₁ | h₂
    · simpa using hχψ
    · exact Or.inr (Or.inl (ih₁ h₁))
    · exact Or.inr (Or.inr (ih₂ h₂))
  | ex ρ ih =>
    simp only [subformulas_ex, Finset.mem_insert] at hψφ ⊢
    rcases hψφ with rfl | hmem
    · simpa using hχψ
    · exact Or.inr (ih hmem)
  | dia ρ ih =>
    simp only [subformulas_dia, Finset.mem_insert] at hψφ ⊢
    rcases hψφ with rfl | hmem
    · simpa using hχψ
    · exact Or.inr (ih hmem)

/-- Every structural subformula of `φ` has signature contained in `φ.sig`. -/
theorem sig_subset_of_mem_subformulas [DecidableEq P] {ψ φ : Formula P}
    (h : ψ ∈ φ.subformulas) : ψ.sig ⊆ φ.sig := by
  induction φ with
  | atom p =>
    simp only [subformulas_atom, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.rfl
  | top =>
    simp only [subformulas_top, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.rfl
  | neg ρ ih =>
    simp only [subformulas_neg, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact Finset.Subset.rfl
    · exact ih hmem
  | and ρ₁ ρ₂ ih₁ ih₂ =>
    simp only [subformulas_and, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact Finset.Subset.rfl
    · exact (ih₁ h₁).trans Finset.subset_union_left
    · exact (ih₂ h₂).trans Finset.subset_union_right
  | ex ρ ih =>
    simp only [subformulas_ex, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact Finset.Subset.rfl
    · exact ih hmem
  | dia ρ ih =>
    simp only [subformulas_dia, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact Finset.Subset.rfl
    · exact ih hmem

/-- Closure of a finite formula set `S` under single negation `singleNeg`. -/
def singleNegClosure [DecidableEq P] (S : Finset (Formula P)) : Finset (Formula P) :=
  S ∪ S.image singleNeg

/-- Definitional expansion of `Formula.singleNegClosure`. -/
lemma singleNegClosure_def [DecidableEq P] (S : Finset (Formula P)) :
    singleNegClosure S = S ∪ S.image singleNeg := rfl

/-- Membership characterization for `Formula.singleNegClosure`. -/
@[simp, grind =]
theorem mem_singleNegClosure_iff [DecidableEq P] {S : Finset (Formula P)} {ψ : Formula P} :
    ψ ∈ singleNegClosure S ↔ ψ ∈ S ∨ ∃ ρ ∈ S, ρ.singleNeg = ψ := by
  simp [singleNegClosure_def]

/-- `S` is a subset of `singleNegClosure S`. -/
theorem subset_singleNegClosure [DecidableEq P] (S : Finset (Formula P)) :
    S ⊆ singleNegClosure S :=
  Finset.subset_union_left

/-- If `ψ ∈ S`, then `ψ.singleNeg ∈ singleNegClosure S`. -/
theorem singleNeg_mem_singleNegClosure [DecidableEq P] {S : Finset (Formula P)} {ψ : Formula P}
    (h : ψ ∈ S) : ψ.singleNeg ∈ singleNegClosure S :=
  mem_singleNegClosure_iff.mpr (Or.inr ⟨ψ, h, rfl⟩)

/-- Subformula single-negation closure $\mathrm{sub}(\varphi)$ of `φ`. -/
def subClosure [DecidableEq P] (φ : Formula P) : Finset (Formula P) :=
  singleNegClosure φ.subformulas

/-- Definitional expansion of `Formula.subClosure`. -/
lemma subClosure_def [DecidableEq P] (φ : Formula P) :
    φ.subClosure = singleNegClosure φ.subformulas := rfl

/-- Every structural subformula of `φ` belongs to `φ.subClosure`. -/
theorem subformula_mem_subClosure [DecidableEq P] {ψ φ : Formula P}
    (h : ψ ∈ φ.subformulas) : ψ ∈ φ.subClosure :=
  subset_singleNegClosure φ.subformulas h

/-- `φ.subformulas` is contained in `φ.subClosure`. -/
theorem subformulas_subset_subClosure [DecidableEq P] (φ : Formula P) :
    φ.subformulas ⊆ φ.subClosure :=
  subset_singleNegClosure φ.subformulas

/-- Every formula belongs to its own subclosure `φ.subClosure`. -/
theorem mem_subClosure_self [DecidableEq P] (φ : Formula P) : φ ∈ φ.subClosure :=
  subformula_mem_subClosure (mem_subformulas_self φ)

/-- The subclosure `φ.subClosure` is closed under `singleNeg`. -/
theorem singleNeg_mem_subClosure [DecidableEq P] {ψ φ : Formula P} (h : ψ ∈ φ.subClosure) :
    ψ.singleNeg ∈ φ.subClosure := by
  rw [subClosure_def, mem_singleNegClosure_iff] at h
  rcases h with hmem | ⟨ρ, hρ, rfl⟩
  · exact singleNeg_mem_singleNegClosure hmem
  · cases ρ with
    | neg χ =>
      have hχ : χ ∈ φ.subformulas :=
        subformulas_trans (by simp [mem_subformulas_self]) hρ
      exact singleNeg_mem_singleNegClosure hχ
    | atom _ | top | and _ _ | ex _ | dia _ =>
      exact subformula_mem_subClosure hρ

/-- Any conjunct of a conjunction in `φ.subClosure` belongs to `φ.subClosure`. -/
theorem mem_subClosure_of_and_mem [DecidableEq P] {ψ₁ ψ₂ φ : Formula P}
    (h : .and ψ₁ ψ₂ ∈ φ.subClosure) : ψ₁ ∈ φ.subClosure ∧ ψ₂ ∈ φ.subClosure := by
  rw [subClosure_def, mem_singleNegClosure_iff] at h
  have hand : .and ψ₁ ψ₂ ∈ φ.subformulas := by
    rcases h with hmem | ⟨ρ, hρ, heq⟩
    · exact hmem
    · cases ρ with
      | neg χ =>
        simp only [singleNeg_neg] at heq
        subst heq
        exact subformulas_trans (by simp) hρ
      | atom _ | top | and _ _ | ex _ | dia _ =>
        rw [singleNeg_def] at heq
        nomatch heq
  exact ⟨subformula_mem_subClosure (subformulas_trans (by simp [mem_subformulas_self]) hand),
    subformula_mem_subClosure (subformulas_trans (by simp [mem_subformulas_self]) hand)⟩

/-- Any body `ψ` of `.ex ψ ∈ φ.subClosure` belongs to `φ.subClosure`. -/
theorem mem_subClosure_of_ex_mem [DecidableEq P] {ψ φ : Formula P}
    (h : .ex ψ ∈ φ.subClosure) : ψ ∈ φ.subClosure := by
  rw [subClosure_def, mem_singleNegClosure_iff] at h
  have hex : .ex ψ ∈ φ.subformulas := by
    rcases h with hmem | ⟨ρ, hρ, heq⟩
    · exact hmem
    · cases ρ with
      | neg χ =>
        simp only [singleNeg_neg] at heq
        subst heq
        exact subformulas_trans (by simp) hρ
      | atom _ | top | and _ _ | ex _ | dia _ =>
        rw [singleNeg_def] at heq
        nomatch heq
  exact subformula_mem_subClosure (subformulas_trans (by simp [mem_subformulas_self]) hex)

/-- Any body `ψ` of `.dia ψ ∈ φ.subClosure` belongs to `φ.subClosure`. -/
theorem mem_subClosure_of_dia_mem [DecidableEq P] {ψ φ : Formula P}
    (h : .dia ψ ∈ φ.subClosure) : ψ ∈ φ.subClosure := by
  rw [subClosure_def, mem_singleNegClosure_iff] at h
  have hdia : .dia ψ ∈ φ.subformulas := by
    rcases h with hmem | ⟨ρ, hρ, heq⟩
    · exact hmem
    · cases ρ with
      | neg χ =>
        simp only [singleNeg_neg] at heq
        subst heq
        exact subformulas_trans (by simp) hρ
      | atom _ | top | and _ _ | ex _ | dia _ =>
        rw [singleNeg_def] at heq
        nomatch heq
  exact subformula_mem_subClosure (subformulas_trans (by simp [mem_subformulas_self]) hdia)

/-- Any body `ψ` of `.neg ψ ∈ φ.subClosure` belongs to `φ.subClosure`. -/
theorem mem_subClosure_of_neg_mem [DecidableEq P] {ψ φ : Formula P}
    (h : .neg ψ ∈ φ.subClosure) : ψ ∈ φ.subClosure := by
  simpa only [singleNeg_neg] using singleNeg_mem_subClosure h

/-- Every formula in `φ.subClosure` has signature contained in `φ.sig`. -/
theorem sig_subset_of_mem_subClosure [DecidableEq P] {ψ φ : Formula P}
    (h : ψ ∈ φ.subClosure) : ψ.sig ⊆ φ.sig := by
  rw [subClosure_def, mem_singleNegClosure_iff] at h
  rcases h with hmem | ⟨ρ, hρ, rfl⟩
  · exact sig_subset_of_mem_subformulas hmem
  · rw [sig_singleNeg]
    exact sig_subset_of_mem_subformulas hρ

/-- Set-level signature inclusion for `ψ ∈ φ.subClosure`. -/
theorem sigSet_subset_of_mem_subClosure [DecidableEq P] {ψ φ : Formula P}
    (h : ψ ∈ φ.subClosure) : ψ.sigSet ⊆ φ.sigSet := by
  rw [← coe_sig ψ, ← coe_sig φ]
  exact Finset.coe_subset.mpr (sig_subset_of_mem_subClosure h)

/-- Closure size $|\varphi| \coloneqq |\mathrm{sub}(\varphi)|$ of `φ`. -/
def closureSize [DecidableEq P] (φ : Formula P) : ℕ := φ.subClosure.card

/-- Definitional expansion of `Formula.closureSize`. -/
lemma closureSize_def [DecidableEq P] (φ : Formula P) :
    φ.closureSize = φ.subClosure.card := rfl

/-- Every formula has strictly positive closure size. -/
theorem closureSize_pos [DecidableEq P] (φ : Formula P) : 0 < φ.closureSize :=
  Finset.card_pos.mpr ⟨φ, mem_subClosure_self φ⟩

/-- Closure size is at most twice the number of structural subformulas. -/
theorem closureSize_le [DecidableEq P] (φ : Formula P) :
    φ.closureSize ≤ 2 * φ.subformulas.card := by
  rw [closureSize_def, subClosure_def, singleNegClosure_def]
  calc
    (φ.subformulas ∪ φ.subformulas.image singleNeg).card
      ≤ φ.subformulas.card + (φ.subformulas.image singleNeg).card := Finset.card_union_le _ _
    _ ≤ φ.subformulas.card + φ.subformulas.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * φ.subformulas.card := (Nat.two_mul _).symm

/-- Predicate testing whether a formula has an outermost existential quantifier `.ex _`. -/
def IsEx : Formula P → Prop
  | .ex _ => True
  | _ => False

/-- Definitional expansion of `Formula.IsEx`. -/
lemma isEx_def (φ : Formula P) :
    φ.IsEx = match φ with | .ex _ => True | _ => False := by
  cases φ <;> rfl

/-- Decidability of `Formula.IsEx`. -/
instance instDecidablePredIsEx : DecidablePred (IsEx (P := P))
  | .ex _ => isTrue trivial
  | .atom _ => isFalse id
  | .top => isFalse id
  | .neg _ => isFalse id
  | .and _ _ => isFalse id
  | .dia _ => isFalse id

/-- Existential formulas satisfy `IsEx`. -/
@[simp]
theorem isEx_ex (φ : Formula P) : φ.ex.IsEx := trivial

/-- Single-negation closure of the existential formulas in `S`. -/
def subExClosure [DecidableEq P] (S : Finset (Formula P)) : Finset (Formula P) :=
  singleNegClosure (S.filter IsEx)

/-- Definitional expansion of `Formula.subExClosure`. -/
lemma subExClosure_def [DecidableEq P] (S : Finset (Formula P)) :
    subExClosure S = singleNegClosure (S.filter IsEx) := rfl

/-- Membership characterization for `Formula.subExClosure`. -/
@[simp, grind =]
theorem mem_subExClosure_iff [DecidableEq P] {S : Finset (Formula P)} {ψ : Formula P} :
    ψ ∈ subExClosure S ↔
      (ψ ∈ S ∧ ψ.IsEx) ∨ ∃ ρ ∈ S, ρ.IsEx ∧ ρ.singleNeg = ψ := by
  simp [subExClosure_def, and_assoc]

/-- Predicate testing whether a formula has an outermost diamond modality `.dia _`. -/
def IsDia : Formula P → Prop
  | .dia _ => True
  | _ => False

/-- Definitional expansion of `Formula.IsDia`. -/
lemma isDia_def (φ : Formula P) :
    φ.IsDia = match φ with | .dia _ => True | _ => False := by
  cases φ <;> rfl

/-- Decidability of `Formula.IsDia`. -/
instance instDecidablePredIsDia : DecidablePred (IsDia (P := P))
  | .dia _ => isTrue trivial
  | .atom _ => isFalse id
  | .top => isFalse id
  | .neg _ => isFalse id
  | .and _ _ => isFalse id
  | .ex _ => isFalse id

/-- Diamond formulas satisfy `IsDia`. -/
@[simp]
theorem isDia_dia (φ : Formula P) : φ.dia.IsDia := trivial

/-- Single-negation closure of the diamond formulas in `S`. -/
def subDiaClosure [DecidableEq P] (S : Finset (Formula P)) : Finset (Formula P) :=
  singleNegClosure (S.filter IsDia)

/-- Definitional expansion of `Formula.subDiaClosure`. -/
lemma subDiaClosure_def [DecidableEq P] (S : Finset (Formula P)) :
    subDiaClosure S = singleNegClosure (S.filter IsDia) := rfl

/-- Membership characterization for `Formula.subDiaClosure`. -/
@[simp, grind =]
theorem mem_subDiaClosure_iff [DecidableEq P] {S : Finset (Formula P)} {ψ : Formula P} :
    ψ ∈ subDiaClosure S ↔
      (ψ ∈ S ∧ ψ.IsDia) ∨ ∃ ρ ∈ S, ρ.IsDia ∧ ρ.singleNeg = ψ := by
  simp [subDiaClosure_def, and_assoc]

end SubformulasAndClosure

section ModalDepthAndClosedness

variable {P : Type u} {Q : Type v} {R : Type w}

/-- Modal operator nesting depth $\mathrm{md}(\varphi) \in \mathbb{N}$ (nesting of $\Diamond$). -/
def modalDepth : Formula P → ℕ
  | .atom _ => 0
  | .top => 0
  | .neg φ => φ.modalDepth
  | .and φ ψ => max φ.modalDepth ψ.modalDepth
  | .ex φ => φ.modalDepth
  | .dia φ => φ.modalDepth + 1

/-- Definitional expansion of `Formula.modalDepth`. -/
lemma modalDepth_def (φ : Formula P) :
    φ.modalDepth = match φ with
      | .atom _ => 0
      | .top => 0
      | .neg ψ => ψ.modalDepth
      | .and ψ χ => max ψ.modalDepth χ.modalDepth
      | .ex ψ => ψ.modalDepth
      | .dia ψ => ψ.modalDepth + 1 := by
  cases φ <;> rfl

/-- Modal depth of an atom is `0`. -/
@[simp, grind =]
theorem modalDepth_atom (p : P) : (atom p).modalDepth = 0 := rfl

/-- Modal depth of `.top` is `0`. -/
@[simp, grind =]
theorem modalDepth_top : (top : Formula P).modalDepth = 0 := rfl

/-- Modal depth of `.neg φ` equals `φ.modalDepth`. -/
@[simp, grind =]
theorem modalDepth_neg (φ : Formula P) : φ.neg.modalDepth = φ.modalDepth := rfl

/-- Modal depth of `.and φ ψ` equals `max φ.modalDepth ψ.modalDepth`. -/
@[simp, grind =]
theorem modalDepth_and (φ ψ : Formula P) :
    (φ.and ψ).modalDepth = max φ.modalDepth ψ.modalDepth := rfl

/-- Modal depth of `.ex φ` equals `φ.modalDepth`. -/
@[simp, grind =]
theorem modalDepth_ex (φ : Formula P) : φ.ex.modalDepth = φ.modalDepth := rfl

/-- Modal depth of `.dia φ` equals `φ.modalDepth + 1`. -/
@[simp, grind =]
theorem modalDepth_dia (φ : Formula P) : φ.dia.modalDepth = φ.modalDepth + 1 := rfl

/-- Modal depth of `bot` is `0`. -/
@[simp, grind =]
theorem modalDepth_bot : (bot : Formula P).modalDepth = 0 := rfl

/-- Modal depth of `φ.or ψ` equals `max φ.modalDepth ψ.modalDepth`. -/
@[simp, grind =]
theorem modalDepth_or (φ ψ : Formula P) :
    (φ.or ψ).modalDepth = max φ.modalDepth ψ.modalDepth := rfl

/-- Modal depth of `φ.imp ψ` equals `max φ.modalDepth ψ.modalDepth`. -/
@[simp, grind =]
theorem modalDepth_imp (φ ψ : Formula P) :
    (φ.imp ψ).modalDepth = max φ.modalDepth ψ.modalDepth := rfl

/-- Modal depth of `φ.iff ψ` equals `max φ.modalDepth ψ.modalDepth`. -/
@[simp, grind =]
theorem modalDepth_iff (φ ψ : Formula P) :
    (φ.iff ψ).modalDepth = max φ.modalDepth ψ.modalDepth := by
  simp [iff_def, max_comm]

/-- Modal depth of `φ.all` equals `φ.modalDepth`. -/
@[simp, grind =]
theorem modalDepth_all (φ : Formula P) : φ.all.modalDepth = φ.modalDepth := rfl

/-- Modal depth of `φ.box` equals `φ.modalDepth + 1`. -/
@[simp, grind =]
theorem modalDepth_box (φ : Formula P) : φ.box.modalDepth = φ.modalDepth + 1 := rfl

/-- Modal depth of `singleNeg φ` equals `φ.modalDepth`. -/
@[simp, grind =]
theorem modalDepth_singleNeg (φ : Formula P) : φ.singleNeg.modalDepth = φ.modalDepth := by
  cases φ <;> rfl

/-- Modal depth of `conjList l`. -/
@[simp, grind =]
theorem modalDepth_conjList (l : List (Formula P)) :
    (conjList l).modalDepth = l.foldr (fun φ acc ↦ max φ.modalDepth acc) 0 := by
  induction l with
  | nil => rfl
  | cons φ tl ih => simp [ih]

/-- `(conjList l).modalDepth ≤ k` iff every formula in `l` has modal depth at most `k`. -/
theorem modalDepth_conjList_le_iff {l : List (Formula P)} {k : ℕ} :
    (conjList l).modalDepth ≤ k ↔ ∀ φ ∈ l, φ.modalDepth ≤ k := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    rw [conjList_cons, modalDepth_and, max_le_iff, ih]
    simp

/-- `(finsetConj S).modalDepth ≤ k` iff every formula in `S` has modal depth at most `k`. -/
theorem modalDepth_finsetConj_le_iff {S : Finset (Formula P)} {k : ℕ} :
    (finsetConj S).modalDepth ≤ k ↔ ∀ φ ∈ S, φ.modalDepth ≤ k := by
  rw [finsetConj_eq_conjList, modalDepth_conjList_le_iff]
  simp only [Finset.mem_toList]

/-- Structural subformulas have modal depth bounded by the parent formula's modal depth. -/
theorem modalDepth_le_of_mem_subformulas [DecidableEq P] {ψ φ : Formula P}
    (h : ψ ∈ φ.subformulas) : ψ.modalDepth ≤ φ.modalDepth := by
  induction φ with
  | atom p =>
    simp only [subformulas_atom, Finset.mem_singleton] at h
    subst h
    exact le_rfl
  | top =>
    simp only [subformulas_top, Finset.mem_singleton] at h
    subst h
    exact le_rfl
  | neg ρ ih =>
    simp only [subformulas_neg, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact le_rfl
    · exact ih hmem
  | and ρ₁ ρ₂ ih₁ ih₂ =>
    simp only [subformulas_and, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact le_rfl
    · exact le_trans (ih₁ h₁) (le_max_left _ _)
    · exact le_trans (ih₂ h₂) (le_max_right _ _)
  | ex ρ ih =>
    simp only [subformulas_ex, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact le_rfl
    · exact ih hmem
  | dia ρ ih =>
    simp only [subformulas_dia, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact le_rfl
    · exact le_trans (ih hmem) (Nat.le_succ _)

/-- Every formula in `φ.subClosure` has modal depth at most `φ.modalDepth`. -/
theorem modalDepth_le_of_mem_subClosure [DecidableEq P] {ψ φ : Formula P}
    (h : ψ ∈ φ.subClosure) : ψ.modalDepth ≤ φ.modalDepth := by
  rw [subClosure_def, mem_singleNegClosure_iff] at h
  rcases h with hmem | ⟨ρ, hρ, rfl⟩
  · exact modalDepth_le_of_mem_subformulas hmem
  · rw [modalDepth_singleNeg]
    exact modalDepth_le_of_mem_subformulas hρ

/-- Syntactic domain-sentence predicate: every predicate atom in `φ` lies inside the scope of
at least one existential quantifier `.ex`. -/
def IsDomainSentence : Formula P → Prop
  | .atom _ => False
  | .top => True
  | .neg φ => φ.IsDomainSentence
  | .and φ ψ => φ.IsDomainSentence ∧ ψ.IsDomainSentence
  | .ex _ => True
  | .dia φ => φ.IsDomainSentence

/-- Definitional expansion of `Formula.IsDomainSentence`. -/
lemma isDomainSentence_def (φ : Formula P) :
    φ.IsDomainSentence = match φ with
      | .atom _ => False
      | .top => True
      | .neg ψ => ψ.IsDomainSentence
      | .and ψ χ => ψ.IsDomainSentence ∧ χ.IsDomainSentence
      | .ex _ => True
      | .dia ψ => ψ.IsDomainSentence := by
  cases φ <;> rfl

/-- Decidability of `Formula.IsDomainSentence`. -/
instance instDecidablePredIsDomainSentence : DecidablePred (IsDomainSentence (P := P))
  | .atom _ => isFalse id
  | .top => isTrue trivial
  | .neg φ => instDecidablePredIsDomainSentence φ
  | .and φ ψ =>
    @instDecidableAnd _ _ (instDecidablePredIsDomainSentence φ)
      (instDecidablePredIsDomainSentence ψ)
  | .ex _ => isTrue trivial
  | .dia φ => instDecidablePredIsDomainSentence φ

/-- Bare atoms are not domain sentences. -/
@[simp, grind =]
theorem isDomainSentence_atom (p : P) : (atom p).IsDomainSentence ↔ False := Iff.rfl

/-- `.top` is a domain sentence. -/
@[simp, grind =]
theorem isDomainSentence_top : (top : Formula P).IsDomainSentence ↔ True := Iff.rfl

/-- `.neg φ` is a domain sentence iff `φ` is a domain sentence. -/
@[simp, grind =]
theorem isDomainSentence_neg (φ : Formula P) :
    φ.neg.IsDomainSentence ↔ φ.IsDomainSentence := Iff.rfl

/-- `.and φ ψ` is a domain sentence iff both `φ` and `ψ` are domain sentences. -/
@[simp, grind =]
theorem isDomainSentence_and (φ ψ : Formula P) :
    (φ.and ψ).IsDomainSentence ↔ φ.IsDomainSentence ∧ ψ.IsDomainSentence := Iff.rfl

/-- Every `.ex φ` is a domain sentence. -/
@[simp, grind =]
theorem isDomainSentence_ex (φ : Formula P) : φ.ex.IsDomainSentence ↔ True := Iff.rfl

/-- `.dia φ` is a domain sentence iff `φ` is a domain sentence. -/
@[simp, grind =]
theorem isDomainSentence_dia (φ : Formula P) :
    φ.dia.IsDomainSentence ↔ φ.IsDomainSentence := Iff.rfl

/-- `bot` is a domain sentence. -/
@[simp, grind =]
theorem isDomainSentence_bot : (bot : Formula P).IsDomainSentence ↔ True := Iff.rfl

/-- `φ.or ψ` is a domain sentence iff both `φ` and `ψ` are domain sentences. -/
@[simp, grind =]
theorem isDomainSentence_or (φ ψ : Formula P) :
    (φ.or ψ).IsDomainSentence ↔ φ.IsDomainSentence ∧ ψ.IsDomainSentence := Iff.rfl

/-- `φ.imp ψ` is a domain sentence iff both `φ` and `ψ` are domain sentences. -/
@[simp, grind =]
theorem isDomainSentence_imp (φ ψ : Formula P) :
    (φ.imp ψ).IsDomainSentence ↔ φ.IsDomainSentence ∧ ψ.IsDomainSentence := Iff.rfl

/-- `φ.iff ψ` is a domain sentence iff both `φ` and `ψ` are domain sentences. -/
@[simp, grind =]
theorem isDomainSentence_iff (φ ψ : Formula P) :
    (φ.iff ψ).IsDomainSentence ↔ φ.IsDomainSentence ∧ ψ.IsDomainSentence := by
  simp [iff_def, and_comm]

/-- Every `φ.all` is a domain sentence. -/
@[simp, grind =]
theorem isDomainSentence_all (φ : Formula P) : φ.all.IsDomainSentence ↔ True := Iff.rfl

/-- `φ.box` is a domain sentence iff `φ` is a domain sentence. -/
@[simp, grind =]
theorem isDomainSentence_box (φ : Formula P) :
    φ.box.IsDomainSentence ↔ φ.IsDomainSentence := Iff.rfl

/-- `conjList l` is a domain sentence iff every member of `l` is a domain sentence. -/
@[simp, grind =]
theorem isDomainSentence_conjList (l : List (Formula P)) :
    (conjList l).IsDomainSentence ↔ ∀ φ ∈ l, φ.IsDomainSentence := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

/-- `finsetConj S` is a domain sentence iff every member of `S` is a domain sentence. -/
@[simp, grind =]
theorem isDomainSentence_finsetConj (S : Finset (Formula P)) :
    (finsetConj S).IsDomainSentence ↔ ∀ φ ∈ S, φ.IsDomainSentence := by
  simp [finsetConj_eq_conjList, Finset.mem_toList]

/-- Syntactic world-closedness predicate: every predicate atom in `φ` lies inside the scope of
at least one modal operator `.dia`. -/
def IsWorldClosed : Formula P → Prop
  | .atom _ => False
  | .top => True
  | .neg φ => φ.IsWorldClosed
  | .and φ ψ => φ.IsWorldClosed ∧ ψ.IsWorldClosed
  | .ex φ => φ.IsWorldClosed
  | .dia _ => True

/-- Definitional expansion of `Formula.IsWorldClosed`. -/
lemma isWorldClosed_def (φ : Formula P) :
    φ.IsWorldClosed = match φ with
      | .atom _ => False
      | .top => True
      | .neg ψ => ψ.IsWorldClosed
      | .and ψ χ => ψ.IsWorldClosed ∧ χ.IsWorldClosed
      | .ex ψ => ψ.IsWorldClosed
      | .dia _ => True := by
  cases φ <;> rfl

/-- Decidability of `Formula.IsWorldClosed`. -/
instance instDecidablePredIsWorldClosed : DecidablePred (IsWorldClosed (P := P))
  | .atom _ => isFalse id
  | .top => isTrue trivial
  | .neg φ => instDecidablePredIsWorldClosed φ
  | .and φ ψ =>
    @instDecidableAnd _ _ (instDecidablePredIsWorldClosed φ) (instDecidablePredIsWorldClosed ψ)
  | .ex φ => instDecidablePredIsWorldClosed φ
  | .dia _ => isTrue trivial

/-- Bare atoms are not world-closed. -/
@[simp, grind =]
theorem isWorldClosed_atom (p : P) : (atom p).IsWorldClosed ↔ False := Iff.rfl

/-- `.top` is world-closed. -/
@[simp, grind =]
theorem isWorldClosed_top : (top : Formula P).IsWorldClosed ↔ True := Iff.rfl

/-- `.neg φ` is world-closed iff `φ` is world-closed. -/
@[simp, grind =]
theorem isWorldClosed_neg (φ : Formula P) : φ.neg.IsWorldClosed ↔ φ.IsWorldClosed := Iff.rfl

/-- `.and φ ψ` is world-closed iff both `φ` and `ψ` are world-closed. -/
@[simp, grind =]
theorem isWorldClosed_and (φ ψ : Formula P) :
    (φ.and ψ).IsWorldClosed ↔ φ.IsWorldClosed ∧ ψ.IsWorldClosed := Iff.rfl

/-- `.ex φ` is world-closed iff `φ` is world-closed. -/
@[simp, grind =]
theorem isWorldClosed_ex (φ : Formula P) : φ.ex.IsWorldClosed ↔ φ.IsWorldClosed := Iff.rfl

/-- Every `.dia φ` is world-closed. -/
@[simp, grind =]
theorem isWorldClosed_dia (φ : Formula P) : φ.dia.IsWorldClosed ↔ True := Iff.rfl

/-- `bot` is world-closed. -/
@[simp, grind =]
theorem isWorldClosed_bot : (bot : Formula P).IsWorldClosed ↔ True := Iff.rfl

/-- `φ.or ψ` is world-closed iff both `φ` and `ψ` are world-closed. -/
@[simp, grind =]
theorem isWorldClosed_or (φ ψ : Formula P) :
    (φ.or ψ).IsWorldClosed ↔ φ.IsWorldClosed ∧ ψ.IsWorldClosed := Iff.rfl

/-- `φ.imp ψ` is world-closed iff both `φ` and `ψ` are world-closed. -/
@[simp, grind =]
theorem isWorldClosed_imp (φ ψ : Formula P) :
    (φ.imp ψ).IsWorldClosed ↔ φ.IsWorldClosed ∧ ψ.IsWorldClosed := Iff.rfl

/-- `φ.iff ψ` is world-closed iff both `φ` and `ψ` are world-closed. -/
@[simp, grind =]
theorem isWorldClosed_iff (φ ψ : Formula P) :
    (φ.iff ψ).IsWorldClosed ↔ φ.IsWorldClosed ∧ ψ.IsWorldClosed := by
  simp [iff_def, and_comm]

/-- `φ.all` is world-closed iff `φ` is world-closed. -/
@[simp, grind =]
theorem isWorldClosed_all (φ : Formula P) : φ.all.IsWorldClosed ↔ φ.IsWorldClosed := Iff.rfl

/-- Every `φ.box` is world-closed. -/
@[simp, grind =]
theorem isWorldClosed_box (φ : Formula P) : φ.box.IsWorldClosed ↔ True := Iff.rfl

/-- Functorial predicate-symbol renaming `Formula.mapAtoms f φ`. -/
def mapAtoms (f : P → Q) : Formula P → Formula Q
  | .atom p => .atom (f p)
  | .top => .top
  | .neg φ => .neg (φ.mapAtoms f)
  | .and φ ψ => .and (φ.mapAtoms f) (ψ.mapAtoms f)
  | .ex φ => .ex (φ.mapAtoms f)
  | .dia φ => .dia (φ.mapAtoms f)

/-- Definitional expansion of `Formula.mapAtoms`. -/
lemma mapAtoms_def (f : P → Q) (φ : Formula P) :
    φ.mapAtoms f = match φ with
      | .atom p => .atom (f p)
      | .top => .top
      | .neg ψ => .neg (ψ.mapAtoms f)
      | .and ψ χ => .and (ψ.mapAtoms f) (χ.mapAtoms f)
      | .ex ψ => .ex (ψ.mapAtoms f)
      | .dia ψ => .dia (ψ.mapAtoms f) := by
  cases φ <;> rfl

/-- `mapAtoms` on `.atom p`. -/
@[simp, grind =]
theorem mapAtoms_atom (f : P → Q) (p : P) : (atom p).mapAtoms f = .atom (f p) := rfl

/-- `mapAtoms` on `.top`. -/
@[simp, grind =]
theorem mapAtoms_top (f : P → Q) : (top : Formula P).mapAtoms f = .top := rfl

/-- `mapAtoms` commutes with `.neg`. -/
@[simp, grind =]
theorem mapAtoms_neg (f : P → Q) (φ : Formula P) :
    φ.neg.mapAtoms f = (φ.mapAtoms f).neg := rfl

/-- `mapAtoms` commutes with `.and`. -/
@[simp, grind =]
theorem mapAtoms_and (f : P → Q) (φ ψ : Formula P) :
    (φ.and ψ).mapAtoms f = (φ.mapAtoms f).and (ψ.mapAtoms f) := rfl

/-- `mapAtoms` commutes with `.ex`. -/
@[simp, grind =]
theorem mapAtoms_ex (f : P → Q) (φ : Formula P) :
    φ.ex.mapAtoms f = (φ.mapAtoms f).ex := rfl

/-- `mapAtoms` commutes with `.dia`. -/
@[simp, grind =]
theorem mapAtoms_dia (f : P → Q) (φ : Formula P) :
    φ.dia.mapAtoms f = (φ.mapAtoms f).dia := rfl

/-- `mapAtoms` preserves `bot`. -/
@[simp, grind =]
theorem mapAtoms_bot (f : P → Q) : (bot : Formula P).mapAtoms f = bot := rfl

/-- `mapAtoms` commutes with `or`. -/
@[simp, grind =]
theorem mapAtoms_or (f : P → Q) (φ ψ : Formula P) :
    (φ.or ψ).mapAtoms f = (φ.mapAtoms f).or (ψ.mapAtoms f) := rfl

/-- `mapAtoms` commutes with `imp`. -/
@[simp, grind =]
theorem mapAtoms_imp (f : P → Q) (φ ψ : Formula P) :
    (φ.imp ψ).mapAtoms f = (φ.mapAtoms f).imp (ψ.mapAtoms f) := rfl

/-- `mapAtoms` commutes with `iff`. -/
@[simp, grind =]
theorem mapAtoms_iff (f : P → Q) (φ ψ : Formula P) :
    (φ.iff ψ).mapAtoms f = (φ.mapAtoms f).iff (ψ.mapAtoms f) := rfl

/-- `mapAtoms` commutes with `all`. -/
@[simp, grind =]
theorem mapAtoms_all (f : P → Q) (φ : Formula P) :
    φ.all.mapAtoms f = (φ.mapAtoms f).all := rfl

/-- `mapAtoms` commutes with `box`. -/
@[simp, grind =]
theorem mapAtoms_box (f : P → Q) (φ : Formula P) :
    φ.box.mapAtoms f = (φ.mapAtoms f).box := rfl

/-- `mapAtoms` commutes with `conjList`. -/
@[simp, grind =]
theorem mapAtoms_conjList (f : P → Q) (l : List (Formula P)) :
    (conjList l).mapAtoms f = conjList (l.map (mapAtoms f)) := by
  induction l with
  | nil => rfl
  | cons φ tl ih => simp [ih]

/-- `mapAtoms` commutes with `disjList`. -/
@[simp, grind =]
theorem mapAtoms_disjList (f : P → Q) (l : List (Formula P)) :
    (disjList l).mapAtoms f = disjList (l.map (mapAtoms f)) := by
  induction l with
  | nil => rfl
  | cons φ tl ih => simp [ih]

/-- Renaming along `id` is the identity on formulas. -/
@[simp, grind =]
theorem mapAtoms_id (φ : Formula P) : φ.mapAtoms id = φ := by
  induction φ with
  | atom _ => rfl
  | top => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex _ ih => simp [ih]
  | dia _ ih => simp [ih]

/-- Functorial composition law for `Formula.mapAtoms`. -/
@[simp, grind =]
theorem mapAtoms_comp (g : Q → R) (f : P → Q) (φ : Formula P) :
    (φ.mapAtoms f).mapAtoms g = φ.mapAtoms (g ∘ f) := by
  induction φ with
  | atom _ => rfl
  | top => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex _ ih => simp [ih]
  | dia _ ih => simp [ih]

/-- Signature set of `φ.mapAtoms f` equals the image `f '' φ.sigSet`. -/
@[simp, grind =]
theorem sigSet_mapAtoms (f : P → Q) (φ : Formula P) :
    (φ.mapAtoms f).sigSet = f '' φ.sigSet := by
  induction φ with
  | atom p => simp
  | top => simp
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, Set.image_union]
  | ex _ ih => simp [ih]
  | dia _ ih => simp [ih]

/-- Signature finset of `φ.mapAtoms f` equals `φ.sig.image f`. -/
@[simp, grind =]
theorem sig_mapAtoms [DecidableEq P] [DecidableEq Q] (f : P → Q) (φ : Formula P) :
    (φ.mapAtoms f).sig = φ.sig.image f := by
  induction φ with
  | atom p => simp
  | top => simp
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, Finset.image_union]
  | ex _ ih => simp [ih]
  | dia _ ih => simp [ih]

/-- `mapAtoms` preserves modal depth. -/
@[simp, grind =]
theorem modalDepth_mapAtoms (f : P → Q) (φ : Formula P) :
    (φ.mapAtoms f).modalDepth = φ.modalDepth := by
  induction φ with
  | atom _ => rfl
  | top => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex _ ih => simp [ih]
  | dia _ ih => simp [ih]

/-- `mapAtoms` preserves `IsDomainSentence`. -/
@[simp, grind =]
theorem isDomainSentence_mapAtoms (f : P → Q) (φ : Formula P) :
    (φ.mapAtoms f).IsDomainSentence ↔ φ.IsDomainSentence := by
  induction φ with
  | atom _ | top => simp
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex _ => simp
  | dia _ ih => simp [ih]

/-- `mapAtoms` preserves `IsWorldClosed`. -/
@[simp, grind =]
theorem isWorldClosed_mapAtoms (f : P → Q) (φ : Formula P) :
    (φ.mapAtoms f).IsWorldClosed ↔ φ.IsWorldClosed := by
  induction φ with
  | atom _ | top => simp
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex _ ih => simp [ih]
  | dia _ => simp

end ModalDepthAndClosedness

section Witnesses

/-- Non-vacuity witness: for every `k : ℕ`, there is a formula of modal depth `k + 1`. -/
theorem exists_formula_pos_modalDepth (P : Type u) (k : ℕ) :
    ∃ φ : Formula P, φ.modalDepth = k + 1 := by
  induction k with
  | zero => exact ⟨.dia .top, rfl⟩
  | succ k ih =>
    obtain ⟨φ, hφ⟩ := ih
    exact ⟨.dia φ, by simp [hφ]⟩

/-- Non-vacuity and non-tautology witness for `IsDomainSentence` over `ℕ`. -/
theorem exists_isDomainSentence_and_not :
    ∃ φ ψ : Formula ℕ, φ.IsDomainSentence ∧ ¬ ψ.IsDomainSentence :=
  ⟨.ex (.atom 0), .atom 0, trivial, id⟩

/-- Non-vacuity and non-tautology witness for `IsWorldClosed` over `ℕ`. -/
theorem exists_isWorldClosed_and_not :
    ∃ φ ψ : Formula ℕ, φ.IsWorldClosed ∧ ¬ ψ.IsWorldClosed :=
  ⟨.dia (.atom 0), .atom 0, trivial, id⟩

end Witnesses

end Formula

end FirstOrderModal
