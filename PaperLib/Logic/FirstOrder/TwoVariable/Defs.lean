module

public import Mathlib.Basic.Rel
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Two-Variable First-Order Logic: Syntax, Fragments, and Binary Models

This module develops the syntactic and semantic foundations of two-variable first-order logic
($\mathrm{FO}^2$) over binary relational signatures `P : Type u`, together with its equality-free
fragment ($\mathrm{FO}^2_{\neq}$) and its equality- and substitution-free fragment
($\mathrm{FO}^2_{\text{ns}}$):

- **Variables, atoms, and formulas (`TwoVariable.TwoVar`, `TwoVariable.Atom`,
  `TwoVariable.Formula`)**: two variables `.x` and `.y` with involution `TwoVar.other`, equality
  and binary relational atoms, primitive formulas built from atoms, $\top$, $\neg$, $\land$, and
  $\exists v$, and derived connectives (`bot`, `or`, `imp`, `iff`, `all`, `conjList`, `disjList`).
- **Syntactic fragments (`TwoVariable.Fragment`, `Atom.InFragment`, `Formula.InFragment`)**: the
  full two-variable fragment `.full`, the equality-free fragment `.eqFree` forbidding `.eq u v`,
  and the equality- and substitution-free fragment `.eqSubstFree` permitting only `.rel p .y .x`,
  with decidability and fragment monotonicity.
- **Signatures and atom renaming (`Formula.sigSet`, `Formula.sig`, `Formula.mapAtoms`)**: finite
  predicate vocabularies and functorial atom maps.
- **Binary relational structures and semantics (`TwoVariable.BinStructure`, `Atom.Satisfies`,
  `Formula.Satisfies`)**: nonempty domain models with binary predicate interpretations, Tarskian
  satisfaction at pairs `(aY, aX)` assigning `.y ↦ aY` and `.x ↦ aX`, universe lifting
  (`BinStructure.ulift`), vocabulary coincidence (`Formula.satisfies_congr_of_sigSet`), and
  validity.
- **Interpolation, definability, and conservativity (`HasInterpolantIn`, `HasExplicitDefIn`,
  `IsConservativeExtensionIn`, `IsStrongConservativeExtensionIn`, `IsUniformInterpolantIn`)**:
  Craig interpolants, explicit definitions, conservative and strong conservative extensions, and
  uniform interpolants parameterized by fragment `L : Fragment`, with positive and negative
  witnesses.

## Main declarations

- `TwoVariable.TwoVar`, `TwoVariable.Atom`, `TwoVariable.Formula`, `TwoVariable.Fragment`:
  syntax and syntactic fragments of $\mathrm{FO}^2$.
- `TwoVariable.Atom.InFragment`, `TwoVariable.Formula.InFragment`: fragment membership predicates.
- `TwoVariable.Formula.sigSet`, `TwoVariable.Formula.sig`, `TwoVariable.Formula.mapAtoms`:
  formula signatures and atom renaming.
- `TwoVariable.BinStructure`, `TwoVariable.evalVar`, `TwoVariable.Atom.Satisfies`,
  `TwoVariable.Formula.Satisfies`, `TwoVariable.BinStructure.ulift`: relational structures and
  satisfaction.
- `TwoVariable.Formula.Valid`, `TwoVariable.HasInterpolantIn`, `TwoVariable.HasExplicitDefIn`,
  `TwoVariable.IsConservativeExtensionIn`, `TwoVariable.IsStrongConservativeExtensionIn`,
  `TwoVariable.IsUniformInterpolantIn`: semantic validity and model-theoretic notions.
-/

@[expose] public section

namespace TwoVariable

universe u v w w₁

/-! ### 1. Two-Variable Syntax and Derived Connectives -/

/-- The two individual variables `x` and `y` of two-variable first-order logic. -/
inductive TwoVar : Type
  /-- First individual variable `x`. -/
  | x : TwoVar
  /-- Second individual variable `y`. -/
  | y : TwoVar
  deriving DecidableEq, Repr

namespace TwoVar

/-- `TwoVar` is finite with universe `{.x, .y}`. -/
instance instFintype : Fintype TwoVar where
  elems := {.x, .y}
  complete v := by cases v <;> simp

/-- Default variable `.x` for `TwoVar`. -/
instance instInhabited : Inhabited TwoVar := ⟨.x⟩

/-- `TwoVar` is nontrivial (`x ≠ y`). -/
instance instNontrivial : Nontrivial TwoVar := ⟨⟨.x, .y, by decide⟩⟩

/-- Involution swapping the two individual variables `.x` and `.y`. -/
def other : TwoVar → TwoVar
  | .x => .y
  | .y => .x

/-- Definitional expansion of `TwoVar.other`. -/
lemma other_def (v : TwoVar) :
    v.other = match v with | .x => .y | .y => .x := by cases v <;> rfl

/-- Applying `TwoVar.other` to `.x` yields `.y`. -/
@[simp, grind =] theorem other_x : TwoVar.x.other = .y := rfl

/-- Applying `TwoVar.other` to `.y` yields `.x`. -/
@[simp, grind =] theorem other_y : TwoVar.y.other = .x := rfl

/-- `TwoVar.other` is an involution. -/
@[simp, grind =]
theorem other_other (v : TwoVar) : v.other.other = v := by cases v <;> rfl

/-- `TwoVar.other v` is always distinct from `v`. -/
theorem other_ne (v : TwoVar) : v.other ≠ v := by cases v <;> decide

end TwoVar

/-- Atomic formulas over binary predicate symbols `P : Type u` and variables `TwoVar`. -/
inductive Atom (P : Type u) : Type u
  /-- Equality atom `u = v`. -/
  | eq (u v : TwoVar) : Atom P
  /-- Binary relational atom `p(u, v)`. -/
  | rel (p : P) (u v : TwoVar) : Atom P
  deriving DecidableEq, Repr

namespace Atom

/-- `Atom P` is inhabited by `.eq .x .x`. -/
instance instInhabited {P : Type u} : Inhabited (Atom P) := ⟨.eq .x .x⟩

/-- `Atom P` is nontrivial (`x = x` differs from `x = y`). -/
instance instNontrivial {P : Type u} : Nontrivial (Atom P) :=
  ⟨⟨.eq .x .x, .eq .x .y, by rintro ⟨⟩⟩⟩

/-- Set of predicate symbols occurring in an atom `a : Atom P`. -/
def sigSet {P : Type u} : Atom P → Set P
  | .eq _ _ => ∅
  | .rel p _ _ => {p}

/-- Definitional expansion of `Atom.sigSet`. -/
lemma sigSet_def {P : Type u} (a : Atom P) :
    a.sigSet = match a with | .eq _ _ => ∅ | .rel p _ _ => {p} := by cases a <;> rfl

/-- Equality atoms have empty predicate signature. -/
@[simp, grind =]
theorem sigSet_eq {P : Type u} (u v : TwoVar) : (Atom.eq u v : Atom P).sigSet = ∅ := rfl

/-- Relational atom `p(u, v)` has singleton predicate signature `{p}`. -/
@[simp, grind =]
theorem sigSet_rel {P : Type u} (p : P) (u v : TwoVar) : (Atom.rel p u v).sigSet = {p} := rfl

/-- Finite set of predicate symbols occurring in an atom `a : Atom P`. -/
def sig {P : Type u} : Atom P → Finset P
  | .eq _ _ => ∅
  | .rel p _ _ => {p}

/-- Definitional expansion of `Atom.sig`. -/
lemma sig_def {P : Type u} (a : Atom P) :
    a.sig = match a with | .eq _ _ => ∅ | .rel p _ _ => {p} := by cases a <;> rfl

/-- Equality atoms have empty finite signature. -/
@[simp, grind =]
theorem sig_eq {P : Type u} (u v : TwoVar) :
    (Atom.eq u v : Atom P).sig = ∅ := rfl

/-- Relational atom `p(u, v)` has singleton finite signature `{p}`. -/
@[simp, grind =]
theorem sig_rel {P : Type u} (p : P) (u v : TwoVar) :
    (Atom.rel p u v).sig = {p} := rfl

/-- Membership in `Atom.sigSet` agrees with membership in `Atom.sig`. -/
@[simp]
theorem mem_sigSet_iff_mem_sig {P : Type u} {a : Atom P} {q : P} :
    q ∈ a.sigSet ↔ q ∈ a.sig := by cases a <;> simp

/-- Predicate-symbol renaming on `Atom`. -/
def mapAtoms {P : Type u} {Q : Type v} (f : P → Q) : Atom P → Atom Q
  | .eq u v => .eq u v
  | .rel p u v => .rel (f p) u v

/-- Definitional expansion of `Atom.mapAtoms`. -/
lemma mapAtoms_def {P : Type u} {Q : Type v} (f : P → Q) (a : Atom P) :
    a.mapAtoms f = match a with | .eq u v => .eq u v | .rel p u v => .rel (f p) u v := by
  cases a <;> rfl

/-- `Atom.mapAtoms` fixes equality atoms. -/
@[simp, grind =]
theorem mapAtoms_eq {P : Type u} {Q : Type v} (f : P → Q) (u v : TwoVar) :
    (Atom.eq u v : Atom P).mapAtoms f = .eq u v := rfl

/-- `Atom.mapAtoms` maps predicate symbol `p` to `f p`. -/
@[simp, grind =]
theorem mapAtoms_rel {P : Type u} {Q : Type v} (f : P → Q) (p : P) (u v : TwoVar) :
    (Atom.rel p u v).mapAtoms f = .rel (f p) u v := rfl

/-- Mapping by `id` leaves an atom unchanged. -/
@[simp] theorem mapAtoms_id {P : Type u} (a : Atom P) : a.mapAtoms id = a := by
  cases a <;> rfl

/-- Composition law for `Atom.mapAtoms`. -/
theorem mapAtoms_comp {P : Type u} {Q : Type v} {R : Type w}
    (g : Q → R) (f : P → Q) (a : Atom P) :
    (a.mapAtoms f).mapAtoms g = a.mapAtoms (g ∘ f) := by cases a <;> rfl

/-- Signature image under `Atom.mapAtoms`. -/
@[simp]
theorem sigSet_mapAtoms {P : Type u} {Q : Type v} (f : P → Q) (a : Atom P) :
    (a.mapAtoms f).sigSet = f '' a.sigSet := by cases a <;> simp

end Atom

/-- Formulas of two-variable first-order logic over binary predicate symbols `P : Type u`. -/
inductive Formula (P : Type u) : Type u
  /-- Atomic formula. -/
  | atom (a : Atom P) : Formula P
  /-- Verum $\top$. -/
  | top : Formula P
  /-- Negation $\neg \varphi$. -/
  | neg (φ : Formula P) : Formula P
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : Formula P) : Formula P
  /-- Existential quantification $\exists v\, \varphi$ over `v : TwoVar`. -/
  | ex (v : TwoVar) (φ : Formula P) : Formula P
  deriving DecidableEq, Repr

namespace Formula

variable {P : Type u} {Q : Type v}

/-- `Formula P` is inhabited by `.top`. -/
instance instInhabited : Inhabited (Formula P) := ⟨.top⟩

/-- `Formula P` is nontrivial ($\top \ne \neg\top$). -/
instance instNontrivial : Nontrivial (Formula P) := ⟨⟨.top, .neg .top, by rintro ⟨⟩⟩⟩

/-- Falsum $\bot \coloneqq \neg \top$. -/
def bot : Formula P := .neg .top

/-- Definitional expansion of `Formula.bot`. -/
lemma bot_def : (bot : Formula P) = .neg .top := rfl

/-- Disjunction $\varphi \lor \psi \coloneqq \neg(\neg \varphi \land \neg \psi)$. -/
def or (φ ψ : Formula P) : Formula P := .neg (.and (.neg φ) (.neg ψ))

/-- Definitional expansion of `Formula.or`. -/
lemma or_def (φ ψ : Formula P) : φ.or ψ = .neg (.and (.neg φ) (.neg ψ)) := rfl

/-- Implication $\varphi \to \psi \coloneqq \neg(\varphi \land \neg \psi)$. -/
def imp (φ ψ : Formula P) : Formula P := .neg (.and φ (.neg ψ))

/-- Definitional expansion of `Formula.imp`. -/
lemma imp_def (φ ψ : Formula P) : φ.imp ψ = .neg (.and φ (.neg ψ)) := rfl

/-- Biconditional $\varphi \leftrightarrow \psi \coloneqq (\varphi \to \psi) \land
(\psi \to \varphi)$. -/
def iff (φ ψ : Formula P) : Formula P := .and (φ.imp ψ) (ψ.imp φ)

/-- Definitional expansion of `Formula.iff`. -/
lemma iff_def (φ ψ : Formula P) : φ.iff ψ = .and (φ.imp ψ) (ψ.imp φ) := rfl

/-- Universal quantification $\forall v\, \varphi \coloneqq \neg \exists v\, \neg \varphi$. -/
def all (v : TwoVar) (φ : Formula P) : Formula P := .neg (.ex v (.neg φ))

/-- Definitional expansion of `Formula.all`. -/
lemma all_def (v : TwoVar) (φ : Formula P) : all v φ = .neg (.ex v (.neg φ)) := rfl

/-- Finite conjunction $\bigwedge_{\varphi \in l} \varphi$ of a list of formulas, defaulting to
`.top` on `[]`. -/
def conjList : List (Formula P) → Formula P
  | [] => .top
  | φ :: l => .and φ (conjList l)

/-- Definitional expansion of `Formula.conjList`. -/
lemma conjList_def (l : List (Formula P)) :
    conjList l = match l with | [] => .top | φ :: tl => .and φ (conjList tl) := by
  cases l <;> rfl

/-- Empty list conjunction equals `.top`. -/
@[simp, grind =] theorem conjList_nil : conjList ([] : List (Formula P)) = .top := rfl

/-- Cons clause for `Formula.conjList`. -/
@[simp, grind =]
theorem conjList_cons (φ : Formula P) (l : List (Formula P)) :
    conjList (φ :: l) = .and φ (conjList l) := rfl

/-- Finite disjunction $\bigvee_{\varphi \in l} \varphi$ of a list of formulas, defaulting to
`bot` on `[]`. -/
def disjList : List (Formula P) → Formula P
  | [] => bot
  | φ :: l => or φ (disjList l)

/-- Definitional expansion of `Formula.disjList`. -/
lemma disjList_def (l : List (Formula P)) :
    disjList l = match l with | [] => bot | φ :: tl => or φ (disjList tl) := by
  cases l <;> rfl

/-- Empty list disjunction equals `bot`. -/
@[simp, grind =] theorem disjList_nil : disjList ([] : List (Formula P)) = bot := rfl

/-- Cons clause for `Formula.disjList`. -/
@[simp, grind =]
theorem disjList_cons (φ : Formula P) (l : List (Formula P)) :
    disjList (φ :: l) = or φ (disjList l) := rfl

end Formula

/-! ### 2. Syntactic Fragments, Signatures, and Atom Maps -/

/-- Syntactic fragments of two-variable first-order logic over binary predicates. -/
inductive Fragment : Type
  /-- Full two-variable first-order logic $\mathrm{FO}^2$ with equality and all variable orders. -/
  | full : Fragment
  /-- Equality-free fragment $\mathrm{FO}^2_{\neq}$ forbidding equality atoms `u = v`. -/
  | eqFree : Fragment
  /-- Equality- and substitution-free fragment permitting only atoms `p(y, x)`. -/
  | eqSubstFree : Fragment
  deriving DecidableEq, Repr

namespace Fragment

/-- `Fragment` is finite with three constructors. -/
instance instFintype : Fintype Fragment where
  elems := {.full, .eqFree, .eqSubstFree}
  complete L := by cases L <;> simp

/-- Default fragment `.full`. -/
instance instInhabited : Inhabited Fragment := ⟨.full⟩

/-- `Fragment` is nontrivial (`.full ≠ .eqFree`). -/
instance instNontrivial : Nontrivial Fragment := ⟨⟨.full, .eqFree, by decide⟩⟩

end Fragment

namespace Atom

/-- Membership of an atom `a : Atom P` in a fragment `L : Fragment`: `.eqFree` forbids `eq`,
while `.eqSubstFree` allows only relational atoms of the form `.rel _ .y .x`. -/
def InFragment {P : Type u} : Fragment → Atom P → Prop
  | .full, _ => True
  | .eqFree, .eq _ _ => False
  | .eqFree, .rel _ _ _ => True
  | .eqSubstFree, .eq _ _ => False
  | .eqSubstFree, .rel _ .y .x => True
  | .eqSubstFree, .rel _ _ _ => False

/-- Definitional expansion of `Atom.InFragment`. -/
lemma inFragment_def {P : Type u} (L : Fragment) (a : Atom P) :
    a.InFragment L = match L, a with
      | .full, _ => True
      | .eqFree, .eq _ _ => False
      | .eqFree, .rel _ _ _ => True
      | .eqSubstFree, .eq _ _ => False
      | .eqSubstFree, .rel _ .y .x => True
      | .eqSubstFree, .rel _ _ _ => False := by
  cases L <;> cases a with
  | eq _ _ => rfl
  | rel _ u v => cases u <;> cases v <;> rfl

/-- Every atom belongs to the full fragment `.full`. -/
@[simp] theorem inFragment_full {P : Type u} (a : Atom P) : a.InFragment .full := trivial

/-- Equality atoms do not belong to `.eqFree`. -/
@[simp] theorem inFragment_eqFree_eq {P : Type u} (u v : TwoVar) :
    ¬ (Atom.eq u v : Atom P).InFragment .eqFree := id

/-- Relational atoms belong to `.eqFree`. -/
@[simp] theorem inFragment_eqFree_rel {P : Type u} (p : P) (u v : TwoVar) :
    (Atom.rel p u v).InFragment .eqFree := trivial

/-- Equality atoms do not belong to `.eqSubstFree`. -/
@[simp] theorem inFragment_eqSubstFree_eq {P : Type u} (u v : TwoVar) :
    ¬ (Atom.eq u v : Atom P).InFragment .eqSubstFree := id

/-- Relational atom `p(u, v)` belongs to `.eqSubstFree` iff `u = .y` and `v = .x`. -/
@[simp] theorem inFragment_eqSubstFree_rel {P : Type u} (p : P) (u v : TwoVar) :
    (Atom.rel p u v).InFragment .eqSubstFree ↔ u = .y ∧ v = .x := by
  cases u <;> cases v <;> simp [inFragment_def]

/-- Decidability of `Atom.InFragment L a`. -/
instance instDecidableInFragment {P : Type u} (L : Fragment) (a : Atom P) :
    Decidable (a.InFragment L) :=
  match L, a with
  | .full, _ => isTrue trivial
  | .eqFree, .eq _ _ => isFalse id
  | .eqFree, .rel _ _ _ => isTrue trivial
  | .eqSubstFree, .eq _ _ => isFalse id
  | .eqSubstFree, .rel _ .y .x => isTrue trivial
  | .eqSubstFree, .rel _ .x .x => isFalse id
  | .eqSubstFree, .rel _ .x .y => isFalse id
  | .eqSubstFree, .rel _ .y .y => isFalse id

/-- Every `.eqSubstFree` atom belongs to `.eqFree`. -/
theorem InFragment.toEqFree {P : Type u} {a : Atom P} (ha : a.InFragment .eqSubstFree) :
    a.InFragment .eqFree := by
  cases a with
  | eq _ _ => exact False.elim ha
  | rel _ _ _ => trivial

/-- Every `.eqFree` atom belongs to `.full`. -/
theorem InFragment.toFull {P : Type u} {a : Atom P} (_ha : a.InFragment .eqFree) :
    a.InFragment .full := trivial

/-- `Atom.mapAtoms` preserves fragment membership. -/
@[simp] theorem inFragment_mapAtoms {P : Type u} {Q : Type v} (f : P → Q)
    (L : Fragment) (a : Atom P) :
    (a.mapAtoms f).InFragment L ↔ a.InFragment L := by
  cases L <;> cases a with
  | eq _ _ => rfl
  | rel _ _ _ => simp

end Atom

namespace Formula

variable {P : Type u} {Q : Type v}

/-- Fragment membership of a formula `φ : Formula P` in `L : Fragment`. -/
def InFragment (L : Fragment) : Formula P → Prop
  | .atom a => a.InFragment L
  | .top => True
  | .neg φ => φ.InFragment L
  | .and φ ψ => φ.InFragment L ∧ ψ.InFragment L
  | .ex _ φ => φ.InFragment L

/-- Definitional expansion of `Formula.InFragment`. -/
lemma inFragment_def (L : Fragment) (φ : Formula P) :
    φ.InFragment L = match φ with
      | .atom a => a.InFragment L
      | .top => True
      | .neg ψ => ψ.InFragment L
      | .and ψ χ => ψ.InFragment L ∧ χ.InFragment L
      | .ex _ ψ => ψ.InFragment L := by cases φ <;> rfl

/-- Atomic formula fragment membership reduces to `Atom.InFragment`. -/
@[simp] theorem inFragment_atom (L : Fragment) (a : Atom P) :
    (Formula.atom a).InFragment L ↔ a.InFragment L := Iff.rfl

/-- Verum belongs to every fragment. -/
@[simp] theorem inFragment_top (L : Fragment) : (Formula.top : Formula P).InFragment L := trivial

/-- Negation preserves fragment membership. -/
@[simp] theorem inFragment_neg (L : Fragment) (φ : Formula P) :
    (Formula.neg φ).InFragment L ↔ φ.InFragment L := Iff.rfl

/-- Conjunction preserves fragment membership. -/
@[simp] theorem inFragment_and (L : Fragment) (φ ψ : Formula P) :
    (Formula.and φ ψ).InFragment L ↔ φ.InFragment L ∧ ψ.InFragment L := Iff.rfl

/-- Existential quantification preserves fragment membership. -/
@[simp] theorem inFragment_ex (L : Fragment) (v : TwoVar) (φ : Formula P) :
    (Formula.ex v φ).InFragment L ↔ φ.InFragment L := Iff.rfl

/-- Falsum belongs to every fragment. -/
@[simp] theorem inFragment_bot (L : Fragment) : (bot : Formula P).InFragment L := trivial

/-- Disjunction preserves fragment membership. -/
@[simp] theorem inFragment_or (L : Fragment) (φ ψ : Formula P) :
    (φ.or ψ).InFragment L ↔ φ.InFragment L ∧ ψ.InFragment L := Iff.rfl

/-- Implication preserves fragment membership. -/
@[simp] theorem inFragment_imp (L : Fragment) (φ ψ : Formula P) :
    (φ.imp ψ).InFragment L ↔ φ.InFragment L ∧ ψ.InFragment L := Iff.rfl

/-- Biconditional preserves fragment membership. -/
@[simp] theorem inFragment_iff (L : Fragment) (φ ψ : Formula P) :
    (φ.iff ψ).InFragment L ↔ φ.InFragment L ∧ ψ.InFragment L := by
  simp only [iff_def, inFragment_and, inFragment_imp]; tauto

/-- Universal quantification preserves fragment membership. -/
@[simp] theorem inFragment_all (L : Fragment) (v : TwoVar) (φ : Formula P) :
    (all v φ).InFragment L ↔ φ.InFragment L := Iff.rfl

/-- List conjunction belongs to `L` iff every element belongs to `L`. -/
@[simp] theorem inFragment_conjList (L : Fragment) (l : List (Formula P)) :
    (conjList l).InFragment L ↔ ∀ φ ∈ l, φ.InFragment L := by
  induction l with | nil => simp | cons φ l ih => simp [ih]

/-- List disjunction belongs to `L` iff every element belongs to `L`. -/
@[simp] theorem inFragment_disjList (L : Fragment) (l : List (Formula P)) :
    (disjList l).InFragment L ↔ ∀ φ ∈ l, φ.InFragment L := by
  induction l with | nil => simp | cons φ l ih => simp [ih]

/-- Every formula belongs to `.full`. -/
@[simp] theorem inFragment_full (φ : Formula P) : φ.InFragment .full := by
  induction φ <;> simp [*]

/-- Decidability of `Formula.InFragment L φ`. -/
instance instDecidableInFragment (L : Fragment) (φ : Formula P) :
    Decidable (φ.InFragment L) :=
  match φ with
  | .atom a => inferInstanceAs (Decidable (a.InFragment L))
  | .top => isTrue trivial
  | .neg ψ => instDecidableInFragment L ψ
  | .and ψ χ =>
    @instDecidableAnd _ _ (instDecidableInFragment L ψ) (instDecidableInFragment L χ)
  | .ex _ ψ => instDecidableInFragment L ψ

/-- Every `.eqSubstFree` formula belongs to `.eqFree`. -/
theorem InFragment.toEqFree {φ : Formula P} (h : φ.InFragment .eqSubstFree) :
    φ.InFragment .eqFree := by
  induction φ with
  | atom a => exact (inFragment_atom .eqFree a).mpr (Atom.InFragment.toEqFree h)
  | top => trivial
  | neg _ ih => exact ih h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | ex _ _ ih => exact ih h

/-- Every `.eqFree` formula belongs to `.full`. -/
theorem InFragment.toFull {φ : Formula P} (_h : φ.InFragment .eqFree) :
    φ.InFragment .full := φ.inFragment_full

/-- Set of binary predicate symbols occurring in `φ : Formula P`. -/
def sigSet : Formula P → Set P
  | .atom a => a.sigSet
  | .top => ∅
  | .neg φ => φ.sigSet
  | .and φ ψ => φ.sigSet ∪ ψ.sigSet
  | .ex _ φ => φ.sigSet

/-- Definitional expansion of `Formula.sigSet`. -/
lemma sigSet_def (φ : Formula P) :
    φ.sigSet = match φ with
      | .atom a => a.sigSet | .top => ∅ | .neg ψ => ψ.sigSet
      | .and ψ χ => ψ.sigSet ∪ χ.sigSet | .ex _ ψ => ψ.sigSet := by cases φ <;> rfl

/-- Atomic formula `sigSet`. -/
@[simp, grind =] theorem sigSet_atom (a : Atom P) : (Formula.atom a).sigSet = a.sigSet := rfl

/-- Verum has empty `sigSet`. -/
@[simp, grind =] theorem sigSet_top : (Formula.top : Formula P).sigSet = ∅ := rfl

/-- Negation preserves `sigSet`. -/
@[simp, grind =] theorem sigSet_neg (φ : Formula P) : (Formula.neg φ).sigSet = φ.sigSet := rfl

/-- Conjunction takes the union of `sigSet`. -/
@[simp, grind =] theorem sigSet_and (φ ψ : Formula P) :
    (Formula.and φ ψ).sigSet = φ.sigSet ∪ ψ.sigSet := rfl

/-- Existential quantification preserves `sigSet`. -/
@[simp, grind =] theorem sigSet_ex (v : TwoVar) (φ : Formula P) :
    (Formula.ex v φ).sigSet = φ.sigSet := rfl

/-- Falsum has empty `sigSet`. -/
@[simp, grind =] theorem sigSet_bot : (bot : Formula P).sigSet = ∅ := rfl

/-- Disjunction takes the union of `sigSet`. -/
@[simp, grind =] theorem sigSet_or (φ ψ : Formula P) :
    (φ.or ψ).sigSet = φ.sigSet ∪ ψ.sigSet := rfl

/-- Implication takes the union of `sigSet`. -/
@[simp, grind =] theorem sigSet_imp (φ ψ : Formula P) :
    (φ.imp ψ).sigSet = φ.sigSet ∪ ψ.sigSet := rfl

/-- Biconditional takes the union of `sigSet`. -/
@[simp, grind =] theorem sigSet_iff (φ ψ : Formula P) :
    (φ.iff ψ).sigSet = φ.sigSet ∪ ψ.sigSet := by
  simp only [iff_def, sigSet_and, sigSet_imp]; ext p; simp [Set.mem_union]

/-- Universal quantification preserves `sigSet`. -/
@[simp, grind =] theorem sigSet_all (v : TwoVar) (φ : Formula P) :
    (all v φ).sigSet = φ.sigSet := rfl

/-- Finite set of binary predicate symbols occurring in `φ : Formula P`. -/
def sig [DecidableEq P] : Formula P → Finset P
  | .atom a => a.sig
  | .top => ∅
  | .neg φ => φ.sig
  | .and φ ψ => φ.sig ∪ ψ.sig
  | .ex _ φ => φ.sig

/-- Definitional expansion of `Formula.sig`. -/
lemma sig_def [DecidableEq P] (φ : Formula P) :
    φ.sig = match φ with
      | .atom a => a.sig | .top => ∅ | .neg ψ => ψ.sig
      | .and ψ χ => ψ.sig ∪ χ.sig | .ex _ ψ => ψ.sig := by cases φ <;> rfl

/-- Atomic formula `sig`. -/
@[simp, grind =] theorem sig_atom [DecidableEq P] (a : Atom P) :
    (Formula.atom a).sig = a.sig := rfl

/-- Verum has empty `sig`. -/
@[simp, grind =] theorem sig_top [DecidableEq P] : (Formula.top : Formula P).sig = ∅ := rfl

/-- Negation preserves `sig`. -/
@[simp, grind =] theorem sig_neg [DecidableEq P] (φ : Formula P) :
    (Formula.neg φ).sig = φ.sig := rfl

/-- Conjunction takes the union of `sig`. -/
@[simp, grind =] theorem sig_and [DecidableEq P] (φ ψ : Formula P) :
    (Formula.and φ ψ).sig = φ.sig ∪ ψ.sig := rfl

/-- Existential quantification preserves `sig`. -/
@[simp, grind =] theorem sig_ex [DecidableEq P] (v : TwoVar) (φ : Formula P) :
    (Formula.ex v φ).sig = φ.sig := rfl

/-- Falsum has empty `sig`. -/
@[simp, grind =] theorem sig_bot [DecidableEq P] : (bot : Formula P).sig = ∅ := rfl

/-- Disjunction takes the union of `sig`. -/
@[simp, grind =] theorem sig_or [DecidableEq P] (φ ψ : Formula P) :
    (φ.or ψ).sig = φ.sig ∪ ψ.sig := rfl

/-- Implication takes the union of `sig`. -/
@[simp, grind =] theorem sig_imp [DecidableEq P] (φ ψ : Formula P) :
    (φ.imp ψ).sig = φ.sig ∪ ψ.sig := rfl

/-- Biconditional takes the union of `sig`. -/
@[simp, grind =] theorem sig_iff [DecidableEq P] (φ ψ : Formula P) :
    (φ.iff ψ).sig = φ.sig ∪ ψ.sig := by
  simp only [iff_def, sig_and, sig_imp]; ext p; simp only [Finset.mem_union]; tauto

/-- Universal quantification preserves `sig`. -/
@[simp, grind =] theorem sig_all [DecidableEq P] (v : TwoVar) (φ : Formula P) :
    (all v φ).sig = φ.sig := rfl

/-- Membership in `Formula.sigSet` agrees with membership in `Formula.sig`. -/
@[simp]
theorem mem_sigSet_iff_mem_sig [DecidableEq P] {φ : Formula P} {p : P} :
    p ∈ φ.sigSet ↔ p ∈ φ.sig := by
  induction φ with
  | atom a => exact Atom.mem_sigSet_iff_mem_sig
  | top => simp
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex _ _ ih => exact ih

/-- Predicate-symbol renaming on `Formula`. -/
def mapAtoms (f : P → Q) : Formula P → Formula Q
  | .atom a => .atom (a.mapAtoms f)
  | .top => .top
  | .neg φ => .neg (φ.mapAtoms f)
  | .and φ ψ => .and (φ.mapAtoms f) (ψ.mapAtoms f)
  | .ex v φ => .ex v (φ.mapAtoms f)

/-- Definitional expansion of `Formula.mapAtoms`. -/
lemma mapAtoms_def (f : P → Q) (φ : Formula P) :
    φ.mapAtoms f = match φ with
      | .atom a => .atom (a.mapAtoms f) | .top => .top | .neg ψ => .neg (ψ.mapAtoms f)
      | .and ψ χ => .and (ψ.mapAtoms f) (χ.mapAtoms f)
      | .ex v ψ => .ex v (ψ.mapAtoms f) := by cases φ <;> rfl

/-- `mapAtoms` on atomic formulas. -/
@[simp, grind =] theorem mapAtoms_atom (f : P → Q) (a : Atom P) :
    (Formula.atom a).mapAtoms f = .atom (a.mapAtoms f) := rfl

/-- `mapAtoms` on `.top`. -/
@[simp, grind =] theorem mapAtoms_top (f : P → Q) :
    (Formula.top : Formula P).mapAtoms f = .top := rfl

/-- `mapAtoms` on `.neg`. -/
@[simp, grind =] theorem mapAtoms_neg (f : P → Q) (φ : Formula P) :
    (Formula.neg φ).mapAtoms f = .neg (φ.mapAtoms f) := rfl

/-- `mapAtoms` on `.and`. -/
@[simp, grind =] theorem mapAtoms_and (f : P → Q) (φ ψ : Formula P) :
    (Formula.and φ ψ).mapAtoms f = .and (φ.mapAtoms f) (ψ.mapAtoms f) := rfl

/-- `mapAtoms` on `.ex`. -/
@[simp, grind =] theorem mapAtoms_ex (f : P → Q) (v : TwoVar) (φ : Formula P) :
    (Formula.ex v φ).mapAtoms f = .ex v (φ.mapAtoms f) := rfl

/-- `mapAtoms` on `bot`. -/
@[simp, grind =] theorem mapAtoms_bot (f : P → Q) : (bot : Formula P).mapAtoms f = bot := rfl

/-- `mapAtoms` on `or`. -/
@[simp, grind =] theorem mapAtoms_or (f : P → Q) (φ ψ : Formula P) :
    (φ.or ψ).mapAtoms f = (φ.mapAtoms f).or (ψ.mapAtoms f) := rfl

/-- `mapAtoms` on `imp`. -/
@[simp, grind =] theorem mapAtoms_imp (f : P → Q) (φ ψ : Formula P) :
    (φ.imp ψ).mapAtoms f = (φ.mapAtoms f).imp (ψ.mapAtoms f) := rfl

/-- `mapAtoms` on `iff`. -/
@[simp, grind =] theorem mapAtoms_iff (f : P → Q) (φ ψ : Formula P) :
    (φ.iff ψ).mapAtoms f = (φ.mapAtoms f).iff (ψ.mapAtoms f) := rfl

/-- `mapAtoms` on `all`. -/
@[simp, grind =] theorem mapAtoms_all (f : P → Q) (v : TwoVar) (φ : Formula P) :
    (all v φ).mapAtoms f = all v (φ.mapAtoms f) := rfl

/-- Mapping by `id` leaves a formula unchanged. -/
@[simp] theorem mapAtoms_id (φ : Formula P) : φ.mapAtoms id = φ := by
  induction φ <;> simp [*]

/-- Composition law for `Formula.mapAtoms`. -/
theorem mapAtoms_comp {R : Type w} (g : Q → R) (f : P → Q) (φ : Formula P) :
    (φ.mapAtoms f).mapAtoms g = φ.mapAtoms (g ∘ f) := by
  induction φ with
  | atom a => simp [Atom.mapAtoms_comp]
  | top => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex _ _ ih => simp [ih]

/-- Signature image under `Formula.mapAtoms`. -/
@[simp] theorem sigSet_mapAtoms (f : P → Q) (φ : Formula P) :
    (φ.mapAtoms f).sigSet = f '' φ.sigSet := by
  induction φ with
  | atom _ => simp
  | top => simp
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, Set.image_union]
  | ex _ _ ih => exact ih

/-- `Formula.mapAtoms` preserves fragment membership. -/
@[simp] theorem inFragment_mapAtoms (f : P → Q) (L : Fragment) (φ : Formula P) :
    (φ.mapAtoms f).InFragment L ↔ φ.InFragment L := by
  induction φ <;> simp [*]

end Formula

/-! ### 3. Binary Relational Models and Tarskian Semantics -/

/-- Relational first-order structure interpreting binary predicate symbols `P : Type u` over a
nonempty domain `A : Type w`. -/
structure BinStructure (P : Type u) : Type (max u (w + 1)) where
  /-- Underlying nonempty domain of elements. -/
  A : Type w
  /-- Proof that the domain `A` is nonempty. -/
  [nonemptyA : Nonempty A]
  /-- Interpretation of each binary predicate symbol `p : P` as a relation on `A`. -/
  interp : P → SetRel A A

attribute [instance] BinStructure.nonemptyA

/-- Evaluation of `TwoVar` assigning `.x ↦ aX` and `.y ↦ aY`. -/
def evalVar {A : Type w} (aX aY : A) : TwoVar → A
  | .x => aX
  | .y => aY

/-- Definitional expansion of `evalVar`. -/
lemma evalVar_def {A : Type w} (aX aY : A) (v : TwoVar) :
    evalVar aX aY v = match v with | .x => aX | .y => aY := by cases v <;> rfl

/-- Evaluating `.x` under `evalVar aX aY` gives `aX`. -/
@[simp, grind =] theorem evalVar_x {A : Type w} (aX aY : A) : evalVar aX aY .x = aX := rfl

/-- Evaluating `.y` under `evalVar aX aY` gives `aY`. -/
@[simp, grind =] theorem evalVar_y {A : Type w} (aX aY : A) : evalVar aX aY .y = aY := rfl

namespace Atom

/-- Tarskian satisfaction of an atom `a : Atom P` at assignment `y ↦ aY, x ↦ aX` in `M`. -/
def Satisfies {P : Type u} (M : BinStructure.{u, w} P) (aY aX : M.A) : Atom P → Prop
  | .eq u v => evalVar aX aY u = evalVar aX aY v
  | .rel p u v => (evalVar aX aY u, evalVar aX aY v) ∈ M.interp p

/-- Definitional expansion of `Atom.Satisfies`. -/
lemma satisfies_def {P : Type u} (M : BinStructure.{u, w} P) (aY aX : M.A) (a : Atom P) :
    a.Satisfies M aY aX = match a with
      | .eq u v => evalVar aX aY u = evalVar aX aY v
      | .rel p u v => (evalVar aX aY u, evalVar aX aY v) ∈ M.interp p := by cases a <;> rfl

/-- Satisfaction of an equality atom `u = v`. -/
@[simp, grind =]
theorem satisfies_eq {P : Type u} (M : BinStructure.{u, w} P) (aY aX : M.A) (u v : TwoVar) :
    (Atom.eq u v : Atom P).Satisfies M aY aX ↔ evalVar aX aY u = evalVar aX aY v := Iff.rfl

/-- Satisfaction of a relational atom `p(u, v)`. -/
@[simp, grind =]
theorem satisfies_rel {P : Type u} (M : BinStructure.{u, w} P) (aY aX : M.A)
    (p : P) (u v : TwoVar) :
    (Atom.rel p u v).Satisfies M aY aX ↔
      (evalVar aX aY u, evalVar aX aY v) ∈ M.interp p := Iff.rfl

end Atom

namespace Formula

variable {P : Type u} {Q : Type v}

/-- Tarskian satisfaction of a formula `φ : Formula P` in `M : BinStructure P` at `y ↦ aY, x ↦ aX`,
where `.ex .x` varies `aX` and `.ex .y` varies `aY`. -/
def Satisfies (M : BinStructure.{u, w} P) (aY aX : M.A) : Formula P → Prop
  | .atom a => a.Satisfies M aY aX
  | .top => True
  | .neg φ => ¬ φ.Satisfies M aY aX
  | .and φ ψ => φ.Satisfies M aY aX ∧ ψ.Satisfies M aY aX
  | .ex .x φ => ∃ x' : M.A, φ.Satisfies M aY x'
  | .ex .y φ => ∃ y' : M.A, φ.Satisfies M y' aX

/-- Definitional expansion of `Formula.Satisfies`. -/
lemma satisfies_def (M : BinStructure.{u, w} P) (aY aX : M.A) (φ : Formula P) :
    φ.Satisfies M aY aX = match φ with
      | .atom a => a.Satisfies M aY aX
      | .top => True
      | .neg ψ => ¬ ψ.Satisfies M aY aX
      | .and ψ χ => ψ.Satisfies M aY aX ∧ χ.Satisfies M aY aX
      | .ex .x ψ => ∃ x' : M.A, ψ.Satisfies M aY x'
      | .ex .y ψ => ∃ y' : M.A, ψ.Satisfies M y' aX := by
  cases φ with | ex v _ => cases v <;> rfl | _ => rfl

/-- Satisfaction of an atomic formula. -/
@[simp, grind =]
theorem satisfies_atom (M : BinStructure.{u, w} P) (aY aX : M.A) (a : Atom P) :
    (Formula.atom a).Satisfies M aY aX ↔ a.Satisfies M aY aX := Iff.rfl

/-- Satisfaction of `.top`. -/
@[simp, grind =]
theorem satisfies_top (M : BinStructure.{u, w} P) (aY aX : M.A) :
    (Formula.top : Formula P).Satisfies M aY aX ↔ True := Iff.rfl

/-- Satisfaction of `.neg`. -/
@[simp, grind =]
theorem satisfies_neg (M : BinStructure.{u, w} P) (aY aX : M.A) (φ : Formula P) :
    (Formula.neg φ).Satisfies M aY aX ↔ ¬ φ.Satisfies M aY aX := Iff.rfl

/-- Satisfaction of `.and`. -/
@[simp, grind =]
theorem satisfies_and (M : BinStructure.{u, w} P) (aY aX : M.A) (φ ψ : Formula P) :
    (Formula.and φ ψ).Satisfies M aY aX ↔
      φ.Satisfies M aY aX ∧ ψ.Satisfies M aY aX := Iff.rfl

/-- Satisfaction of `.ex .x`. -/
@[simp, grind =]
theorem satisfies_ex_x (M : BinStructure.{u, w} P) (aY aX : M.A) (φ : Formula P) :
    (Formula.ex .x φ).Satisfies M aY aX ↔ ∃ x' : M.A, φ.Satisfies M aY x' := Iff.rfl

/-- Satisfaction of `.ex .y`. -/
@[simp, grind =]
theorem satisfies_ex_y (M : BinStructure.{u, w} P) (aY aX : M.A) (φ : Formula P) :
    (Formula.ex .y φ).Satisfies M aY aX ↔ ∃ y' : M.A, φ.Satisfies M y' aX := Iff.rfl

/-- Satisfaction of `bot`. -/
@[simp, grind =]
theorem satisfies_bot (M : BinStructure.{u, w} P) (aY aX : M.A) :
    (bot : Formula P).Satisfies M aY aX ↔ False := by simp [bot_def]

/-- Satisfaction of `or`. -/
@[simp, grind =]
theorem satisfies_or (M : BinStructure.{u, w} P) (aY aX : M.A) (φ ψ : Formula P) :
    (φ.or ψ).Satisfies M aY aX ↔ φ.Satisfies M aY aX ∨ ψ.Satisfies M aY aX := by
  simp only [or_def, satisfies_neg, satisfies_and]; tauto

/-- Satisfaction of `imp`. -/
@[simp, grind =]
theorem satisfies_imp (M : BinStructure.{u, w} P) (aY aX : M.A) (φ ψ : Formula P) :
    (φ.imp ψ).Satisfies M aY aX ↔ (φ.Satisfies M aY aX → ψ.Satisfies M aY aX) := by
  simp only [imp_def, satisfies_neg, satisfies_and]; tauto

/-- Satisfaction of `iff`. -/
@[simp, grind =]
theorem satisfies_iff (M : BinStructure.{u, w} P) (aY aX : M.A) (φ ψ : Formula P) :
    (φ.iff ψ).Satisfies M aY aX ↔ (φ.Satisfies M aY aX ↔ ψ.Satisfies M aY aX) := by
  simp only [iff_def, satisfies_and, satisfies_imp]; tauto

/-- Satisfaction of `all .x`. -/
@[simp, grind =]
theorem satisfies_all_x (M : BinStructure.{u, w} P) (aY aX : M.A) (φ : Formula P) :
    (all .x φ).Satisfies M aY aX ↔ ∀ x' : M.A, φ.Satisfies M aY x' := by simp [all_def]

/-- Satisfaction of `all .y`. -/
@[simp, grind =]
theorem satisfies_all_y (M : BinStructure.{u, w} P) (aY aX : M.A) (φ : Formula P) :
    (all .y φ).Satisfies M aY aX ↔ ∀ y' : M.A, φ.Satisfies M y' aX := by simp [all_def]

/-- Satisfaction of `conjList`. -/
@[simp, grind =]
theorem satisfies_conjList (M : BinStructure.{u, w} P) (aY aX : M.A) (l : List (Formula P)) :
    (conjList l).Satisfies M aY aX ↔ ∀ φ ∈ l, φ.Satisfies M aY aX := by
  induction l with | nil => simp | cons φ l ih => simp [ih]

/-- Satisfaction of `disjList`. -/
@[simp, grind =]
theorem satisfies_disjList (M : BinStructure.{u, w} P) (aY aX : M.A) (l : List (Formula P)) :
    (disjList l).Satisfies M aY aX ↔ ∃ φ ∈ l, φ.Satisfies M aY aX := by
  induction l with | nil => simp | cons φ l ih => simp [ih]

end Formula

namespace BinStructure

/-- Universe lift of a binary model `M : BinStructure.{u, w} P` to domain `ULift.{w₁} M.A`. -/
def ulift {P : Type u} (M : BinStructure.{u, w} P) : BinStructure.{u, max w w₁} P where
  A := ULift.{w₁} M.A
  nonemptyA := M.nonemptyA.elim fun a ↦ ⟨ULift.up a⟩
  interp p := {(x, y) | (x.down, y.down) ∈ M.interp p}

/-- Definitional expansion of `BinStructure.ulift`. -/
lemma ulift_def {P : Type u} (M : BinStructure.{u, w} P) :
    M.ulift.{u, w, w₁} = {
      A := ULift.{w₁} M.A
      nonemptyA := M.nonemptyA.elim fun a ↦ ⟨ULift.up a⟩
      interp := fun p ↦ {(x, y) | (x.down, y.down) ∈ M.interp p} } := rfl

/-- Domain of `BinStructure.ulift`. -/
@[simp] theorem ulift_A {P : Type u} (M : BinStructure.{u, w} P) :
    (M.ulift.{u, w, w₁}).A = ULift.{w₁} M.A := rfl

/-- Relation membership in `BinStructure.ulift`. -/
@[simp] theorem mem_ulift_interp {P : Type u} (M : BinStructure.{u, w} P) (p : P)
    (x y : (M.ulift.{u, w, w₁}).A) :
    (x, y) ∈ (M.ulift.{u, w, w₁}).interp p ↔ (x.down, y.down) ∈ M.interp p := Iff.rfl

/-- Pullback of a binary model along a predicate-symbol map `f : P → Q`. -/
def comap {P : Type u} {Q : Type v} (f : P → Q) (M : BinStructure.{v, w} Q) :
    BinStructure.{u, w} P where
  A := M.A
  nonemptyA := M.nonemptyA
  interp p := M.interp (f p)

/-- Definitional expansion of `BinStructure.comap`. -/
lemma comap_def {P : Type u} {Q : Type v} (f : P → Q) (M : BinStructure.{v, w} Q) :
    M.comap f = { A := M.A, nonemptyA := M.nonemptyA, interp := fun p ↦ M.interp (f p) } := rfl

/-- Domain of `BinStructure.comap`. -/
@[simp] theorem comap_A {P : Type u} {Q : Type v} (f : P → Q) (M : BinStructure.{v, w} Q) :
    (M.comap f).A = M.A := rfl

/-- Interpretation of `BinStructure.comap`. -/
@[simp] theorem comap_interp {P : Type u} {Q : Type v} (f : P → Q) (M : BinStructure.{v, w} Q)
    (p : P) : (M.comap f).interp p = M.interp (f p) := rfl

end BinStructure

namespace Atom

/-- Universe lifting preserves atomic satisfaction. -/
@[simp] theorem satisfies_ulift_iff {P : Type u} (M : BinStructure.{u, w} P) (a : Atom P)
    (aY aX : M.A) :
    a.Satisfies (M.ulift.{u, w, w₁}) (ULift.up aY) (ULift.up aX) ↔ a.Satisfies M aY aX := by
  cases a with
  | eq u v => cases u <;> cases v <;> simp [Atom.Satisfies, BinStructure.ulift]
  | rel p u v => cases u <;> cases v <;> rfl

/-- Satisfaction of `a.mapAtoms f` in `M` equals satisfaction of `a` in `M.comap f`. -/
@[simp] theorem satisfies_mapAtoms {P : Type u} {Q : Type v} (f : P → Q)
    (M : BinStructure.{v, w} Q) (aY aX : M.A) (a : Atom P) :
    (a.mapAtoms f).Satisfies M aY aX ↔ a.Satisfies (M.comap f) aY aX := by
  cases a <;> rfl

end Atom

namespace Formula

variable {P : Type u} {Q : Type v}

/-- Universe lifting preserves formula satisfaction. -/
@[simp] theorem satisfies_ulift_iff (M : BinStructure.{u, w} P) (φ : Formula P) (aY aX : M.A) :
    φ.Satisfies (M.ulift.{u, w, w₁}) (ULift.up aY) (ULift.up aX) ↔ φ.Satisfies M aY aX := by
  induction φ generalizing aY aX with
  | atom a => exact Atom.satisfies_ulift_iff M a aY aX
  | top => rfl
  | neg _ ih => exact not_congr (ih aY aX)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ aY aX) (ih₂ aY aX)
  | ex v _ ih =>
    cases v
    · exact ⟨fun ⟨⟨x'⟩, hx'⟩ ↦ ⟨x', (ih aY x').mp hx'⟩,
        fun ⟨x', hx'⟩ ↦ ⟨ULift.up x', (ih aY x').mpr hx'⟩⟩
    · exact ⟨fun ⟨⟨y'⟩, hy'⟩ ↦ ⟨y', (ih y' aX).mp hy'⟩,
        fun ⟨y', hy'⟩ ↦ ⟨ULift.up y', (ih y' aX).mpr hy'⟩⟩

/-- Satisfaction of `φ.mapAtoms f` in `M` equals satisfaction of `φ` in `M.comap f`. -/
@[simp] theorem satisfies_mapAtoms (f : P → Q) (M : BinStructure.{v, w} Q) (aY aX : M.A)
    (φ : Formula P) :
    (φ.mapAtoms f).Satisfies M aY aX ↔ φ.Satisfies (M.comap f) aY aX := by
  induction φ generalizing aY aX with
  | atom a => exact Atom.satisfies_mapAtoms f M aY aX a
  | top => rfl
  | neg _ ih => exact not_congr (ih aY aX)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ aY aX) (ih₂ aY aX)
  | ex v _ ih =>
    cases v
    · exact exists_congr fun x' ↦ ih aY x'
    · exact exists_congr fun y' ↦ ih y' aX

/-- Vocabulary coincidence: satisfaction depends only on the interpretations of symbols in
`φ.sigSet`. -/
theorem satisfies_congr_of_sigSet {A : Type w} [Nonempty A] {I₁ I₂ : P → SetRel A A}
    {φ : Formula P} (hI : ∀ p ∈ φ.sigSet, I₁ p = I₂ p) (aY aX : A) :
    φ.Satisfies ⟨A, I₁⟩ aY aX ↔ φ.Satisfies ⟨A, I₂⟩ aY aX := by
  induction φ generalizing aY aX with
  | atom a =>
    cases a with
    | eq _ _ => simp
    | rel p _ _ => have hp : I₁ p = I₂ p := hI p (by simp); simp [hp]
  | top => simp
  | neg _ ih => simp only [satisfies_neg]; exact not_congr (ih (fun p hp ↦ hI p hp) aY aX)
  | and _ _ ih₁ ih₂ =>
    simp only [satisfies_and]
    exact and_congr (ih₁ (fun p hp ↦ hI p (Or.inl hp)) aY aX)
      (ih₂ (fun p hp ↦ hI p (Or.inr hp)) aY aX)
  | ex v _ ih =>
    cases v
    · simp only [satisfies_ex_x]; exact exists_congr fun x' ↦ ih (fun p hp ↦ hI p hp) aY x'
    · simp only [satisfies_ex_y]; exact exists_congr fun y' ↦ ih (fun p hp ↦ hI p hp) y' aX

/-! ### 4. Validity, Interpolation, Explicit Definitions, and Conservative Extensions -/

/-- Validity of `φ : Formula P` across all binary models with domain universe `Type w`. -/
def ValidIn (φ : Formula P) : Prop :=
  ∀ (M : BinStructure.{u, w} P) (aY aX : M.A), φ.Satisfies M aY aX

/-- Definitional expansion of `Formula.ValidIn`. -/
lemma validIn_def (φ : Formula P) :
    φ.ValidIn.{u, w} = ∀ (M : BinStructure.{u, w} P) (aY aX : M.A), φ.Satisfies M aY aX := rfl

/-- Unfolding characterization of `Formula.ValidIn`. -/
@[simp] theorem validIn_iff (φ : Formula P) :
    φ.ValidIn.{u, w} ↔ ∀ (M : BinStructure.{u, w} P) (aY aX : M.A), φ.Satisfies M aY aX := Iff.rfl

/-- Validity of `φ : Formula P` across all binary models in universe `Type u`. -/
def Valid (φ : Formula P) : Prop :=
  ∀ (M : BinStructure.{u, u} P) (aY aX : M.A), φ.Satisfies M aY aX

/-- Definitional expansion of `Formula.Valid`. -/
lemma valid_def (φ : Formula P) :
    φ.Valid = ∀ (M : BinStructure.{u, u} P) (aY aX : M.A), φ.Satisfies M aY aX := rfl

/-- Unfolding characterization of `Formula.Valid`. -/
@[simp] theorem valid_iff (φ : Formula P) :
    φ.Valid ↔ ∀ (M : BinStructure.{u, u} P) (aY aX : M.A), φ.Satisfies M aY aX := Iff.rfl

/-- Validity in universe `max u w` implies validity in universe `u`. -/
theorem ValidIn.valid {φ : Formula P} (h : φ.ValidIn.{u, max u w}) : φ.Valid := by
  intro M aY aX
  exact (satisfies_ulift_iff.{u, u, w} M φ aY aX).mp
    (h (M.ulift.{u, u, w}) (ULift.up aY) (ULift.up aX))

/-- Validity in universe `u` implies satisfaction on any `Type 0` binary model via `ulift`. -/
theorem Valid.satisfies_of_type0 {φ : Formula P} (h : φ.Valid) (M : BinStructure.{u, 0} P)
    (aY aX : M.A) : φ.Satisfies M aY aX :=
  (satisfies_ulift_iff.{u, 0, u} M φ aY aX).mp
    (h (M.ulift.{u, 0, u}) (ULift.up aY) (ULift.up aX))

/-- Modus ponens for `Formula.Valid`. -/
theorem Valid.mp {φ ψ : Formula P} (himp : (φ.imp ψ).Valid) (hφ : φ.Valid) : ψ.Valid := by
  intro M aY aX
  exact (satisfies_imp M aY aX φ ψ).mp (himp M aY aX) (hφ M aY aX)

/-- Reflexivity of implication validity. -/
theorem Valid.imp_refl (φ : Formula P) : (φ.imp φ).Valid := by intro M aY aX; simp

/-- Transitivity of implication validity. -/
theorem Valid.imp_trans {φ χ ψ : Formula P} (h₁ : (φ.imp χ).Valid)
    (h₂ : (χ.imp ψ).Valid) : (φ.imp ψ).Valid := by
  intro M aY aX
  exact (satisfies_imp M aY aX φ ψ).mpr fun hφ ↦
    (satisfies_imp M aY aX χ ψ).mp (h₂ M aY aX)
      ((satisfies_imp M aY aX φ χ).mp (h₁ M aY aX) hφ)

end Formula

/-- Formulas `φ` and `ψ` admit a Craig interpolant `χ` in fragment `L` over their shared
signature `φ.sigSet ∩ ψ.sigSet`. -/
def HasInterpolantIn {P : Type u} (L : Fragment) (φ ψ : Formula P) : Prop :=
  ∃ χ : Formula P, χ.InFragment L ∧ χ.sigSet ⊆ φ.sigSet ∩ ψ.sigSet ∧
    (φ.imp χ).Valid ∧ (χ.imp ψ).Valid

/-- Definitional expansion of `HasInterpolantIn`. -/
lemma hasInterpolantIn_def {P : Type u} (L : Fragment) (φ ψ : Formula P) :
    HasInterpolantIn L φ ψ =
      ∃ χ : Formula P, χ.InFragment L ∧ χ.sigSet ⊆ φ.sigSet ∩ ψ.sigSet ∧
        (φ.imp χ).Valid ∧ (χ.imp ψ).Valid := rfl

/-- Unfolding characterization of `HasInterpolantIn`. -/
@[simp] theorem hasInterpolantIn_iff {P : Type u} {L : Fragment} {φ ψ : Formula P} :
    HasInterpolantIn L φ ψ ↔
      ∃ χ : Formula P, χ.InFragment L ∧ χ.sigSet ⊆ φ.sigSet ∩ ψ.sigSet ∧
        (φ.imp χ).Valid ∧ (χ.imp ψ).Valid := Iff.rfl

/-- An interpolant guarantees validity of `φ.imp ψ`. -/
theorem HasInterpolantIn.valid_imp {P : Type u} {L : Fragment} {φ ψ : Formula P}
    (h : HasInterpolantIn L φ ψ) : (φ.imp ψ).Valid := by
  rcases h with ⟨_, _, _, h₁, h₂⟩; exact Formula.Valid.imp_trans h₁ h₂

/-- Interpolant existence lifts from `.eqSubstFree` to `.eqFree`. -/
theorem HasInterpolantIn.toEqFree {P : Type u} {φ ψ : Formula P}
    (h : HasInterpolantIn .eqSubstFree φ ψ) : HasInterpolantIn .eqFree φ ψ := by
  rcases h with ⟨χ, hχ, hsig, h₁, h₂⟩; exact ⟨χ, hχ.toEqFree, hsig, h₁, h₂⟩

/-- Interpolant existence lifts to `.full`. -/
theorem HasInterpolantIn.toFull {P : Type u} {L : Fragment} {φ ψ : Formula P}
    (h : HasInterpolantIn L φ ψ) : HasInterpolantIn .full φ ψ := by
  rcases h with ⟨χ, _, hsig, h₁, h₂⟩; exact ⟨χ, χ.inFragment_full, hsig, h₁, h₂⟩

/-- Formula `ψ` admits an explicit `σ`-definition modulo `φ` in fragment `L`. -/
def HasExplicitDefIn {P : Type u} (L : Fragment) (σ : Set P) (φ ψ : Formula P) : Prop :=
  ∃ χ : Formula P, χ.InFragment L ∧ χ.sigSet ⊆ σ ∧ (φ.imp (ψ.iff χ)).Valid

/-- Definitional expansion of `HasExplicitDefIn`. -/
lemma hasExplicitDefIn_def {P : Type u} (L : Fragment) (σ : Set P) (φ ψ : Formula P) :
    HasExplicitDefIn L σ φ ψ =
      ∃ χ : Formula P, χ.InFragment L ∧ χ.sigSet ⊆ σ ∧ (φ.imp (ψ.iff χ)).Valid := rfl

/-- Unfolding characterization of `HasExplicitDefIn`. -/
@[simp] theorem hasExplicitDefIn_iff {P : Type u} {L : Fragment} {σ : Set P} {φ ψ : Formula P} :
    HasExplicitDefIn L σ φ ψ ↔
      ∃ χ : Formula P, χ.InFragment L ∧ χ.sigSet ⊆ σ ∧ (φ.imp (ψ.iff χ)).Valid := Iff.rfl

/-- Explicit definability lifts from `.eqSubstFree` to `.eqFree`. -/
theorem HasExplicitDefIn.toEqFree {P : Type u} {σ : Set P} {φ ψ : Formula P}
    (h : HasExplicitDefIn .eqSubstFree σ φ ψ) : HasExplicitDefIn .eqFree σ φ ψ := by
  rcases h with ⟨χ, hχ, hsig, hv⟩; exact ⟨χ, hχ.toEqFree, hsig, hv⟩

/-- Explicit definability lifts to `.full`. -/
theorem HasExplicitDefIn.toFull {P : Type u} {L : Fragment} {σ : Set P} {φ ψ : Formula P}
    (h : HasExplicitDefIn L σ φ ψ) : HasExplicitDefIn .full σ φ ψ := by
  rcases h with ⟨χ, _, hsig, hv⟩; exact ⟨χ, χ.inFragment_full, hsig, hv⟩

/-- Formula `φ` is an `L`-conservative extension of `ψ`. -/
def IsConservativeExtensionIn {P : Type u} (L : Fragment) (φ ψ : Formula P) : Prop :=
  (φ.imp ψ).Valid ∧
    ∀ χ : Formula P, χ.InFragment L → χ.sigSet ⊆ ψ.sigSet →
      (φ.imp χ).Valid → (ψ.imp χ).Valid

/-- Definitional expansion of `IsConservativeExtensionIn`. -/
lemma isConservativeExtensionIn_def {P : Type u} (L : Fragment) (φ ψ : Formula P) :
    IsConservativeExtensionIn L φ ψ =
      ((φ.imp ψ).Valid ∧
        ∀ χ : Formula P, χ.InFragment L → χ.sigSet ⊆ ψ.sigSet →
          (φ.imp χ).Valid → (ψ.imp χ).Valid) := rfl

/-- Unfolding characterization of `IsConservativeExtensionIn`. -/
@[simp] theorem isConservativeExtensionIn_iff {P : Type u} {L : Fragment} {φ ψ : Formula P} :
    IsConservativeExtensionIn L φ ψ ↔
      (φ.imp ψ).Valid ∧
        ∀ χ : Formula P, χ.InFragment L → χ.sigSet ⊆ ψ.sigSet →
          (φ.imp χ).Valid → (ψ.imp χ).Valid := Iff.rfl

/-- Formula `φ` is a strong `L`-conservative extension of `ψ`. -/
def IsStrongConservativeExtensionIn {P : Type u} (L : Fragment) (φ ψ : Formula P) : Prop :=
  (φ.imp ψ).Valid ∧
    ∀ χ : Formula P, χ.InFragment L → χ.sigSet ∩ φ.sigSet ⊆ ψ.sigSet →
      (φ.imp χ).Valid → (ψ.imp χ).Valid

/-- Definitional expansion of `IsStrongConservativeExtensionIn`. -/
lemma isStrongConservativeExtensionIn_def {P : Type u} (L : Fragment) (φ ψ : Formula P) :
    IsStrongConservativeExtensionIn L φ ψ =
      ((φ.imp ψ).Valid ∧
        ∀ χ : Formula P, χ.InFragment L → χ.sigSet ∩ φ.sigSet ⊆ ψ.sigSet →
          (φ.imp χ).Valid → (ψ.imp χ).Valid) := rfl

/-- Unfolding characterization of `IsStrongConservativeExtensionIn`. -/
@[simp]
theorem isStrongConservativeExtensionIn_iff {P : Type u} {L : Fragment} {φ ψ : Formula P} :
    IsStrongConservativeExtensionIn L φ ψ ↔
      (φ.imp ψ).Valid ∧
        ∀ χ : Formula P, χ.InFragment L → χ.sigSet ∩ φ.sigSet ⊆ ψ.sigSet →
          (φ.imp χ).Valid → (ψ.imp χ).Valid := Iff.rfl

/-- Every strong `L`-conservative extension is an `L`-conservative extension. -/
theorem IsStrongConservativeExtensionIn.isConservativeExtensionIn {P : Type u} {L : Fragment}
    {φ ψ : Formula P} (h : IsStrongConservativeExtensionIn L φ ψ) :
    IsConservativeExtensionIn L φ ψ :=
  ⟨h.1, fun χ hχ hsub hφχ ↦ h.2 χ hχ (Set.inter_subset_left.trans hsub) hφχ⟩

/-- Formula `ψ` is a `σ`-uniform interpolant of `φ` in fragment `L`. -/
def IsUniformInterpolantIn {P : Type u} (L : Fragment) (σ : Set P) (φ ψ : Formula P) : Prop :=
  ψ.InFragment L ∧ ψ.sigSet = σ ∧ IsStrongConservativeExtensionIn L φ ψ

/-- Definitional expansion of `IsUniformInterpolantIn`. -/
lemma isUniformInterpolantIn_def {P : Type u} (L : Fragment) (σ : Set P) (φ ψ : Formula P) :
    IsUniformInterpolantIn L σ φ ψ =
      (ψ.InFragment L ∧ ψ.sigSet = σ ∧ IsStrongConservativeExtensionIn L φ ψ) := rfl

/-- Unfolding characterization of `IsUniformInterpolantIn`. -/
@[simp]
theorem isUniformInterpolantIn_iff {P : Type u} {L : Fragment} {σ : Set P} {φ ψ : Formula P} :
    IsUniformInterpolantIn L σ φ ψ ↔
      ψ.InFragment L ∧ ψ.sigSet = σ ∧ IsStrongConservativeExtensionIn L φ ψ := Iff.rfl

/-- A `(φ.sigSet ∩ χ.sigSet)`-uniform interpolant of `φ` yields a Craig interpolant for any
entailed formula `χ` in fragment `L`. -/
theorem IsUniformInterpolantIn.hasInterpolantIn {P : Type u} {L : Fragment}
    {φ ψ χ : Formula P} (h : IsUniformInterpolantIn L (φ.sigSet ∩ χ.sigSet) φ ψ)
    (hχ : χ.InFragment L) (himp : (φ.imp χ).Valid) :
    HasInterpolantIn L φ χ := by
  refine ⟨ψ, h.1, h.2.1.subset, h.2.2.1, h.2.2.2 χ hχ ?_ himp⟩
  rw [h.2.1]
  exact Set.inter_comm φ.sigSet χ.sigSet ▸ Set.Subset.rfl

/-! ### 5. Non-Vacuity and Separation Witnesses -/

/-- Non-vacuity witness: there exist both valid and invalid formulas over any predicate type. -/
theorem exists_valid_and_not_valid (P : Type u) :
    ∃ φ ψ : Formula P, φ.Valid ∧ ¬ ψ.Valid := by
  refine ⟨.atom (.eq .x .x), .atom (.eq .x .y), ?_, ?_⟩
  · intro M aY aX; simp
  · intro h
    let M : BinStructure.{u, u} P :=
      { A := ULift.{u} Bool, nonemptyA := ⟨ULift.up false⟩, interp := fun _ ↦ ∅ }
    have hxy := h M (ULift.up true) (ULift.up false)
    simp [M] at hxy

/-- Non-vacuity witness: the three fragments `.eqSubstFree`, `.eqFree`, and `.full` are pairwise
separated by explicit formulas. -/
theorem exists_fragment_separation_formulas :
    ∃ φ₁ φ₂ φ₃ : Formula Unit,
      φ₁.InFragment .eqSubstFree ∧
      (φ₂.InFragment .eqFree ∧ ¬ φ₂.InFragment .eqSubstFree) ∧
      (φ₃.InFragment .full ∧ ¬ φ₃.InFragment .eqFree) := by
  refine ⟨.atom (.rel () .y .x), .atom (.rel () .x .y), .atom (.eq .x .y), ?_, ?_, ?_⟩
  · simp
  · simp
  · simp

/-- Non-vacuity witness for `HasInterpolantIn` in `.eqSubstFree`. -/
theorem exists_hasInterpolantIn :
    ∃ φ ψ : Formula (Fin 2), HasInterpolantIn .eqSubstFree φ ψ := by
  let p : Formula (Fin 2) := .atom (.rel 0 .y .x)
  let q : Formula (Fin 2) := .atom (.rel 1 .y .x)
  refine ⟨.and p q, p, p, by simp [p], ?_, ?_, ?_⟩
  · intro x hx; exact ⟨Or.inl hx, hx⟩
  · intro M aY aX
    simp only [Formula.satisfies_imp, Formula.satisfies_and]
    exact And.left
  · intro M aY aX; simp [p]

/-- Non-tautology witness: there exist formulas without any interpolant even in `.full`. -/
theorem exists_not_hasInterpolantIn :
    ∃ φ ψ : Formula (Fin 2), ¬ HasInterpolantIn .full φ ψ := by
  let p : Formula (Fin 2) := .atom (.rel 0 .y .x)
  let q : Formula (Fin 2) := .atom (.rel 1 .y .x)
  refine ⟨p, q, fun h ↦ ?_⟩
  have himp := h.valid_imp
  let M : BinStructure.{0, 0} (Fin 2) :=
    { A := Unit, nonemptyA := ⟨()⟩, interp := fun i ↦ if i = 0 then Set.univ else ∅ }
  have hsat := (Formula.satisfies_imp M () () p q).mp (himp M () ())
  simp [p, q, M] at hsat

/-- Non-vacuity witness for `HasExplicitDefIn` in `.eqSubstFree`. -/
theorem exists_hasExplicitDefIn :
    ∃ (σ : Set (Fin 2)) (φ ψ : Formula (Fin 2)), HasExplicitDefIn .eqSubstFree σ φ ψ := by
  let p : Formula (Fin 2) := .atom (.rel 0 .y .x)
  let q : Formula (Fin 2) := .atom (.rel 1 .y .x)
  refine ⟨{0}, p.iff q, q, p, by simp [p], by simp [p], ?_⟩
  intro M aY aX
  simp only [Formula.satisfies_imp, Formula.satisfies_iff]
  exact Iff.symm

/-- Non-tautology witness for `HasExplicitDefIn`: a fresh predicate is not explicitly definable
over `∅` modulo `.top`. -/
theorem exists_not_hasExplicitDefIn :
    ∃ (σ : Set Unit) (φ ψ : Formula Unit), ¬ HasExplicitDefIn .full σ φ ψ := by
  let p : Formula Unit := .atom (.rel () .y .x)
  refine ⟨∅, .top, p, ?_⟩
  rintro ⟨χ, -, hsig, hv⟩
  have hχsig : χ.sigSet = ∅ := Set.subset_empty_iff.mp hsig
  let M₁ : BinStructure.{0, 0} Unit := { A := Unit, nonemptyA := ⟨()⟩, interp := fun _ ↦ Set.univ }
  let M₂ : BinStructure.{0, 0} Unit := { A := Unit, nonemptyA := ⟨()⟩, interp := fun _ ↦ ∅ }
  have hcongr : χ.Satisfies M₁ () () ↔ χ.Satisfies M₂ () () :=
    Formula.satisfies_congr_of_sigSet (fun r hr ↦ by rw [hχsig] at hr; exact hr.elim) () ()
  have hv₁ : p.Satisfies M₁ () () ↔ χ.Satisfies M₁ () () := by simpa using hv M₁ () ()
  have hv₂ : p.Satisfies M₂ () () ↔ χ.Satisfies M₂ () () := by simpa using hv M₂ () ()
  have hp₁ : p.Satisfies M₁ () () := by simp [p, M₁]
  have hp₂ : ¬ p.Satisfies M₂ () () := by simp [p, M₂]
  exact hp₂ (hv₂.mpr (hcongr.mp (hv₁.mp hp₁)))

/-- Non-vacuity witness for `IsConservativeExtensionIn` and `IsUniformInterpolantIn`. -/
theorem exists_isConservativeExtensionIn_and_isUniformInterpolantIn :
    ∃ (σ : Set (Fin 2)) (φ ψ : Formula (Fin 2)),
      IsConservativeExtensionIn .eqSubstFree φ ψ ∧
      IsUniformInterpolantIn .eqSubstFree σ φ ψ := by
  let p : Formula (Fin 2) := .atom (.rel 0 .y .x)
  let q : Formula (Fin 2) := .atom (.rel 1 .y .x)
  have hstrong : IsStrongConservativeExtensionIn .eqSubstFree (p.and q) p := by
    refine ⟨?_, ?_⟩
    · intro M aY aX
      simp only [Formula.satisfies_imp, Formula.satisfies_and]
      exact And.left
    intro χ _hχ hsub hφχ M aY aX
    rw [Formula.satisfies_imp]
    intro hp
    have hq : ∀ r ∈ χ.sigSet, M.interp r = (if r = 1 then Set.univ else M.interp r) := by
      intro r hr
      by_cases hr1 : r = 1
      · subst hr1
        have hmem : (1 : Fin 2) ∈ χ.sigSet ∩ (p.and q).sigSet := by simp [p, q, hr]
        have hcontra := hsub hmem
        simp [p] at hcontra
      · simp [hr1]
    let M' : BinStructure.{0, 0} (Fin 2) :=
      { A := M.A, nonemptyA := M.nonemptyA
        interp := fun r ↦ if r = 1 then Set.univ else M.interp r }
    have hsatM' : (p.and q).Satisfies M' aY aX := by
      have hp' : (aY, aX) ∈ M.interp 0 := by simpa [p] using hp
      exact ⟨hp', by simp [q, M']⟩
    have hχM' : χ.Satisfies M' aY aX :=
      (Formula.satisfies_imp M' aY aX (p.and q) χ).mp (hφχ M' aY aX) hsatM'
    exact (Formula.satisfies_congr_of_sigSet (A := M.A) hq aY aX).mpr hχM'
  exact ⟨{0}, p.and q, p, hstrong.isConservativeExtensionIn, by simp [p], by simp [p], hstrong⟩

end TwoVariable
