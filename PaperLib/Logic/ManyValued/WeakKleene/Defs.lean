module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Option.NAry

import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List

/-!
# Weak Kleene Truth Algebra, Four-Valued Compression, and Propositional Semantics

This module develops the three-valued truth algebra of Bochvar–Kleene Weak Kleene logic, its
representation via four-valued Boolean-product compression, and the syntax and compositional
semantics of propositional Weak Kleene logic over an arbitrary variable carrier `P : Type u`:
- The three-valued truth carrier `Kleene3` (`trueVal`, `undef`, `falseVal`) with its canonical
  bijection `Kleene3.equivOptionBool : Kleene3 ≃ Option Bool`, infectious Weak Kleene connectives
  (`Kleene3.wkNeg`, `Kleene3.wkAnd`, `Kleene3.wkOr`), distributive bisemilattice and De Morgan
  laws, failure of lattice absorption, monadic `Option.map` / `Option.map₂` characterizations,
  and explicit separation from the Strong Kleene connectives (`Kleene3.skAnd`, `Kleene3.skOr`).
- The four-valued Boolean-product operations (`Kleene3.fourNeg`, `Kleene3.fourAnd`,
  `Kleene3.fourOr`) on `Bool × Bool` combining a classical truth coordinate with a
  false-infectious definedness coordinate, together with the surjective compression homomorphism
  `Kleene3.ofBoolPair : Bool × Bool → Kleene3` and its canonical section `Kleene3.toBoolPair`.
- Propositional Weak Kleene syntax and valuation semantics (`WeakKleeneFormula`,
  `WeakKleeneFormula.varSet`, `WeakKleeneFormula.eval`, `WeakKleeneFormula.Satisfies`,
  `WeakKleeneFormula.Entails`), variable-renaming functoriality (`WeakKleeneFormula.map`,
  `WeakKleeneFormula.mapEquiv`), infectiousness of `undef`, four-valued coordinate valuations
  (`WeakKleeneFormula.evalClassical`, `WeakKleeneFormula.evalInfectious`) and their compression
  identity, and the absence of Weak Kleene tautologies (`WeakKleeneFormula.not_entails_empty`).

## Main declarations

- `Kleene3`, `Kleene3.toOptionBool`, `Kleene3.ofOptionBool`, `Kleene3.equivOptionBool`:
  three-valued Kleene carrier $\{\mathbf{t}, \mathbf{u}, \mathbf{f}\}$ and equivalence with
  `Option Bool`.
- `Kleene3.wkNeg`, `Kleene3.wkAnd`, `Kleene3.wkOr`, `Kleene3.skAnd`, `Kleene3.skOr`: Weak Kleene
  and Strong Kleene truth-functional connectives on `Kleene3`.
- `Kleene3.fourNeg`, `Kleene3.fourAnd`, `Kleene3.fourOr`, `Kleene3.ofBoolPair`,
  `Kleene3.toBoolPair`: four-valued Boolean-product operations and compression onto `Kleene3`.
- `WeakKleeneFormula`, `WeakKleeneFormula.map`, `WeakKleeneFormula.mapEquiv`,
  `WeakKleeneFormula.varSet`, `WeakKleeneFormula.eval`, `WeakKleeneFormula.Satisfies`,
  `WeakKleeneFormula.Entails`: propositional Weak Kleene formulas, variable sets, truth-value
  evaluation, designated-truth satisfaction, and semantic entailment.
- `WeakKleeneFormula.evalClassical`, `WeakKleeneFormula.evalInfectious`,
  `WeakKleeneFormula.ofBoolPair_evalClassical_evalInfectious`,
  `WeakKleeneFormula.eval_const_undef`, `WeakKleeneFormula.not_entails_empty`: four-valued
  coordinate valuations, formula-level compression theorem, and absence of tautologies.
-/

@[expose] public section

/-! ### Three-Valued Kleene Carrier and Weak / Strong Kleene Truth Operations -/

/-- The three-valued Kleene truth-value carrier $\{\mathbf{t}, \mathbf{u}, \mathbf{f}\}$, consisting
of classical truth `trueVal`, the undefined / infectious value `undef`, and classical falsity
`falseVal`. -/
inductive Kleene3 : Type where
  /-- Designated classical truth value $\mathbf{t}$. -/
  | trueVal : Kleene3
  /-- Undefined / meaningless truth value $\mathbf{u}$. -/
  | undef : Kleene3
  /-- Classical falsity value $\mathbf{f}$. -/
  | falseVal : Kleene3
  deriving DecidableEq

namespace Kleene3

/-- Default inhabitant of `Kleene3`, taken to be the undefined value `undef`. -/
instance instInhabited : Inhabited Kleene3 := ⟨.undef⟩

/-- Canonical `Option Bool` encoding of `Kleene3`, mapping `trueVal ↦ some true`, `undef ↦ none`,
and `falseVal ↦ some false`. -/
def toOptionBool : Kleene3 → Option Bool
  | trueVal => some true
  | undef => none
  | falseVal => some false

lemma toOptionBool_def (x : Kleene3) :
    x.toOptionBool =
      match x with | trueVal => some true | undef => none | falseVal => some false := rfl

@[simp, grind =] theorem toOptionBool_trueVal : trueVal.toOptionBool = some true := rfl

@[simp, grind =] theorem toOptionBool_undef : undef.toOptionBool = none := rfl

@[simp, grind =] theorem toOptionBool_falseVal : falseVal.toOptionBool = some false := rfl

/-- Inverse of `Kleene3.toOptionBool`, mapping `some true ↦ trueVal`, `none ↦ undef`, and
`some false ↦ falseVal`. -/
def ofOptionBool : Option Bool → Kleene3
  | some true => trueVal
  | none => undef
  | some false => falseVal

lemma ofOptionBool_def (o : Option Bool) :
    ofOptionBool o =
      match o with | some true => trueVal | none => undef | some false => falseVal := rfl

@[simp, grind =] theorem ofOptionBool_some_true : ofOptionBool (some true) = trueVal := rfl

@[simp, grind =] theorem ofOptionBool_none : ofOptionBool none = undef := rfl

@[simp, grind =] theorem ofOptionBool_some_false : ofOptionBool (some false) = falseVal := rfl

@[simp, grind =] theorem ofOptionBool_toOptionBool (x : Kleene3) :
    ofOptionBool x.toOptionBool = x := by cases x <;> rfl

@[simp, grind =] theorem toOptionBool_ofOptionBool (o : Option Bool) :
    (ofOptionBool o).toOptionBool = o := by
  cases o with | none => rfl | some b => cases b <;> rfl

@[simp, grind =] theorem toOptionBool_eq_some_true_iff {x : Kleene3} :
    x.toOptionBool = some true ↔ x = trueVal := by cases x <;> simp

@[simp, grind =] theorem toOptionBool_eq_none_iff {x : Kleene3} :
    x.toOptionBool = none ↔ x = undef := by cases x <;> simp

@[simp, grind =] theorem toOptionBool_eq_some_false_iff {x : Kleene3} :
    x.toOptionBool = some false ↔ x = falseVal := by cases x <;> simp

/-- Canonical bijection between `Kleene3` and `Option Bool`. -/
def equivOptionBool : Kleene3 ≃ Option Bool where
  toFun := toOptionBool
  invFun := ofOptionBool
  left_inv := ofOptionBool_toOptionBool
  right_inv := toOptionBool_ofOptionBool

lemma equivOptionBool_def :
    equivOptionBool =
      ⟨toOptionBool, ofOptionBool, ofOptionBool_toOptionBool, toOptionBool_ofOptionBool⟩ := rfl

@[simp, grind =] theorem equivOptionBool_apply (x : Kleene3) :
    equivOptionBool x = x.toOptionBool := rfl

@[simp, grind =] theorem equivOptionBool_symm_apply (o : Option Bool) :
    equivOptionBool.symm o = ofOptionBool o := rfl

/-- Finite enumeration of `Kleene3` induced via `Kleene3.equivOptionBool`. -/
instance instFintype : Fintype Kleene3 :=
  Fintype.ofEquiv (Option Bool) equivOptionBool.symm

/-- The truth-value carrier `Kleene3` has cardinality $3$. -/
@[simp] theorem card_eq : Fintype.card Kleene3 = 3 := by decide

/-- Weak Kleene (and Strong Kleene) involutive negation on `Kleene3`, swapping `trueVal` and
`falseVal` while fixing `undef`. -/
def wkNeg : Kleene3 → Kleene3
  | trueVal => falseVal
  | undef => undef
  | falseVal => trueVal

lemma wkNeg_def (x : Kleene3) :
    wkNeg x = match x with | trueVal => falseVal | undef => undef | falseVal => trueVal := rfl

@[simp, grind =] theorem wkNeg_trueVal : wkNeg trueVal = falseVal := rfl

@[simp, grind =] theorem wkNeg_undef : wkNeg undef = undef := rfl

@[simp, grind =] theorem wkNeg_falseVal : wkNeg falseVal = trueVal := rfl

/-- Weak Kleene conjunction on `Kleene3`: `undef` is absorbing, `trueVal` is the identity, and
conjunction on classical values agrees with Boolean conjunction. -/
def wkAnd : Kleene3 → Kleene3 → Kleene3
  | undef, _ => undef
  | _, undef => undef
  | trueVal, trueVal => trueVal
  | _, _ => falseVal

lemma wkAnd_def (x y : Kleene3) :
    wkAnd x y = match x, y with
      | undef, _ | _, undef => undef | trueVal, trueVal => trueVal | _, _ => falseVal := rfl

@[simp, grind =] theorem wkAnd_undef_left (x : Kleene3) : wkAnd undef x = undef := rfl

@[simp, grind =] theorem wkAnd_undef_right (x : Kleene3) : wkAnd x undef = undef := by
  cases x <;> rfl

@[simp, grind =] theorem wkAnd_trueVal_left (x : Kleene3) : wkAnd trueVal x = x := by
  cases x <;> rfl

@[simp, grind =] theorem wkAnd_trueVal_right (x : Kleene3) : wkAnd x trueVal = x := by
  cases x <;> rfl

/-- `wkAnd` is idempotent on `Kleene3`. -/
@[simp, grind =] theorem wkAnd_idem (x : Kleene3) : wkAnd x x = x := by cases x <;> rfl

/-- Weak Kleene disjunction on `Kleene3`: `undef` is absorbing, `falseVal` is the identity, and
disjunction on classical values agrees with Boolean disjunction. -/
def wkOr : Kleene3 → Kleene3 → Kleene3
  | undef, _ => undef
  | _, undef => undef
  | falseVal, falseVal => falseVal
  | _, _ => trueVal

lemma wkOr_def (x y : Kleene3) :
    wkOr x y = match x, y with
      | undef, _ | _, undef => undef | falseVal, falseVal => falseVal | _, _ => trueVal := rfl

@[simp, grind =] theorem wkOr_undef_left (x : Kleene3) : wkOr undef x = undef := rfl

@[simp, grind =] theorem wkOr_undef_right (x : Kleene3) : wkOr x undef = undef := by
  cases x <;> rfl

@[simp, grind =] theorem wkOr_falseVal_left (x : Kleene3) : wkOr falseVal x = x := by
  cases x <;> rfl

@[simp, grind =] theorem wkOr_falseVal_right (x : Kleene3) : wkOr x falseVal = x := by
  cases x <;> rfl

/-- `wkOr` is idempotent on `Kleene3`. -/
@[simp, grind =] theorem wkOr_idem (x : Kleene3) : wkOr x x = x := by cases x <;> rfl

/-- Weak Kleene negation `wkNeg` is an involution. -/
@[simp, grind =] theorem wkNeg_wkNeg (x : Kleene3) : wkNeg (wkNeg x) = x := by cases x <;> rfl

/-- Weak Kleene conjunction `wkAnd` is commutative. -/
theorem wkAnd_comm (x y : Kleene3) : wkAnd x y = wkAnd y x := by cases x <;> cases y <;> rfl

/-- Weak Kleene conjunction `wkAnd` is associative. -/
theorem wkAnd_assoc (x y z : Kleene3) : wkAnd (wkAnd x y) z = wkAnd x (wkAnd y z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Weak Kleene disjunction `wkOr` is commutative. -/
theorem wkOr_comm (x y : Kleene3) : wkOr x y = wkOr y x := by cases x <;> cases y <;> rfl

/-- Weak Kleene disjunction `wkOr` is associative. -/
theorem wkOr_assoc (x y z : Kleene3) : wkOr (wkOr x y) z = wkOr x (wkOr y z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- De Morgan law for Weak Kleene negation over conjunction. -/
theorem wkNeg_wkAnd (x y : Kleene3) : wkNeg (wkAnd x y) = wkOr (wkNeg x) (wkNeg y) := by
  cases x <;> cases y <;> rfl

/-- De Morgan law for Weak Kleene negation over disjunction. -/
theorem wkNeg_wkOr (x y : Kleene3) : wkNeg (wkOr x y) = wkAnd (wkNeg x) (wkNeg y) := by
  cases x <;> cases y <;> rfl

/-- Left distributivity of `wkAnd` over `wkOr`. -/
theorem wkAnd_wkOr_distrib_left (x y z : Kleene3) :
    wkAnd x (wkOr y z) = wkOr (wkAnd x y) (wkAnd x z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Right distributivity of `wkAnd` over `wkOr`. -/
theorem wkAnd_wkOr_distrib_right (x y z : Kleene3) :
    wkAnd (wkOr x y) z = wkOr (wkAnd x z) (wkAnd y z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Left distributivity of `wkOr` over `wkAnd`. -/
theorem wkOr_wkAnd_distrib_left (x y z : Kleene3) :
    wkOr x (wkAnd y z) = wkAnd (wkOr x y) (wkOr x z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Right distributivity of `wkOr` over `wkAnd`. -/
theorem wkOr_wkAnd_distrib_right (x y z : Kleene3) :
    wkOr (wkAnd x y) z = wkAnd (wkOr x z) (wkOr y z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- `wkNeg x = trueVal` if and only if `x = falseVal`. -/
@[simp, grind =] theorem wkNeg_eq_trueVal_iff {x : Kleene3} :
    wkNeg x = trueVal ↔ x = falseVal := by cases x <;> simp

/-- `wkNeg x = falseVal` if and only if `x = trueVal`. -/
@[simp, grind =] theorem wkNeg_eq_falseVal_iff {x : Kleene3} :
    wkNeg x = falseVal ↔ x = trueVal := by cases x <;> simp

/-- `wkNeg x = undef` if and only if `x = undef`. -/
@[simp, grind =] theorem wkNeg_eq_undef_iff {x : Kleene3} :
    wkNeg x = undef ↔ x = undef := by cases x <;> simp

/-- `wkAnd x y = trueVal` if and only if both `x = trueVal` and `y = trueVal`. -/
@[simp, grind =] theorem wkAnd_eq_trueVal_iff {x y : Kleene3} :
    wkAnd x y = trueVal ↔ x = trueVal ∧ y = trueVal := by cases x <;> cases y <;> simp

/-- `wkAnd x y = undef` if and only if `x = undef` or `y = undef`. -/
@[simp, grind =] theorem wkAnd_eq_undef_iff {x y : Kleene3} :
    wkAnd x y = undef ↔ x = undef ∨ y = undef := by cases x <;> cases y <;> simp

/-- `wkAnd x y = falseVal` iff both arguments are defined and at least one equals `falseVal`. -/
@[simp, grind =] theorem wkAnd_eq_falseVal_iff {x y : Kleene3} :
    wkAnd x y = falseVal ↔ x ≠ undef ∧ y ≠ undef ∧ (x = falseVal ∨ y = falseVal) := by
  cases x <;> cases y <;> simp

/-- `wkOr x y = trueVal` iff both arguments are defined and at least one equals `trueVal`. -/
@[simp, grind =] theorem wkOr_eq_trueVal_iff {x y : Kleene3} :
    wkOr x y = trueVal ↔ x ≠ undef ∧ y ≠ undef ∧ (x = trueVal ∨ y = trueVal) := by
  cases x <;> cases y <;> simp

/-- Three-branch classical case characterization of `wkOr x y = trueVal`. -/
theorem wkOr_eq_trueVal_iff_disj {x y : Kleene3} :
    wkOr x y = trueVal ↔
      (x = trueVal ∧ y = trueVal) ∨ (x = trueVal ∧ y = falseVal) ∨
        (x = falseVal ∧ y = trueVal) := by
  cases x <;> cases y <;> simp

/-- `wkOr x y = undef` if and only if `x = undef` or `y = undef`. -/
@[simp, grind =] theorem wkOr_eq_undef_iff {x y : Kleene3} :
    wkOr x y = undef ↔ x = undef ∨ y = undef := by cases x <;> cases y <;> simp

/-- `wkOr x y = falseVal` if and only if both `x = falseVal` and `y = falseVal`. -/
@[simp, grind =] theorem wkOr_eq_falseVal_iff {x y : Kleene3} :
    wkOr x y = falseVal ↔ x = falseVal ∧ y = falseVal := by cases x <;> cases y <;> simp

/-- `wkNeg (wkAnd x y) = trueVal` iff both arguments are defined and at least one is `falseVal`. -/
@[grind =] theorem wkNeg_wkAnd_eq_trueVal_iff {x y : Kleene3} :
    wkNeg (wkAnd x y) = trueVal ↔ x ≠ undef ∧ y ≠ undef ∧ (x = falseVal ∨ y = falseVal) := by
  simp

/-- `wkNeg (wkOr x y) = trueVal` if and only if both `x = falseVal` and `y = falseVal`. -/
@[grind =] theorem wkNeg_wkOr_eq_trueVal_iff {x y : Kleene3} :
    wkNeg (wkOr x y) = trueVal ↔ x = falseVal ∧ y = falseVal := by simp

/-- In Weak Kleene logic, `wkOr x (wkNeg x)` evaluates to `trueVal` iff `x ≠ undef`. -/
theorem wkOr_wkNeg_self_eq_trueVal_iff {x : Kleene3} :
    wkOr x (wkNeg x) = trueVal ↔ x ≠ undef := by cases x <;> simp

/-- In Weak Kleene logic, `wkOr x (wkNeg x)` evaluates to `undef` iff `x = undef`. -/
theorem wkOr_wkNeg_self_eq_undef_iff {x : Kleene3} :
    wkOr x (wkNeg x) = undef ↔ x = undef := by cases x <;> simp

/-- In Weak Kleene logic, `wkOr x (wkNeg x)` never evaluates to `falseVal`. -/
theorem wkOr_wkNeg_self_ne_falseVal {x : Kleene3} : wkOr x (wkNeg x) ≠ falseVal := by
  cases x <;> decide

/-- Concrete witness to the failure of lattice absorption `wkAnd x (wkOr x y) = x` in `Kleene3`. -/
theorem wkAnd_wkOr_self_undef : wkAnd trueVal (wkOr trueVal undef) = undef := rfl

/-- Lattice absorption `wkAnd x (wkOr x y) = x` fails on `Kleene3`. -/
theorem exists_wkAnd_wkOr_ne_left : ∃ x y : Kleene3, wkAnd x (wkOr x y) ≠ x :=
  ⟨trueVal, undef, by decide⟩

/-- Dual witness to the failure of lattice absorption `wkOr x (wkAnd x y) = x` in `Kleene3`. -/
theorem wkOr_wkAnd_self_undef : wkOr falseVal (wkAnd falseVal undef) = undef := rfl

/-- Dual lattice absorption `wkOr x (wkAnd x y) = x` fails on `Kleene3`. -/
theorem exists_wkOr_wkAnd_ne_left : ∃ x y : Kleene3, wkOr x (wkAnd x y) ≠ x :=
  ⟨falseVal, undef, by decide⟩

/-- Under `Kleene3.toOptionBool`, Weak Kleene negation corresponds to `Option.map Bool.not`. -/
@[simp, grind =] theorem toOptionBool_wkNeg (x : Kleene3) :
    (wkNeg x).toOptionBool = x.toOptionBool.map Bool.not := by cases x <;> rfl

/-- Under `Kleene3.toOptionBool`, Weak Kleene conjunction corresponds to `Option.map₂ and`. -/
@[simp, grind =] theorem toOptionBool_wkAnd (x y : Kleene3) :
    (wkAnd x y).toOptionBool = Option.map₂ and x.toOptionBool y.toOptionBool := by
  cases x <;> cases y <;> rfl

/-- Under `Kleene3.toOptionBool`, Weak Kleene disjunction corresponds to `Option.map₂ or`. -/
@[simp, grind =] theorem toOptionBool_wkOr (x y : Kleene3) :
    (wkOr x y).toOptionBool = Option.map₂ or x.toOptionBool y.toOptionBool := by
  cases x <;> cases y <;> rfl

/-- Strong Kleene conjunction on `Kleene3`: `falseVal` is absorbing and `trueVal` is neutral. -/
def skAnd : Kleene3 → Kleene3 → Kleene3
  | falseVal, _ => falseVal
  | _, falseVal => falseVal
  | trueVal, trueVal => trueVal
  | _, _ => undef

lemma skAnd_def (x y : Kleene3) :
    skAnd x y = match x, y with
      | falseVal, _ | _, falseVal => falseVal | trueVal, trueVal => trueVal | _, _ => undef := rfl

@[simp, grind =] theorem skAnd_falseVal_left (x : Kleene3) : skAnd falseVal x = falseVal := rfl

@[simp, grind =] theorem skAnd_falseVal_right (x : Kleene3) : skAnd x falseVal = falseVal := by
  cases x <;> rfl

@[simp, grind =] theorem skAnd_trueVal_left (x : Kleene3) : skAnd trueVal x = x := by
  cases x <;> rfl

@[simp, grind =] theorem skAnd_trueVal_right (x : Kleene3) : skAnd x trueVal = x := by
  cases x <;> rfl

@[simp, grind =] theorem skAnd_idem (x : Kleene3) : skAnd x x = x := by cases x <;> rfl

/-- Strong Kleene disjunction on `Kleene3`: `trueVal` is absorbing and `falseVal` is neutral. -/
def skOr : Kleene3 → Kleene3 → Kleene3
  | trueVal, _ => trueVal
  | _, trueVal => trueVal
  | falseVal, falseVal => falseVal
  | _, _ => undef

lemma skOr_def (x y : Kleene3) :
    skOr x y = match x, y with
      | trueVal, _ | _, trueVal => trueVal | falseVal, falseVal => falseVal | _, _ => undef := rfl

@[simp, grind =] theorem skOr_trueVal_left (x : Kleene3) : skOr trueVal x = trueVal := rfl

@[simp, grind =] theorem skOr_trueVal_right (x : Kleene3) : skOr x trueVal = trueVal := by
  cases x <;> rfl

@[simp, grind =] theorem skOr_falseVal_left (x : Kleene3) : skOr falseVal x = x := by
  cases x <;> rfl

@[simp, grind =] theorem skOr_falseVal_right (x : Kleene3) : skOr x falseVal = x := by
  cases x <;> rfl

@[simp, grind =] theorem skOr_idem (x : Kleene3) : skOr x x = x := by cases x <;> rfl

/-- Concrete separation between Weak Kleene and Strong Kleene conjunction at `(falseVal, undef)`. -/
theorem wkAnd_falseVal_undef_ne_skAnd : wkAnd falseVal undef ≠ skAnd falseVal undef := by decide

/-- Weak Kleene conjunction and Strong Kleene conjunction disagree on `(falseVal, undef)`. -/
theorem exists_wkAnd_ne_skAnd : ∃ x y : Kleene3, wkAnd x y ≠ skAnd x y :=
  ⟨falseVal, undef, wkAnd_falseVal_undef_ne_skAnd⟩

/-- Concrete separation between Weak Kleene and Strong Kleene disjunction at `(trueVal, undef)`. -/
theorem wkOr_trueVal_undef_ne_skOr : wkOr trueVal undef ≠ skOr trueVal undef := by decide

/-- Weak Kleene disjunction and Strong Kleene disjunction disagree on `(trueVal, undef)`. -/
theorem exists_wkOr_ne_skOr : ∃ x y : Kleene3, wkOr x y ≠ skOr x y :=
  ⟨trueVal, undef, wkOr_trueVal_undef_ne_skOr⟩

/-! ### Four-Valued Boolean Product Representation and Compression -/

/-- Four-valued negation on `Bool × Bool`, negating the classical first coordinate while preserving
the definedness second coordinate. -/
def fourNeg (p : Bool × Bool) : Bool × Bool := (!p.1, p.2)

lemma fourNeg_def (p : Bool × Bool) : fourNeg p = (!p.1, p.2) := rfl

@[simp, grind =] theorem fourNeg_fst (p : Bool × Bool) : (fourNeg p).1 = !p.1 := rfl

@[simp, grind =] theorem fourNeg_snd (p : Bool × Bool) : (fourNeg p).2 = p.2 := rfl

/-- Four-valued conjunction on `Bool × Bool`, taking Boolean conjunction in both the classical
first coordinate and the false-infectious second coordinate. -/
def fourAnd (p q : Bool × Bool) : Bool × Bool := (p.1 && q.1, p.2 && q.2)

lemma fourAnd_def (p q : Bool × Bool) : fourAnd p q = (p.1 && q.1, p.2 && q.2) := rfl

@[simp, grind =] theorem fourAnd_fst (p q : Bool × Bool) : (fourAnd p q).1 = (p.1 && q.1) := rfl

@[simp, grind =] theorem fourAnd_snd (p q : Bool × Bool) : (fourAnd p q).2 = (p.2 && q.2) := rfl

/-- Four-valued disjunction on `Bool × Bool`, combining classical disjunction in the first
coordinate with false-infectious conjunction in the second coordinate. -/
def fourOr (p q : Bool × Bool) : Bool × Bool := (p.1 || q.1, p.2 && q.2)

lemma fourOr_def (p q : Bool × Bool) : fourOr p q = (p.1 || q.1, p.2 && q.2) := rfl

@[simp, grind =] theorem fourOr_fst (p q : Bool × Bool) : (fourOr p q).1 = (p.1 || q.1) := rfl

@[simp, grind =] theorem fourOr_snd (p q : Bool × Bool) : (fourOr p q).2 = (p.2 && q.2) := rfl

/-- Compression map $f_C : \mathrm{Bool} \times \mathrm{Bool} \to \mathrm{Kleene3}$ sending
`(true, true) ↦ trueVal`, `(false, true) ↦ falseVal`, and `(b, false) ↦ undef`. -/
def ofBoolPair (p : Bool × Bool) : Kleene3 :=
  if p.2 then (if p.1 then trueVal else falseVal) else undef

lemma ofBoolPair_def (p : Bool × Bool) :
    ofBoolPair p = if p.2 then (if p.1 then trueVal else falseVal) else undef := rfl

@[simp, grind =] theorem ofBoolPair_true_true : ofBoolPair (true, true) = trueVal := rfl

@[simp, grind =] theorem ofBoolPair_false_true : ofBoolPair (false, true) = falseVal := rfl

@[simp, grind =] theorem ofBoolPair_true_false : ofBoolPair (true, false) = undef := rfl

@[simp, grind =] theorem ofBoolPair_false_false : ofBoolPair (false, false) = undef := rfl

/-- `ofBoolPair p = trueVal` if and only if `p = (true, true)`. -/
@[simp, grind =] theorem ofBoolPair_eq_trueVal_iff {p : Bool × Bool} :
    ofBoolPair p = trueVal ↔ p = (true, true) := by
  rcases p with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp

/-- `ofBoolPair p = falseVal` if and only if `p = (false, true)`. -/
@[simp, grind =] theorem ofBoolPair_eq_falseVal_iff {p : Bool × Bool} :
    ofBoolPair p = falseVal ↔ p = (false, true) := by
  rcases p with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp

/-- `ofBoolPair p = undef` if and only if the definedness coordinate `p.2` is `false`. -/
@[simp, grind =] theorem ofBoolPair_eq_undef_iff {p : Bool × Bool} :
    ofBoolPair p = undef ↔ p.2 = false := by
  rcases p with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp

/-- Canonical section of `Kleene3.ofBoolPair`, mapping `trueVal ↦ (true, true)`,
`undef ↦ (false, false)`, and `falseVal ↦ (false, true)`. -/
def toBoolPair : Kleene3 → Bool × Bool
  | trueVal => (true, true)
  | undef => (false, false)
  | falseVal => (false, true)

lemma toBoolPair_def (x : Kleene3) :
    x.toBoolPair = match x with
      | trueVal => (true, true) | undef => (false, false) | falseVal => (false, true) := rfl

@[simp, grind =] theorem toBoolPair_trueVal : trueVal.toBoolPair = (true, true) := rfl

@[simp, grind =] theorem toBoolPair_undef : undef.toBoolPair = (false, false) := rfl

@[simp, grind =] theorem toBoolPair_falseVal : falseVal.toBoolPair = (false, true) := rfl

@[simp, grind =] theorem ofBoolPair_toBoolPair (x : Kleene3) : ofBoolPair x.toBoolPair = x := by
  cases x <;> rfl

/-- The four-to-three compression map `Kleene3.ofBoolPair` is surjective. -/
theorem surjective_ofBoolPair : Function.Surjective ofBoolPair :=
  fun x ↦ ⟨x.toBoolPair, ofBoolPair_toBoolPair x⟩

/-- `Kleene3.ofBoolPair` intertwines `fourNeg` on `Bool × Bool` with `wkNeg` on `Kleene3`. -/
@[simp, grind =] theorem ofBoolPair_fourNeg (p : Bool × Bool) :
    ofBoolPair (fourNeg p) = wkNeg (ofBoolPair p) := by
  rcases p with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> rfl

/-- `Kleene3.ofBoolPair` intertwines `fourAnd` on `Bool × Bool` with `wkAnd` on `Kleene3`. -/
@[simp, grind =] theorem ofBoolPair_fourAnd (p q : Bool × Bool) :
    ofBoolPair (fourAnd p q) = wkAnd (ofBoolPair p) (ofBoolPair q) := by
  rcases p with ⟨a₁, a₂⟩; rcases q with ⟨b₁, b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl

/-- `Kleene3.ofBoolPair` intertwines `fourOr` on `Bool × Bool` with `wkOr` on `Kleene3`. -/
@[simp, grind =] theorem ofBoolPair_fourOr (p q : Bool × Bool) :
    ofBoolPair (fourOr p q) = wkOr (ofBoolPair p) (ofBoolPair q) := by
  rcases p with ⟨a₁, a₂⟩; rcases q with ⟨b₁, b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl

end Kleene3

/-! ### Propositional Weak Kleene Syntax, Valuation Semantics, and Four-Valued Lift -/

section PropositionalWeakKleene

universe u v w

/-- Propositional formulas of Weak Kleene logic over an arbitrary propositional-variable carrier
`P : Type u`, generated from atomic variables `var` by primitive negation `neg`, conjunction `and`,
and disjunction `or`. -/
inductive WeakKleeneFormula (P : Type u) : Type u where
  /-- Atomic propositional variable `p : P`. -/
  | var (p : P) : WeakKleeneFormula P
  /-- Primitive Weak Kleene negation `¬ A`. -/
  | neg (A : WeakKleeneFormula P) : WeakKleeneFormula P
  /-- Primitive Weak Kleene conjunction `A ∧ B`. -/
  | and (A B : WeakKleeneFormula P) : WeakKleeneFormula P
  /-- Primitive Weak Kleene disjunction `A ∨ B`. -/
  | or (A B : WeakKleeneFormula P) : WeakKleeneFormula P
  deriving DecidableEq

namespace WeakKleeneFormula

variable {P : Type u} {Q : Type v} {R : Type w}

/-- When `P` is inhabited, `WeakKleeneFormula P` is inhabited by `var default`. -/
instance instInhabited [Inhabited P] : Inhabited (WeakKleeneFormula P) := ⟨var default⟩

private def toPolish : WeakKleeneFormula P → List (P ⊕ Fin 3)
  | var p => [.inl p]
  | neg A => .inr 0 :: A.toPolish
  | and A B => .inr 1 :: (A.toPolish ++ B.toPolish)
  | or A B => .inr 2 :: (A.toPolish ++ B.toPolish)

private lemma toPolish_append_inj {A : WeakKleeneFormula P} :
    ∀ {B : WeakKleeneFormula P} {l₁ l₂ : List (P ⊕ Fin 3)},
      A.toPolish ++ l₁ = B.toPolish ++ l₂ → A = B ∧ l₁ = l₂ := by
  induction A with
  | var p =>
    intro B l₁ l₂ h
    cases B with
    | var q =>
      simp only [toPolish, List.cons_append, List.nil_append, List.cons.injEq, Sum.inl.injEq] at h
      exact ⟨congrArg var h.1, h.2⟩
    | _ => simp [toPolish] at h
  | neg A ih =>
    intro B l₁ l₂ h
    cases B with
    | neg B₁ =>
      simp only [toPolish, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩
    | _ => simp [toPolish] at h
  | and A₁ A₂ ih₁ ih₂ =>
    intro B l₁ l₂ h
    cases B with
    | and B₁ B₂ =>
      simp only [toPolish, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h₂⟩ := ih₁ h; obtain ⟨rfl, rfl⟩ := ih₂ h₂; exact ⟨rfl, rfl⟩
    | _ => simp [toPolish] at h
  | or A₁ A₂ ih₁ ih₂ =>
    intro B l₁ l₂ h
    cases B with
    | or B₁ B₂ =>
      simp only [toPolish, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h₂⟩ := ih₁ h; obtain ⟨rfl, rfl⟩ := ih₂ h₂; exact ⟨rfl, rfl⟩
    | _ => simp [toPolish] at h

/-- When `P` is countable, `WeakKleeneFormula P` is countable. -/
instance instCountable [Countable P] : Countable (WeakKleeneFormula P) :=
  Function.Injective.countable fun A B h ↦
    (toPolish_append_inj (l₁ := []) (l₂ := []) (by simpa using h)).1

/-- Functorial renaming of propositional variables along `f : P → Q`. -/
def map (f : P → Q) : WeakKleeneFormula P → WeakKleeneFormula Q
  | var p => var (f p)
  | neg A => (A.map f).neg
  | and A B => (A.map f).and (B.map f)
  | or A B => (A.map f).or (B.map f)

lemma map_def (f : P → Q) (A : WeakKleeneFormula P) :
    A.map f = match A with
      | var p => var (f p) | neg B => (B.map f).neg
      | and B C => (B.map f).and (C.map f) | or B C => (B.map f).or (C.map f) := by
  cases A <;> rfl

@[simp, grind =] theorem map_var (f : P → Q) (p : P) : (var p).map f = var (f p) := rfl

@[simp, grind =] theorem map_neg (f : P → Q) (A : WeakKleeneFormula P) :
    A.neg.map f = (A.map f).neg := rfl

@[simp, grind =] theorem map_and (f : P → Q) (A B : WeakKleeneFormula P) :
    (A.and B).map f = (A.map f).and (B.map f) := rfl

@[simp, grind =] theorem map_or (f : P → Q) (A B : WeakKleeneFormula P) :
    (A.or B).map f = (A.map f).or (B.map f) := rfl

/-- `map id` is the identity on `WeakKleeneFormula P`. -/
@[simp, grind =] theorem map_id (A : WeakKleeneFormula P) : A.map id = A := by
  induction A <;> simp [*]

/-- `map` is functorial under function composition. -/
theorem map_comp (g : Q → R) (f : P → Q) (A : WeakKleeneFormula P) :
    (A.map f).map g = A.map (g ∘ f) := by induction A <;> simp [*]

/-- Equivalence of Weak Kleene formula types induced by an equivalence of variable types `P ≃ Q`. -/
def mapEquiv (e : P ≃ Q) : WeakKleeneFormula P ≃ WeakKleeneFormula Q where
  toFun := map e
  invFun := map e.symm
  left_inv A := by rw [map_comp, e.symm_comp_self, map_id]
  right_inv B := by rw [map_comp, e.self_comp_symm, map_id]

lemma mapEquiv_def (e : P ≃ Q) :
    mapEquiv e = ⟨map e, map e.symm, fun A ↦ by rw [map_comp, e.symm_comp_self, map_id],
      fun B ↦ by rw [map_comp, e.self_comp_symm, map_id]⟩ := rfl

@[simp, grind =] theorem mapEquiv_apply (e : P ≃ Q) (A : WeakKleeneFormula P) :
    mapEquiv e A = A.map e := rfl

@[simp, grind =] theorem mapEquiv_symm_apply (e : P ≃ Q) (B : WeakKleeneFormula Q) :
    (mapEquiv e).symm B = B.map e.symm := rfl

/-- Set of propositional variables occurring in a formula `A : WeakKleeneFormula P`. -/
def varSet : WeakKleeneFormula P → Set P
  | var p => {p}
  | neg A => A.varSet
  | and A B => A.varSet ∪ B.varSet
  | or A B => A.varSet ∪ B.varSet

lemma varSet_def (A : WeakKleeneFormula P) :
    A.varSet = match A with
      | var p => {p} | neg B => B.varSet | and B C | or B C => B.varSet ∪ C.varSet := by
  cases A <;> rfl

@[simp, grind =] theorem varSet_var (p : P) : (var p).varSet = {p} := rfl

@[simp, grind =] theorem varSet_neg (A : WeakKleeneFormula P) : A.neg.varSet = A.varSet := rfl

@[simp, grind =] theorem varSet_and (A B : WeakKleeneFormula P) :
    (A.and B).varSet = A.varSet ∪ B.varSet := rfl

@[simp, grind =] theorem varSet_or (A B : WeakKleeneFormula P) :
    (A.or B).varSet = A.varSet ∪ B.varSet := rfl

@[simp, grind =] theorem varSet_map (f : P → Q) (A : WeakKleeneFormula P) :
    (A.map f).varSet = f '' A.varSet := by induction A <;> simp [Set.image_union, *]

/-- Every Weak Kleene formula contains at least one propositional variable, since the syntax has no
nullary logical constants. -/
theorem varSet_nonempty (A : WeakKleeneFormula P) : A.varSet.Nonempty := by
  induction A with
  | var p => exact ⟨p, rfl⟩
  | neg _ ih => exact ih
  | and _ _ ih _ | or _ _ ih _ => exact ih.mono Set.subset_union_left

/-- Any formula `A : WeakKleeneFormula P` witnesses that the variable carrier `P` is nonempty. -/
theorem nonempty_of_formula : WeakKleeneFormula P → Nonempty P
  | var p => ⟨p⟩
  | neg A | and A _ | or A _ => nonempty_of_formula A

/-- Compositional Weak Kleene truth-value evaluation of a formula under `V : P → Kleene3`. -/
def eval (V : P → Kleene3) : WeakKleeneFormula P → Kleene3
  | var p => V p
  | neg A => Kleene3.wkNeg (A.eval V)
  | and A B => Kleene3.wkAnd (A.eval V) (B.eval V)
  | or A B => Kleene3.wkOr (A.eval V) (B.eval V)

lemma eval_def (V : P → Kleene3) (A : WeakKleeneFormula P) :
    A.eval V = match A with
      | var p => V p | neg B => Kleene3.wkNeg (B.eval V)
      | and B C => Kleene3.wkAnd (B.eval V) (C.eval V)
      | or B C => Kleene3.wkOr (B.eval V) (C.eval V) := by
  cases A <;> rfl

@[simp, grind =] theorem eval_var (V : P → Kleene3) (p : P) : (var p).eval V = V p := rfl

@[simp, grind =] theorem eval_neg (V : P → Kleene3) (A : WeakKleeneFormula P) :
    A.neg.eval V = Kleene3.wkNeg (A.eval V) := rfl

@[simp, grind =] theorem eval_and (V : P → Kleene3) (A B : WeakKleeneFormula P) :
    (A.and B).eval V = Kleene3.wkAnd (A.eval V) (B.eval V) := rfl

@[simp, grind =] theorem eval_or (V : P → Kleene3) (A B : WeakKleeneFormula P) :
    (A.or B).eval V = Kleene3.wkOr (A.eval V) (B.eval V) := rfl

/-- Evaluation of a renamed formula `A.map f` pulls back the valuation along `f`. -/
@[simp, grind =] theorem eval_map (f : P → Q) (V : Q → Kleene3) (A : WeakKleeneFormula P) :
    (A.map f).eval V = A.eval (V ∘ f) := by induction A <;> simp [*]

/-- Coincidence lemma: `A.eval V` depends only on the values of `V` on `A.varSet`. -/
theorem eval_congr {V₁ V₂ : P → Kleene3} {A : WeakKleeneFormula P}
    (h : ∀ p ∈ A.varSet, V₁ p = V₂ p) : A.eval V₁ = A.eval V₂ := by
  induction A with
  | var p => exact h p rfl
  | neg _ ih => simp [ih h]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp [ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp),
      ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp)]

/-- Infectiousness of `undef`: `A.eval V = .undef` if and only if some variable in `A.varSet` is
assigned `.undef` by `V`. -/
theorem eval_eq_undef_iff {V : P → Kleene3} {A : WeakKleeneFormula P} :
    A.eval V = .undef ↔ ∃ p ∈ A.varSet, V p = .undef := by
  induction A with
  | var p => simp
  | neg _ ih => simpa using ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂, or_and_right, exists_or]

/-- `A.eval V ≠ .undef` if and only if every variable in `A.varSet` is defined under `V`. -/
theorem eval_ne_undef_iff {V : P → Kleene3} {A : WeakKleeneFormula P} :
    A.eval V ≠ .undef ↔ ∀ p ∈ A.varSet, V p ≠ .undef := by
  rw [Ne, eval_eq_undef_iff]; push Not; rfl

/-- Designated-truth satisfaction $V \vDash_{\mathrm{wK}} A$ of `A` under `V : P → Kleene3`,
holding when `A.eval V = .trueVal`. -/
def Satisfies (V : P → Kleene3) (A : WeakKleeneFormula P) : Prop :=
  A.eval V = .trueVal

lemma satisfies_def (V : P → Kleene3) (A : WeakKleeneFormula P) :
    A.Satisfies V = (A.eval V = .trueVal) := rfl

/-- `A.Satisfies V` holds if and only if `A.eval V = .trueVal`. -/
@[simp, grind =] theorem satisfies_iff {V : P → Kleene3} {A : WeakKleeneFormula P} :
    A.Satisfies V ↔ A.eval V = .trueVal := Iff.rfl

/-- Satisfaction clause for an atomic variable `var p`. -/
theorem satisfies_var {V : P → Kleene3} {p : P} : (var p).Satisfies V ↔ V p = .trueVal := Iff.rfl

/-- `A.neg.Satisfies V` holds if and only if `A.eval V = .falseVal`. -/
theorem satisfies_neg_iff {V : P → Kleene3} {A : WeakKleeneFormula P} :
    A.neg.Satisfies V ↔ A.eval V = .falseVal := by simp

/-- Satisfaction clause for conjunction `A.and B`. -/
theorem satisfies_and {V : P → Kleene3} {A B : WeakKleeneFormula P} :
    (A.and B).Satisfies V ↔ A.Satisfies V ∧ B.Satisfies V := by simp

/-- Satisfaction clause for disjunction `A.or B`: both disjuncts are defined and at least one is
satisfied. -/
theorem satisfies_or {V : P → Kleene3} {A B : WeakKleeneFormula P} :
    (A.or B).Satisfies V ↔
      A.eval V ≠ .undef ∧ B.eval V ≠ .undef ∧ (A.Satisfies V ∨ B.Satisfies V) := by simp

/-- Three-branch satisfaction decomposition for `A.or B` in terms of `Satisfies` and `neg`. -/
theorem satisfies_or_iff_cases {V : P → Kleene3} {A B : WeakKleeneFormula P} :
    (A.or B).Satisfies V ↔
      (A.Satisfies V ∧ B.Satisfies V) ∨ (A.Satisfies V ∧ B.neg.Satisfies V) ∨
        (A.neg.Satisfies V ∧ B.Satisfies V) := by
  simp only [satisfies_iff, eval_or, eval_neg, Kleene3.wkNeg_eq_trueVal_iff,
    Kleene3.wkOr_eq_trueVal_iff_disj]

/-- Double-negation equivalence for Weak Kleene satisfaction. -/
theorem satisfies_neg_neg {V : P → Kleene3} {A : WeakKleeneFormula P} :
    A.neg.neg.Satisfies V ↔ A.Satisfies V := by simp

/-- De Morgan satisfaction clause for negated disjunction `(A.or B).neg`. -/
theorem satisfies_neg_or {V : P → Kleene3} {A B : WeakKleeneFormula P} :
    (A.or B).neg.Satisfies V ↔ A.neg.Satisfies V ∧ B.neg.Satisfies V := by simp

/-- De Morgan satisfaction clause for negated conjunction `(A.and B).neg`. -/
theorem satisfies_neg_and {V : P → Kleene3} {A B : WeakKleeneFormula P} :
    (A.and B).neg.Satisfies V ↔ (A.neg.or B.neg).Satisfies V := by simp [Kleene3.wkNeg_wkAnd]

/-- Definedness characterization via excluded middle: `(A.or A.neg).Satisfies V` holds iff
`A.eval V ≠ .undef`. -/
theorem satisfies_or_neg_self_iff {V : P → Kleene3} {A : WeakKleeneFormula P} :
    (A.or A.neg).Satisfies V ↔ A.eval V ≠ .undef := by
  simp only [satisfies_iff, eval_or, eval_neg, Kleene3.wkOr_wkNeg_self_eq_trueVal_iff]

/-- No Weak Kleene valuation simultaneously satisfies `A` and `A.neg`. -/
theorem not_satisfies_and_satisfies_neg {V : P → Kleene3} {A : WeakKleeneFormula P} :
    ¬ (A.Satisfies V ∧ A.neg.Satisfies V) := by
  simp only [satisfies_iff, eval_neg, Kleene3.wkNeg_eq_trueVal_iff]
  rintro ⟨h₁, h₂⟩
  exact absurd (h₁.symm.trans h₂) nofun

/-- Semantic Weak Kleene entailment $\Gamma \vDash_{\mathrm{wK}} A$: every valuation satisfying all
premises in `Γ` also satisfies `A`. -/
def Entails (Γ : Set (WeakKleeneFormula P)) (A : WeakKleeneFormula P) : Prop :=
  ∀ V : P → Kleene3, (∀ B ∈ Γ, B.Satisfies V) → A.Satisfies V

lemma entails_def (Γ : Set (WeakKleeneFormula P)) (A : WeakKleeneFormula P) :
    Entails Γ A = ∀ V : P → Kleene3, (∀ B ∈ Γ, B.Satisfies V) → A.Satisfies V := rfl

/-- Characterization of `WeakKleeneFormula.Entails`. -/
@[simp, grind =] theorem entails_iff {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P} :
    Entails Γ A ↔ ∀ V : P → Kleene3, (∀ B ∈ Γ, B.Satisfies V) → A.Satisfies V := Iff.rfl

/-- Reflexivity / membership rule for `Entails`. -/
theorem Entails.of_mem {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P} (h : A ∈ Γ) :
    Entails Γ A := fun _ hΓ ↦ hΓ A h

/-- Monotonicity of `Entails` in the premise set. -/
theorem Entails.mono {Γ Δ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P}
    (hsub : Γ ⊆ Δ) (h : Entails Γ A) : Entails Δ A :=
  fun V hΔ ↦ h V fun B hB ↦ hΔ B (hsub hB)

/-- Transitivity / cut rule for `Entails`. -/
theorem Entails.cut {Γ Δ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P}
    (hΓ : ∀ B ∈ Δ, Entails Γ B) (hΔ : Entails Δ A) : Entails Γ A :=
  fun V hV ↦ hΔ V fun B hB ↦ hΓ B hB V hV

/-- Ex falso quodlibet for Weak Kleene entailment: `{A, A.neg}` entails every formula `B`. -/
theorem entails_pair_contradiction (A B : WeakKleeneFormula P) : Entails {A, A.neg} B :=
  fun _ h ↦ False.elim <| not_satisfies_and_satisfies_neg
    ⟨h A (Set.mem_insert _ _), h A.neg (Set.mem_insert_of_mem _ rfl)⟩

/-- Classical first-coordinate Boolean valuation $\mathrm{Val}_1^{V_4}(A)$ under a four-valued
assignment `V₄ : P → Bool × Bool`. -/
def evalClassical (V₄ : P → Bool × Bool) : WeakKleeneFormula P → Bool
  | var p => (V₄ p).1
  | neg A => !(A.evalClassical V₄)
  | and A B => A.evalClassical V₄ && B.evalClassical V₄
  | or A B => A.evalClassical V₄ || B.evalClassical V₄

lemma evalClassical_def (V₄ : P → Bool × Bool) (A : WeakKleeneFormula P) :
    A.evalClassical V₄ = match A with
      | var p => (V₄ p).1 | neg B => !(B.evalClassical V₄)
      | and B C => B.evalClassical V₄ && C.evalClassical V₄
      | or B C => B.evalClassical V₄ || C.evalClassical V₄ := by
  cases A <;> rfl

@[simp, grind =] theorem evalClassical_var (V₄ : P → Bool × Bool) (p : P) :
    (var p).evalClassical V₄ = (V₄ p).1 := rfl

@[simp, grind =] theorem evalClassical_neg (V₄ : P → Bool × Bool) (A : WeakKleeneFormula P) :
    A.neg.evalClassical V₄ = !(A.evalClassical V₄) := rfl

@[simp, grind =] theorem evalClassical_and (V₄ : P → Bool × Bool) (A B : WeakKleeneFormula P) :
    (A.and B).evalClassical V₄ = (A.evalClassical V₄ && B.evalClassical V₄) := rfl

@[simp, grind =] theorem evalClassical_or (V₄ : P → Bool × Bool) (A B : WeakKleeneFormula P) :
    (A.or B).evalClassical V₄ = (A.evalClassical V₄ || B.evalClassical V₄) := rfl

/-- False-infectious second-coordinate Boolean valuation $\mathrm{Val}_2^{V_4}(A)$ under a
four-valued assignment `V₄ : P → Bool × Bool`. -/
def evalInfectious (V₄ : P → Bool × Bool) : WeakKleeneFormula P → Bool
  | var p => (V₄ p).2
  | neg A => A.evalInfectious V₄
  | and A B => A.evalInfectious V₄ && B.evalInfectious V₄
  | or A B => A.evalInfectious V₄ && B.evalInfectious V₄

lemma evalInfectious_def (V₄ : P → Bool × Bool) (A : WeakKleeneFormula P) :
    A.evalInfectious V₄ = match A with
      | var p => (V₄ p).2 | neg B => B.evalInfectious V₄
      | and B C | or B C => B.evalInfectious V₄ && C.evalInfectious V₄ := by
  cases A <;> rfl

@[simp, grind =] theorem evalInfectious_var (V₄ : P → Bool × Bool) (p : P) :
    (var p).evalInfectious V₄ = (V₄ p).2 := rfl

@[simp, grind =] theorem evalInfectious_neg (V₄ : P → Bool × Bool) (A : WeakKleeneFormula P) :
    A.neg.evalInfectious V₄ = A.evalInfectious V₄ := rfl

@[simp, grind =] theorem evalInfectious_and (V₄ : P → Bool × Bool) (A B : WeakKleeneFormula P) :
    (A.and B).evalInfectious V₄ = (A.evalInfectious V₄ && B.evalInfectious V₄) := rfl

@[simp, grind =] theorem evalInfectious_or (V₄ : P → Bool × Bool) (A B : WeakKleeneFormula P) :
    (A.or B).evalInfectious V₄ = (A.evalInfectious V₄ && B.evalInfectious V₄) := rfl

/-- Classical negation coordinate equivalence: `A.neg.evalClassical V₄ = true` iff
`A.evalClassical V₄ = false`. -/
theorem evalClassical_neg_eq_true_iff {V₄ : P → Bool × Bool} {A : WeakKleeneFormula P} :
    A.neg.evalClassical V₄ = true ↔ A.evalClassical V₄ = false := by simp

/-- Classical conjunction coordinate equivalence: `(A.and B).evalClassical V₄ = true` iff both
factors evaluate to `true`. -/
theorem evalClassical_and_eq_true_iff {V₄ : P → Bool × Bool} {A B : WeakKleeneFormula P} :
    (A.and B).evalClassical V₄ = true ↔
      A.evalClassical V₄ = true ∧ B.evalClassical V₄ = true := by simp

/-- Classical disjunction coordinate equivalence: `(A.or B).evalClassical V₄ = true` iff at least
one disjunct evaluates to `true`. -/
theorem evalClassical_or_eq_true_iff {V₄ : P → Bool × Bool} {A B : WeakKleeneFormula P} :
    (A.or B).evalClassical V₄ = true ↔
      A.evalClassical V₄ = true ∨ B.evalClassical V₄ = true := by simp

/-- Infectious negation coordinate equivalence: `A.neg.evalInfectious V₄ = false` iff
`A.evalInfectious V₄ = false`. -/
theorem evalInfectious_neg_eq_false_iff {V₄ : P → Bool × Bool} {A : WeakKleeneFormula P} :
    A.neg.evalInfectious V₄ = false ↔ A.evalInfectious V₄ = false := Iff.rfl

/-- Infectious conjunction coordinate equivalence: `(A.and B).evalInfectious V₄ = false` iff at
least one conjunct has infectious coordinate `false`. -/
theorem evalInfectious_and_eq_false_iff {V₄ : P → Bool × Bool} {A B : WeakKleeneFormula P} :
    (A.and B).evalInfectious V₄ = false ↔
      A.evalInfectious V₄ = false ∨ B.evalInfectious V₄ = false := by
  rw [evalInfectious_and, Bool.and_eq_false_iff]

/-- Infectious disjunction coordinate equivalence: `(A.or B).evalInfectious V₄ = false` iff at
least one disjunct has infectious coordinate `false`. -/
theorem evalInfectious_or_eq_false_iff {V₄ : P → Bool × Bool} {A B : WeakKleeneFormula P} :
    (A.or B).evalInfectious V₄ = false ↔
      A.evalInfectious V₄ = false ∨ B.evalInfectious V₄ = false := by
  rw [evalInfectious_or, Bool.and_eq_false_iff]

/-- Fundamental four-valued compression theorem: compressing the pair of classical and infectious
Boolean evaluations of `A` coincides with evaluating `A` under the pointwise compressed three-valued
valuation `fun p ↦ Kleene3.ofBoolPair (V₄ p)`. -/
theorem ofBoolPair_evalClassical_evalInfectious (V₄ : P → Bool × Bool)
    (A : WeakKleeneFormula P) :
    Kleene3.ofBoolPair (A.evalClassical V₄, A.evalInfectious V₄) =
      A.eval (fun p ↦ Kleene3.ofBoolPair (V₄ p)) := by
  induction A with
  | var _ => rfl
  | neg B ih =>
    change Kleene3.ofBoolPair (Kleene3.fourNeg (B.evalClassical V₄, B.evalInfectious V₄)) = _
    rw [Kleene3.ofBoolPair_fourNeg, ih, eval_neg]
  | and B C ihB ihC =>
    change Kleene3.ofBoolPair
      (Kleene3.fourAnd (B.evalClassical V₄, B.evalInfectious V₄)
        (C.evalClassical V₄, C.evalInfectious V₄)) = _
    rw [Kleene3.ofBoolPair_fourAnd, ihB, ihC, eval_and]
  | or B C ihB ihC =>
    change Kleene3.ofBoolPair
      (Kleene3.fourOr (B.evalClassical V₄, B.evalInfectious V₄)
        (C.evalClassical V₄, C.evalInfectious V₄)) = _
    rw [Kleene3.ofBoolPair_fourOr, ihB, ihC, eval_or]

/-- Satisfaction under a compressed four-valued assignment holds iff both the classical and
infectious coordinates evaluate to `true`. -/
theorem satisfies_ofBoolPair_iff {V₄ : P → Bool × Bool} {A : WeakKleeneFormula P} :
    A.Satisfies (fun p ↦ Kleene3.ofBoolPair (V₄ p)) ↔
      A.evalClassical V₄ = true ∧ A.evalInfectious V₄ = true := by
  rw [satisfies_iff, ← ofBoolPair_evalClassical_evalInfectious, Kleene3.ofBoolPair_eq_trueVal_iff,
    Prod.mk.injEq]

/-- Every Weak Kleene formula evaluates to `undef` under the constant `undef` valuation. -/
@[simp, grind =] theorem eval_const_undef (A : WeakKleeneFormula P) :
    A.eval (fun _ ↦ .undef) = .undef := by induction A <;> simp [*]

/-- No Weak Kleene formula is satisfied by the constant `undef` valuation. -/
theorem not_satisfies_const_undef (A : WeakKleeneFormula P) :
    ¬ A.Satisfies (fun _ ↦ .undef) := by simp

/-- Absence of Weak Kleene tautologies: every formula is falsified (left unsatisfied) by at least
one three-valued valuation. -/
theorem exists_not_satisfies (A : WeakKleeneFormula P) : ∃ V : P → Kleene3, ¬ A.Satisfies V :=
  ⟨fun _ ↦ .undef, not_satisfies_const_undef A⟩

/-- No Weak Kleene formula is entailed by the empty premise set `∅`. -/
theorem not_entails_empty (A : WeakKleeneFormula P) : ¬ Entails ∅ A := by
  intro h
  exact not_satisfies_const_undef A (h (fun _ ↦ .undef) (by simp))

end WeakKleeneFormula

end PropositionalWeakKleene
