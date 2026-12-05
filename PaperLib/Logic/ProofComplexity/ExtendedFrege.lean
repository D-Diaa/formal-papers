module

public import PaperLib.Computability.ProofComplexity.CookReckhow
public import PaperLib.Logic.ProofComplexity.FregeModP
public import PaperLib.Logic.Propositional.Basic
public import PaperLib.Computability.Circuit.Defs.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Propositional Frege and Extended Frege Proof Systems

This module formalizes Frege and Extended Frege proof systems over the canonical De Morgan
propositional formula type `PropositionalLogic.PropFormula`
(`PaperLib.Logic.Propositional.Basic`), the Tseitin--Cook--Reckhow extension soundness theorem,
polynomial-size simulation of Frege by Extended Frege via `ProofComplexity.PolySizeSimulates`,
linear-size Tseitin compilation of straight-line De Morgan Boolean circuits
(`BooleanCircuit.Circuit` from `PaperLib.Computability.Circuit.Defs.Basic`), and concrete
non-degenerate witnesses. All results are proved under standard Lean axioms.

## Main declarations

- `ProofComplexity.propConst`, `ProofComplexity.propSize`, `ProofComplexity.propVars`,
  `ProofComplexity.propSubst`, `ProofComplexity.propRelabel`, `ProofComplexity.toModPFormula`,
  `ProofComplexity.DeMorganSchema.instProp`: size, finite variable support, substitution,
  relabeling, embedding into `ModPFormula`, and schematic instantiation on
  `PropositionalLogic.PropFormula`.
- `ProofComplexity.FregeProof`: Frege derivations over `FregeCalculus` with `steps`, `size`,
  `Proves`, `IsRefutation`, `append`, `extendRule`, `weaken`, `sound`, and
  `IsRefutation.unsatisfiable`.
- `ProofComplexity.ExtendedFregeProof`: Extended Frege derivations with fresh extension axioms
  `q ↔ ψ`, `extVars`, `empty`, `extendHyp`, `extendRule`, `extendExt`,
  `exists_satisfying_extension`, `sound_of_disjoint`, and `IsRefutation.unsatisfiable`.
- `ProofComplexity.FregeProof.toExtendedFregeProof`, `ProofComplexity.UnsatFinset`,
  `ProofComplexity.FregeRefutation`, `ProofComplexity.EFRefutation`,
  `ProofComplexity.polySizeSimulates_frege_extendedFrege`: Frege-to-EF embedding and
  polynomial-size simulation bounded by `Polynomial.X`.
- `ProofComplexity.tseitinWireFormula`, `ProofComplexity.tseitinGateFormula`,
  `ProofComplexity.tseitinGateAxiom`, `ProofComplexity.tseitinExtensionAxioms`,
  `ProofComplexity.tseitinExtensionProof`, `ProofComplexity.exists_ef_circuit_equiv`:
  linear-size (`≤ 13 * C.size`) Tseitin compilation of `BooleanCircuit.Circuit` into
  `ExtendedFregeProof`.
- `ProofComplexity.witnessExtProof`, `ProofComplexity.witnessExtProof_spec`,
  `ProofComplexity.witnessExt_assignment_repair`, `ProofComplexity.witnessExtRefutation`,
  `ProofComplexity.witnessExtRefutation_spec`, `ProofComplexity.witnessTseitinAnd_spec`:
  non-degenerate Extended Frege and Tseitin compilation witnesses over `demorganFrege`.
-/

public section

namespace ProofComplexity

open PropositionalLogic

section PropSyntax

variable {σ τ : Type*}

/-- Embed a Boolean constant `b : Bool` as `PropFormula.top` (`true`) or `PropFormula.bot`
(`false`). -/
def propConst (b : Bool) : PropFormula σ := if b then .top else .bot

/-- Definitional expansion of `propConst`. -/
theorem propConst_def (b : Bool) : (propConst b : PropFormula σ) = if b then .top else .bot := by
  rfl

@[simp, grind =] theorem propConst_true : (propConst true : PropFormula σ) = .top := by rfl

@[simp, grind =] theorem propConst_false : (propConst false : PropFormula σ) = .bot := by rfl

@[simp, grind =] theorem eval_propConst (a : σ → Bool) (b : Bool) :
    PropositionalLogic.eval a (propConst b) = b := by cases b <;> rfl

/-- Syntactic size (total number of connectives, constants, and variable occurrences). -/
def propSize : PropFormula σ → ℕ
  | .var _ => 1
  | .top => 1
  | .bot => 1
  | .neg φ => propSize φ + 1
  | .and φ ψ => propSize φ + propSize ψ + 1
  | .or φ ψ => propSize φ + propSize ψ + 1

/-- Definitional expansion of `propSize`. -/
theorem propSize_def (φ : PropFormula σ) :
    propSize φ =
      match φ with
      | .var _ => 1 | .top => 1 | .bot => 1 | .neg φ₁ => propSize φ₁ + 1
      | .and φ₁ φ₂ => propSize φ₁ + propSize φ₂ + 1
      | .or φ₁ φ₂ => propSize φ₁ + propSize φ₂ + 1 := by cases φ <;> rfl

@[simp, grind =] theorem propSize_var (x : σ) : propSize (PropFormula.var x) = 1 := by rfl

@[simp, grind =] theorem propSize_top : propSize (PropFormula.top : PropFormula σ) = 1 := by rfl

@[simp, grind =] theorem propSize_bot : propSize (PropFormula.bot : PropFormula σ) = 1 := by rfl

@[simp, grind =] theorem propSize_propConst (b : Bool) :
    propSize (propConst b : PropFormula σ) = 1 := by cases b <;> rfl

@[simp, grind =] theorem propSize_neg (φ : PropFormula σ) :
    propSize (.neg φ) = propSize φ + 1 := by rfl

@[simp, grind =] theorem propSize_and (φ ψ : PropFormula σ) :
    propSize (.and φ ψ) = propSize φ + propSize ψ + 1 := by rfl

@[simp, grind =] theorem propSize_or (φ ψ : PropFormula σ) :
    propSize (.or φ ψ) = propSize φ + propSize ψ + 1 := by rfl

@[simp, grind =] theorem propSize_imp (φ ψ : PropFormula σ) :
    propSize (imp φ ψ) = propSize φ + propSize ψ + 2 := by
  rw [imp_def, propSize_or, propSize_neg]; omega

@[simp, grind =] theorem propSize_iff (φ ψ : PropFormula σ) :
    propSize (PropositionalLogic.iff φ ψ) = 2 * propSize φ + 2 * propSize ψ + 5 := by
  rw [PropositionalLogic.iff_def, propSize_and, propSize_imp, propSize_imp]; omega

/-- Every propositional formula has strictly positive syntactic size. -/
theorem propSize_pos (φ : PropFormula σ) : 0 < propSize φ := by cases φ <;> simp

/-- Finite set of propositional variables occurring in a formula over arbitrary `σ`. -/
def propVars [DecidableEq σ] : PropFormula σ → Finset σ
  | .var x => {x}
  | .top => ∅
  | .bot => ∅
  | .neg φ => propVars φ
  | .and φ ψ => propVars φ ∪ propVars ψ
  | .or φ ψ => propVars φ ∪ propVars ψ

/-- Definitional expansion of `propVars`. -/
theorem propVars_def [DecidableEq σ] (φ : PropFormula σ) :
    propVars φ =
      match φ with
      | .var x => {x} | .top => ∅ | .bot => ∅ | .neg φ₁ => propVars φ₁
      | .and φ₁ φ₂ => propVars φ₁ ∪ propVars φ₂
      | .or φ₁ φ₂ => propVars φ₁ ∪ propVars φ₂ := by cases φ <;> rfl

@[simp, grind =] theorem propVars_var [DecidableEq σ] (x : σ) :
    propVars (PropFormula.var x) = {x} := by rfl

@[simp, grind =] theorem propVars_top [DecidableEq σ] :
    propVars (PropFormula.top : PropFormula σ) = ∅ := by rfl

@[simp, grind =] theorem propVars_bot [DecidableEq σ] :
    propVars (PropFormula.bot : PropFormula σ) = ∅ := by rfl

@[simp, grind =] theorem propVars_propConst [DecidableEq σ] (b : Bool) :
    propVars (propConst b : PropFormula σ) = ∅ := by cases b <;> rfl

@[simp, grind =] theorem propVars_neg [DecidableEq σ] (φ : PropFormula σ) :
    propVars (.neg φ) = propVars φ := by rfl

@[simp, grind =] theorem propVars_and [DecidableEq σ] (φ ψ : PropFormula σ) :
    propVars (.and φ ψ) = propVars φ ∪ propVars ψ := by rfl

@[simp, grind =] theorem propVars_or [DecidableEq σ] (φ ψ : PropFormula σ) :
    propVars (.or φ ψ) = propVars φ ∪ propVars ψ := by rfl

@[simp, grind =] theorem propVars_imp [DecidableEq σ] (φ ψ : PropFormula σ) :
    propVars (imp φ ψ) = propVars φ ∪ propVars ψ := by rfl

@[simp, grind =] theorem propVars_iff [DecidableEq σ] (φ ψ : PropFormula σ) :
    propVars (PropositionalLogic.iff φ ψ) = propVars φ ∪ propVars ψ := by
  rw [PropositionalLogic.iff_def, propVars_and, propVars_imp, propVars_imp,
    Finset.union_comm (propVars ψ), Finset.union_idempotent]

/-- Simultaneous substitution of formulas `f : σ → PropFormula τ` for variables. -/
def propSubst (f : σ → PropFormula τ) : PropFormula σ → PropFormula τ
  | .var x => f x
  | .top => .top
  | .bot => .bot
  | .neg φ => .neg (propSubst f φ)
  | .and φ ψ => .and (propSubst f φ) (propSubst f ψ)
  | .or φ ψ => .or (propSubst f φ) (propSubst f ψ)

/-- Definitional expansion of `propSubst`. -/
theorem propSubst_def (f : σ → PropFormula τ) (φ : PropFormula σ) :
    propSubst f φ =
      match φ with
      | .var x => f x | .top => .top | .bot => .bot | .neg φ₁ => .neg (propSubst f φ₁)
      | .and φ₁ φ₂ => .and (propSubst f φ₁) (propSubst f φ₂)
      | .or φ₁ φ₂ => .or (propSubst f φ₁) (propSubst f φ₂) := by cases φ <;> rfl

@[simp, grind =] theorem propSubst_var (f : σ → PropFormula τ) (x : σ) :
    propSubst f (.var x) = f x := by rfl

@[simp, grind =] theorem propSubst_top (f : σ → PropFormula τ) :
    propSubst f .top = .top := by rfl

@[simp, grind =] theorem propSubst_bot (f : σ → PropFormula τ) :
    propSubst f .bot = .bot := by rfl

@[simp, grind =] theorem propSubst_propConst (f : σ → PropFormula τ) (b : Bool) :
    propSubst f (propConst b) = propConst b := by cases b <;> rfl

@[simp, grind =] theorem propSubst_neg (f : σ → PropFormula τ) (φ : PropFormula σ) :
    propSubst f (.neg φ) = .neg (propSubst f φ) := by rfl

@[simp, grind =] theorem propSubst_and (f : σ → PropFormula τ) (φ ψ : PropFormula σ) :
    propSubst f (.and φ ψ) = .and (propSubst f φ) (propSubst f ψ) := by rfl

@[simp, grind =] theorem propSubst_or (f : σ → PropFormula τ) (φ ψ : PropFormula σ) :
    propSubst f (.or φ ψ) = .or (propSubst f φ) (propSubst f ψ) := by rfl

@[simp, grind =] theorem propSubst_imp (f : σ → PropFormula τ) (φ ψ : PropFormula σ) :
    propSubst f (imp φ ψ) = imp (propSubst f φ) (propSubst f ψ) := by rfl

@[simp, grind =] theorem propSubst_iff (f : σ → PropFormula τ) (φ ψ : PropFormula σ) :
    propSubst f (PropositionalLogic.iff φ ψ) =
      PropositionalLogic.iff (propSubst f φ) (propSubst f ψ) := by rfl

/-- Evaluating a substituted formula equals evaluating on the substituted truth values. -/
@[simp, grind =] theorem eval_propSubst (f : σ → PropFormula τ) (φ : PropFormula σ) (a : τ → Bool) :
    PropositionalLogic.eval a (propSubst f φ) =
      PropositionalLogic.eval (fun x ↦ PropositionalLogic.eval a (f x)) φ := by
  induction φ <;> simp [*]

/-- Variable relabeling along `f : σ → τ`. -/
def propRelabel (f : σ → τ) (φ : PropFormula σ) : PropFormula τ :=
  propSubst (fun x ↦ .var (f x)) φ

/-- Definitional expansion of `propRelabel`. -/
theorem propRelabel_def (f : σ → τ) (φ : PropFormula σ) :
    propRelabel f φ = propSubst (fun x ↦ .var (f x)) φ := by rfl

@[simp, grind =] theorem propRelabel_var (f : σ → τ) (x : σ) :
    propRelabel f (.var x) = .var (f x) := by rfl

@[simp, grind =] theorem propRelabel_top (f : σ → τ) : propRelabel f .top = .top := by rfl

@[simp, grind =] theorem propRelabel_bot (f : σ → τ) : propRelabel f .bot = .bot := by rfl

@[simp, grind =] theorem propRelabel_neg (f : σ → τ) (φ : PropFormula σ) :
    propRelabel f (.neg φ) = .neg (propRelabel f φ) := by rfl

@[simp, grind =] theorem propRelabel_and (f : σ → τ) (φ ψ : PropFormula σ) :
    propRelabel f (.and φ ψ) = .and (propRelabel f φ) (propRelabel f ψ) := by rfl

@[simp, grind =] theorem propRelabel_or (f : σ → τ) (φ ψ : PropFormula σ) :
    propRelabel f (.or φ ψ) = .or (propRelabel f φ) (propRelabel f ψ) := by rfl

@[simp, grind =] theorem propRelabel_imp (f : σ → τ) (φ ψ : PropFormula σ) :
    propRelabel f (imp φ ψ) = imp (propRelabel f φ) (propRelabel f ψ) := by rfl

@[simp, grind =] theorem propRelabel_iff (f : σ → τ) (φ ψ : PropFormula σ) :
    propRelabel f (PropositionalLogic.iff φ ψ) =
      PropositionalLogic.iff (propRelabel f φ) (propRelabel f ψ) := by rfl

@[simp, grind =] theorem eval_propRelabel (f : σ → τ) (φ : PropFormula σ) (a : τ → Bool) :
    PropositionalLogic.eval a (propRelabel f φ) = PropositionalLogic.eval (a ∘ f) φ := by
  rw [propRelabel_def, eval_propSubst]; rfl

@[simp, grind =] theorem propSize_propRelabel (f : σ → τ) (φ : PropFormula σ) :
    propSize (propRelabel f φ) = propSize φ := by induction φ <;> simp [*]

@[simp, grind =] theorem propVars_propRelabel [DecidableEq σ] [DecidableEq τ] (f : σ → τ)
    (φ : PropFormula σ) : propVars (propRelabel f φ) = (propVars φ).image f := by
  induction φ <;> simp [Finset.image_union, *]

/-- Formula evaluation depends only on the assignment values on `propVars φ`. -/
theorem eval_congr_propVars [DecidableEq σ] {φ : PropFormula σ} {a b : σ → Bool}
    (h : ∀ x ∈ propVars φ, a x = b x) :
    PropositionalLogic.eval a φ = PropositionalLogic.eval b φ := by
  induction φ with
  | var x => exact h x (by simp)
  | top | bot => rfl
  | neg φ ih => simp [ih h]
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ =>
    simp [ih₁ fun x hx ↦ h x (Finset.mem_union_left _ hx),
      ih₂ fun x hx ↦ h x (Finset.mem_union_right _ hx)]

/-- Updating an assignment at a variable outside `propVars φ` leaves `eval` unchanged. -/
theorem eval_update_of_not_mem_propVars [DecidableEq σ] {φ : PropFormula σ} {a : σ → Bool}
    {q : σ} {b : Bool} (hq : q ∉ propVars φ) :
    PropositionalLogic.eval (Function.update a q b) φ = PropositionalLogic.eval a φ :=
  eval_congr_propVars fun x hx ↦ Function.update_of_ne (by rintro rfl; exact hq hx) b a

/-- Canonical embedding of a DeMorgan `PropositionalLogic.PropFormula σ` into `ModPFormula p σ`. -/
def toModPFormula (p : ℕ) : PropFormula σ → ModPFormula p σ
  | .var x => .var x
  | .top => .const true
  | .bot => .const false
  | .neg φ => (toModPFormula p φ).neg
  | .and φ ψ => (toModPFormula p φ).and (toModPFormula p ψ)
  | .or φ ψ => (toModPFormula p φ).or (toModPFormula p ψ)

/-- Definitional expansion of `toModPFormula`. -/
theorem toModPFormula_def (p : ℕ) (φ : PropFormula σ) :
    toModPFormula p φ =
      match φ with
      | .var x => .var x | .top => .const true | .bot => .const false
      | .neg φ₁ => (toModPFormula p φ₁).neg
      | .and φ₁ φ₂ => (toModPFormula p φ₁).and (toModPFormula p φ₂)
      | .or φ₁ φ₂ => (toModPFormula p φ₁).or (toModPFormula p φ₂) := by cases φ <;> rfl

@[simp, grind =] theorem toModPFormula_var (p : ℕ) (x : σ) :
    toModPFormula p (.var x) = .var x := by rfl

@[simp, grind =] theorem toModPFormula_top (p : ℕ) :
    toModPFormula p (.top : PropFormula σ) = .const true := by rfl

@[simp, grind =] theorem toModPFormula_bot (p : ℕ) :
    toModPFormula p (.bot : PropFormula σ) = .const false := by rfl

@[simp, grind =] theorem toModPFormula_propConst (p : ℕ) (b : Bool) :
    toModPFormula p (propConst b : PropFormula σ) = .const b := by cases b <;> rfl

@[simp, grind =] theorem toModPFormula_neg (p : ℕ) (φ : PropFormula σ) :
    toModPFormula p (.neg φ) = (toModPFormula p φ).neg := by rfl

@[simp, grind =] theorem toModPFormula_and (p : ℕ) (φ ψ : PropFormula σ) :
    toModPFormula p (.and φ ψ) = (toModPFormula p φ).and (toModPFormula p ψ) := by rfl

@[simp, grind =] theorem toModPFormula_or (p : ℕ) (φ ψ : PropFormula σ) :
    toModPFormula p (.or φ ψ) = (toModPFormula p φ).or (toModPFormula p ψ) := by rfl

@[simp, grind =] theorem toModPFormula_imp (p : ℕ) (φ ψ : PropFormula σ) :
    toModPFormula p (imp φ ψ) = (toModPFormula p φ).imp (toModPFormula p ψ) := by rfl

@[simp, grind =] theorem toModPFormula_iff (p : ℕ) (φ ψ : PropFormula σ) :
    toModPFormula p (PropositionalLogic.iff φ ψ) =
      (toModPFormula p φ).iff (toModPFormula p ψ) := by rfl

/-- Embedding into `ModPFormula p σ` preserves Boolean truth evaluation. -/
@[simp, grind =] theorem eval_toModPFormula (p : ℕ) (φ : PropFormula σ) (a : σ → Bool) :
    (toModPFormula p φ).eval a = PropositionalLogic.eval a φ := by
  induction φ <;> simp [*]

/-- Embedding into `ModPFormula p σ` preserves syntactic size. -/
@[simp, grind =] theorem size_toModPFormula (p : ℕ) (φ : PropFormula σ) :
    (toModPFormula p φ).size = propSize φ := by
  induction φ <;> simp [*]

namespace DeMorganSchema

/-- Schematic instantiation of a `DeMorganSchema` into `PropositionalLogic.PropFormula σ` via `ρ`.
-/
def instProp (ρ : ℕ → PropFormula σ) : DeMorganSchema → PropFormula σ
  | .const b => propConst b
  | .var n => ρ n
  | .neg s => .neg (instProp ρ s)
  | .or s₁ s₂ => .or (instProp ρ s₁) (instProp ρ s₂)
  | .and s₁ s₂ => .and (instProp ρ s₁) (instProp ρ s₂)

/-- Definitional expansion of `DeMorganSchema.instProp`. -/
theorem instProp_def (ρ : ℕ → PropFormula σ) (s : DeMorganSchema) :
    instProp ρ s =
      match s with
      | .const b => propConst b | .var n => ρ n | .neg s₁ => .neg (instProp ρ s₁)
      | .or s₁ s₂ => .or (instProp ρ s₁) (instProp ρ s₂)
      | .and s₁ s₂ => .and (instProp ρ s₁) (instProp ρ s₂) := by cases s <;> rfl

@[simp, grind =] theorem instProp_const (ρ : ℕ → PropFormula σ) (b : Bool) :
    instProp ρ (.const b) = propConst b := by rfl

@[simp, grind =] theorem instProp_var (ρ : ℕ → PropFormula σ) (n : ℕ) :
    instProp ρ (.var n) = ρ n := by rfl

@[simp, grind =] theorem instProp_neg (ρ : ℕ → PropFormula σ) (s : DeMorganSchema) :
    instProp ρ s.neg = .neg (instProp ρ s) := by rfl

@[simp, grind =] theorem instProp_or (ρ : ℕ → PropFormula σ) (s₁ s₂ : DeMorganSchema) :
    instProp ρ (s₁.or s₂) = .or (instProp ρ s₁) (instProp ρ s₂) := by rfl

@[simp, grind =] theorem instProp_and (ρ : ℕ → PropFormula σ) (s₁ s₂ : DeMorganSchema) :
    instProp ρ (s₁.and s₂) = .and (instProp ρ s₁) (instProp ρ s₂) := by rfl

@[simp, grind =] theorem instProp_imp (ρ : ℕ → PropFormula σ) (s₁ s₂ : DeMorganSchema) :
    instProp ρ (s₁.imp s₂) = PropositionalLogic.imp (instProp ρ s₁) (instProp ρ s₂) := by rfl

@[simp, grind =] theorem instProp_iff (ρ : ℕ → PropFormula σ) (s₁ s₂ : DeMorganSchema) :
    instProp ρ (s₁.iff s₂) = PropositionalLogic.iff (instProp ρ s₁) (instProp ρ s₂) := by rfl

/-- Evaluating an instantiated `DeMorganSchema` equals evaluating on the induced valuation. -/
@[simp, grind =] theorem eval_instProp (s : DeMorganSchema)
    (ρ : ℕ → PropFormula σ) (a : σ → Bool) :
    PropositionalLogic.eval a (s.instProp ρ) =
      s.eval (fun n ↦ PropositionalLogic.eval a (ρ n)) := by
  induction s <;> simp [*]

/-- Instantiation commutes with `toModPFormula`. -/
theorem toModPFormula_instProp {p : ℕ} (s : DeMorganSchema) (ρ : ℕ → PropFormula σ) :
    toModPFormula p (s.instProp ρ) = s.inst (fun n ↦ toModPFormula p (ρ n)) := by
  induction s <;> simp [*]

end DeMorganSchema

end PropSyntax

section FregeAndExtendedFrege

/-- A Frege derivation from a finite hypothesis set `H` using the schematic rules of `F`. -/
structure FregeProof (F : FregeCalculus) {σ : Type*} (H : Finset (PropFormula σ)) where
  /-- Sequence of proof lines. -/
  lines : List (PropFormula σ)
  /-- Every line is either in `H` or obtained from earlier lines via a rule in `F`. -/
  valid : ∀ (k : ℕ) (hk : k < lines.length),
    lines[k] ∈ H ∨
    ∃ r ∈ F.rules, ∃ ρ : ℕ → PropFormula σ,
      lines[k] = DeMorganSchema.instProp ρ r.conclusion ∧
      ∀ s ∈ r.premises,
        ∃ (j : ℕ) (hjk : j < k), lines[j]'(lt_trans hjk hk) = DeMorganSchema.instProp ρ s

namespace FregeProof

variable {F : FregeCalculus} {σ : Type*} {H : Finset (PropFormula σ)}

/-- Number of lines (proof steps) in a Frege derivation. -/
def steps (π : FregeProof F H) : ℕ := π.lines.length

/-- Definitional expansion of `FregeProof.steps`. -/
theorem steps_def (π : FregeProof F H) : π.steps = π.lines.length := by rfl

/-- Total syntactic size of a Frege derivation. -/
def size (π : FregeProof F H) : ℕ := (π.lines.map propSize).sum

/-- Definitional expansion of `FregeProof.size`. -/
theorem size_def (π : FregeProof F H) : π.size = (π.lines.map propSize).sum := by rfl

/-- Predicate asserting that `π` derives `φ`. -/
def Proves (π : FregeProof F H) (φ : PropFormula σ) : Prop := φ ∈ π.lines

/-- Definitional expansion of `FregeProof.Proves`. -/
theorem proves_def (π : FregeProof F H) (φ : PropFormula σ) : π.Proves φ = (φ ∈ π.lines) := by rfl

/-- Characterization of `FregeProof.Proves`. -/
@[simp, grind =] theorem proves_iff (π : FregeProof F H) (φ : PropFormula σ) :
    π.Proves φ ↔ φ ∈ π.lines := by rfl

/-- Predicate asserting that `π` is a refutation of `H` (derives `PropFormula.bot`). -/
def IsRefutation (π : FregeProof F H) : Prop := PropFormula.bot ∈ π.lines

/-- Definitional expansion of `FregeProof.IsRefutation`. -/
theorem isRefutation_def (π : FregeProof F H) :
    π.IsRefutation = (PropFormula.bot ∈ π.lines) := by rfl

/-- Characterization of `FregeProof.IsRefutation`. -/
@[simp, grind =] theorem isRefutation_iff (π : FregeProof F H) :
    π.IsRefutation ↔ PropFormula.bot ∈ π.lines := by rfl

/-- Soundness of Frege derivations: every line holds under every assignment satisfying `H`. -/
theorem sound (π : FregeProof F H) (a : σ → Bool)
    (hH : ∀ ψ ∈ H, PropositionalLogic.eval a ψ = true) :
    ∀ φ ∈ π.lines, PropositionalLogic.eval a φ = true := by
  have hidx : ∀ (k : ℕ) (hk : k < π.lines.length),
      PropositionalLogic.eval a (π.lines[k]) = true := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      rcases π.valid k hk with hmem | ⟨r, _, ρ, hconcl, hprem⟩
      · exact hH _ hmem
      · rw [hconcl, DeMorganSchema.eval_instProp]
        apply r.sound; intro s hs
        rcases hprem s hs with ⟨j, hjk, hj⟩
        have hjval := ih j hjk (lt_trans hjk hk)
        rw [hj, DeMorganSchema.eval_instProp] at hjval; exact hjval
  intro φ hφ; rcases List.mem_iff_getElem.mp hφ with ⟨k, hk, rfl⟩; exact hidx k hk

/-- Soundness of Frege refutations: any refuted hypothesis set `H` is unsatisfiable. -/
theorem IsRefutation.unsatisfiable {π : FregeProof F H} (href : π.IsRefutation) :
    ¬ ∃ a : σ → Bool, ∀ ψ ∈ H, PropositionalLogic.eval a ψ = true := by
  rintro ⟨a, ha⟩; have hfalse := π.sound a ha .bot href; simp at hfalse

/-- Concatenate two Frege derivations over the same hypothesis set `H`. -/
def append (π₁ π₂ : FregeProof F H) : FregeProof F H where
  lines := π₁.lines ++ π₂.lines
  valid k hk := by
    by_cases hlt : k < π₁.lines.length
    · rw [List.getElem_append_left hlt]
      rcases π₁.valid k hlt with hmem | ⟨r, hr, ρ, hconcl, hprem⟩
      · exact Or.inl hmem
      · refine Or.inr ⟨r, hr, ρ, hconcl, fun s hs ↦ ?_⟩
        rcases hprem s hs with ⟨j, hjk, hj⟩
        exact ⟨j, hjk, by rw [List.getElem_append_left (lt_trans hjk hlt)]; exact hj⟩
    · have hk₂ : k - π₁.lines.length < π₂.lines.length := by rw [List.length_append] at hk; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      rcases π₂.valid (k - π₁.lines.length) hk₂ with hmem | ⟨r, hr, ρ, hconcl, hprem⟩
      · exact Or.inl hmem
      · refine Or.inr ⟨r, hr, ρ, hconcl, fun s hs ↦ ?_⟩
        rcases hprem s hs with ⟨j, hjk, hj⟩
        refine ⟨π₁.lines.length + j, by omega, ?_⟩
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simpa [Nat.add_sub_cancel_left] using hj

@[simp, grind =] theorem lines_append (π₁ π₂ : FregeProof F H) :
    (π₁.append π₂).lines = π₁.lines ++ π₂.lines := by rfl

@[simp, grind =] theorem steps_append (π₁ π₂ : FregeProof F H) :
    (π₁.append π₂).steps = π₁.steps + π₂.steps := by simp [steps_def]

@[simp, grind =] theorem size_append (π₁ π₂ : FregeProof F H) :
    (π₁.append π₂).size = π₁.size + π₂.size := by simp [size_def]

/-- Append one inference step obtained by applying `r ∈ F.rules` to previously derived lines. -/
def extendRule (π : FregeProof F H) (r : FregeRule) (hr : r ∈ F.rules)
    (ρ : ℕ → PropFormula σ) (hprem : ∀ s ∈ r.premises, DeMorganSchema.instProp ρ s ∈ π.lines) :
    FregeProof F H where
  lines := π.lines ++ [DeMorganSchema.instProp ρ r.conclusion]
  valid k hk := by
    by_cases hlt : k < π.lines.length
    · rw [List.getElem_append_left hlt]
      rcases π.valid k hlt with hmem | ⟨r', hr', ρ', hconcl, hprem'⟩
      · exact Or.inl hmem
      · refine Or.inr ⟨r', hr', ρ', hconcl, fun s hs ↦ ?_⟩
        rcases hprem' s hs with ⟨j, hjk, hj⟩
        exact ⟨j, hjk, by rw [List.getElem_append_left (lt_trans hjk hlt)]; exact hj⟩
    · have hkEq : k = π.lines.length := by rw [List.length_append] at hk; simp at hk; omega
      subst hkEq; rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      refine Or.inr ⟨r, hr, ρ, rfl, fun s hs ↦ ?_⟩
      rcases List.mem_iff_getElem.mp (hprem s hs) with ⟨j, hj, hget⟩
      exact ⟨j, hj, by rw [List.getElem_append_left hj]; exact hget⟩

@[simp, grind =] theorem lines_extendRule (π : FregeProof F H) (r : FregeRule) (hr : r ∈ F.rules)
    (ρ : ℕ → PropFormula σ) (hprem : ∀ s ∈ r.premises, DeMorganSchema.instProp ρ s ∈ π.lines) :
    (π.extendRule r hr ρ hprem).lines = π.lines ++ [DeMorganSchema.instProp ρ r.conclusion] := by
      rfl

/-- Weakening of a Frege derivation to a larger hypothesis set `H₁ ⊆ H₂`. -/
def weaken {H₁ H₂ : Finset (PropFormula σ)} (hsub : H₁ ⊆ H₂) (π : FregeProof F H₁) :
    FregeProof F H₂ where
  lines := π.lines
  valid k hk := (π.valid k hk).elim (fun hmem ↦ Or.inl (hsub hmem)) Or.inr

@[simp, grind =] theorem lines_weaken {H₁ H₂ : Finset (PropFormula σ)} (hsub : H₁ ⊆ H₂)
    (π : FregeProof F H₁) : (π.weaken hsub).lines = π.lines := by rfl

end FregeProof

/-- An Extended Frege derivation from `H` over `F` with explicit sequential extension axioms
`q ↔ ψ` introducing fresh extension variables `q ∈ extVars` not occurring in `H`, `ψ`, or any
strictly earlier line. -/
structure ExtendedFregeProof (F : FregeCalculus) {σ : Type*} [DecidableEq σ]
    (H : Finset (PropFormula σ)) where
  /-- Sequence of proof lines. -/
  lines : List (PropFormula σ)
  /-- Exact finite set of extension variables introduced by extension axioms. -/
  extVars : Finset σ
  /-- No extension variable occurs in any hypothesis of `H`. -/
  extVars_disjoint_hyp : ∀ q ∈ extVars, ∀ χ ∈ H, q ∉ propVars χ
  /-- Every declared extension variable is introduced by a biconditional line `q ↔ ψ`. -/
  extVars_mem : ∀ q ∈ extVars, ∃ (k : ℕ) (hk : k < lines.length) (ψ : PropFormula σ),
    lines[k] = PropositionalLogic.iff (.var q) ψ
  /-- Every line is in `H`, a Frege rule inference from earlier lines, or a fresh acyclic
  extension axiom `q ↔ ψ` with `q ∈ extVars`. -/
  valid : ∀ (k : ℕ) (hk : k < lines.length),
    lines[k] ∈ H ∨
    (∃ r ∈ F.rules, ∃ ρ : ℕ → PropFormula σ,
      lines[k] = DeMorganSchema.instProp ρ r.conclusion ∧
      ∀ s ∈ r.premises,
        ∃ (j : ℕ) (hjk : j < k), lines[j]'(lt_trans hjk hk) = DeMorganSchema.instProp ρ s) ∨
    (∃ q ∈ extVars, ∃ ψ : PropFormula σ,
      lines[k] = PropositionalLogic.iff (.var q) ψ ∧
      q ∉ propVars ψ ∧
      ∀ (j : ℕ) (hjk : j < k), q ∉ propVars (lines[j]'(lt_trans hjk hk)))

namespace ExtendedFregeProof

variable {F : FregeCalculus} {σ : Type*} [DecidableEq σ] {H : Finset (PropFormula σ)}

/-- Number of lines (proof steps) in an Extended Frege derivation. -/
def steps (π : ExtendedFregeProof F H) : ℕ := π.lines.length

/-- Definitional expansion of `ExtendedFregeProof.steps`. -/
theorem steps_def (π : ExtendedFregeProof F H) : π.steps = π.lines.length := by rfl

/-- Total syntactic size of an Extended Frege derivation. -/
def size (π : ExtendedFregeProof F H) : ℕ := (π.lines.map propSize).sum

/-- Definitional expansion of `ExtendedFregeProof.size`. -/
theorem size_def (π : ExtendedFregeProof F H) :
    π.size = (π.lines.map propSize).sum := by rfl

/-- Predicate asserting that `π` derives `φ`. -/
def Proves (π : ExtendedFregeProof F H) (φ : PropFormula σ) : Prop := φ ∈ π.lines

/-- Definitional expansion of `ExtendedFregeProof.Proves`. -/
theorem proves_def (π : ExtendedFregeProof F H) (φ : PropFormula σ) :
    π.Proves φ = (φ ∈ π.lines) := by rfl

/-- Characterization of `ExtendedFregeProof.Proves`. -/
@[simp, grind =] theorem proves_iff (π : ExtendedFregeProof F H) (φ : PropFormula σ) :
    π.Proves φ ↔ φ ∈ π.lines := by rfl

/-- Predicate asserting that `π` is a refutation of `H` (derives `PropFormula.bot`). -/
def IsRefutation (π : ExtendedFregeProof F H) : Prop := PropFormula.bot ∈ π.lines

/-- Definitional expansion of `ExtendedFregeProof.IsRefutation`. -/
theorem isRefutation_def (π : ExtendedFregeProof F H) :
    π.IsRefutation = (PropFormula.bot ∈ π.lines) := by rfl

/-- Characterization of `ExtendedFregeProof.IsRefutation`. -/
@[simp, grind =] theorem isRefutation_iff (π : ExtendedFregeProof F H) :
    π.IsRefutation ↔ PropFormula.bot ∈ π.lines := by rfl

/-- The empty Extended Frege derivation with no lines and no extension variables. -/
def empty (F : FregeCalculus) (H : Finset (PropFormula σ)) : ExtendedFregeProof F H where
  lines := []
  extVars := ∅
  extVars_disjoint_hyp _ hq := by simp at hq
  extVars_mem _ hq := by simp at hq
  valid _ hk := by simp at hk

@[simp, grind =] theorem lines_empty : (empty F H).lines = [] := by rfl

@[simp, grind =] theorem extVars_empty : (empty F H).extVars = ∅ := by rfl

private theorem extVars_mem_append (π : ExtendedFregeProof F H) (φ : PropFormula σ)
    {q : σ} (hq : q ∈ π.extVars) :
    ∃ (k : ℕ) (hk : k < (π.lines ++ [φ]).length) (ψ : PropFormula σ),
      (π.lines ++ [φ])[k] = PropositionalLogic.iff (.var q) ψ := by
  rcases π.extVars_mem q hq with ⟨k, hk, ψ, hline⟩
  exact ⟨k, by rw [List.length_append]; omega, ψ, by rw [List.getElem_append_left hk]; exact hline⟩

private theorem valid_append_prefix (π : ExtendedFregeProof F H) (φ : PropFormula σ)
    {E : Finset σ} (hE : π.extVars ⊆ E) {k : ℕ} (hlt : k < π.lines.length)
    (hk : k < (π.lines ++ [φ]).length) :
    (π.lines ++ [φ])[k] ∈ H ∨
    (∃ r ∈ F.rules, ∃ ρ : ℕ → PropFormula σ,
      (π.lines ++ [φ])[k] = DeMorganSchema.instProp ρ r.conclusion ∧
      ∀ s ∈ r.premises,
        ∃ (j : ℕ) (hjk : j < k),
          (π.lines ++ [φ])[j]'(lt_trans hjk hk) = DeMorganSchema.instProp ρ s) ∨
    (∃ q ∈ E, ∃ ψ : PropFormula σ,
      (π.lines ++ [φ])[k] = PropositionalLogic.iff (.var q) ψ ∧
      q ∉ propVars ψ ∧
      ∀ (j : ℕ) (hjk : j < k), q ∉ propVars ((π.lines ++ [φ])[j]'(lt_trans hjk hk))) := by
  rw [List.getElem_append_left hlt]
  rcases π.valid k hlt with hmem | ⟨r, hr, ρ, hconcl, hprem⟩ | ⟨q, hq, ψ, hline, hqψ, hprev⟩
  · exact Or.inl hmem
  · refine Or.inr (Or.inl ⟨r, hr, ρ, hconcl, fun s hs ↦ ?_⟩)
    rcases hprem s hs with ⟨j, hjk, hj⟩
    exact ⟨j, hjk, by rw [List.getElem_append_left (lt_trans hjk hlt)]; exact hj⟩
  · refine Or.inr (Or.inr ⟨q, hE hq, ψ, hline, hqψ, fun j hjk ↦ ?_⟩)
    rw [List.getElem_append_left (lt_trans hjk hlt)]; exact hprev j hjk

/-- Append a hypothesis `φ ∈ H` to an Extended Frege derivation. -/
def extendHyp (π : ExtendedFregeProof F H) (φ : PropFormula σ) (hφ : φ ∈ H) :
    ExtendedFregeProof F H where
  lines := π.lines ++ [φ]
  extVars := π.extVars
  extVars_disjoint_hyp := π.extVars_disjoint_hyp
  extVars_mem _ hq := π.extVars_mem_append φ hq
  valid k hk := by
    by_cases hlt : k < π.lines.length
    · exact π.valid_append_prefix φ Finset.Subset.rfl hlt hk
    · have hkEq : k = π.lines.length := by rw [List.length_append] at hk; simp at hk; omega
      subst hkEq; rw [List.getElem_append_right le_rfl]; simpa using Or.inl hφ

@[simp, grind =] theorem lines_extendHyp (π : ExtendedFregeProof F H) (φ : PropFormula σ)
    (hφ : φ ∈ H) : (π.extendHyp φ hφ).lines = π.lines ++ [φ] := by rfl

@[simp, grind =] theorem extVars_extendHyp (π : ExtendedFregeProof F H) (φ : PropFormula σ)
    (hφ : φ ∈ H) : (π.extendHyp φ hφ).extVars = π.extVars := by rfl

/-- Append a Frege rule inference step to an Extended Frege derivation. -/
def extendRule (π : ExtendedFregeProof F H) (r : FregeRule) (hr : r ∈ F.rules)
    (ρ : ℕ → PropFormula σ) (hprem : ∀ s ∈ r.premises, DeMorganSchema.instProp ρ s ∈ π.lines) :
    ExtendedFregeProof F H where
  lines := π.lines ++ [DeMorganSchema.instProp ρ r.conclusion]
  extVars := π.extVars
  extVars_disjoint_hyp := π.extVars_disjoint_hyp
  extVars_mem _ hq := π.extVars_mem_append _ hq
  valid k hk := by
    by_cases hlt : k < π.lines.length
    · exact π.valid_append_prefix _ Finset.Subset.rfl hlt hk
    · have hkEq : k = π.lines.length := by rw [List.length_append] at hk; simp at hk; omega
      subst hkEq; rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      refine Or.inr (Or.inl ⟨r, hr, ρ, rfl, fun s hs ↦ ?_⟩)
      rcases List.mem_iff_getElem.mp (hprem s hs) with ⟨j, hj, hget⟩
      exact ⟨j, hj, by rw [List.getElem_append_left hj]; exact hget⟩

@[simp, grind =] theorem lines_extendRule (π : ExtendedFregeProof F H) (r : FregeRule)
    (hr : r ∈ F.rules) (ρ : ℕ → PropFormula σ)
    (hprem : ∀ s ∈ r.premises, DeMorganSchema.instProp ρ s ∈ π.lines) :
    (π.extendRule r hr ρ hprem).lines = π.lines ++ [DeMorganSchema.instProp ρ r.conclusion] := by
      rfl

@[simp, grind =] theorem extVars_extendRule (π : ExtendedFregeProof F H) (r : FregeRule)
    (hr : r ∈ F.rules) (ρ : ℕ → PropFormula σ)
    (hprem : ∀ s ∈ r.premises, DeMorganSchema.instProp ρ s ∈ π.lines) :
    (π.extendRule r hr ρ hprem).extVars = π.extVars := by rfl

/-- Append a fresh acyclic extension axiom `q ↔ ψ` to an Extended Frege derivation. -/
def extendExt (π : ExtendedFregeProof F H) (q : σ) (ψ : PropFormula σ)
    (hH : ∀ χ ∈ H, q ∉ propVars χ) (hψ : q ∉ propVars ψ)
    (hlines : ∀ χ ∈ π.lines, q ∉ propVars χ) : ExtendedFregeProof F H where
  lines := π.lines ++ [PropositionalLogic.iff (.var q) ψ]
  extVars := insert q π.extVars
  extVars_disjoint_hyp q' hq' :=
    (Finset.mem_insert.mp hq').elim (fun h ↦ h ▸ hH) (π.extVars_disjoint_hyp q')
  extVars_mem q' hq' := by
    rcases Finset.mem_insert.mp hq' with rfl | hmem
    · refine ⟨π.lines.length, by rw [List.length_append]; simp, ψ, ?_⟩
      rw [List.getElem_append_right le_rfl]; simp
    · exact π.extVars_mem_append _ hmem
  valid k hk := by
    by_cases hlt : k < π.lines.length
    · exact π.valid_append_prefix _ (Finset.subset_insert q π.extVars) hlt hk
    · have hkEq : k = π.lines.length := by rw [List.length_append] at hk; simp at hk; omega
      subst hkEq; rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      refine Or.inr (Or.inr ⟨q, Finset.mem_insert_self q _, ψ, rfl, hψ, fun j hj ↦ ?_⟩)
      rw [List.getElem_append_left hj]; exact hlines _ (List.getElem_mem hj)

@[simp, grind =] theorem lines_extendExt (π : ExtendedFregeProof F H) (q : σ) (ψ : PropFormula σ)
    (hH : ∀ χ ∈ H, q ∉ propVars χ) (hψ : q ∉ propVars ψ) (hlines : ∀ χ ∈ π.lines, q ∉ propVars χ) :
    (π.extendExt q ψ hH hψ hlines).lines = π.lines ++ [PropositionalLogic.iff (.var q) ψ] := by rfl

@[simp, grind =] theorem extVars_extendExt (π : ExtendedFregeProof F H) (q : σ) (ψ : PropFormula σ)
    (hH : ∀ χ ∈ H, q ∉ propVars χ) (hψ : q ∉ propVars ψ) (hlines : ∀ χ ∈ π.lines, q ∉ propVars χ) :
    (π.extendExt q ψ hH hψ hlines).extVars = insert q π.extVars := by rfl

/-- **Tseitin--Cook--Reckhow Extension Soundness Theorem**: every Boolean assignment `a`
satisfying `H` extends to an assignment `a'` agreeing with `a` outside `π.extVars` and
satisfying every line of `π`. -/
theorem exists_satisfying_extension (π : ExtendedFregeProof F H) (a : σ → Bool)
    (hH : ∀ χ ∈ H, PropositionalLogic.eval a χ = true) :
    ∃ a' : σ → Bool,
      (∀ x : σ, x ∉ π.extVars → a' x = a x) ∧
      ∀ χ ∈ π.lines, PropositionalLogic.eval a' χ = true := by
  suffices hpref : ∀ (n : ℕ) (hn : n ≤ π.lines.length),
      ∃ a' : σ → Bool,
        (∀ x : σ, x ∉ π.extVars → a' x = a x) ∧
        ∀ (j : ℕ) (hj : j < n),
          PropositionalLogic.eval a' (π.lines[j]'(lt_of_lt_of_le hj hn)) = true by
    rcases hpref π.lines.length le_rfl with ⟨a', hagree, hall⟩
    refine ⟨a', hagree, fun χ hχ ↦ ?_⟩
    rcases List.mem_iff_getElem.mp hχ with ⟨j, hj, rfl⟩; exact hall j hj
  intro n; induction n with
  | zero => intro _; exact ⟨a, fun _ _ ↦ rfl, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    intro hn
    have hn' : n < π.lines.length := Nat.lt_of_succ_le hn
    rcases ih (Nat.le_of_lt hn') with ⟨aₙ, hagree, hall⟩
    rcases π.valid n hn' with hmem | ⟨r, _, ρ, hconcl, hprem⟩ | ⟨q, hq, ψ, hline, hqψ, hprev⟩
    · refine ⟨aₙ, hagree, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjeq
      · exact hall j hlt
      · subst hjeq
        rw [eval_congr_propVars fun x hx ↦
          hagree x fun hxext ↦ π.extVars_disjoint_hyp x hxext _ hmem hx]
        exact hH _ hmem
    · refine ⟨aₙ, hagree, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjeq
      · exact hall j hlt
      · subst hjeq; rw [hconcl, DeMorganSchema.eval_instProp]
        apply r.sound; intro s hs
        rcases hprem s hs with ⟨i, hij, higet⟩
        have hival := hall i hij; rw [higet, DeMorganSchema.eval_instProp] at hival; exact hival
    · refine ⟨Function.update aₙ q (PropositionalLogic.eval aₙ ψ), ?_, fun j hj ↦ ?_⟩
      · intro x hx; rw [Function.update_of_ne (by rintro rfl; exact hx hq), hagree x hx]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjeq
        · rw [eval_update_of_not_mem_propVars (hprev j hlt)]; exact hall j hlt
        · subst hjeq
          rw [hline, eval_iff, eval_var, Function.update_self,
            eval_update_of_not_mem_propVars hqψ, beq_self_eq_true]

/-- Soundness of Extended Frege derivations for any formula `φ` disjoint from `π.extVars`. -/
theorem sound_of_disjoint (π : ExtendedFregeProof F H) {φ : PropFormula σ}
    (hproves : π.Proves φ) (hdisj : ∀ q ∈ π.extVars, q ∉ propVars φ)
    (a : σ → Bool) (hH : ∀ χ ∈ H, PropositionalLogic.eval a χ = true) :
    PropositionalLogic.eval a φ = true := by
  rcases π.exists_satisfying_extension a hH with ⟨a', hagree, hall⟩
  rw [← eval_congr_propVars fun x hx ↦ hagree x fun hxext ↦ hdisj x hxext hx]
  exact hall φ hproves

/-- Unconditional soundness of Extended Frege refutations: any refuted `H` is unsatisfiable. -/
theorem IsRefutation.unsatisfiable {π : ExtendedFregeProof F H} (href : π.IsRefutation) :
    ¬ ∃ a : σ → Bool, ∀ χ ∈ H, PropositionalLogic.eval a χ = true := by
  rintro ⟨a, ha⟩
  have hfalse : PropositionalLogic.eval a (.bot : PropFormula σ) = true :=
    π.sound_of_disjoint href (fun _ _ h ↦ by simp at h) a ha
  simp at hfalse

end ExtendedFregeProof

end FregeAndExtendedFrege

section Simulation

/-- Embed any Frege derivation into an Extended Frege derivation with identical lines, steps,
and size, and empty extension variable set `extVars = ∅`. -/
def FregeProof.toExtendedFregeProof {F : FregeCalculus} {σ : Type*} [DecidableEq σ]
    {H : Finset (PropFormula σ)} (π : FregeProof F H) : ExtendedFregeProof F H where
  lines := π.lines
  extVars := ∅
  extVars_disjoint_hyp _ hq := by simp at hq
  extVars_mem _ hq := by simp at hq
  valid k hk := (π.valid k hk).elim Or.inl (fun h ↦ Or.inr (Or.inl h))

@[simp, grind =] theorem FregeProof.lines_toExtendedFregeProof {F : FregeCalculus} {σ : Type*}
    [DecidableEq σ] {H : Finset (PropFormula σ)} (π : FregeProof F H) :
    π.toExtendedFregeProof.lines = π.lines := by rfl

@[simp, grind =] theorem FregeProof.extVars_toExtendedFregeProof {F : FregeCalculus} {σ : Type*}
    [DecidableEq σ] {H : Finset (PropFormula σ)} (π : FregeProof F H) :
    π.toExtendedFregeProof.extVars = ∅ := by rfl

@[simp, grind =] theorem FregeProof.steps_toExtendedFregeProof {F : FregeCalculus} {σ : Type*}
    [DecidableEq σ] {H : Finset (PropFormula σ)} (π : FregeProof F H) :
    π.toExtendedFregeProof.steps = π.steps := by rfl

@[simp, grind =] theorem FregeProof.size_toExtendedFregeProof {F : FregeCalculus} {σ : Type*}
    [DecidableEq σ] {H : Finset (PropFormula σ)} (π : FregeProof F H) :
    π.toExtendedFregeProof.size = π.size := by rfl

theorem FregeProof.proves_toExtendedFregeProof {F : FregeCalculus} {σ : Type*} [DecidableEq σ]
    {H : Finset (PropFormula σ)} (π : FregeProof F H) (φ : PropFormula σ) :
    π.toExtendedFregeProof.Proves φ ↔ π.Proves φ := by rfl

theorem FregeProof.isRefutation_toExtendedFregeProof {F : FregeCalculus} {σ : Type*}
    [DecidableEq σ] {H : Finset (PropFormula σ)} (π : FregeProof F H) :
    π.toExtendedFregeProof.IsRefutation ↔ π.IsRefutation := by rfl

/-- The set of unsatisfiable finite sets of propositional formulas over `σ`. -/
def UnsatFinset (σ : Type*) : Set (Finset (PropFormula σ)) :=
  {H | ¬ ∃ a : σ → Bool, ∀ φ ∈ H, PropositionalLogic.eval a φ = true}

/-- Definitional expansion of `UnsatFinset`. -/
theorem unsatFinset_def (σ : Type*) :
    UnsatFinset σ = {H | ¬ ∃ a : σ → Bool, ∀ φ ∈ H, PropositionalLogic.eval a φ = true} := by rfl

/-- Membership characterization for `UnsatFinset`. -/
@[simp, grind =] theorem mem_unsatFinset_iff {σ : Type*} {H : Finset (PropFormula σ)} :
    H ∈ UnsatFinset σ ↔ ¬ ∃ a : σ → Bool, ∀ φ ∈ H, PropositionalLogic.eval a φ = true := by rfl

/-- Type of Frege refutations over calculus `F` and variables `σ`. -/
abbrev FregeRefutation (F : FregeCalculus) (σ : Type*) :=
  Σ H : Finset (PropFormula σ), { π : FregeProof F H // π.IsRefutation }

/-- Type of Extended Frege refutations over calculus `F` and variables `σ`. -/
abbrev EFRefutation (F : FregeCalculus) (σ : Type*) [DecidableEq σ] :=
  Σ H : Finset (PropFormula σ), { π : ExtendedFregeProof F H // π.IsRefutation }

/-- Soundness of a Frege refutation `P : FregeRefutation F σ`: `P.1 ∈ UnsatFinset σ`. -/
theorem FregeRefutation.hyps_mem_unsat {F : FregeCalculus} {σ : Type*}
    (P : FregeRefutation F σ) : P.1 ∈ UnsatFinset σ := P.2.2.unsatisfiable

/-- Soundness of an Extended Frege refutation `P : EFRefutation F σ`: `P.1 ∈ UnsatFinset σ`. -/
theorem EFRefutation.hyps_mem_unsat {F : FregeCalculus} {σ : Type*} [DecidableEq σ]
    (P : EFRefutation F σ) : P.1 ∈ UnsatFinset σ := P.2.2.unsatisfiable

/-- **Polynomial-Size Simulation of Frege by Extended Frege**: Extended Frege polynomial-size
simulates Frege via the identity size polynomial `Polynomial.X`. -/
theorem polySizeSimulates_frege_extendedFrege (F : FregeCalculus) (σ : Type*) [DecidableEq σ] :
    PolySizeSimulates
      (fun P : FregeRefutation F σ ↦ P.2.1.size)
      (fun P : EFRefutation F σ ↦ P.2.1.size)
      (fun P : FregeRefutation F σ ↦ P.1)
      (fun P : EFRefutation F σ ↦ P.1) := by
  refine ⟨fun P ↦ ⟨P.1, P.2.1.toExtendedFregeProof, P.2.2⟩, Polynomial.X,
    fun _ ↦ rfl, fun P ↦ ?_⟩
  simp

end Simulation

section TseitinCircuitCompilation

open BooleanCircuit

/-- Propositional formula over `σ ⊕ Fin n` representing a stage-`k` circuit wire (`k ≤ n`). -/
def tseitinWireFormula {σ : Type*} {n k : ℕ} (hk : k ≤ n) :
    Wire σ k → PropFormula (σ ⊕ Fin n)
  | .const b => propConst b
  | .input x => .var (Sum.inl x)
  | .gate j => .var (Sum.inr ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

/-- Definitional expansion of `tseitinWireFormula`. -/
theorem tseitinWireFormula_def {σ : Type*} {n k : ℕ} (hk : k ≤ n) (w : Wire σ k) :
    tseitinWireFormula hk w =
      match w with
      | .const b => propConst b
      | .input x => .var (Sum.inl x)
      | .gate j => .var (Sum.inr ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by cases w <;> rfl

@[simp, grind =] theorem tseitinWireFormula_const {σ : Type*} {n k : ℕ} (hk : k ≤ n) (b : Bool) :
    tseitinWireFormula (σ := σ) hk (.const b) = propConst b := by rfl

@[simp, grind =] theorem tseitinWireFormula_input {σ : Type*} {n k : ℕ} (hk : k ≤ n) (x : σ) :
    tseitinWireFormula (σ := σ) hk (.input x) = .var (Sum.inl x) := by rfl

@[simp, grind =] theorem tseitinWireFormula_gate {σ : Type*} {n k : ℕ} (hk : k ≤ n) (j : Fin k) :
    tseitinWireFormula (σ := σ) hk (.gate j) =
      .var (Sum.inr ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by rfl

@[simp, grind =] theorem propSize_tseitinWireFormula {σ : Type*} {n k : ℕ} (hk : k ≤ n)
    (w : Wire σ k) : propSize (tseitinWireFormula hk w) = 1 := by
  cases w with | const b => cases b <;> rfl | input _ | gate _ => rfl

/-- Right-hand side propositional formula encoding gate `i : Fin C.size` of `C : Circuit σ`. -/
def tseitinGateFormula {σ : Type*} (C : Circuit σ) (i : Fin C.size) :
    PropFormula (σ ⊕ Fin C.size) :=
  match C.gates i with
  | .compl w => .neg (tseitinWireFormula i.isLt.le w)
  | .inf w₁ w₂ => .and (tseitinWireFormula i.isLt.le w₁) (tseitinWireFormula i.isLt.le w₂)
  | .sup w₁ w₂ => .or (tseitinWireFormula i.isLt.le w₁) (tseitinWireFormula i.isLt.le w₂)

/-- Definitional expansion of `tseitinGateFormula`. -/
theorem tseitinGateFormula_def {σ : Type*} (C : Circuit σ) (i : Fin C.size) :
    tseitinGateFormula C i =
      match C.gates i with
      | .compl w => .neg (tseitinWireFormula i.isLt.le w)
      | .inf w₁ w₂ => .and (tseitinWireFormula i.isLt.le w₁) (tseitinWireFormula i.isLt.le w₂)
      | .sup w₁ w₂ => .or (tseitinWireFormula i.isLt.le w₁) (tseitinWireFormula i.isLt.le w₂) := by
  rfl

/-- Negation-gate expansion of `tseitinGateFormula`. -/
theorem tseitinGateFormula_compl {σ : Type*} (C : Circuit σ) (i : Fin C.size)
    {w : Wire σ i.val} (h : C.gates i = .compl w) :
    tseitinGateFormula C i = .neg (tseitinWireFormula i.isLt.le w) := by
  rw [tseitinGateFormula_def, h]

/-- Conjunction-gate expansion of `tseitinGateFormula`. -/
theorem tseitinGateFormula_inf {σ : Type*} (C : Circuit σ) (i : Fin C.size)
    {w₁ w₂ : Wire σ i.val} (h : C.gates i = .inf w₁ w₂) :
    tseitinGateFormula C i =
      .and (tseitinWireFormula i.isLt.le w₁) (tseitinWireFormula i.isLt.le w₂) := by
  rw [tseitinGateFormula_def, h]

/-- Disjunction-gate expansion of `tseitinGateFormula`. -/
theorem tseitinGateFormula_sup {σ : Type*} (C : Circuit σ) (i : Fin C.size)
    {w₁ w₂ : Wire σ i.val} (h : C.gates i = .sup w₁ w₂) :
    tseitinGateFormula C i =
      .or (tseitinWireFormula i.isLt.le w₁) (tseitinWireFormula i.isLt.le w₂) := by
  rw [tseitinGateFormula_def, h]

/-- Tseitin extension axiom `q_i ↔ tseitinGateFormula C i` for gate `i : Fin C.size`. -/
def tseitinGateAxiom {σ : Type*} (C : Circuit σ) (i : Fin C.size) :
    PropFormula (σ ⊕ Fin C.size) :=
  PropositionalLogic.iff (.var (Sum.inr i)) (tseitinGateFormula C i)

/-- Definitional expansion of `tseitinGateAxiom`. -/
theorem tseitinGateAxiom_def {σ : Type*} (C : Circuit σ) (i : Fin C.size) :
    tseitinGateAxiom C i = PropositionalLogic.iff (.var (Sum.inr i)) (tseitinGateFormula C i) := by
      rfl

/-- Every gate defining formula has syntactic size at most `3`. -/
theorem propSize_tseitinGateFormula_le {σ : Type*} (C : Circuit σ) (i : Fin C.size) :
    propSize (tseitinGateFormula C i) ≤ 3 := by
  rw [tseitinGateFormula_def]; cases C.gates i <;> simp

/-- Every Tseitin gate extension axiom has syntactic size at most `13`. -/
theorem propSize_tseitinGateAxiom_le {σ : Type*} (C : Circuit σ) (i : Fin C.size) :
    propSize (tseitinGateAxiom C i) ≤ 13 := by
  rw [tseitinGateAxiom_def, propSize_iff, propSize_var]
  have h := propSize_tseitinGateFormula_le C i; omega

private lemma bool_evalVal_wire {σ : Type*} {k : ℕ} (v : σ → Bool) (prev : Fin k → Bool)
    (w : Wire σ k) :
    w.evalVal v prev =
      match w with
      | .const b => b
      | .input x => v x
      | .gate j => prev j := by
  cases w with
  | const b => cases b <;> rfl
  | input _ | gate _ => rfl

private lemma bool_inf_eq_and (a b : Bool) : (a ⊓ b) = (a && b) := by
  cases a <;> cases b <;> rfl

private lemma bool_sup_eq_or (a b : Bool) : (a ⊔ b) = (a || b) := by
  cases a <;> cases b <;> rfl

private lemma bool_evalVal_gate {σ : Type*} {k : ℕ} (v : σ → Bool) (prev : Fin k → Bool)
    (g : Gate σ k) :
    g.evalVal v prev =
      match g with
      | .compl w => !(w.evalVal v prev)
      | .inf w₁ w₂ => w₁.evalVal v prev && w₂.evalVal v prev
      | .sup w₁ w₂ => w₁.evalVal v prev || w₂.evalVal v prev := by
  cases g with
  | compl _ => rfl
  | inf w₁ w₂ => rw [Gate.evalVal_inf, bool_inf_eq_and]
  | sup w₁ w₂ => rw [Gate.evalVal_sup, bool_sup_eq_or]

/-- Evaluation of `tseitinWireFormula hk w` matches `Wire.evalVal`. -/
@[simp, grind =] theorem eval_tseitinWireFormula {σ : Type*} {n k : ℕ} (hk : k ≤ n)
    (a' : σ ⊕ Fin n → Bool) (w : Wire σ k) :
    PropositionalLogic.eval a' (tseitinWireFormula hk w) =
      w.evalVal (a' ∘ Sum.inl) (fun j ↦ a' (Sum.inr ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) := by
  rw [bool_evalVal_wire]
  cases w with
  | const b => simp [tseitinWireFormula_const]
  | input x => simp [tseitinWireFormula_input]
  | gate j => simp [tseitinWireFormula_gate]

/-- Evaluation of `tseitinGateFormula C i` matches `Gate.evalVal`. -/
@[simp, grind =] theorem eval_tseitinGateFormula {σ : Type*} (C : Circuit σ) (i : Fin C.size)
    (a' : σ ⊕ Fin C.size → Bool) :
    PropositionalLogic.eval a' (tseitinGateFormula C i) =
      (C.gates i).evalVal (a' ∘ Sum.inl)
        (fun j ↦ a' (Sum.inr ⟨j.val, lt_of_lt_of_le j.isLt i.isLt.le⟩)) := by
  rw [tseitinGateFormula_def, bool_evalVal_gate]
  cases C.gates i <;> simp

private theorem mem_propVars_tseitinWireFormula_lt {σ : Type*} [DecidableEq σ] {n k : ℕ}
    (hk : k ≤ n) {w : Wire σ k} {j : Fin n}
    (h : Sum.inr j ∈ propVars (tseitinWireFormula hk w)) :
    j.val < k := by
  cases w with
  | const b => cases b <;> simp at h
  | input _ => simp at h
  | gate m =>
    simp only [tseitinWireFormula_gate, propVars_var, Finset.mem_singleton,
      Sum.inr.injEq, Fin.ext_iff] at h
    omega

private theorem mem_propVars_tseitinGateFormula_lt {σ : Type*} [DecidableEq σ] (C : Circuit σ)
    (i : Fin C.size) {j : Fin C.size}
    (hj : Sum.inr j ∈ propVars (tseitinGateFormula C i)) : j.val < i.val := by
  rw [tseitinGateFormula_def] at hj
  cases h : C.gates i with
  | compl w =>
    simp only [h, propVars_neg] at hj
    exact mem_propVars_tseitinWireFormula_lt i.isLt.le hj
  | inf w₁ w₂ | sup w₁ w₂ =>
    simp only [h, propVars_and, propVars_or, Finset.mem_union] at hj
    exact hj.elim (mem_propVars_tseitinWireFormula_lt i.isLt.le)
      (mem_propVars_tseitinWireFormula_lt i.isLt.le)

/-- Linear-size list of all `C.size` sequential Tseitin extension axioms of `C`. -/
def tseitinExtensionAxioms {σ : Type*} (C : Circuit σ) : List (PropFormula (σ ⊕ Fin C.size)) :=
  (List.finRange C.size).map (tseitinGateAxiom C)

/-- Definitional expansion of `tseitinExtensionAxioms`. -/
theorem tseitinExtensionAxioms_def {σ : Type*} (C : Circuit σ) :
    tseitinExtensionAxioms C = (List.finRange C.size).map (tseitinGateAxiom C) := by rfl

/-- Compile a `BooleanCircuit.Circuit σ` into a valid Extended Frege derivation containing
all `C.size` sequential Tseitin gate-definition extension axioms. -/
def tseitinExtensionProof {σ : Type*} [DecidableEq σ] (C : Circuit σ) (F : FregeCalculus)
    (H : Finset (PropFormula (σ ⊕ Fin C.size)))
    (hH : ∀ i : Fin C.size, ∀ χ ∈ H, Sum.inr i ∉ propVars χ) : ExtendedFregeProof F H where
  lines := tseitinExtensionAxioms C
  extVars := Finset.univ.image Sum.inr
  extVars_disjoint_hyp q hq := by
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; exact hH i
  extVars_mem q hq := by
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
    exact ⟨i.val, by simp [tseitinExtensionAxioms_def], tseitinGateFormula C i,
      by simp [tseitinExtensionAxioms_def, tseitinGateAxiom_def]⟩
  valid k hk := by
    have hk' : k < C.size := by simpa [tseitinExtensionAxioms_def] using hk
    let i : Fin C.size := ⟨k, hk'⟩
    refine Or.inr (Or.inr ⟨Sum.inr i, Finset.mem_image_of_mem _ (Finset.mem_univ i),
      tseitinGateFormula C i, by simp [tseitinExtensionAxioms_def, tseitinGateAxiom_def, i],
      fun hmem ↦ Nat.lt_irrefl k (mem_propVars_tseitinGateFormula_lt C i hmem),
        fun j hjk hmem ↦ ?_⟩)
    have hj' : j < C.size := lt_trans hjk hk'
    have hline : (tseitinExtensionAxioms C)[j]'(lt_trans hjk hk) =
        tseitinGateAxiom C ⟨j, hj'⟩ := by
      simp [tseitinExtensionAxioms_def]
    rw [hline, tseitinGateAxiom_def, propVars_iff, propVars_var, Finset.mem_union,
      Finset.mem_singleton] at hmem
    rcases hmem with heq | hmem
    · simp only [Sum.inr.injEq, Fin.ext_iff, i] at heq; omega
    · have hlt := mem_propVars_tseitinGateFormula_lt C ⟨j, hj'⟩ hmem; simp only [i] at hlt; omega

@[simp, grind =] theorem lines_tseitinExtensionProof {σ : Type*} [DecidableEq σ] (C : Circuit σ)
    (F : FregeCalculus) (H : Finset (PropFormula (σ ⊕ Fin C.size)))
    (hH : ∀ i : Fin C.size, ∀ χ ∈ H, Sum.inr i ∉ propVars χ) :
    (tseitinExtensionProof C F H hH).lines = tseitinExtensionAxioms C := by rfl

@[simp, grind =] theorem extVars_tseitinExtensionProof {σ : Type*} [DecidableEq σ] (C : Circuit σ)
    (F : FregeCalculus) (H : Finset (PropFormula (σ ⊕ Fin C.size)))
    (hH : ∀ i : Fin C.size, ∀ χ ∈ H, Sum.inr i ∉ propVars χ) :
    (tseitinExtensionProof C F H hH).extVars = Finset.univ.image Sum.inr := by rfl

@[simp, grind =] theorem steps_tseitinExtensionProof {σ : Type*} [DecidableEq σ] (C : Circuit σ)
    (F : FregeCalculus) (H : Finset (PropFormula (σ ⊕ Fin C.size)))
    (hH : ∀ i : Fin C.size, ∀ χ ∈ H, Sum.inr i ∉ propVars χ) :
    (tseitinExtensionProof C F H hH).steps = C.size := by
  simp [ExtendedFregeProof.steps_def, tseitinExtensionAxioms_def]

/-- Linear syntactic size bound: compiling a circuit `C` has size at most `13 * C.size`. -/
theorem size_tseitinExtensionProof_le {σ : Type*} [DecidableEq σ] (C : Circuit σ)
    (F : FregeCalculus) (H : Finset (PropFormula (σ ⊕ Fin C.size)))
    (hH : ∀ i : Fin C.size, ∀ χ ∈ H, Sum.inr i ∉ propVars χ) :
    (tseitinExtensionProof C F H hH).size ≤ 13 * C.size := by
  rw [ExtendedFregeProof.size_def, lines_tseitinExtensionProof, tseitinExtensionAxioms_def,
    List.map_map]
  have hsum : ∀ l : List (Fin C.size),
      (l.map (propSize ∘ tseitinGateAxiom C)).sum ≤ 13 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.length_cons]
      have hi := propSize_tseitinGateAxiom_le C i; omega
  simpa using hsum (List.finRange C.size)

/-- Any assignment `a'` satisfying all Tseitin gate axioms of `C` agrees with `C.gateVal` on
every gate `i : Fin C.size` and with `C.eval` on the output formula. -/
theorem eval_eq_of_tseitinExtension {σ : Type*} (C : Circuit σ) (a' : σ ⊕ Fin C.size → Bool)
    (hax : ∀ i : Fin C.size, PropositionalLogic.eval a' (tseitinGateAxiom C i) = true) :
    (∀ i : Fin C.size, a' (Sum.inr i) = C.gateVal (a' ∘ Sum.inl) i) ∧
    PropositionalLogic.eval a' (tseitinWireFormula le_rfl C.output) =
      C.eval (a' ∘ Sum.inl) := by
  have hgate : ∀ (k : ℕ) (hk : k < C.size),
      a' (Sum.inr ⟨k, hk⟩) = C.gateVal (a' ∘ Sum.inl) ⟨k, hk⟩ := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk; let i : Fin C.size := ⟨k, hk⟩
      have hi := hax i
      rw [tseitinGateAxiom_def, eval_iff, eval_var, beq_iff_eq] at hi
      rw [show (⟨k, hk⟩ : Fin C.size) = i from rfl, hi, Circuit.gateVal_eq,
        eval_tseitinGateFormula]
      congr 1
      funext j
      exact ih j.val j.isLt (lt_trans j.isLt hk)
  have hgateFin : ∀ i : Fin C.size, a' (Sum.inr i) = C.gateVal (a' ∘ Sum.inl) i :=
    fun i ↦ hgate i.val i.isLt
  refine ⟨hgateFin, ?_⟩
  rw [Circuit.eval_def, Circuit.wireVal_def, eval_tseitinWireFormula]
  congr 1
  funext j
  exact hgateFin j

/-- **Tseitin Gate-Definition Theorem**: every straight-line `BooleanCircuit.Circuit σ` compiles
into an Extended Frege derivation `π` of `C.size` steps and size `≤ 13 * C.size` whose
satisfying extension for any compatible input assignment `a : σ → Bool` agrees with
`C.gateVal a` on every gate and with `C.eval a` at the output wire formula. -/
theorem exists_ef_circuit_equiv {σ : Type*} [DecidableEq σ] (F : FregeCalculus) (C : Circuit σ)
    (H : Finset (PropFormula (σ ⊕ Fin C.size)))
    (hH : ∀ i : Fin C.size, ∀ χ ∈ H, Sum.inr i ∉ propVars χ) :
    ∃ π : ExtendedFregeProof F H,
      π.steps = C.size ∧ π.size ≤ 13 * C.size ∧
        (∀ i : Fin C.size, π.Proves (tseitinGateAxiom C i)) ∧
      ∀ a : σ → Bool,
        (∀ χ ∈ H, PropositionalLogic.eval (Sum.elim a (fun _ ↦ false)) χ = true) →
        ∃ a' : σ ⊕ Fin C.size → Bool,
          (∀ x : σ, a' (Sum.inl x) = a x) ∧
          (∀ χ ∈ π.lines, PropositionalLogic.eval a' χ = true) ∧
          (∀ i : Fin C.size, a' (Sum.inr i) = C.gateVal a i) ∧
          PropositionalLogic.eval a' (tseitinWireFormula le_rfl C.output) = C.eval a := by
  refine ⟨tseitinExtensionProof C F H hH, steps_tseitinExtensionProof C F H hH,
    size_tseitinExtensionProof_le C F H hH, fun i ↦ ?_, fun a ha ↦ ?_⟩
  · rw [ExtendedFregeProof.proves_iff, lines_tseitinExtensionProof, tseitinExtensionAxioms_def]
    exact List.mem_map_of_mem (List.mem_finRange i)
  · rcases (tseitinExtensionProof C F H hH).exists_satisfying_extension
      (Sum.elim a (fun _ ↦ false)) ha with ⟨a', hagree, hall⟩
    have hleft : ∀ x : σ, a' (Sum.inl x) = a x := fun x ↦ by
      simpa using hagree (Sum.inl x) (by simp)
    have hcomp : a' ∘ Sum.inl = a := funext hleft
    have hax : ∀ i : Fin C.size, PropositionalLogic.eval a' (tseitinGateAxiom C i) = true :=
      fun i ↦ hall _ (List.mem_map_of_mem (List.mem_finRange i))
    obtain ⟨hgates, hout⟩ := eval_eq_of_tseitinExtension C a' hax
    rw [hcomp] at hgates hout
    exact ⟨a', hleft, hall, hgates, hout⟩

end TseitinCircuitCompilation

section NonDegenerateWitnesses

private def mkPropRho4 {σ : Type*} (f₀ f₁ f₂ f₃ : PropFormula σ) : ℕ → PropFormula σ
  | 0 => f₀ | 1 => f₁ | 2 => f₂ | 3 => f₃ | _ => .bot

/-- Concrete hypothesis set `{x, y}` over `Fin 3` (`0 = x`, `1 = y`, `2 = q`). -/
def witnessExtHyps : Finset (PropFormula (Fin 3)) :=
  {PropFormula.var 0, PropFormula.var 1}

/-- Definitional expansion of `witnessExtHyps`. -/
theorem witnessExtHyps_def :
    witnessExtHyps = ({PropFormula.var 0, PropFormula.var 1} : Finset (PropFormula (Fin 3))) := by
  rfl

/-- Membership characterization for `witnessExtHyps`. -/
@[simp, grind =] theorem mem_witnessExtHyps_iff (φ : PropFormula (Fin 3)) :
    φ ∈ witnessExtHyps ↔ φ = PropFormula.var 0 ∨ φ = PropFormula.var 1 := by
  simp [witnessExtHyps]

private lemma mem_witnessExtHyps_var0 : PropFormula.var (0 : Fin 3) ∈ witnessExtHyps := by
  simp [witnessExtHyps]

private lemma mem_witnessExtHyps_var1 : PropFormula.var (1 : Fin 3) ∈ witnessExtHyps := by
  simp [witnessExtHyps]

private def wExt0 : ExtendedFregeProof demorganFrege witnessExtHyps :=
  (ExtendedFregeProof.empty demorganFrege witnessExtHyps).extendHyp (.var 0)
    mem_witnessExtHyps_var0

private def wExt1 : ExtendedFregeProof demorganFrege witnessExtHyps :=
  wExt0.extendHyp (.var 1) mem_witnessExtHyps_var1

private def wExt2 : ExtendedFregeProof demorganFrege witnessExtHyps :=
  wExt1.extendRule (demorganFrege.rules[3]' (by decide)) (List.getElem_mem (by decide))
    (mkPropRho4 (.var 0) (.var 1) .bot .bot)
    (by intro s hs
        have hmem : s ∈ [DeMorganSchema.var 0, DeMorganSchema.var 1] := hs
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · simp [wExt1, wExt0, mkPropRho4]
        · rw [List.mem_singleton.mp hmem']; simp [wExt1, mkPropRho4])

private lemma wExt2_lines :
    wExt2.lines = [.var 0, .var 1, .and (.var 0) (.var 1)] := by
  rfl

private def wExt3 : ExtendedFregeProof demorganFrege witnessExtHyps :=
  wExt2.extendExt 2 (.and (.var 0) (.var 1))
    (by intro χ hχ
        simp only [witnessExtHyps, Finset.mem_insert, Finset.mem_singleton] at hχ
        rcases hχ with rfl | rfl <;> decide)
    (by decide)
    (by intro χ hχ
        rw [wExt2_lines] at hχ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl | rfl <;> decide)

private lemma wExt3_lines :
    wExt3.lines = wExt2.lines ++ [PropositionalLogic.iff (.var 2) (.and (.var 0) (.var 1))] := by
  rfl

private def wExt4 : ExtendedFregeProof demorganFrege witnessExtHyps :=
  wExt3.extendRule (demorganFrege.rules[5]' (by decide)) (List.getElem_mem (by decide))
    (mkPropRho4 (imp (.var 2) (.and (.var 0) (.var 1)))
      (imp (.and (.var 0) (.var 1)) (.var 2)) .bot .bot)
    (by intro s hs
        have hmem : s ∈ [(DeMorganSchema.var 0).and (.var 1)] := hs
        rw [List.mem_singleton.mp hmem]
        rw [wExt3_lines, List.mem_append, List.mem_singleton]
        exact Or.inr (by simp [mkPropRho4, PropositionalLogic.iff_def]))

private lemma wExt4_lines :
    wExt4.lines = wExt3.lines ++ [imp (.and (.var 0) (.var 1)) (.var 2)] := by
  rw [wExt4, ExtendedFregeProof.lines_extendRule]
  rfl

/-- Concrete non-degenerate `ExtendedFregeProof demorganFrege witnessExtHyps` introducing the
extension axiom `q ↔ x ∧ y` (`q = 2`) and deriving `q` from `{x, y}`. -/
def witnessExtProof : ExtendedFregeProof demorganFrege witnessExtHyps :=
  wExt4.extendRule (demorganFrege.rules[2]' (by decide)) (List.getElem_mem (by decide))
    (mkPropRho4 (.and (.var 0) (.var 1)) (.var 2) .bot .bot)
    (by intro s hs
        have hmem : s ∈ [DeMorganSchema.var 0, (DeMorganSchema.var 0).neg.or (.var 1)] := hs
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · rw [wExt4_lines, wExt3_lines, wExt2_lines]
          simp [mkPropRho4]
        · rw [List.mem_singleton.mp hmem', wExt4_lines]
          simp [mkPropRho4, imp_def])

/-- `witnessExtProof` introduces `q = 2` as an extension variable and proves `q ↔ x ∧ y` and `q`.
-/
theorem witnessExtProof_spec :
    witnessExtProof.extVars = {2} ∧
    witnessExtProof.Proves (PropositionalLogic.iff (.var 2) (.and (.var 0) (.var 1))) ∧
    witnessExtProof.Proves (.var 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [witnessExtProof, wExt4, wExt3, wExt2, wExt1, wExt0]
  · rw [ExtendedFregeProof.proves_iff, witnessExtProof, ExtendedFregeProof.lines_extendRule,
      wExt4_lines, wExt3_lines]
    simp
  · rw [ExtendedFregeProof.proves_iff, witnessExtProof, ExtendedFregeProof.lines_extendRule]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- Concrete assignment-repair witness: `a₀ = (true, true, false)` satisfies `witnessExtHyps`,
falsifies the extension line `q ↔ x ∧ y`, and is repaired on `q = 2` by
`ExtendedFregeProof.exists_satisfying_extension`. -/
theorem witnessExt_assignment_repair :
    let a₀ : Fin 3 → Bool := fun i ↦ decide (i.val < 2)
    (∀ χ ∈ witnessExtHyps, PropositionalLogic.eval a₀ χ = true) ∧
    (PropositionalLogic.eval a₀
      (PropositionalLogic.iff (.var 2) (.and (.var 0) (.var 1))) = false) ∧
    ∃ a' : Fin 3 → Bool,
      a' 0 = true ∧ a' 1 = true ∧ a' 2 = true ∧
      ∀ χ ∈ witnessExtProof.lines, PropositionalLogic.eval a' χ = true := by
  intro a₀
  have hH : ∀ χ ∈ witnessExtHyps, PropositionalLogic.eval a₀ χ = true := by
    intro χ hχ; simp only [witnessExtHyps, Finset.mem_insert, Finset.mem_singleton] at hχ
    rcases hχ with rfl | rfl <;> decide
  rcases witnessExtProof.exists_satisfying_extension a₀ hH with ⟨a', hagree, hall⟩
  exact ⟨hH, by decide, a',
    by rw [hagree 0 (by rw [witnessExtProof_spec.1]; decide)]; decide,
    by rw [hagree 1 (by rw [witnessExtProof_spec.1]; decide)]; decide,
    hall (.var 2) witnessExtProof_spec.2.2, hall⟩

/-- Unsatisfiable concrete hypothesis set `{x, y, ¬(x ∧ y)}` over `Fin 3`, disjoint from `q = 2`.
-/
def witnessRefHyps : Finset (PropFormula (Fin 3)) :=
  {PropFormula.var 0, PropFormula.var 1, PropFormula.neg (.and (.var 0) (.var 1))}

/-- Definitional expansion of `witnessRefHyps`. -/
theorem witnessRefHyps_def :
    witnessRefHyps =
      ({PropFormula.var 0, PropFormula.var 1, PropFormula.neg (.and (.var 0) (.var 1))} :
        Finset (PropFormula (Fin 3))) := by rfl

/-- Membership characterization for `witnessRefHyps`. -/
@[simp, grind =] theorem mem_witnessRefHyps_iff (φ : PropFormula (Fin 3)) :
    φ ∈ witnessRefHyps ↔
      φ = PropFormula.var 0 ∨ φ = PropFormula.var 1 ∨
        φ = PropFormula.neg (.and (.var 0) (.var 1)) := by
  simp [witnessRefHyps]

private lemma mem_witnessRefHyps_var0 : PropFormula.var (0 : Fin 3) ∈ witnessRefHyps := by
  simp [witnessRefHyps]

private lemma mem_witnessRefHyps_var1 : PropFormula.var (1 : Fin 3) ∈ witnessRefHyps := by
  simp [witnessRefHyps]

private lemma mem_witnessRefHyps_neg :
    PropFormula.neg (.and (.var (0 : Fin 3)) (.var 1)) ∈ witnessRefHyps := by
  simp [witnessRefHyps]

private def wRef0 : ExtendedFregeProof demorganFrege witnessRefHyps :=
  (ExtendedFregeProof.empty demorganFrege witnessRefHyps).extendHyp (.var 0)
    mem_witnessRefHyps_var0

private def wRef1 : ExtendedFregeProof demorganFrege witnessRefHyps :=
  wRef0.extendHyp (.var 1) mem_witnessRefHyps_var1

private def wRef2 : ExtendedFregeProof demorganFrege witnessRefHyps :=
  wRef1.extendHyp (.neg (.and (.var 0) (.var 1))) mem_witnessRefHyps_neg

private lemma wRef2_lines :
    wRef2.lines = [.var 0, .var 1, .neg (.and (.var 0) (.var 1))] := by
  dsimp [wRef2, wRef1, wRef0, ExtendedFregeProof.extendHyp, ExtendedFregeProof.empty]

private def wRef3 : ExtendedFregeProof demorganFrege witnessRefHyps :=
  wRef2.extendExt 2 (.and (.var 0) (.var 1))
    (by intro χ hχ
        simp only [witnessRefHyps, Finset.mem_insert, Finset.mem_singleton] at hχ
        rcases hχ with rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro χ hχ
        rw [wRef2_lines] at hχ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl | rfl <;> decide)

private lemma wRef3_lines :
    wRef3.lines = wRef2.lines ++ [PropositionalLogic.iff (.var 2) (.and (.var 0) (.var 1))] := by
  rfl

private def wRef4 : ExtendedFregeProof demorganFrege witnessRefHyps :=
  wRef3.extendRule (demorganFrege.rules[3]' (by decide)) (List.getElem_mem (by decide))
    (mkPropRho4 (.var 0) (.var 1) .bot .bot)
    (by intro s hs
        have hmem : s ∈ [DeMorganSchema.var 0, DeMorganSchema.var 1] := hs
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · rw [wRef3_lines, wRef2_lines]; simp [mkPropRho4]
        · rw [List.mem_singleton.mp hmem', wRef3_lines, wRef2_lines]; simp [mkPropRho4])

private lemma wRef4_lines :
    wRef4.lines = wRef3.lines ++ [.and (.var 0) (.var 1)] := by
  rw [wRef4, ExtendedFregeProof.lines_extendRule]
  rfl

private def wRef5 : ExtendedFregeProof demorganFrege witnessRefHyps :=
  wRef4.extendRule (demorganFrege.rules[5]' (by decide)) (List.getElem_mem (by decide))
    (mkPropRho4 (imp (.var 2) (.and (.var 0) (.var 1)))
      (imp (.and (.var 0) (.var 1)) (.var 2)) .bot .bot)
    (by intro s hs
        have hmem : s ∈ [(DeMorganSchema.var 0).and (.var 1)] := hs
        rw [List.mem_singleton.mp hmem, wRef4_lines, wRef3_lines]
        simp [mkPropRho4, PropositionalLogic.iff_def])

private lemma wRef5_lines :
    wRef5.lines = wRef4.lines ++ [imp (.and (.var 0) (.var 1)) (.var 2)] := by
  rw [wRef5, ExtendedFregeProof.lines_extendRule]
  rfl

private def wRef6 : ExtendedFregeProof demorganFrege witnessRefHyps :=
  wRef5.extendRule (demorganFrege.rules[2]' (by decide)) (List.getElem_mem (by decide))
    (mkPropRho4 (.and (.var 0) (.var 1)) (.var 2) .bot .bot)
    (by intro s hs
        have hmem : s ∈ [DeMorganSchema.var 0, (DeMorganSchema.var 0).neg.or (.var 1)] := hs
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · rw [wRef5_lines, wRef4_lines]; simp [mkPropRho4]
        · rw [List.mem_singleton.mp hmem', wRef5_lines]; simp [mkPropRho4, imp_def])

private lemma wRef6_lines :
    wRef6.lines = wRef5.lines ++ [.var 2] := by
  rw [wRef6, ExtendedFregeProof.lines_extendRule]
  rfl

private def wRef7 : ExtendedFregeProof demorganFrege witnessRefHyps :=
  wRef6.extendRule (demorganFrege.rules[4]' (by decide)) (List.getElem_mem (by decide))
    (mkPropRho4 (imp (.var 2) (.and (.var 0) (.var 1)))
      (imp (.and (.var 0) (.var 1)) (.var 2)) .bot .bot)
    (by intro s hs
        have hmem : s ∈ [(DeMorganSchema.var 0).and (.var 1)] := hs
        rw [List.mem_singleton.mp hmem, wRef6_lines, wRef5_lines, wRef4_lines, wRef3_lines]
        simp [mkPropRho4, PropositionalLogic.iff_def])

private lemma wRef7_lines :
    wRef7.lines = wRef6.lines ++ [imp (.var 2) (.and (.var 0) (.var 1))] := by
  rw [wRef7, ExtendedFregeProof.lines_extendRule]
  rfl

private def wRef8 : ExtendedFregeProof demorganFrege witnessRefHyps :=
  wRef7.extendRule (demorganFrege.rules[8]' (by decide)) (List.getElem_mem (by decide))
    (mkPropRho4 (.neg (.var 2)) (.and (.var 0) (.var 1)) .bot .bot)
    (by intro s hs
        have hmem : s ∈ [(DeMorganSchema.var 0).or (.var 1)] := hs
        rw [List.mem_singleton.mp hmem, wRef7_lines]
        simp [mkPropRho4, imp_def])

private lemma wRef8_lines :
    wRef8.lines = wRef7.lines ++ [.or (.and (.var 0) (.var 1)) (.neg (.var 2))] := by
  rw [wRef8, ExtendedFregeProof.lines_extendRule]
  rfl

private def wRef9 : ExtendedFregeProof demorganFrege witnessRefHyps :=
  wRef8.extendRule (demorganFrege.rules[25]' (by decide)) (List.getElem_mem (by decide))
    (mkPropRho4 (.and (.var 0) (.var 1)) (.neg (.var 2)) .bot .bot)
    (by intro s hs
        have hmem : s ∈ [(DeMorganSchema.var 0).or (.var 1), (DeMorganSchema.var 0).neg] := hs
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · rw [wRef8_lines]; simp [mkPropRho4]
        · rw [List.mem_singleton.mp hmem', wRef8_lines, wRef7_lines, wRef6_lines, wRef5_lines,
            wRef4_lines, wRef3_lines, wRef2_lines]
          simp [mkPropRho4])

private lemma wRef9_lines :
    wRef9.lines = wRef8.lines ++ [.neg (.var 2)] := by
  rw [wRef9, ExtendedFregeProof.lines_extendRule]
  rfl

/-- Concrete non-degenerate `ExtendedFregeProof demorganFrege witnessRefHyps` refutation routing
the contradiction through the extension axiom `q ↔ x ∧ y`. -/
def witnessExtRefutation : ExtendedFregeProof demorganFrege witnessRefHyps :=
  wRef9.extendRule (demorganFrege.rules[12]' (by decide)) (List.getElem_mem (by decide))
    (mkPropRho4 (.var 2) .bot .bot .bot)
    (by intro s hs
        have hmem : s ∈ [DeMorganSchema.var 0, (DeMorganSchema.var 0).neg] := hs
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · rw [wRef9_lines, wRef8_lines, wRef7_lines, wRef6_lines]; simp [mkPropRho4]
        · rw [List.mem_singleton.mp hmem', wRef9_lines]; simp [mkPropRho4])

/-- `witnessExtRefutation` is a genuine Extended Frege refutation with `extVars = {2}`, yielding
unsatisfiability of `witnessRefHyps` via `ExtendedFregeProof.IsRefutation.unsatisfiable`. -/
theorem witnessExtRefutation_spec :
    witnessExtRefutation.extVars = {2} ∧
    witnessExtRefutation.IsRefutation ∧
    witnessRefHyps ∈ UnsatFinset (Fin 3) := by
  have href : witnessExtRefutation.IsRefutation := by
    rw [ExtendedFregeProof.isRefutation_iff, witnessExtRefutation,
      ExtendedFregeProof.lines_extendRule]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  exact ⟨by simp [witnessExtRefutation, wRef9, wRef8, wRef7, wRef6, wRef5, wRef4, wRef3, wRef2,
      wRef1, wRef0], href, href.unsatisfiable⟩

/-- Concrete non-degenerate witness for Tseitin compilation of the 1-gate conjunction circuit
over `Fin 2`. -/
theorem witnessTseitinAnd_spec :
    let C : BooleanCircuit.Circuit (Fin 2) :=
      ⟨1, fun _ ↦ .inf (.input 0) (.input 1), .gate 0⟩
    ∃ π : ExtendedFregeProof demorganFrege (∅ : Finset (PropFormula (Fin 2 ⊕ Fin C.size))),
      π.steps = 1 ∧ π.size ≤ 13 ∧
      (∀ i : Fin C.size, π.Proves (tseitinGateAxiom C i)) ∧
      ∃ a' : Fin 2 ⊕ Fin C.size → Bool,
        a' (Sum.inl 0) = true ∧ a' (Sum.inl 1) = true ∧
        PropositionalLogic.eval a' (tseitinWireFormula le_rfl C.output) = true := by
  intro C
  obtain ⟨π, hsteps, hsize, hproves, hext⟩ :=
    exists_ef_circuit_equiv demorganFrege C ∅ (fun _ _ h ↦ by simp at h)
  obtain ⟨a', hleft, _, _, hout⟩ := hext (fun _ ↦ true) (fun _ h ↦ by simp at h)
  refine ⟨π, hsteps, hsize, hproves, a', hleft 0, hleft 1, ?_⟩
  rw [hout, BooleanCircuit.Circuit.eval_def, BooleanCircuit.Circuit.wireVal_gate,
    BooleanCircuit.Circuit.gateVal_eq]
  simp [C, BooleanCircuit.Gate.evalVal_inf, BooleanCircuit.Wire.evalVal_input]

end NonDegenerateWitnesses

end ProofComplexity
