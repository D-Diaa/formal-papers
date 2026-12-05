module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.ModelTheory.Order
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.ModelTheory.Algebra.Ring.MvPolynomial

import PaperLib.ModelTheory.Algebra.IsRealClosed.QuantifierElimination
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.ModelTheory.Order

/-!
# Quantifier-Free Polynomial Formulas and Semi-Algebraic Presentations

This module defines quantifier-free polynomial formulas (`PaperLib.MvPolynomial.RealPolyFormula`)
and conjunctive semi-algebraic presentations (`PaperLib.MvPolynomial.SemialgebraicPresentation` for
$[F, N_\ge, P_>, H_{\ne}]$) over multivariate polynomial rings `MvPolynomial (Fin n) R`, develops
their evaluation, variable-support, coefficient-map, and variable-renaming APIs, and connects
their real zero sets to `TauCeti.IsSemialgebraic`, Tarski–Seidenberg quantifier elimination over
`ℚ` (`FirstOrder.Language.Theory.hasQuantifierElimination_RCF`), real quantifier-free formula
extraction (`TauCeti.isSemialgebraic_iff_exists_isQF`), and coordinate projections
(`TauCeti.IsSemialgebraic.image_eval`).

## Main declarations

- `PaperLib.MvPolynomial.RealPolyFormula`: inductive syntax for quantifier-free polynomial formulas
  in `Fin n` variables over `R`, with constructors `eqZero`, `pos`, `not`, `and`, `or`, derived
  connectives (`top`, `bot`, `neZero`, `nonneg`, `imp`, `conj`, `disj`), evaluation
  (`RealPolyFormula.eval`), zero sets (`RealPolyFormula.zeroSet`), polynomial support
  (`RealPolyFormula.polys`), variable support (`RealPolyFormula.vars`,
  `RealPolyFormula.varsSupportedOn`), coefficient ring-homomorphism transport
  (`RealPolyFormula.map`), and variable renaming (`RealPolyFormula.rename`).
- `PaperLib.MvPolynomial.RealPolyFormula.isSemialgebraic_zeroSet`: every quantifier-free polynomial
  formula over an `ℝ`-algebra defines a `TauCeti.IsSemialgebraic` subset of `Fin n → ℝ`.
- `PaperLib.MvPolynomial.RealPolyFormula.ofFirstOrderQF`,
  `PaperLib.MvPolynomial.RealPolyFormula.zeroSet_ofFirstOrderQF`,
  `PaperLib.MvPolynomial.RealPolyFormula.exists_realPolyFormula_rat_of_firstOrder`,
  `PaperLib.MvPolynomial.RealPolyFormula.exists_realPolyFormula_real_of_isSemialgebraic`,
  `PaperLib.MvPolynomial.RealPolyFormula.isSemialgebraic_iff_exists_realPolyFormula`:
  quantifier-elimination bridges between first-order
  `(FirstOrder.Language.ring.sum FirstOrder.Language.order)` formulas, quantifier-free polynomial
  formulas over `ℚ` and `ℝ`, and `TauCeti.IsSemialgebraic`.
- `PaperLib.MvPolynomial.SemialgebraicPresentation`: bundled conjunctive semi-algebraic system
  $[F, N_\ge, P_>, H_{\ne}]$ with finite polynomial sets `eqs`, `nonneg`, `pos`, `neq`,
  realization `SemialgebraicPresentation.zeroSet`, formula translation
  (`SemialgebraicPresentation.toFormula`, `SemialgebraicPresentation.zeroSet_toFormula`),
  semialgebraicity (`SemialgebraicPresentation.isSemialgebraic_zeroSet`), and projection closure
  (`SemialgebraicPresentation.isSemialgebraic_image_drop`).
- `PaperLib.MvPolynomial.semialgebraicPresentation_unitSemicircle_nonempty`,
  `PaperLib.MvPolynomial.semialgebraicPresentation_sumSqAddOne_empty`: concrete positive and
  negative semi-algebraic presentation examples on `Fin 2 → ℝ`.
-/

public section

open FirstOrder FirstOrder.Language MvPolynomial Set TauCeti

namespace PaperLib.MvPolynomial

/-! ### 1. Quantifier-Free Polynomial Formulas (`RealPolyFormula`) -/

/-- A quantifier-free polynomial formula in `n` variables over a base ring `R`, built from
polynomial equations `p = 0`, strict positivity conditions `0 < p`, negation, conjunction, and
disjunction. -/
inductive RealPolyFormula (n : ℕ) (R : Type*) [CommSemiring R] : Type _
  /-- Atomic polynomial equation `p = 0`. -/
  | eqZero (p : MvPolynomial (Fin n) R) : RealPolyFormula n R
  /-- Atomic strict positivity inequality `0 < p`. -/
  | pos (p : MvPolynomial (Fin n) R) : RealPolyFormula n R
  /-- Logical negation `¬ φ`. -/
  | not (φ : RealPolyFormula n R) : RealPolyFormula n R
  /-- Logical conjunction `φ ∧ ψ`. -/
  | and (φ ψ : RealPolyFormula n R) : RealPolyFormula n R
  /-- Logical disjunction `φ ∨ ψ`. -/
  | or (φ ψ : RealPolyFormula n R) : RealPolyFormula n R

namespace RealPolyFormula

section Connectives

variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- Always-true polynomial formula `0 = 0`. -/
noncomputable def top : RealPolyFormula n R := eqZero 0

/-- Always-false polynomial formula `0 < 0`. -/
noncomputable def bot : RealPolyFormula n R := pos 0

/-- Polynomial inequation `p ≠ 0`, encoded as `¬ (p = 0)`. -/
def neZero (p : MvPolynomial (Fin n) R) : RealPolyFormula n R := not (eqZero p)

/-- Polynomial nonnegativity condition `0 ≤ p`, encoded as `p = 0 ∨ 0 < p`. -/
def nonneg (p : MvPolynomial (Fin n) R) : RealPolyFormula n R := or (eqZero p) (pos p)

/-- Logical implication `φ → ψ`, encoded as `¬ φ ∨ ψ`. -/
def imp (φ ψ : RealPolyFormula n R) : RealPolyFormula n R := or (not φ) ψ

/-- Finite list conjunction of quantifier-free polynomial formulas. -/
noncomputable def conj (l : List (RealPolyFormula n R)) : RealPolyFormula n R := l.foldr and top

/-- Finite list disjunction of quantifier-free polynomial formulas. -/
noncomputable def disj (l : List (RealPolyFormula n R)) : RealPolyFormula n R := l.foldr or bot

/-- Definitional equation for `RealPolyFormula.top`. -/
theorem top_def : (top : RealPolyFormula n R) = eqZero 0 := by rfl

/-- Definitional equation for `RealPolyFormula.bot`. -/
theorem bot_def : (bot : RealPolyFormula n R) = pos 0 := by rfl

/-- Definitional equation for `RealPolyFormula.neZero`. -/
theorem neZero_def (p : MvPolynomial (Fin n) R) : neZero p = not (eqZero p) := by rfl

/-- Definitional equation for `RealPolyFormula.nonneg`. -/
theorem nonneg_def (p : MvPolynomial (Fin n) R) : nonneg p = or (eqZero p) (pos p) := by rfl

/-- Definitional equation for `RealPolyFormula.imp`. -/
theorem imp_def (φ ψ : RealPolyFormula n R) : imp φ ψ = or (not φ) ψ := by rfl

/-- Definitional equation for `RealPolyFormula.conj`. -/
theorem conj_def (l : List (RealPolyFormula n R)) : conj l = l.foldr and top := by rfl

/-- Definitional equation for `RealPolyFormula.disj`. -/
theorem disj_def (l : List (RealPolyFormula n R)) : disj l = l.foldr or bot := by rfl

end Connectives

section Semantics

variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- Evaluation of a quantifier-free polynomial formula `φ : RealPolyFormula n R` at a point
`x : Fin n → S` in an ordered commutative `R`-algebra `S`. -/
def eval {S : Type*} [CommRing S] [LinearOrder S] [Algebra R S] :
    RealPolyFormula n R → (Fin n → S) → Prop
  | eqZero p, x => MvPolynomial.aeval x p = 0
  | pos p, x => 0 < MvPolynomial.aeval x p
  | not ψ, x => ¬ ψ.eval x
  | and ψ₁ ψ₂, x => ψ₁.eval x ∧ ψ₂.eval x
  | or ψ₁ ψ₂, x => ψ₁.eval x ∨ ψ₂.eval x

/-- Definitional unfolding of `RealPolyFormula.eval`. -/
theorem eval_def {S : Type*} [CommRing S] [LinearOrder S] [Algebra R S]
    (φ : RealPolyFormula n R) (x : Fin n → S) :
    φ.eval x =
      match φ with
      | eqZero p => MvPolynomial.aeval x p = 0
      | pos p => 0 < MvPolynomial.aeval x p
      | not ψ => ¬ ψ.eval x
      | and ψ₁ ψ₂ => ψ₁.eval x ∧ ψ₂.eval x
      | or ψ₁ ψ₂ => ψ₁.eval x ∨ ψ₂.eval x := by
  cases φ <;> rfl

section EvalSimp

variable {S : Type*} [CommRing S] [LinearOrder S] [Algebra R S]

/-- Atomic equation evaluation. -/
@[simp, grind =] theorem eval_eqZero (p : MvPolynomial (Fin n) R) (x : Fin n → S) :
    (eqZero p).eval x ↔ MvPolynomial.aeval x p = 0 := Iff.rfl

/-- Atomic strict-positivity evaluation. -/
@[simp, grind =] theorem eval_pos (p : MvPolynomial (Fin n) R) (x : Fin n → S) :
    (pos p).eval x ↔ 0 < MvPolynomial.aeval x p := Iff.rfl

/-- Negation evaluation. -/
@[simp, grind =] theorem eval_not (φ : RealPolyFormula n R) (x : Fin n → S) :
    (not φ).eval x ↔ ¬ φ.eval x := Iff.rfl

/-- Conjunction evaluation. -/
@[simp, grind =] theorem eval_and (φ ψ : RealPolyFormula n R) (x : Fin n → S) :
    (and φ ψ).eval x ↔ φ.eval x ∧ ψ.eval x := Iff.rfl

/-- Disjunction evaluation. -/
@[simp, grind =] theorem eval_or (φ ψ : RealPolyFormula n R) (x : Fin n → S) :
    (or φ ψ).eval x ↔ φ.eval x ∨ ψ.eval x := Iff.rfl

/-- `top` always evaluates to `True`. -/
@[simp, grind =] theorem eval_top (x : Fin n → S) :
    (top : RealPolyFormula n R).eval x ↔ True := by simp [top]

/-- `bot` always evaluates to `False`. -/
@[simp, grind =] theorem eval_bot (x : Fin n → S) :
    (bot : RealPolyFormula n R).eval x ↔ False := by simp [bot]

/-- Inequation evaluation. -/
@[simp, grind =] theorem eval_neZero (p : MvPolynomial (Fin n) R) (x : Fin n → S) :
    (neZero p).eval x ↔ MvPolynomial.aeval x p ≠ 0 := Iff.rfl

/-- Nonnegativity evaluation (`0 ≤ aeval x p`). -/
@[simp, grind =] theorem eval_nonneg (p : MvPolynomial (Fin n) R) (x : Fin n → S) :
    (nonneg p).eval x ↔ 0 ≤ MvPolynomial.aeval x p := by
  rw [nonneg, eval_or, eval_eqZero, eval_pos, le_iff_eq_or_lt, eq_comm]

/-- Implication evaluation. -/
@[simp, grind =] theorem eval_imp (φ ψ : RealPolyFormula n R) (x : Fin n → S) :
    (imp φ ψ).eval x ↔ (φ.eval x → ψ.eval x) := by simp [imp, imp_iff_not_or]

/-- List conjunction evaluation. -/
@[simp, grind =] theorem eval_conj (l : List (RealPolyFormula n R)) (x : Fin n → S) :
    (conj l).eval x ↔ ∀ φ ∈ l, φ.eval x := by
  induction l with
  | nil => simp [conj]
  | cons φ l ih => simp only [conj, List.foldr_cons, eval_and] at ih ⊢; simp [ih]

/-- List disjunction evaluation. -/
@[simp, grind =] theorem eval_disj (l : List (RealPolyFormula n R)) (x : Fin n → S) :
    (disj l).eval x ↔ ∃ φ ∈ l, φ.eval x := by
  induction l with
  | nil => simp [disj]
  | cons φ l ih => simp only [disj, List.foldr_cons, eval_or] at ih ⊢; simp [ih]

end EvalSimp

/-- The realization (zero/solution set) of `φ : RealPolyFormula n R` in `Fin n → S`. -/
def zeroSet (S : Type*) [CommRing S] [LinearOrder S] [Algebra R S]
    (φ : RealPolyFormula n R) : Set (Fin n → S) := {x | φ.eval x}

/-- Definitional equation for `RealPolyFormula.zeroSet`. -/
theorem zeroSet_def (S : Type*) [CommRing S] [LinearOrder S] [Algebra R S]
    (φ : RealPolyFormula n R) : φ.zeroSet S = {x | φ.eval x} := by rfl

section ZeroSetSimp

variable (S : Type*) [CommRing S] [LinearOrder S] [Algebra R S]

/-- Membership characterization for `RealPolyFormula.zeroSet`. -/
@[simp, grind =] theorem mem_zeroSet_iff (φ : RealPolyFormula n R) (x : Fin n → S) :
    x ∈ φ.zeroSet S ↔ φ.eval x := Iff.rfl

/-- Zero set of `eqZero p`. -/
@[simp, grind =] theorem zeroSet_eqZero (p : MvPolynomial (Fin n) R) :
    (eqZero p).zeroSet S = {x : Fin n → S | MvPolynomial.aeval x p = 0} := by rfl

/-- Zero set of `pos p`. -/
@[simp, grind =] theorem zeroSet_pos (p : MvPolynomial (Fin n) R) :
    (pos p).zeroSet S = {x : Fin n → S | 0 < MvPolynomial.aeval x p} := by rfl

/-- Zero set of `not φ` is the complement of `φ.zeroSet S`. -/
@[simp, grind =] theorem zeroSet_not (φ : RealPolyFormula n R) :
    (not φ).zeroSet S = (φ.zeroSet S)ᶜ := by ext x; simp

/-- Zero set of `and φ ψ` is the intersection `φ.zeroSet S ∩ ψ.zeroSet S`. -/
@[simp, grind =] theorem zeroSet_and (φ ψ : RealPolyFormula n R) :
    (and φ ψ).zeroSet S = φ.zeroSet S ∩ ψ.zeroSet S := by ext x; simp

/-- Zero set of `or φ ψ` is the union `φ.zeroSet S ∪ ψ.zeroSet S`. -/
@[simp, grind =] theorem zeroSet_or (φ ψ : RealPolyFormula n R) :
    (or φ ψ).zeroSet S = φ.zeroSet S ∪ ψ.zeroSet S := by ext x; simp

/-- Zero set of `top` is `Set.univ`. -/
@[simp, grind =] theorem zeroSet_top :
    (top : RealPolyFormula n R).zeroSet S = Set.univ := by ext x; simp

/-- Zero set of `bot` is `∅`. -/
@[simp, grind =] theorem zeroSet_bot :
    (bot : RealPolyFormula n R).zeroSet S = ∅ := by ext x; simp

/-- Zero set of `neZero p`. -/
@[simp, grind =] theorem zeroSet_neZero (p : MvPolynomial (Fin n) R) :
    (neZero p).zeroSet S = {x : Fin n → S | MvPolynomial.aeval x p ≠ 0} := by ext x; simp

/-- Zero set of `nonneg p`. -/
@[simp, grind =] theorem zeroSet_nonneg (p : MvPolynomial (Fin n) R) :
    (nonneg p).zeroSet S = {x : Fin n → S | 0 ≤ MvPolynomial.aeval x p} := by ext x; simp

/-- Zero set of `imp φ ψ`. -/
@[simp, grind =] theorem zeroSet_imp (φ ψ : RealPolyFormula n R) :
    (imp φ ψ).zeroSet S = (φ.zeroSet S)ᶜ ∪ ψ.zeroSet S := by ext x; simp [imp_iff_not_or]

end ZeroSetSimp

end Semantics

section PolysAndVars

variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- Finite set of polynomials appearing in a quantifier-free polynomial formula `φ`. -/
def polys [DecidableEq (MvPolynomial (Fin n) R)] :
    RealPolyFormula n R → Finset (MvPolynomial (Fin n) R)
  | eqZero p => {p}
  | pos p => {p}
  | not φ => φ.polys
  | and φ ψ => φ.polys ∪ ψ.polys
  | or φ ψ => φ.polys ∪ ψ.polys

/-- Definitional equation for `RealPolyFormula.polys`. -/
theorem polys_def [DecidableEq (MvPolynomial (Fin n) R)] (φ : RealPolyFormula n R) :
    φ.polys =
      match φ with
      | eqZero p => {p}
      | pos p => {p}
      | not ψ => ψ.polys
      | and ψ₁ ψ₂ => ψ₁.polys ∪ ψ₂.polys
      | or ψ₁ ψ₂ => ψ₁.polys ∪ ψ₂.polys := by
  cases φ <;> rfl

section PolysSimp

variable [DecidableEq (MvPolynomial (Fin n) R)]

/-- Polynomials appearing in `eqZero p`. -/
@[simp, grind =]
theorem polys_eqZero (p : MvPolynomial (Fin n) R) : (eqZero p).polys = {p} := by rfl

/-- Polynomials appearing in `pos p`. -/
@[simp, grind =] theorem polys_pos (p : MvPolynomial (Fin n) R) : (pos p).polys = {p} := by rfl

/-- Polynomials appearing in `not φ`. -/
@[simp, grind =] theorem polys_not (φ : RealPolyFormula n R) : (not φ).polys = φ.polys := by rfl

/-- Polynomials appearing in `and φ ψ`. -/
@[simp, grind =]
theorem polys_and (φ ψ : RealPolyFormula n R) : (and φ ψ).polys = φ.polys ∪ ψ.polys := by rfl

/-- Polynomials appearing in `or φ ψ`. -/
@[simp, grind =]
theorem polys_or (φ ψ : RealPolyFormula n R) : (or φ ψ).polys = φ.polys ∪ ψ.polys := by rfl

end PolysSimp

/-- Finite set of variable indices occurring in any polynomial of `φ : RealPolyFormula n R`. -/
noncomputable def vars : RealPolyFormula n R → Finset (Fin n)
  | eqZero p => p.vars
  | pos p => p.vars
  | not φ => φ.vars
  | and φ ψ => φ.vars ∪ ψ.vars
  | or φ ψ => φ.vars ∪ ψ.vars

/-- Definitional equation for `RealPolyFormula.vars`. -/
theorem vars_def (φ : RealPolyFormula n R) :
    φ.vars =
      match φ with
      | eqZero p => p.vars
      | pos p => p.vars
      | not ψ => ψ.vars
      | and ψ₁ ψ₂ => ψ₁.vars ∪ ψ₂.vars
      | or ψ₁ ψ₂ => ψ₁.vars ∪ ψ₂.vars := by
  cases φ <;> rfl

/-- Variables of `eqZero p`. -/
@[simp, grind =]
theorem vars_eqZero (p : MvPolynomial (Fin n) R) : (eqZero p).vars = p.vars := by rfl

/-- Variables of `pos p`. -/
@[simp, grind =] theorem vars_pos (p : MvPolynomial (Fin n) R) : (pos p).vars = p.vars := by rfl

/-- Variables of `not φ`. -/
@[simp, grind =] theorem vars_not (φ : RealPolyFormula n R) : (not φ).vars = φ.vars := by rfl

/-- Variables of `and φ ψ`. -/
@[simp, grind =]
theorem vars_and (φ ψ : RealPolyFormula n R) : (and φ ψ).vars = φ.vars ∪ ψ.vars := by rfl

/-- Variables of `or φ ψ`. -/
@[simp, grind =]
theorem vars_or (φ ψ : RealPolyFormula n R) : (or φ ψ).vars = φ.vars ∪ ψ.vars := by rfl

/-- Predicate stating that every polynomial occurring in `φ : RealPolyFormula n R` only uses
variables from `U : Finset (Fin n)`. -/
def varsSupportedOn : RealPolyFormula n R → Finset (Fin n) → Prop
  | eqZero p, U => p.vars ⊆ U
  | pos p, U => p.vars ⊆ U
  | not ψ, U => ψ.varsSupportedOn U
  | and ψ₁ ψ₂, U => ψ₁.varsSupportedOn U ∧ ψ₂.varsSupportedOn U
  | or ψ₁ ψ₂, U => ψ₁.varsSupportedOn U ∧ ψ₂.varsSupportedOn U

/-- Definitional equation for `RealPolyFormula.varsSupportedOn`. -/
theorem varsSupportedOn_def (φ : RealPolyFormula n R) (U : Finset (Fin n)) :
    φ.varsSupportedOn U =
      match φ with
      | eqZero p => p.vars ⊆ U
      | pos p => p.vars ⊆ U
      | not ψ => ψ.varsSupportedOn U
      | and ψ₁ ψ₂ => ψ₁.varsSupportedOn U ∧ ψ₂.varsSupportedOn U
      | or ψ₁ ψ₂ => ψ₁.varsSupportedOn U ∧ ψ₂.varsSupportedOn U := by
  cases φ <;> rfl

/-- Variable support of `eqZero p`. -/
@[simp, grind =] theorem varsSupportedOn_eqZero (p : MvPolynomial (Fin n) R) (U : Finset (Fin n)) :
    (eqZero p).varsSupportedOn U ↔ p.vars ⊆ U := Iff.rfl

/-- Variable support of `pos p`. -/
@[simp, grind =] theorem varsSupportedOn_pos (p : MvPolynomial (Fin n) R) (U : Finset (Fin n)) :
    (pos p).varsSupportedOn U ↔ p.vars ⊆ U := Iff.rfl

/-- Variable support of `not φ`. -/
@[simp, grind =] theorem varsSupportedOn_not (φ : RealPolyFormula n R) (U : Finset (Fin n)) :
    (not φ).varsSupportedOn U ↔ φ.varsSupportedOn U := Iff.rfl

/-- Variable support of `and φ ψ`. -/
@[simp, grind =]
theorem varsSupportedOn_and (φ ψ : RealPolyFormula n R) (U : Finset (Fin n)) :
    (and φ ψ).varsSupportedOn U ↔ φ.varsSupportedOn U ∧ ψ.varsSupportedOn U := Iff.rfl

/-- Variable support of `or φ ψ`. -/
@[simp, grind =]
theorem varsSupportedOn_or (φ ψ : RealPolyFormula n R) (U : Finset (Fin n)) :
    (or φ ψ).varsSupportedOn U ↔ φ.varsSupportedOn U ∧ ψ.varsSupportedOn U := Iff.rfl

/-- `φ.varsSupportedOn U` holds if and only if `φ.vars ⊆ U`. -/
theorem varsSupportedOn_iff_vars_subset (φ : RealPolyFormula n R) (U : Finset (Fin n)) :
    φ.varsSupportedOn U ↔ φ.vars ⊆ U := by
  induction φ with
  | eqZero p => simp
  | pos p => simp
  | not ψ ih => simpa using ih
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- `φ.varsSupportedOn U` holds if and only if every polynomial `p ∈ φ.polys` has `p.vars ⊆ U`. -/
theorem varsSupportedOn_iff_forall_mem_polys [DecidableEq (MvPolynomial (Fin n) R)]
    (φ : RealPolyFormula n R) (U : Finset (Fin n)) :
    φ.varsSupportedOn U ↔ ∀ p ∈ φ.polys, p.vars ⊆ U := by
  induction φ with
  | eqZero p => simp
  | pos p => simp
  | not ψ ih => simpa using ih
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [ih₁, ih₂, or_imp, forall_and]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [ih₁, ih₂, or_imp, forall_and]

/-- Monotonicity of `varsSupportedOn` in the variable finset `U`. -/
theorem varsSupportedOn.mono {φ : RealPolyFormula n R} {U V : Finset (Fin n)}
    (hUV : U ⊆ V) (hU : φ.varsSupportedOn U) : φ.varsSupportedOn V :=
  (varsSupportedOn_iff_vars_subset φ V).mpr
    (((varsSupportedOn_iff_vars_subset φ U).mp hU).trans hUV)

/-- If `φ.varsSupportedOn U` and `x` agrees with `y` on `U`, then `φ.eval x ↔ φ.eval y`. -/
theorem eval_iff_of_eqOn {S : Type*} [CommRing S] [LinearOrder S] [Algebra R S]
    {φ : RealPolyFormula n R} {U : Finset (Fin n)} (hU : φ.varsSupportedOn U)
    {x y : Fin n → S} (hxy : Set.EqOn x y U) : φ.eval x ↔ φ.eval y := by
  induction φ with
  | eqZero p | pos p =>
    have hp : MvPolynomial.aeval x p = MvPolynomial.aeval y p :=
      MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ ↦ hxy (hU hi)) rfl
    simp [hp]
  | not ψ ih => simp [ih hU]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁ hU.1, ih₂ hU.2]

end PolysAndVars

section MapAndRename

/-- Map the polynomial coefficients of `φ : RealPolyFormula n R` along a ring homomorphism
`f : R →+* S`. -/
noncomputable def map {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) :
    RealPolyFormula n R → RealPolyFormula n S
  | eqZero p => eqZero (MvPolynomial.map f p)
  | pos p => pos (MvPolynomial.map f p)
  | not φ => not (φ.map f)
  | and φ ψ => and (φ.map f) (ψ.map f)
  | or φ ψ => or (φ.map f) (ψ.map f)

/-- Definitional equation for `RealPolyFormula.map`. -/
theorem map_def {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (φ : RealPolyFormula n R) :
    φ.map f =
      match φ with
      | eqZero p => eqZero (MvPolynomial.map f p)
      | pos p => pos (MvPolynomial.map f p)
      | not ψ => not (ψ.map f)
      | and ψ₁ ψ₂ => and (ψ₁.map f) (ψ₂.map f)
      | or ψ₁ ψ₂ => or (ψ₁.map f) (ψ₂.map f) := by
  cases φ <;> rfl

section MapSimp

variable {n : ℕ} {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]

/-- Mapping `eqZero p` along `f`. -/
@[simp, grind =] theorem map_eqZero (f : R →+* S) (p : MvPolynomial (Fin n) R) :
    (eqZero p).map f = eqZero (MvPolynomial.map f p) := by rfl

/-- Mapping `pos p` along `f`. -/
@[simp, grind =] theorem map_pos (f : R →+* S) (p : MvPolynomial (Fin n) R) :
    (pos p).map f = pos (MvPolynomial.map f p) := by rfl

/-- Mapping `not φ` along `f`. -/
@[simp, grind =] theorem map_not (f : R →+* S) (φ : RealPolyFormula n R) :
    (not φ).map f = not (φ.map f) := by rfl

/-- Mapping `and φ ψ` along `f`. -/
@[simp, grind =] theorem map_and (f : R →+* S) (φ ψ : RealPolyFormula n R) :
    (and φ ψ).map f = and (φ.map f) (ψ.map f) := by rfl

/-- Mapping `or φ ψ` along `f`. -/
@[simp, grind =] theorem map_or (f : R →+* S) (φ ψ : RealPolyFormula n R) :
    (or φ ψ).map f = or (φ.map f) (ψ.map f) := by rfl

/-- Mapping along the identity ring homomorphism leaves `φ` unchanged. -/
@[simp] theorem map_id (φ : RealPolyFormula n R) : φ.map (RingHom.id R) = φ := by
  induction φ with
  | eqZero p | pos p => simp [MvPolynomial.map_id]
  | not ψ ih => simp [ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Functoriality of `RealPolyFormula.map` under ring-homomorphism composition. -/
theorem map_map (f : R →+* S) (g : S →+* T) (φ : RealPolyFormula n R) :
    (φ.map f).map g = φ.map (g.comp f) := by
  induction φ with
  | eqZero p | pos p => simp [MvPolynomial.map_map]
  | not ψ ih => simp [ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

end MapSimp

/-- Evaluation of `φ.map f` in an `S`-algebra `T` agrees with evaluation of `φ` when
`(algebraMap S T).comp f = algebraMap R T`. -/
theorem eval_map {n : ℕ} {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommRing T]
    [LinearOrder T] [Algebra R T] [Algebra S T] (f : R →+* S)
    (hf : (algebraMap S T).comp f = algebraMap R T) (φ : RealPolyFormula n R) (x : Fin n → T) :
    (φ.map f).eval x ↔ φ.eval x := by
  induction φ with
  | eqZero p | pos p =>
    have hp : MvPolynomial.aeval x (MvPolynomial.map f p) = MvPolynomial.aeval x p := by
      simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hf]
    simp [hp]
  | not ψ ih => simp [ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Evaluating `φ.map (algebraMap R S)` in `S` agrees with evaluating `φ` in `S`. -/
@[simp, grind =] theorem eval_map_algebraMap {n : ℕ} {R S : Type*} [CommSemiring R] [CommRing S]
    [LinearOrder S] [Algebra R S] (φ : RealPolyFormula n R) (x : Fin n → S) :
    (φ.map (algebraMap R S)).eval x ↔ φ.eval x :=
  eval_map (algebraMap R S) (by ext; simp) φ x

/-- Zero set of `φ.map (algebraMap R S)` in `Fin n → S` equals `φ.zeroSet S`. -/
@[simp, grind =] theorem zeroSet_map_algebraMap {n : ℕ} {R S : Type*} [CommSemiring R] [CommRing S]
    [LinearOrder S] [Algebra R S] (φ : RealPolyFormula n R) :
    (φ.map (algebraMap R S)).zeroSet S = φ.zeroSet S := by ext x; simp

/-- Coefficient-mapping preserves variable support (`varsSupportedOn`). -/
theorem varsSupportedOn_map {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {φ : RealPolyFormula n R} {U : Finset (Fin n)} (hU : φ.varsSupportedOn U) :
    (φ.map f).varsSupportedOn U := by
  induction φ with
  | eqZero p | pos p => exact (MvPolynomial.vars_map p f).trans hU
  | not ψ ih => exact ih hU
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ hU.1, ih₂ hU.2⟩

/-- Rename the variables of `φ : RealPolyFormula m R` along `g : Fin m → Fin n`. -/
noncomputable def rename {m n : ℕ} {R : Type*} [CommSemiring R] (g : Fin m → Fin n) :
    RealPolyFormula m R → RealPolyFormula n R
  | eqZero p => eqZero (MvPolynomial.rename g p)
  | pos p => pos (MvPolynomial.rename g p)
  | not φ => not (φ.rename g)
  | and φ ψ => and (φ.rename g) (ψ.rename g)
  | or φ ψ => or (φ.rename g) (ψ.rename g)

/-- Definitional equation for `RealPolyFormula.rename`. -/
theorem rename_def {m n : ℕ} {R : Type*} [CommSemiring R] (g : Fin m → Fin n)
    (φ : RealPolyFormula m R) :
    φ.rename g =
      match φ with
      | eqZero p => eqZero (MvPolynomial.rename g p)
      | pos p => pos (MvPolynomial.rename g p)
      | not ψ => not (ψ.rename g)
      | and ψ₁ ψ₂ => and (ψ₁.rename g) (ψ₂.rename g)
      | or ψ₁ ψ₂ => or (ψ₁.rename g) (ψ₂.rename g) := by
  cases φ <;> rfl

section RenameSimp

variable {m n k : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Renaming `eqZero p` along `g`. -/
@[simp, grind =] theorem rename_eqZero (g : Fin m → Fin n) (p : MvPolynomial (Fin m) R) :
    (eqZero p).rename g = eqZero (MvPolynomial.rename g p) := by rfl

/-- Renaming `pos p` along `g`. -/
@[simp, grind =] theorem rename_pos (g : Fin m → Fin n) (p : MvPolynomial (Fin m) R) :
    (pos p).rename g = pos (MvPolynomial.rename g p) := by rfl

/-- Renaming `not φ` along `g`. -/
@[simp, grind =] theorem rename_not (g : Fin m → Fin n) (φ : RealPolyFormula m R) :
    (not φ).rename g = not (φ.rename g) := by rfl

/-- Renaming `and φ ψ` along `g`. -/
@[simp, grind =] theorem rename_and (g : Fin m → Fin n) (φ ψ : RealPolyFormula m R) :
    (and φ ψ).rename g = and (φ.rename g) (ψ.rename g) := by rfl

/-- Renaming `or φ ψ` along `g`. -/
@[simp, grind =] theorem rename_or (g : Fin m → Fin n) (φ ψ : RealPolyFormula m R) :
    (or φ ψ).rename g = or (φ.rename g) (ψ.rename g) := by rfl

/-- Renaming along `id` leaves `φ` unchanged. -/
@[simp] theorem rename_id (φ : RealPolyFormula m R) : φ.rename id = φ := by
  induction φ with
  | eqZero p | pos p => simp
  | not ψ ih => simp [ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Composition law for `RealPolyFormula.rename`. -/
theorem rename_rename (g : Fin m → Fin n) (h : Fin n → Fin k) (φ : RealPolyFormula m R) :
    (φ.rename g).rename h = φ.rename (h ∘ g) := by
  induction φ with
  | eqZero p | pos p => simp [MvPolynomial.rename_rename]
  | not ψ ih => simp [ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Commutativity of `RealPolyFormula.map` and `RealPolyFormula.rename`. -/
theorem map_rename (f : R →+* S) (g : Fin m → Fin n) (φ : RealPolyFormula m R) :
    (φ.rename g).map f = (φ.map f).rename g := by
  induction φ with
  | eqZero p | pos p => simp [MvPolynomial.map_rename]
  | not ψ ih => simp [ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Evaluation of `φ.rename g` at `x` equals evaluation of `φ` at `x ∘ g`. -/
@[simp, grind =] theorem eval_rename {T : Type*} [CommRing T] [LinearOrder T] [Algebra R T]
    (g : Fin m → Fin n) (φ : RealPolyFormula m R) (x : Fin n → T) :
    (φ.rename g).eval x ↔ φ.eval (x ∘ g) := by
  induction φ with
  | eqZero p | pos p => simp [MvPolynomial.aeval_rename]
  | not ψ ih => simp [ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Zero set of `φ.rename g` is the preimage of `φ.zeroSet T` under `fun x ↦ x ∘ g`. -/
@[simp, grind =] theorem zeroSet_rename (T : Type*) [CommRing T] [LinearOrder T] [Algebra R T]
    (g : Fin m → Fin n) (φ : RealPolyFormula m R) :
    (φ.rename g).zeroSet T = (fun x : Fin n → T ↦ x ∘ g) ⁻¹' φ.zeroSet T := by ext x; simp

/-- Variable renaming maps `U`-supported formulas to `(U.image g)`-supported formulas. -/
theorem varsSupportedOn_rename (g : Fin m → Fin n) {φ : RealPolyFormula m R}
    {U : Finset (Fin m)} (hU : φ.varsSupportedOn U) :
    (φ.rename g).varsSupportedOn (U.image g) := by
  induction φ with
  | eqZero p | pos p => exact (MvPolynomial.vars_rename g p).trans (Finset.image_subset_image hU)
  | not ψ ih => exact ih hU
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ hU.1, ih₂ hU.2⟩

end RenameSimp

end MapAndRename

section Semialgebraicity

/-- Over any ordered commutative `R`-algebra `S`, the zero set `φ.zeroSet S` of a quantifier-free
polynomial formula `φ : RealPolyFormula n R` is `TauCeti.IsSemialgebraic`. -/
theorem isSemialgebraic_zeroSet_ring {n : ℕ} {R : Type*} [CommSemiring R]
    (S : Type*) [CommRing S] [LinearOrder S] [Algebra R S] (φ : RealPolyFormula n R) :
    TauCeti.IsSemialgebraic (φ.zeroSet S) := by
  induction φ with
  | eqZero p =>
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval_map] using
      TauCeti.isSemialgebraic_eval_eq_zero (R := S) (p.map (algebraMap R S))
  | pos p =>
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval_map] using
      TauCeti.isSemialgebraic_eval_pos (R := S) (p.map (algebraMap R S))
  | not ψ ih => rw [zeroSet_not]; exact ih.compl
  | and ψ₁ ψ₂ ih₁ ih₂ => rw [zeroSet_and]; exact ih₁.inter ih₂
  | or ψ₁ ψ₂ ih₁ ih₂ => rw [zeroSet_or]; exact ih₁.union ih₂

/-- Over `ℝ`, every quantifier-free polynomial formula `φ : RealPolyFormula n R` defines a
semialgebraic subset `φ.zeroSet ℝ`. -/
theorem isSemialgebraic_zeroSet {n : ℕ} {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (φ : RealPolyFormula n R) : TauCeti.IsSemialgebraic (φ.zeroSet ℝ) :=
  φ.isSemialgebraic_zeroSet_ring ℝ

end Semialgebraicity

section QuantifierEliminationBridge

private lemma aeval_subst_termToMvPoly {d : ℕ} {α R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Ring.CompatibleRing S] [Language.order.Structure S]
    (g : α → MvPolynomial (Fin d) R)
    (t : (Language.ring.sum Language.order).Term (α ⊕ Fin 0)) (x : Fin d → S) :
    MvPolynomial.aeval x (MvPolynomial.aeval (Sum.elim g Fin.elim0) t.toMvPolynomial) =
      t.realize (Sum.elim (fun a ↦ MvPolynomial.aeval x (g a)) default) := by
  have hcomp :
      (MvPolynomial.aeval x : MvPolynomial (Fin d) R →ₐ[R] S).toRingHom.comp
          (MvPolynomial.aeval (R := ℤ) (Sum.elim g Fin.elim0)).toRingHom =
        (MvPolynomial.aeval (R := ℤ)
          (Sum.elim (fun a ↦ MvPolynomial.aeval x (g a)) default)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro k; simp
    · rintro (a | j)
      · simp
      · exact Fin.elim0 j
  have heq :
      MvPolynomial.aeval x (MvPolynomial.aeval (Sum.elim g Fin.elim0) t.toMvPolynomial) =
        MvPolynomial.aeval (Sum.elim (fun a ↦ MvPolynomial.aeval x (g a)) default)
          t.toMvPolynomial :=
    RingHom.congr_fun hcomp t.toMvPolynomial
  exact heq.trans (Term.realize_eq_aeval_toMvPolynomial t _).symm

/-- Parameterized translation of a quantifier-free first-order formula of ordered rings
`ψ : (Language.ring.sum Language.order).Formula α` into `RealPolyFormula d R` along a
variable substitution `g : α → MvPolynomial (Fin d) R`. -/
noncomputable def ofFirstOrderQFWith {d : ℕ} {α R : Type*} [CommRing R]
    (g : α → MvPolynomial (Fin d) R) :
    ∀ (ψ : (Language.ring.sum Language.order).Formula α), ψ.IsQF → RealPolyFormula d R
  | .falsum, _ => bot
  | .equal t₁ t₂, _ =>
    eqZero (MvPolynomial.aeval (Sum.elim g Fin.elim0) t₁.toMvPolynomial -
      MvPolynomial.aeval (Sum.elim g Fin.elim0) t₂.toMvPolynomial)
  | .rel r ts, _ =>
    match r with
    | .inl f => Empty.elim f
    | .inr .le =>
      not (pos (MvPolynomial.aeval (Sum.elim g Fin.elim0) (ts 0).toMvPolynomial -
        MvPolynomial.aeval (Sum.elim g Fin.elim0) (ts 1).toMvPolynomial))
  | .imp ψ₁ ψ₂, h =>
    have h₁ : ψ₁.IsQF := by cases h with | of_isAtomic ha => cases ha | imp h₁ _ => exact h₁
    have h₂ : ψ₂.IsQF := by cases h with | of_isAtomic ha => cases ha | imp _ h₂ => exact h₂
    imp (ofFirstOrderQFWith g ψ₁ h₁) (ofFirstOrderQFWith g ψ₂ h₂)
  | .all ψ₁, h => False.elim (BoundedFormula.not_all_isQF ψ₁ h)

private lemma eval_ofFirstOrderQFWith {d : ℕ} {α R S : Type*} [CommRing R] [CommRing S]
    [LinearOrder S] [IsOrderedAddMonoid S] [Algebra R S] [Ring.CompatibleRing S]
    [Language.order.Structure S] [(Language.ring.sum Language.order).OrderedStructure S]
    (g : α → MvPolynomial (Fin d) R) :
    ∀ (ψ : (Language.ring.sum Language.order).Formula α) (hψ : ψ.IsQF) (x : Fin d → S),
      (ofFirstOrderQFWith g ψ hψ).eval x ↔ ψ.Realize (fun a ↦ MvPolynomial.aeval x (g a))
  | .falsum, _, _ => by
    simp [ofFirstOrderQFWith, Formula.Realize, BoundedFormula.Realize]
  | .equal t₁ t₂, _, x => by
    simp [ofFirstOrderQFWith, Formula.Realize, BoundedFormula.Realize,
      aeval_subst_termToMvPoly, sub_eq_zero]
  | .rel r ts, _, x => by
    rcases r with r | r
    · exact Empty.elim r
    · cases r
      have hle := relMap_leSymb (L := Language.ring.sum Language.order)
        (fun i : Fin 2 ↦ (ts i).realize (Sum.elim (fun a ↦ MvPolynomial.aeval x (g a)) default))
      simp only [ofFirstOrderQFWith, eval_not, eval_pos, map_sub, aeval_subst_termToMvPoly,
        not_lt, sub_nonpos, Formula.Realize]
      exact hle.symm
  | .imp ψ₁ ψ₂, hψ, x => by
    have h₁ : ψ₁.IsQF := by cases hψ with | of_isAtomic ha => cases ha | imp h₁ _ => exact h₁
    have h₂ : ψ₂.IsQF := by cases hψ with | of_isAtomic ha => cases ha | imp _ h₂ => exact h₂
    simp only [ofFirstOrderQFWith, eval_imp, Formula.Realize, BoundedFormula.realize_imp]
    exact imp_congr (eval_ofFirstOrderQFWith g ψ₁ h₁ x) (eval_ofFirstOrderQFWith g ψ₂ h₂ x)
  | .all ψ₁, hψ, _ => False.elim (BoundedFormula.not_all_isQF ψ₁ hψ)

/-- Translate a quantifier-free formula `ψ` of `(Language.ring.sum Language.order).Formula (Fin d)`
into a quantifier-free polynomial formula `RealPolyFormula d ℚ`, sending ring terms to
`MvPolynomial (Fin d) ℚ`, equations `t₁ = t₂` to `eqZero (p₁ - p₂)`, and inequalities `t₁ ≤ t₂` to
`not (pos (p₁ - p₂))`. -/
noncomputable def ofFirstOrderQF {d : ℕ}
    (ψ : (Language.ring.sum Language.order).Formula (Fin d)) (hψ : ψ.IsQF) :
    RealPolyFormula d ℚ :=
  ofFirstOrderQFWith MvPolynomial.X ψ hψ

/-- Definitional equation for `RealPolyFormula.ofFirstOrderQF`. -/
theorem ofFirstOrderQF_def {d : ℕ}
    (ψ : (Language.ring.sum Language.order).Formula (Fin d)) (hψ : ψ.IsQF) :
    ofFirstOrderQF ψ hψ = ofFirstOrderQFWith MvPolynomial.X ψ hψ := by rfl

/-- Over any compatibly ordered commutative `ℚ`-algebra `S`, `(ofFirstOrderQF ψ hψ).zeroSet S`
agrees with `{v | ψ.Realize v}`. -/
theorem zeroSet_ofFirstOrderQF_of_orderedStructure {d : ℕ} {S : Type*} [CommRing S]
    [LinearOrder S] [IsOrderedAddMonoid S] [Algebra ℚ S] [Ring.CompatibleRing S]
    [Language.order.Structure S] [(Language.ring.sum Language.order).OrderedStructure S]
    (ψ : (Language.ring.sum Language.order).Formula (Fin d)) (hψ : ψ.IsQF) :
    (ofFirstOrderQF ψ hψ).zeroSet S = {v : Fin d → S | ψ.Realize v} := by
  ext v
  simpa [ofFirstOrderQF] using eval_ofFirstOrderQFWith MvPolynomial.X ψ hψ v

/-- Over `ℝ`, `(ofFirstOrderQF ψ hψ).zeroSet ℝ` equals the realization set `{v | ψ.Realize v}`. -/
theorem zeroSet_ofFirstOrderQF {d : ℕ}
    (ψ : (Language.ring.sum Language.order).Formula (Fin d)) (hψ : ψ.IsQF) :
    (ofFirstOrderQF ψ hψ).zeroSet ℝ =
      {v : Fin d → ℝ |
        @Formula.Realize _ ℝ
          (@Language.sumStructure _ _ ℝ
            (Ring.compatibleRingOfRing ℝ).toStructure (Language.orderStructure ℝ))
          _ ψ v} := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  exact zeroSet_ofFirstOrderQF_of_orderedStructure ψ hψ

/-- **Tarski–Seidenberg Bridge over `ℚ` (abstract real closed field)**: over any compatibly ordered
real closed `ℚ`-algebra field `S`, every first-order formula `φ` in
`Language.ring.sum Language.order` has the same realization set as some `ψ : RealPolyFormula d ℚ`.
-/
theorem exists_realPolyFormula_rat_of_firstOrder_of_isRealClosed {d : ℕ} {S : Type*} [Field S]
    [LinearOrder S] [IsStrictOrderedRing S] [IsRealClosed S] [Algebra ℚ S] [Ring.CompatibleRing S]
    [Language.order.Structure S] [(Language.ring.sum Language.order).OrderedStructure S]
    (φ : (Language.ring.sum Language.order).Formula (Fin d)) :
    ∃ ψ : RealPolyFormula d ℚ, ψ.zeroSet S = {v : Fin d → S | φ.Realize v} := by
  obtain ⟨χ, hχ, hiff⟩ := Theory.hasQuantifierElimination_RCF.exists_isQF φ
  refine ⟨ofFirstOrderQF χ hχ, ?_⟩
  rw [zeroSet_ofFirstOrderQF_of_orderedStructure χ hχ]
  ext v
  exact (BoundedFormula.realize_iff.mp
    (Theory.ModelsBoundedFormula.realize_boundedFormula hiff S (v := v) (xs := default))).symm

/-- **Tarski–Seidenberg Bridge over `ℚ` on `ℝ`**: every first-order formula `φ` of ordered rings
in `Fin d` variables is realized on `Fin d → ℝ` by some `ψ : RealPolyFormula d ℚ`. -/
theorem exists_realPolyFormula_rat_of_firstOrder {d : ℕ}
    (φ : (Language.ring.sum Language.order).Formula (Fin d)) :
    ∃ ψ : RealPolyFormula d ℚ, ψ.zeroSet ℝ =
      {v : Fin d → ℝ |
        @Formula.Realize _ ℝ
          (@Language.sumStructure _ _ ℝ
            (Ring.compatibleRingOfRing ℝ).toStructure (Language.orderStructure ℝ))
          _ φ v} := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  exact exists_realPolyFormula_rat_of_firstOrder_of_isRealClosed φ

/-- **Real Quantifier-Free Presentation**: every `TauCeti.IsSemialgebraic` subset `s ⊆ Fin d → ℝ`
is the zero set `ψ.zeroSet ℝ` of some quantifier-free polynomial formula `ψ : RealPolyFormula d ℝ`.
-/
theorem exists_realPolyFormula_real_of_isSemialgebraic {d : ℕ} {s : Set (Fin d → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    ∃ ψ : RealPolyFormula d ℝ, ψ.zeroSet ℝ = s := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  obtain ⟨φ, hφ, hs_eq⟩ := TauCeti.isSemialgebraic_iff_exists_isQF.mp hs
  refine ⟨ofFirstOrderQFWith (Sum.elim MvPolynomial.C MvPolynomial.X) φ hφ, ?_⟩
  rw [hs_eq]
  ext v
  have h := eval_ofFirstOrderQFWith (Sum.elim MvPolynomial.C MvPolynomial.X) φ hφ v
  have hsub : (fun a : ℝ ⊕ Fin d ↦
      MvPolynomial.aeval v (Sum.elim MvPolynomial.C MvPolynomial.X a)) = Sum.elim id v := by
    ext (r | i) <;> simp
  rw [hsub] at h
  simpa using h

/-- A subset `s ⊆ Fin d → ℝ` is `TauCeti.IsSemialgebraic` if and only if it is the zero set
`ψ.zeroSet ℝ` of a quantifier-free real polynomial formula `ψ : RealPolyFormula d ℝ`. -/
theorem isSemialgebraic_iff_exists_realPolyFormula {d : ℕ} {s : Set (Fin d → ℝ)} :
    TauCeti.IsSemialgebraic s ↔ ∃ ψ : RealPolyFormula d ℝ, ψ.zeroSet ℝ = s :=
  ⟨exists_realPolyFormula_real_of_isSemialgebraic,
    fun ⟨ψ, hψ⟩ ↦ hψ ▸ ψ.isSemialgebraic_zeroSet⟩

end QuantifierEliminationBridge

end RealPolyFormula

/-! ### 2. Conjunctive Semi-Algebraic Presentations (`SemialgebraicPresentation`) -/

/-- A conjunctive semi-algebraic presentation $[F, N_\ge, P_>, H_{\ne}]$ in `n` variables over
`R`, encoding finite polynomial sets for equations (`eqs`), nonnegativity constraints (`nonneg`),
strict positivity constraints (`pos`), and inequations (`neq`). -/
@[ext]
structure SemialgebraicPresentation (n : ℕ) (R : Type*) [CommSemiring R] : Type _ where
  /-- Polynomial equations `f = 0` (`F`). -/
  eqs : Finset (MvPolynomial (Fin n) R)
  /-- Polynomial nonnegativity constraints `g ≥ 0` (`N_≥`). -/
  nonneg : Finset (MvPolynomial (Fin n) R)
  /-- Polynomial strict positivity constraints `p > 0` (`P_>`). -/
  pos : Finset (MvPolynomial (Fin n) R)
  /-- Polynomial inequations `h ≠ 0` (`H_≠`). -/
  neq : Finset (MvPolynomial (Fin n) R)

namespace SemialgebraicPresentation

section ZeroSetAndFormula

variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- Realization (zero set) of a conjunctive semi-algebraic presentation
`P : SemialgebraicPresentation n R` in `Fin n → S`. -/
def zeroSet (S : Type*) [CommRing S] [LinearOrder S] [Algebra R S]
    (P : SemialgebraicPresentation n R) : Set (Fin n → S) :=
  {x | (∀ f ∈ P.eqs, MvPolynomial.aeval x f = 0) ∧
       (∀ g ∈ P.nonneg, 0 ≤ MvPolynomial.aeval x g) ∧
       (∀ p ∈ P.pos, 0 < MvPolynomial.aeval x p) ∧
       (∀ h ∈ P.neq, MvPolynomial.aeval x h ≠ 0)}

/-- Definitional equation for `SemialgebraicPresentation.zeroSet`. -/
theorem zeroSet_def (S : Type*) [CommRing S] [LinearOrder S] [Algebra R S]
    (P : SemialgebraicPresentation n R) :
    P.zeroSet S =
      {x | (∀ f ∈ P.eqs, MvPolynomial.aeval x f = 0) ∧
           (∀ g ∈ P.nonneg, 0 ≤ MvPolynomial.aeval x g) ∧
           (∀ p ∈ P.pos, 0 < MvPolynomial.aeval x p) ∧
           (∀ h ∈ P.neq, MvPolynomial.aeval x h ≠ 0)} := by rfl

/-- Membership characterization for `SemialgebraicPresentation.zeroSet`. -/
@[grind =]
theorem mem_zeroSet_iff (S : Type*) [CommRing S] [LinearOrder S] [Algebra R S]
    (P : SemialgebraicPresentation n R) (x : Fin n → S) :
    x ∈ P.zeroSet S ↔
      (∀ f ∈ P.eqs, MvPolynomial.aeval x f = 0) ∧
      (∀ g ∈ P.nonneg, 0 ≤ MvPolynomial.aeval x g) ∧
      (∀ p ∈ P.pos, 0 < MvPolynomial.aeval x p) ∧
      (∀ h ∈ P.neq, MvPolynomial.aeval x h ≠ 0) := Iff.rfl

/-- Translation of a conjunctive semi-algebraic presentation `P : SemialgebraicPresentation n R`
into a quantifier-free polynomial formula `RealPolyFormula n R`. -/
noncomputable def toFormula (P : SemialgebraicPresentation n R) : RealPolyFormula n R :=
  RealPolyFormula.and
    (RealPolyFormula.and
      (RealPolyFormula.conj (P.eqs.toList.map RealPolyFormula.eqZero))
      (RealPolyFormula.conj (P.nonneg.toList.map RealPolyFormula.nonneg)))
    (RealPolyFormula.and
      (RealPolyFormula.conj (P.pos.toList.map RealPolyFormula.pos))
      (RealPolyFormula.conj (P.neq.toList.map RealPolyFormula.neZero)))

/-- Definitional equation for `SemialgebraicPresentation.toFormula`. -/
theorem toFormula_def (P : SemialgebraicPresentation n R) :
    P.toFormula =
      RealPolyFormula.and
        (RealPolyFormula.and
          (RealPolyFormula.conj (P.eqs.toList.map RealPolyFormula.eqZero))
          (RealPolyFormula.conj (P.nonneg.toList.map RealPolyFormula.nonneg)))
        (RealPolyFormula.and
          (RealPolyFormula.conj (P.pos.toList.map RealPolyFormula.pos))
          (RealPolyFormula.conj (P.neq.toList.map RealPolyFormula.neZero))) := by rfl

/-- Exact agreement between `P.toFormula.zeroSet S` and `P.zeroSet S` over every ordered
commutative `R`-algebra `S`. -/
@[simp, grind =]
theorem zeroSet_toFormula (S : Type*) [CommRing S] [LinearOrder S] [Algebra R S]
    (P : SemialgebraicPresentation n R) :
    P.toFormula.zeroSet S = P.zeroSet S := by
  ext x
  simp [toFormula, mem_zeroSet_iff, Finset.mem_toList, and_assoc]

/-- Over any ordered commutative `R`-algebra `S`, the zero set `P.zeroSet S` of a conjunctive
semi-algebraic presentation is `TauCeti.IsSemialgebraic`. -/
theorem isSemialgebraic_zeroSet_ring (S : Type*) [CommRing S] [LinearOrder S] [Algebra R S]
    (P : SemialgebraicPresentation n R) : TauCeti.IsSemialgebraic (P.zeroSet S) := by
  rw [← P.zeroSet_toFormula S]
  exact P.toFormula.isSemialgebraic_zeroSet_ring S

/-- Over `ℝ`, the zero set `P.zeroSet ℝ` of a conjunctive semi-algebraic presentation is
`TauCeti.IsSemialgebraic`. -/
theorem isSemialgebraic_zeroSet [Algebra R ℝ] (P : SemialgebraicPresentation n R) :
    TauCeti.IsSemialgebraic (P.zeroSet ℝ) :=
  P.isSemialgebraic_zeroSet_ring ℝ

/-- **Coordinate Projection Closure**: for any `P : SemialgebraicPresentation (m + r) R`, the
image of `P.zeroSet ℝ` under dropping the first `m` coordinates is `TauCeti.IsSemialgebraic`. -/
theorem isSemialgebraic_image_drop {m r : ℕ} [Algebra R ℝ]
    (P : SemialgebraicPresentation (m + r) R) :
    TauCeti.IsSemialgebraic
      ((fun x : Fin (m + r) → ℝ ↦ fun j : Fin r ↦ x (Fin.natAdd m j)) '' P.zeroSet ℝ) := by
  simpa [MvPolynomial.eval_X] using
    (P.isSemialgebraic_zeroSet).image_eval fun j : Fin r ↦ MvPolynomial.X (Fin.natAdd m j)

end ZeroSetAndFormula

end SemialgebraicPresentation

/-! ### 3. Concrete Non-Vacuity and Separating Witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- Positive witness on `Fin 2 → ℝ`: the closed right unit semicircle presentation
`[ {x₀^2 + x₁^2 - 1}, {x₀}, ∅, ∅ ]` over `ℚ` has nonempty semialgebraic real zero set containing
`(1, 0)`, excluding `(-1, 0)`, and admitting semialgebraic drop projection onto `Fin 1 → ℝ`. -/
theorem semialgebraicPresentation_unitSemicircle_nonempty :
    let P : SemialgebraicPresentation 2 ℚ :=
      { eqs := {X 0 ^ 2 + X 1 ^ 2 - 1}
        nonneg := {X 0}
        pos := ∅
        neq := ∅ }
    (![1, 0] : Fin 2 → ℝ) ∈ P.zeroSet ℝ ∧
    (![-1, 0] : Fin 2 → ℝ) ∉ P.zeroSet ℝ ∧
    (P.zeroSet ℝ).Nonempty ∧
    TauCeti.IsSemialgebraic (P.zeroSet ℝ) ∧
    TauCeti.IsSemialgebraic
      ((fun x : Fin 2 → ℝ ↦ fun j : Fin 1 ↦ x (Fin.natAdd 1 j)) '' P.zeroSet ℝ) := by
  intro P
  have h1 : (![1, 0] : Fin 2 → ℝ) ∈ P.zeroSet ℝ := by
    simp [P, SemialgebraicPresentation.mem_zeroSet_iff]
  have h2 : (![-1, 0] : Fin 2 → ℝ) ∉ P.zeroSet ℝ := by
    simp [P, SemialgebraicPresentation.mem_zeroSet_iff]
  exact ⟨h1, h2, ⟨![1, 0], h1⟩, P.isSemialgebraic_zeroSet,
    P.isSemialgebraic_image_drop (m := 1) (r := 1)⟩

/-- Negative witness on `Fin 2 → ℝ`: the presentation `[ {x₀^2 + x₁^2 + 1}, ∅, ∅, ∅ ]` over `ℚ`
has empty real zero set (`P.zeroSet ℝ = ∅`). -/
theorem semialgebraicPresentation_sumSqAddOne_empty :
    let P : SemialgebraicPresentation 2 ℚ :=
      { eqs := {X 0 ^ 2 + X 1 ^ 2 + 1}
        nonneg := ∅
        pos := ∅
        neq := ∅ }
    P.zeroSet ℝ = ∅ := by
  intro P
  ext x
  simp only [SemialgebraicPresentation.mem_zeroSet_iff, P, Finset.mem_singleton,
    Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, forall_eq, map_add,
    map_pow, aeval_X, map_one, Set.mem_empty_iff_false, iff_false]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Separating witness for `RealPolyFormula` on `Fin 2 → ℝ`: the open right unit semicircle
formula `x₀^2 + x₁^2 - 1 = 0 ∧ x₀ > 0` contains `(1, 0)` yet excludes `(0, 1)`, and defines a
semialgebraic subset of `Fin 2 → ℝ` supported on all coordinates. -/
private theorem realPolyFormula_openSemicircle_witness :
    let φ : RealPolyFormula 2 ℚ := .and (.eqZero (X 0 ^ 2 + X 1 ^ 2 - 1)) (.pos (X 0))
    (![1, 0] : Fin 2 → ℝ) ∈ φ.zeroSet ℝ ∧
    (![0, 1] : Fin 2 → ℝ) ∉ φ.zeroSet ℝ ∧
    φ.varsSupportedOn Finset.univ ∧
    TauCeti.IsSemialgebraic (φ.zeroSet ℝ) := by
  intro φ
  refine ⟨by simp [φ], by simp [φ], ?_, φ.isSemialgebraic_zeroSet⟩
  simp [φ, Finset.subset_univ]

/-- Quantifier-elimination bridge witness: the first-order order formula `x₀ ≤ x₁` on `Fin 2`
translates via `RealPolyFormula.ofFirstOrderQF` to `not (pos (X 0 - X 1))` over `ℚ`, whose real
zero set is `{v : Fin 2 → ℝ | v 0 ≤ v 1}`. -/
private theorem realPolyFormula_firstOrder_le_witness :
    let ψ : (Language.ring.sum Language.order).Formula (Fin 2) :=
      (Term.var (Sum.inl 0)).le (Term.var (Sum.inl 1))
    let hψ : ψ.IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF
    (RealPolyFormula.ofFirstOrderQF ψ hψ).zeroSet ℝ = {v : Fin 2 → ℝ | v 0 ≤ v 1} ∧
    TauCeti.IsSemialgebraic {v : Fin 2 → ℝ | v 0 ≤ v 1} := by
  intro ψ hψ
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  have hzero : (RealPolyFormula.ofFirstOrderQF ψ hψ).zeroSet ℝ = {v : Fin 2 → ℝ | ψ.Realize v} := by
    rw [RealPolyFormula.zeroSet_ofFirstOrderQF]
  have hreal : {v : Fin 2 → ℝ | ψ.Realize v} = {v : Fin 2 → ℝ | v 0 ≤ v 1} := by
    ext v; simp [ψ, Formula.Realize]
  rw [hreal] at hzero
  exact ⟨hzero, hzero ▸ (RealPolyFormula.ofFirstOrderQF ψ hψ).isSemialgebraic_zeroSet⟩

end Witnesses

end PaperLib.MvPolynomial
