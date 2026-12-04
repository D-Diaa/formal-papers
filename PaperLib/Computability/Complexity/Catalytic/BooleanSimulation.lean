/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import PaperLib.Computability.Circuit.Formula
public import PaperLib.Computability.Complexity.Catalytic.Defs
public import PaperLib.Computability.Complexity.Catalytic.Multiplication

import Mathlib.Tactic.Ring

/-!
# Transparent Boolean-Gate and Formula Simulation over Commutative Rings

This module develops transparent (catalytic) Boolean-gate, De Morgan formula, and straight-line
Boolean circuit compilation over an arbitrary commutative unital ring `R`, together with faithful
Boolean recovery over `ℤ` and `ZMod m` (`2 ≤ m`) and ring-homomorphism naturality.

Embedding `Bool` into `R` via `boolToRing R` (`false ↦ 0`, `true ↦ 1`) turns Boolean connectives
into exact low-degree ring polynomials on `{0, 1}`-valued inputs `boolVecToRing R x`:
`¬x = 1 - x`, `x ∧ y = x * y`, `x ∨ y = 1 - (1 - x) * (1 - y) = x + y - x * y`, and
`x ⊕ y = x + y - 2 * x * y`. Using transparent linear operations and the four-call
transparent multiplication identity (`Program.mulCompile`), every De Morgan formula
`φ : BooleanCircuit.Formula ι` and straight-line circuit `C : BooleanCircuit.Circuit ι`
compiles into a three-register transparent program of length at most `4 ^ (depth + 1) - 3` that
restores all auxiliary catalytic registers to their arbitrary initial contents `τ`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Computability.Catalytic.boolToRing`,
  `PaperLib.Computability.Catalytic.boolVecToRing`: indicator embedding of `Bool` and Boolean
  input vectors into any commutative unital ring `R`.
* `PaperLib.Computability.Catalytic.Program.ComputesBool`: transparent Boolean computation
  predicate on `{0, 1}`-embedded inputs `boolVecToRing R x`.
* `PaperLib.Computability.Catalytic.Program.boolNotCompile`,
  `PaperLib.Computability.Catalytic.Program.boolAndCompile`,
  `PaperLib.Computability.Catalytic.Program.boolOrCompile`,
  `PaperLib.Computability.Catalytic.Program.boolXorCompile`: transparent compilers for NOT, AND,
  OR (via De Morgan), and XOR.
* `PaperLib.Computability.Catalytic.Program.boolFormulaCompile`,
  `PaperLib.Computability.Catalytic.Program.boolCircuitCompile`: cyclic three-register transparent
  compilers for De Morgan formulas and straight-line circuits.

## Main results

* `PaperLib.Computability.Catalytic.boolToRing_injective`: injectivity of `boolToRing R` over any
  nontrivial commutative ring `R`.
* `PaperLib.Computability.Catalytic.Program.ComputesBool.boolNotCompile`,
  `PaperLib.Computability.Catalytic.Program.ComputesBool.boolAndCompile`,
  `PaperLib.Computability.Catalytic.Program.ComputesBool.boolOrCompile`,
  `PaperLib.Computability.Catalytic.Program.ComputesBool.boolXorCompile`: soundness of the four
  Boolean-gate compilers on `{0, 1}`-embedded inputs.
* `PaperLib.Computability.Catalytic.Program.boolFormulaCompile_computesBool`,
  `PaperLib.Computability.Catalytic.Program.length_boolFormulaCompile_le`: soundness and
  `4 ^ (φ.depth + 1) - 3` length bound for De Morgan formula simulation.
* `PaperLib.Computability.Catalytic.Program.boolCircuitCompile_computesBool`,
  `PaperLib.Computability.Catalytic.Program.length_boolCircuitCompile_le`: soundness and
  `4 ^ (C.depth + 1) - 3` length bound for straight-line circuit simulation.
* `PaperLib.Computability.Catalytic.Program.boolFormulaCompile_int_eq_one_iff`,
  `PaperLib.Computability.Catalytic.Program.boolFormulaCompile_zmod_eq_one_iff`: faithful Boolean
  recovery over `ℤ` and `ZMod m` (`2 ≤ m`) from arbitrary catalytic states `τ`.
* `PaperLib.Computability.Catalytic.Program.exec_mapRing_boolFormulaCompile`,
  `PaperLib.Computability.Catalytic.Program.exec_zmod_boolFormulaCompile_eq_intCast`:
  ring-homomorphism execution naturality of formula simulation.

## References

* M. Ben-Or and R. Cleve, *Computing Algebraic Formulas Using a Constant Number of Registers*,
  SIAM Journal on Computing **21** (1992), no. 1, 54–58, `doi:10.1137/0221006`.
* H. Buhrman, R. Cleve, M. Koucký, B. Loff, and F. Speelman, *Computing with a Full Memory:
  Catalytic Space*, in *Proceedings of the 46th Annual ACM Symposium on Theory of Computing*
  (STOC 2014), ACM, 2014, pp. 857–866, `doi:10.1145/2591796.2591874`.
-/

public section

namespace PaperLib.Computability.Catalytic

/-! ### Boolean-to-Ring Embedding -/

section BoolEmbedding

/-- Indicator embedding of `Bool` into a commutative unital ring `R`, sending `false ↦ 0` and
`true ↦ 1`. -/
@[expose]
def boolToRing (R : Type*) [CommRing R] : Bool → R
  | false => 0
  | true => 1

/-- Definitional unfolding of `boolToRing`. -/
lemma boolToRing_def (R : Type*) [CommRing R] (b : Bool) :
    boolToRing R b = match b with | false => 0 | true => 1 := by
  cases b <;> rfl

@[simp, grind =]
lemma boolToRing_false (R : Type*) [CommRing R] : boolToRing R false = 0 := rfl

@[simp, grind =]
lemma boolToRing_true (R : Type*) [CommRing R] : boolToRing R true = 1 := rfl

@[simp, grind =]
lemma boolToRing_not (R : Type*) [CommRing R] (b : Bool) :
    boolToRing R (!b) = 1 - boolToRing R b := by
  cases b <;> simp

@[simp, grind =]
lemma boolToRing_and (R : Type*) [CommRing R] (a b : Bool) :
    boolToRing R (a && b) = boolToRing R a * boolToRing R b := by
  cases a <;> cases b <;> simp

@[simp, grind =]
lemma boolToRing_or (R : Type*) [CommRing R] (a b : Bool) :
    boolToRing R (a || b) = boolToRing R a + boolToRing R b - boolToRing R a * boolToRing R b := by
  cases a <;> cases b <;> simp

@[grind =]
lemma boolToRing_or_eq_one_sub (R : Type*) [CommRing R] (a b : Bool) :
    boolToRing R (a || b) = 1 - (1 - boolToRing R a) * (1 - boolToRing R b) := by
  cases a <;> cases b <;> simp

@[simp]
lemma boolToRing_xor (R : Type*) [CommRing R] (a b : Bool) :
    boolToRing R (xor a b) =
      boolToRing R a + boolToRing R b - 2 * (boolToRing R a * boolToRing R b) := by
  (cases a <;> cases b <;> simp); ring

@[simp, grind =]
lemma map_boolToRing {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (b : Bool) :
    φ (boolToRing R b) = boolToRing S b := by
  cases b <;> simp

/-- In any nontrivial commutative ring `R` (`0 ≠ 1`), `boolToRing R` is injective. -/
theorem boolToRing_injective (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Injective (boolToRing R) := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · exact absurd hab zero_ne_one
  · exact absurd hab one_ne_zero
  · rfl

/-- Pointwise embedding of a Boolean input vector `x : ι → Bool` into `ι → R`. -/
@[expose]
def boolVecToRing (R : Type*) [CommRing R] {ι : Type*} (x : ι → Bool) : ι → R :=
  fun k ↦ boolToRing R (x k)

@[simp, grind =]
lemma boolVecToRing_apply (R : Type*) [CommRing R] {ι : Type*} (x : ι → Bool) (k : ι) :
    boolVecToRing R x k = boolToRing R (x k) := rfl

@[simp, grind =]
lemma map_boolVecToRing {R S ι : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : ι → Bool) :
    φ ∘ boolVecToRing R x = boolVecToRing S x := by
  ext k
  simp [boolVecToRing]

end BoolEmbedding

namespace Program

/-! ### Transparent Boolean Computation Predicate -/

section ComputesBool

variable {R ι ρ : Type*} [CommRing R] [DecidableEq ρ]

/-- `P.ComputesBool o f` holds when for every Boolean input `x : ι → Bool` and every arbitrary
initial register state `τ : ρ → R`, executing `P` on `boolVecToRing R x` adds `boolToRing R (f x)`
to register `o` while restoring every other register `r ≠ o` to `τ r`. -/
def ComputesBool (P : Program R ι ρ) (o : ρ) (f : (ι → Bool) → Bool) : Prop :=
  ∀ (x : ι → Bool) (τ : ρ → R),
    P.exec (boolVecToRing R x) τ = Function.update τ o (τ o + boolToRing R (f x))

/-- Definitional unfolding of `Program.ComputesBool`. -/
lemma computesBool_def (P : Program R ι ρ) (o : ρ) (f : (ι → Bool) → Bool) :
    P.ComputesBool o f =
      ∀ (x : ι → Bool) (τ : ρ → R),
        P.exec (boolVecToRing R x) τ = Function.update τ o (τ o + boolToRing R (f x)) := by
  rfl

/-- Unfolded execution law for a program satisfying `P.ComputesBool o f`. -/
theorem ComputesBool.exec_eq {P : Program R ι ρ} {o : ρ} {f : (ι → Bool) → Bool}
    (hP : P.ComputesBool o f) (x : ι → Bool) (τ : ρ → R) :
    P.exec (boolVecToRing R x) τ = Function.update τ o (τ o + boolToRing R (f x)) :=
  hP x τ

/-- Constructor for `Program.ComputesBool` from the pointwise execution law on `boolVecToRing`. -/
theorem ComputesBool.of_exec_eq {P : Program R ι ρ} {o : ρ} {f : (ι → Bool) → Bool}
    (h : ∀ (x : ι → Bool) (τ : ρ → R),
      P.exec (boolVecToRing R x) τ = Function.update τ o (τ o + boolToRing R (f x))) :
    P.ComputesBool o f :=
  h

/-- Auxiliary catalytic register restoration for `Program.ComputesBool`. -/
theorem ComputesBool.restore_aux {P : Program R ι ρ} {o : ρ} {f : (ι → Bool) → Bool}
    (hP : P.ComputesBool o f) (x : ι → Bool) (τ : ρ → R) {r : ρ} (hr : r ≠ o) :
    P.exec (boolVecToRing R x) τ r = τ r := by
  rw [hP x τ, Function.update_of_ne hr]

/-- Output register update equation for `Program.ComputesBool`. -/
theorem ComputesBool.output_eq {P : Program R ι ρ} {o : ρ} {f : (ι → Bool) → Bool}
    (hP : P.ComputesBool o f) (x : ι → Bool) (τ : ρ → R) :
    P.exec (boolVecToRing R x) τ o = τ o + boolToRing R (f x) := by
  rw [hP x τ, Function.update_self]

/-- Starting from the zero catalytic state, `P.exec (boolVecToRing R x) 0 o` equals
`boolToRing R (f x)`. -/
theorem ComputesBool.eval_zero {P : Program R ι ρ} {o : ρ} {f : (ι → Bool) → Bool}
    (hP : P.ComputesBool o f) (x : ι → Bool) :
    P.exec (boolVecToRing R x) 0 o = boolToRing R (f x) := by
  rw [hP.output_eq, Pi.zero_apply, zero_add]

/-- Function extensionality congruence for `Program.ComputesBool`. -/
theorem ComputesBool.congr {P : Program R ι ρ} {o : ρ} {f g : (ι → Bool) → Bool}
    (hP : P.ComputesBool o f) (hfg : ∀ x, f x = g x) : P.ComputesBool o g := by
  intro x τ
  rw [← hfg x, hP x τ]

/-- Lifts full ring-level transparent computation `Program.Computes` to `Program.ComputesBool`
whenever `g` agrees with `boolToRing R ∘ f` on `{0, 1}`-embedded inputs. -/
theorem ComputesBool.of_computes {P : Program R ι ρ} {o : ρ} {g : (ι → R) → R}
    {f : (ι → Bool) → Bool} (hP : P.Computes o g)
    (hfg : ∀ x : ι → Bool, g (boolVecToRing R x) = boolToRing R (f x)) :
    P.ComputesBool o f := by
  intro x τ
  rw [hP.exec_eq, hfg]

/-- The empty program transparently computes the constant `false` Boolean function. -/
theorem ComputesBool.constFalse (o : ρ) :
    (Program.nil : Program R ι ρ).ComputesBool o (fun _ ↦ false) :=
  ComputesBool.of_computes (Computes.zero o) (fun _ ↦ (boolToRing_false R).symm)

/-- `constProg o 1` transparently computes the constant `true` Boolean function. -/
theorem ComputesBool.constTrue (o : ρ) :
    (constProg (R := R) (ι := ι) o 1).ComputesBool o (fun _ ↦ true) :=
  ComputesBool.of_computes (Computes.const o 1) (fun _ ↦ (boolToRing_true R).symm)

/-- `constProg o (boolToRing R b)` transparently computes the constant Boolean function `b`. -/
theorem ComputesBool.const (o : ρ) (b : Bool) :
    (constProg (R := R) (ι := ι) o (boolToRing R b)).ComputesBool o (fun _ ↦ b) :=
  ComputesBool.of_computes (Computes.const o (boolToRing R b)) (fun _ ↦ rfl)

/-- `inputProg o 1 k` transparently computes the coordinate projection `fun x ↦ x k`. -/
theorem ComputesBool.input (o : ρ) (k : ι) :
    (inputProg (R := R) (ρ := ρ) o 1 k).ComputesBool o (fun x ↦ x k) :=
  ComputesBool.of_computes (Computes.input o 1 k)
    (fun x ↦ by simp only [boolVecToRing_apply, one_mul])

/-- In any nontrivial commutative ring `R`, `P.exec (boolVecToRing R x) τ o - τ o = 1` holds if
and only if `f x = true`. -/
theorem ComputesBool.eval_sub_eq_one_iff [Nontrivial R]
    {P : Program R ι ρ} {o : ρ} {f : (ι → Bool) → Bool}
    (hP : P.ComputesBool o f) (x : ι → Bool) (τ : ρ → R) :
    P.exec (boolVecToRing R x) τ o - τ o = 1 ↔ f x = true := by
  rw [hP.output_eq, add_sub_cancel_left]
  constructor
  · intro h
    exact boolToRing_injective R (h.trans (boolToRing_true R).symm)
  · intro h
    rw [h, boolToRing_true]

/-- In any nontrivial commutative ring `R`, `P.exec (boolVecToRing R x) τ o - τ o = 0` holds if
and only if `f x = false`. -/
theorem ComputesBool.eval_sub_eq_zero_iff [Nontrivial R]
    {P : Program R ι ρ} {o : ρ} {f : (ι → Bool) → Bool}
    (hP : P.ComputesBool o f) (x : ι → Bool) (τ : ρ → R) :
    P.exec (boolVecToRing R x) τ o - τ o = 0 ↔ f x = false := by
  rw [hP.output_eq, add_sub_cancel_left]
  constructor
  · intro h
    exact boolToRing_injective R (h.trans (boolToRing_false R).symm)
  · intro h
    rw [h, boolToRing_false]

end ComputesBool

/-! ### Pointwise Execution Helpers -/

section PointwiseHelpers

private lemma exec_inv_of_exec_eq {R ι ρ : Type*} [CommRing R] [DecidableEq ρ]
    {P : Program R ι ρ} {o : ρ} {x₀ : ι → R} {u : R}
    (hP : ∀ τ : ρ → R, P.exec x₀ τ = Function.update τ o (τ o + u)) (τ : ρ → R) :
    P.inv.exec x₀ τ = Function.update τ o (τ o - u) := by
  let τ' : ρ → R := Function.update τ o (τ o - u)
  have hfwd : P.exec x₀ τ' = τ := by
    rw [hP τ', Function.update_idem]
    simp only [τ', Function.update_self, sub_add_cancel, Function.update_eq_self]
  calc
    P.inv.exec x₀ τ = P.inv.exec x₀ (P.exec x₀ τ') := by rw [hfwd]
    _ = τ' := Program.exec_inv_left P x₀ τ'

private lemma exec_mulCompile_of_exec_eq {R ι ρ : Type*} [CommRing R] [DecidableEq ρ]
    {o a b : ρ} (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    {Pg Ph : Program R ι ρ} {x₀ : ι → R} {u v : R}
    (hPg : ∀ τ : ρ → R, Pg.exec x₀ τ = Function.update τ a (τ a + u))
    (hPh : ∀ τ : ρ → R, Ph.exec x₀ τ = Function.update τ b (τ b + v)) (τ : ρ → R) :
    (mulCompile o a b hoa hob Pg Ph).exec x₀ τ = Function.update τ o (τ o + u * v) := by
  have hPgInv : ∀ τ', Pg.inv.exec x₀ τ' = Function.update τ' a (τ' a - u) :=
    exec_inv_of_exec_eq hPg
  have hPhInv : ∀ τ', Ph.inv.exec x₀ τ' = Function.update τ' b (τ' b - v) :=
    exec_inv_of_exec_eq hPh
  have hao : a ≠ o := hoa.symm
  have hbo : b ≠ o := hob.symm
  have hba : b ≠ a := hab.symm
  simp only [mulCompile_def, concatList_cons, concatList_nil, append_nil, exec_append,
    exec_single, Instr.exec_addMul, Sign.val_neg, Sign.val_pos]
  rw [hPg τ]
  simp only [Function.update_of_ne hoa, Function.update_self, Function.update_of_ne hba]
  rw [hPh]
  simp only [Function.update_of_ne hbo, Function.update_of_ne hba, Function.update_of_ne hab,
    Function.update_of_ne hob, Function.update_self]
  rw [hPgInv]
  simp only [Function.update_of_ne hoa, Function.update_of_ne hao,
    Function.update_of_ne hbo, Function.update_of_ne hab, Function.update_of_ne hba,
    Function.update_self]
  rw [hPhInv]
  funext r
  by_cases hro : r = o
  · subst hro
    simp only [Function.update_self, Function.update_of_ne hob, Function.update_of_ne hao,
      Function.update_of_ne hbo, Function.update_of_ne hab, Function.update_of_ne hba]; ring
  · by_cases hra : r = a
    · subst hra
      simp only [Function.update_self, Function.update_of_ne hob, Function.update_of_ne hao,
        Function.update_of_ne hbo, Function.update_of_ne hab, Function.update_of_ne hba]; ring
    · by_cases hrb : r = b
      · subst hrb
        simp only [Function.update_self, Function.update_of_ne hob, Function.update_of_ne hao,
          Function.update_of_ne hbo, Function.update_of_ne hab, Function.update_of_ne hba]; ring
      · simp only [Function.update_of_ne hro, Function.update_of_ne hra, Function.update_of_ne hrb]

end PointwiseHelpers

/-! ### Transparent Boolean-Gate Compilers -/

section GateCompilers

variable {R ι ρ : Type*} [CommRing R]

/-- Transparent Boolean negation compiler: given a program `P` computing `f` into `o`, compiles
`¬ f` (`1 - f`) into `o` as `(constProg o 1).append P.inv`. -/
def boolNotCompile (o : ρ) (P : Program R ι ρ) : Program R ι ρ :=
  (constProg o 1).append P.inv

/-- Definitional unfolding of `Program.boolNotCompile`. -/
lemma boolNotCompile_def (o : ρ) (P : Program R ι ρ) :
    boolNotCompile o P = (constProg o 1).append P.inv := by
  rfl

/-- Exact instruction count of `boolNotCompile`: `P.length + 1`. -/
@[simp, grind =]
theorem length_boolNotCompile (o : ρ) (P : Program R ι ρ) :
    (boolNotCompile o P).length = P.length + 1 := by
  simp only [boolNotCompile_def, length_append, length_constProg, length_inv]
  omega

/-- Transparent Boolean conjunction compiler: compiles `f₁ ∧ f₂` (`f₁ * f₂`) into `o` via
four-call transparent multiplication `mulCompile`. -/
def boolAndCompile (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (P1 P2 : Program R ι ρ) :
    Program R ι ρ :=
  mulCompile o a b hoa hob P1 P2

/-- Definitional unfolding of `Program.boolAndCompile`. -/
lemma boolAndCompile_def (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (P1 P2 : Program R ι ρ) :
    boolAndCompile o a b hoa hob P1 P2 = mulCompile o a b hoa hob P1 P2 := by
  rfl

/-- Exact instruction count of `boolAndCompile`: `2 * P1.length + 2 * P2.length + 4`. -/
@[simp, grind =]
theorem length_boolAndCompile (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (P1 P2 : Program R ι ρ) :
    (boolAndCompile o a b hoa hob P1 P2).length = 2 * P1.length + 2 * P2.length + 4 :=
  length_mulCompile o a b hoa hob P1 P2

/-- Transparent Boolean disjunction compiler via De Morgan's law `1 - (1 - f₁)(1 - f₂)`: given
programs `P1` into `a` and `P2` into `b`, compiles `f₁ ∨ f₂` into `o` using
`2 * P1.length + 2 * P2.length + 9` instructions. -/
def boolOrCompile (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (P1 P2 : Program R ι ρ) :
    Program R ι ρ :=
  (constProg o 1).append
    (mulCompile o a b hoa hob (boolNotCompile a P1) (boolNotCompile b P2)).inv

/-- Definitional unfolding of `Program.boolOrCompile`. -/
lemma boolOrCompile_def (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (P1 P2 : Program R ι ρ) :
    boolOrCompile o a b hoa hob P1 P2 =
      (constProg o 1).append
        (mulCompile o a b hoa hob (boolNotCompile a P1) (boolNotCompile b P2)).inv := by
  rfl

/-- Exact instruction count of `boolOrCompile`: `2 * P1.length + 2 * P2.length + 9`. -/
@[simp, grind =]
theorem length_boolOrCompile (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (P1 P2 : Program R ι ρ) :
    (boolOrCompile o a b hoa hob P1 P2).length = 2 * P1.length + 2 * P2.length + 9 := by
  simp only [boolOrCompile_def, length_append, length_constProg, length_inv, length_mulCompile,
    length_boolNotCompile]
  omega

/-- Transparent Boolean parity (XOR) compiler computing `f₁ + f₂ - 2 * (f₁ * f₂)` into `o` from
target-`o` programs `P1_o`, `P2_o` and auxiliary-target programs `P1_a`, `P2_b`. -/
def boolXorCompile (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b)
    (P1_o P2_o P1_a P2_b : Program R ι ρ) : Program R ι ρ :=
  concatList
    [P1_o, P2_o, (mulCompile o a b hoa hob P1_a P2_b).inv,
      (mulCompile o a b hoa hob P1_a P2_b).inv]

/-- Definitional unfolding of `Program.boolXorCompile`. -/
lemma boolXorCompile_def (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b)
    (P1_o P2_o P1_a P2_b : Program R ι ρ) :
    boolXorCompile o a b hoa hob P1_o P2_o P1_a P2_b =
      concatList
        [P1_o, P2_o, (mulCompile o a b hoa hob P1_a P2_b).inv,
          (mulCompile o a b hoa hob P1_a P2_b).inv] := by
  rfl

/-- Exact instruction count of `boolXorCompile`. -/
@[simp, grind =]
theorem length_boolXorCompile (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b)
    (P1_o P2_o P1_a P2_b : Program R ι ρ) :
    (boolXorCompile o a b hoa hob P1_o P2_o P1_a P2_b).length =
      P1_o.length + P2_o.length + 4 * P1_a.length + 4 * P2_b.length + 8 := by
  simp only [boolXorCompile_def, length_concatList, List.map_cons, List.map_nil, length_inv,
    length_mulCompile, List.sum_cons, List.sum_nil]
  omega

section Soundness

variable [DecidableEq ρ]

/-- Ring-level soundness of `boolNotCompile`: computes `1 - g x` into `o`. -/
theorem Computes.boolNotCompile {o : ρ} {P : Program R ι ρ} {g : (ι → R) → R}
    (hP : P.Computes o g) :
    (Program.boolNotCompile o P).Computes o (fun x ↦ 1 - g x) :=
  ((Computes.const o 1).add hP.inv).congr (fun x ↦ (sub_eq_add_neg 1 (g x)).symm)

/-- Ring-level soundness of `boolAndCompile`: computes `g₁ x * g₂ x` into `o`. -/
theorem Computes.boolAndCompile {o a b : ρ} (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    {P1 P2 : Program R ι ρ} {g1 g2 : (ι → R) → R}
    (hP1 : P1.Computes a g1) (hP2 : P2.Computes b g2) :
    (Program.boolAndCompile o a b hoa hob P1 P2).Computes o (fun x ↦ g1 x * g2 x) :=
  hP1.mulCompile hoa hob hab hP2

/-- Ring-level soundness of `boolOrCompile`: computes `g₁ x + g₂ x - g₁ x * g₂ x` into `o`. -/
theorem Computes.boolOrCompile {o a b : ρ} (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    {P1 P2 : Program R ι ρ} {g1 g2 : (ι → R) → R}
    (hP1 : P1.Computes a g1) (hP2 : P2.Computes b g2) :
    (Program.boolOrCompile o a b hoa hob P1 P2).Computes o
      (fun x ↦ g1 x + g2 x - g1 x * g2 x) := by
  have h1 : (Program.boolNotCompile a P1).Computes a (fun x ↦ 1 - g1 x) :=
    hP1.boolNotCompile
  have h2 : (Program.boolNotCompile b P2).Computes b (fun x ↦ 1 - g2 x) :=
    hP2.boolNotCompile
  have hmul := (h1.mulCompile hoa hob hab h2).inv
  exact ((Computes.const o 1).add hmul).congr (fun x ↦ by ring)

/-- Ring-level soundness of `boolXorCompile`: computes `g₁ x + g₂ x - 2 * (g₁ x * g₂ x)` into
`o`. -/
theorem Computes.boolXorCompile {o a b : ρ} (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    {P1_o P2_o P1_a P2_b : Program R ι ρ} {g1 g2 : (ι → R) → R}
    (hP1o : P1_o.Computes o g1) (hP2o : P2_o.Computes o g2)
    (hP1a : P1_a.Computes a g1) (hP2b : P2_b.Computes b g2) :
    (Program.boolXorCompile o a b hoa hob P1_o P2_o P1_a P2_b).Computes o
      (fun x ↦ g1 x + g2 x - 2 * (g1 x * g2 x)) := by
  have hmulInv := (hP1a.mulCompile hoa hob hab hP2b).inv
  have hsum := hP1o.add (hP2o.add (hmulInv.add hmulInv))
  refine Computes.of_exec_eq fun x τ ↦ ?_
  have h := hsum.exec_eq x τ
  simp only [Program.boolXorCompile_def, concatList_cons, concatList_nil, append_nil]
  rw [h]
  congr 1
  ring

/-- `ComputesBool` soundness of `boolNotCompile`: computes `fun x ↦ !(f x)` into `o`. -/
theorem ComputesBool.boolNotCompile {o : ρ} {P : Program R ι ρ} {f : (ι → Bool) → Bool}
    (hP : P.ComputesBool o f) :
    (Program.boolNotCompile o P).ComputesBool o (fun x ↦ !(f x)) := by
  refine ComputesBool.of_exec_eq fun x τ ↦ ?_
  have hinv := exec_inv_of_exec_eq (hP x)
  rw [Program.boolNotCompile_def, exec_append, (Computes.const o (1 : R)).exec_eq, hinv,
    Function.update_idem, Function.update_self, boolToRing_not]
  congr 1
  ring

/-- `ComputesBool` soundness of `boolAndCompile`: computes `fun x ↦ f₁ x && f₂ x` into `o`. -/
theorem ComputesBool.boolAndCompile {o a b : ρ} (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    {P1 P2 : Program R ι ρ} {f1 f2 : (ι → Bool) → Bool}
    (hP1 : P1.ComputesBool a f1) (hP2 : P2.ComputesBool b f2) :
    (Program.boolAndCompile o a b hoa hob P1 P2).ComputesBool o (fun x ↦ f1 x && f2 x) := by
  refine ComputesBool.of_exec_eq fun x τ ↦ ?_
  rw [boolAndCompile_def, exec_mulCompile_of_exec_eq hoa hob hab (hP1 x) (hP2 x) τ,
    boolToRing_and]

/-- `ComputesBool` soundness of `boolOrCompile`: computes `fun x ↦ f₁ x || f₂ x` into `o`. -/
theorem ComputesBool.boolOrCompile {o a b : ρ} (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    {P1 P2 : Program R ι ρ} {f1 f2 : (ι → Bool) → Bool}
    (hP1 : P1.ComputesBool a f1) (hP2 : P2.ComputesBool b f2) :
    (Program.boolOrCompile o a b hoa hob P1 P2).ComputesBool o (fun x ↦ f1 x || f2 x) := by
  have h1 : (Program.boolNotCompile a P1).ComputesBool a (fun x ↦ !(f1 x)) :=
    hP1.boolNotCompile
  have h2 : (Program.boolNotCompile b P2).ComputesBool b (fun x ↦ !(f2 x)) :=
    hP2.boolNotCompile
  have hand :
      (mulCompile o a b hoa hob (Program.boolNotCompile a P1)
        (Program.boolNotCompile b P2)).ComputesBool o (fun x ↦ !(f1 x) && !(f2 x)) := by
    refine ComputesBool.of_exec_eq fun x τ ↦ ?_
    rw [exec_mulCompile_of_exec_eq hoa hob hab (h1 x) (h2 x) τ, boolToRing_and]
  refine (hand.boolNotCompile).congr fun x ↦ ?_
  cases f1 x <;> cases f2 x <;> rfl

/-- `ComputesBool` soundness of `boolXorCompile`: computes `fun x ↦ xor (f₁ x) (f₂ x)` into
`o`. -/
theorem ComputesBool.boolXorCompile {o a b : ρ} (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    {P1_o P2_o P1_a P2_b : Program R ι ρ} {f1 f2 : (ι → Bool) → Bool}
    (hP1o : P1_o.ComputesBool o f1) (hP2o : P2_o.ComputesBool o f2)
    (hP1a : P1_a.ComputesBool a f1) (hP2b : P2_b.ComputesBool b f2) :
    (Program.boolXorCompile o a b hoa hob P1_o P2_o P1_a P2_b).ComputesBool o
      (fun x ↦ xor (f1 x) (f2 x)) := by
  refine ComputesBool.of_exec_eq fun x τ ↦ ?_
  have hmulInv :
      ∀ τ', (mulCompile o a b hoa hob P1_a P2_b).inv.exec (boolVecToRing R x) τ' =
        Function.update τ' o (τ' o - boolToRing R (f1 x) * boolToRing R (f2 x)) :=
    exec_inv_of_exec_eq (exec_mulCompile_of_exec_eq hoa hob hab (hP1a x) (hP2b x))
  simp only [Program.boolXorCompile_def, concatList_cons, concatList_nil, append_nil, exec_append]
  rw [hP1o x τ, hP2o x, hmulInv, hmulInv, Function.update_idem, Function.update_idem,
    Function.update_idem, Function.update_self, Function.update_self, Function.update_self,
    boolToRing_xor]
  congr 1
  ring

end Soundness

end GateCompilers

/-! ### Transparent De Morgan Formula and Circuit Compilation -/

section FormulaAndCircuit

variable {R ι ρ : Type*} [CommRing R]

/-- Cyclic three-register transparent compiler for De Morgan Boolean formulas
`BooleanCircuit.Formula ι`, targeting `o` with auxiliary catalytic registers `a` and `b`. -/
def boolFormulaCompile (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) :
    BooleanCircuit.Formula ι → Program R ι ρ
  | .bot => .nil
  | .top => constProg o 1
  | .var k => inputProg o 1 k
  | .compl φ => boolNotCompile o (boolFormulaCompile o a b hoa hob hab φ)
  | .inf φ₁ φ₂ =>
      boolAndCompile o a b hoa hob
        (boolFormulaCompile a b o hab hoa.symm hob.symm φ₁)
        (boolFormulaCompile b o a hob.symm hab.symm hoa φ₂)
  | .sup φ₁ φ₂ =>
      boolOrCompile o a b hoa hob
        (boolFormulaCompile a b o hab hoa.symm hob.symm φ₁)
        (boolFormulaCompile b o a hob.symm hab.symm hoa φ₂)

@[simp, grind =]
lemma boolFormulaCompile_bot (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) :
    boolFormulaCompile (R := R) o a b hoa hob hab (BooleanCircuit.Formula.bot :
      BooleanCircuit.Formula ι) = .nil := by
  rfl

@[simp, grind =]
lemma boolFormulaCompile_top (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) :
    boolFormulaCompile (R := R) o a b hoa hob hab (BooleanCircuit.Formula.top :
      BooleanCircuit.Formula ι) = constProg o 1 := by
  rfl

@[simp, grind =]
lemma boolFormulaCompile_var (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) (k : ι) :
    boolFormulaCompile (R := R) o a b hoa hob hab (.var k) = inputProg o 1 k := by
  rfl

@[simp, grind =]
lemma boolFormulaCompile_compl (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (φ : BooleanCircuit.Formula ι) :
    boolFormulaCompile (R := R) o a b hoa hob hab φ.compl =
      boolNotCompile o (boolFormulaCompile o a b hoa hob hab φ) := by
  rfl

@[simp, grind =]
lemma boolFormulaCompile_inf (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (φ₁ φ₂ : BooleanCircuit.Formula ι) :
    boolFormulaCompile (R := R) o a b hoa hob hab (φ₁.inf φ₂) =
      boolAndCompile o a b hoa hob
        (boolFormulaCompile a b o hab hoa.symm hob.symm φ₁)
        (boolFormulaCompile b o a hob.symm hab.symm hoa φ₂) := by
  rfl

@[simp, grind =]
lemma boolFormulaCompile_sup (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (φ₁ φ₂ : BooleanCircuit.Formula ι) :
    boolFormulaCompile (R := R) o a b hoa hob hab (φ₁.sup φ₂) =
      boolOrCompile o a b hoa hob
        (boolFormulaCompile a b o hab hoa.symm hob.symm φ₁)
        (boolFormulaCompile b o a hob.symm hab.symm hoa φ₂) := by
  rfl

/-- Soundness of `boolFormulaCompile`: transparently computes `φ.eval x` into `o` while restoring
all auxiliary catalytic registers (including `a` and `b`) to their arbitrary initial values `τ`. -/
theorem boolFormulaCompile_computesBool [DecidableEq ρ] :
    ∀ (φ : BooleanCircuit.Formula ι) (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b),
      (boolFormulaCompile (R := R) o a b hoa hob hab φ).ComputesBool o (fun x ↦ φ.eval x)
  | .bot, o, a, b, hoa, hob, hab => by
    rw [boolFormulaCompile_bot]
    refine (ComputesBool.constFalse o).congr fun x ↦ ?_
    rfl
  | .top, o, a, b, hoa, hob, hab => by
    rw [boolFormulaCompile_top]
    refine (ComputesBool.constTrue o).congr fun x ↦ ?_
    rfl
  | .var k, o, a, b, hoa, hob, hab => by
    rw [boolFormulaCompile_var]
    exact ComputesBool.input o k
  | .compl φ, o, a, b, hoa, hob, hab => by
    rw [boolFormulaCompile_compl]
    have ih := boolFormulaCompile_computesBool φ o a b hoa hob hab
    refine ih.boolNotCompile.congr fun x ↦ ?_
    simp only [BooleanCircuit.Formula.eval_compl]
    cases φ.eval x <;> rfl
  | .inf φ₁ φ₂, o, a, b, hoa, hob, hab => by
    rw [boolFormulaCompile_inf]
    have ih₁ := boolFormulaCompile_computesBool φ₁ a b o hab hoa.symm hob.symm
    have ih₂ := boolFormulaCompile_computesBool φ₂ b o a hob.symm hab.symm hoa
    refine (ih₁.boolAndCompile hoa hob hab ih₂).congr fun x ↦ ?_
    simp only [BooleanCircuit.Formula.eval_inf]
    cases φ₁.eval x <;> cases φ₂.eval x <;> rfl
  | .sup φ₁ φ₂, o, a, b, hoa, hob, hab => by
    rw [boolFormulaCompile_sup]
    have ih₁ := boolFormulaCompile_computesBool φ₁ a b o hab hoa.symm hob.symm
    have ih₂ := boolFormulaCompile_computesBool φ₂ b o a hob.symm hab.symm hoa
    refine (ih₁.boolOrCompile hoa hob hab ih₂).congr fun x ↦ ?_
    simp only [BooleanCircuit.Formula.eval_sup]
    cases φ₁.eval x <;> cases φ₂.eval x <;> rfl

/-- Explicit execution form of `boolFormulaCompile_computesBool`. -/
theorem boolFormulaCompile_exec [DecidableEq ρ]
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (φ : BooleanCircuit.Formula ι) (x : ι → Bool) (τ : ρ → R) :
    (boolFormulaCompile (R := R) o a b hoa hob hab φ).exec (boolVecToRing R x) τ =
      Function.update τ o (τ o + boolToRing R (φ.eval x)) :=
  (boolFormulaCompile_computesBool φ o a b hoa hob hab).exec_eq x τ

/-- Subtraction-free inductive length bound
`(boolFormulaCompile ... φ).length + 3 ≤ 4 ^ (φ.depth + 1)`. -/
theorem length_boolFormulaCompile_add_three_le :
    ∀ (φ : BooleanCircuit.Formula ι) (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b),
      (boolFormulaCompile (R := R) o a b hoa hob hab φ).length + 3 ≤ 4 ^ (φ.depth + 1)
  | .bot, o, a, b, hoa, hob, hab => by
    simp only [boolFormulaCompile_bot, length_nil, BooleanCircuit.Formula.depth_bot]
    omega
  | .top, o, a, b, hoa, hob, hab => by
    simp only [boolFormulaCompile_top, length_constProg, BooleanCircuit.Formula.depth_top]
    omega
  | .var k, o, a, b, hoa, hob, hab => by
    simp only [boolFormulaCompile_var, length_inputProg, BooleanCircuit.Formula.depth_var]
    omega
  | .compl φ, o, a, b, hoa, hob, hab => by
    have ih := length_boolFormulaCompile_add_three_le φ o a b hoa hob hab
    have hpow : 1 ≤ 4 ^ (φ.depth + 1) := Nat.one_le_pow _ _ (by omega)
    simp only [boolFormulaCompile_compl, length_boolNotCompile,
      BooleanCircuit.Formula.depth_compl]
    have h4 : 4 ^ (φ.depth + 1 + 1) = 4 * 4 ^ (φ.depth + 1) := by ring
    omega
  | .inf φ₁ φ₂, o, a, b, hoa, hob, hab => by
    have ih₁ := length_boolFormulaCompile_add_three_le φ₁ a b o hab hoa.symm hob.symm
    have ih₂ := length_boolFormulaCompile_add_three_le φ₂ b o a hob.symm hab.symm hoa
    have h1 : 4 ^ (φ₁.depth + 1) ≤ 4 ^ (max φ₁.depth φ₂.depth + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (le_max_left _ _))
    have h2 : 4 ^ (φ₂.depth + 1) ≤ 4 ^ (max φ₁.depth φ₂.depth + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (le_max_right _ _))
    simp only [boolFormulaCompile_inf, length_boolAndCompile,
      BooleanCircuit.Formula.depth_inf]
    have h4 : 4 ^ (max φ₁.depth φ₂.depth + 1 + 1) =
        4 * 4 ^ (max φ₁.depth φ₂.depth + 1) := by ring
    omega
  | .sup φ₁ φ₂, o, a, b, hoa, hob, hab => by
    have ih₁ := length_boolFormulaCompile_add_three_le φ₁ a b o hab hoa.symm hob.symm
    have ih₂ := length_boolFormulaCompile_add_three_le φ₂ b o a hob.symm hab.symm hoa
    have h1 : 4 ^ (φ₁.depth + 1) ≤ 4 ^ (max φ₁.depth φ₂.depth + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (le_max_left _ _))
    have h2 : 4 ^ (φ₂.depth + 1) ≤ 4 ^ (max φ₁.depth φ₂.depth + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (le_max_right _ _))
    simp only [boolFormulaCompile_sup, length_boolOrCompile,
      BooleanCircuit.Formula.depth_sup]
    have h4 : 4 ^ (max φ₁.depth φ₂.depth + 1 + 1) =
        4 * 4 ^ (max φ₁.depth φ₂.depth + 1) := by ring
    omega

/-- Depth-exponential instruction-count bound for `boolFormulaCompile`: at most
`4 ^ (φ.depth + 1) - 3`. -/
theorem length_boolFormulaCompile_le (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (φ : BooleanCircuit.Formula ι) :
    (boolFormulaCompile (R := R) o a b hoa hob hab φ).length ≤ 4 ^ (φ.depth + 1) - 3 := by
  have h := length_boolFormulaCompile_add_three_le (R := R) φ o a b hoa hob hab
  omega

/-- Compiles any straight-line De Morgan Boolean circuit `C : BooleanCircuit.Circuit ι` into a
three-register transparent program over `R` via DAG-to-tree unfolding `C.toFormula`. -/
def boolCircuitCompile (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (C : BooleanCircuit.Circuit ι) : Program R ι ρ :=
  boolFormulaCompile o a b hoa hob hab C.toFormula

/-- Definitional unfolding of `Program.boolCircuitCompile`. -/
lemma boolCircuitCompile_def (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (C : BooleanCircuit.Circuit ι) :
    boolCircuitCompile (R := R) o a b hoa hob hab C =
      boolFormulaCompile o a b hoa hob hab C.toFormula := by
  rfl

/-- Soundness of `boolCircuitCompile`: transparently computes `C.eval x` into `o` while restoring
all auxiliary catalytic registers to `τ`. -/
theorem boolCircuitCompile_computesBool [DecidableEq ρ]
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (C : BooleanCircuit.Circuit ι) :
    (boolCircuitCompile (R := R) o a b hoa hob hab C).ComputesBool o (fun x ↦ C.eval x) :=
  (boolFormulaCompile_computesBool C.toFormula o a b hoa hob hab).congr C.eval_toFormula

/-- Explicit execution form of `boolCircuitCompile_computesBool`. -/
theorem boolCircuitCompile_exec [DecidableEq ρ]
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (C : BooleanCircuit.Circuit ι) (x : ι → Bool) (τ : ρ → R) :
    (boolCircuitCompile (R := R) o a b hoa hob hab C).exec (boolVecToRing R x) τ =
      Function.update τ o (τ o + boolToRing R (C.eval x)) :=
  (boolCircuitCompile_computesBool o a b hoa hob hab C).exec_eq x τ

/-- Depth-exponential instruction-count bound for `boolCircuitCompile`: at most
`4 ^ (C.depth + 1) - 3`. -/
theorem length_boolCircuitCompile_le (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (C : BooleanCircuit.Circuit ι) :
    (boolCircuitCompile (R := R) o a b hoa hob hab C).length ≤ 4 ^ (C.depth + 1) - 3 := by
  simpa only [boolCircuitCompile_def, C.depth_toFormula] using
    length_boolFormulaCompile_le (R := R) o a b hoa hob hab C.toFormula

end FormulaAndCircuit

/-! ### Faithful Simulation over `ℤ` and `ZMod m`, and Ring-Homomorphism Naturality -/

section IntegersAndQuotients

variable {ι ρ : Type*}

/-- Faithful Boolean recovery over `ℤ` from an arbitrary catalytic initial state `τ`: the output
difference at register `o` equals `1` if and only if `φ.eval x = true`. -/
theorem boolFormulaCompile_int_eq_one_iff [DecidableEq ρ]
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (φ : BooleanCircuit.Formula ι) (x : ι → Bool) (τ : ρ → ℤ) :
    (boolFormulaCompile (R := ℤ) o a b hoa hob hab φ).exec (boolVecToRing ℤ x) τ o - τ o = 1 ↔
      φ.eval x = true :=
  (boolFormulaCompile_computesBool φ o a b hoa hob hab).eval_sub_eq_one_iff x τ

/-- Faithful Boolean recovery over `ℤ` for false outputs: the output difference at register `o`
equals `0` if and only if `φ.eval x = false`. -/
theorem boolFormulaCompile_int_eq_zero_iff [DecidableEq ρ]
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (φ : BooleanCircuit.Formula ι) (x : ι → Bool) (τ : ρ → ℤ) :
    (boolFormulaCompile (R := ℤ) o a b hoa hob hab φ).exec (boolVecToRing ℤ x) τ o - τ o = 0 ↔
      φ.eval x = false :=
  (boolFormulaCompile_computesBool φ o a b hoa hob hab).eval_sub_eq_zero_iff x τ

/-- Execution of `boolFormulaCompile` over `ℤ` starting from the zero catalytic state `0` equals
`boolToRing ℤ (φ.eval x)` at register `o`. -/
theorem boolFormulaCompile_int_eval_zero [DecidableEq ρ]
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (φ : BooleanCircuit.Formula ι) (x : ι → Bool) :
    (boolFormulaCompile (R := ℤ) o a b hoa hob hab φ).exec (boolVecToRing ℤ x) 0 o =
      boolToRing ℤ (φ.eval x) :=
  (boolFormulaCompile_computesBool φ o a b hoa hob hab).eval_zero x

/-- Faithful Boolean recovery over `ZMod m` for any modulus `m ≥ 2` from an arbitrary catalytic
initial state `τ`: the output difference at register `o` equals `1` in `ZMod m` if and only if
`φ.eval x = true`. -/
theorem boolFormulaCompile_zmod_eq_one_iff [DecidableEq ρ] {m : ℕ} (hm : 2 ≤ m)
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (φ : BooleanCircuit.Formula ι) (x : ι → Bool) (τ : ρ → ZMod m) :
    (boolFormulaCompile (R := ZMod m) o a b hoa hob hab φ).exec
        (boolVecToRing (ZMod m) x) τ o - τ o = 1 ↔ φ.eval x = true := by
  have : NeZero m := ⟨by omega⟩
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.2 (by omega)
  exact (boolFormulaCompile_computesBool φ o a b hoa hob hab).eval_sub_eq_one_iff x τ

/-- Faithful Boolean recovery over `ZMod m` (`m ≥ 2`) for false outputs: the output difference at
register `o` equals `0` in `ZMod m` if and only if `φ.eval x = false`. -/
theorem boolFormulaCompile_zmod_eq_zero_iff [DecidableEq ρ] {m : ℕ} (hm : 2 ≤ m)
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (φ : BooleanCircuit.Formula ι) (x : ι → Bool) (τ : ρ → ZMod m) :
    (boolFormulaCompile (R := ZMod m) o a b hoa hob hab φ).exec
        (boolVecToRing (ZMod m) x) τ o - τ o = 0 ↔ φ.eval x = false := by
  have : NeZero m := ⟨by omega⟩
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.2 (by omega)
  exact (boolFormulaCompile_computesBool φ o a b hoa hob hab).eval_sub_eq_zero_iff x τ

/-- Execution of `boolFormulaCompile` over `ZMod m` starting from the zero catalytic state `0`
equals `boolToRing (ZMod m) (φ.eval x)` at register `o`. -/
theorem boolFormulaCompile_zmod_eval_zero [DecidableEq ρ] (m : ℕ)
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (φ : BooleanCircuit.Formula ι) (x : ι → Bool) :
    (boolFormulaCompile (R := ZMod m) o a b hoa hob hab φ).exec
        (boolVecToRing (ZMod m) x) 0 o = boolToRing (ZMod m) (φ.eval x) :=
  (boolFormulaCompile_computesBool φ o a b hoa hob hab).eval_zero x

/-- Execution naturality of `boolFormulaCompile` along any ring homomorphism `φ : R →+* S`. -/
theorem exec_mapRing_boolFormulaCompile {R S : Type*} [CommRing R] [CommRing S] [DecidableEq ρ]
    (φ : R →+* S) (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (ψ : BooleanCircuit.Formula ι) (x : ι → Bool) (τ : ρ → R) :
    (boolFormulaCompile (R := S) o a b hoa hob hab ψ).exec (boolVecToRing S x) (φ ∘ τ) =
      φ ∘ (boolFormulaCompile (R := R) o a b hoa hob hab ψ).exec (boolVecToRing R x) τ := by
  rw [boolFormulaCompile_exec, boolFormulaCompile_exec]
  funext r
  by_cases h : r = o
  · subst h
    simp only [Function.update_self, Function.comp_apply, map_add, map_boolToRing]
  · simp only [Function.update_of_ne h, Function.comp_apply]

/-- Quotient specialization of execution naturality along `Int.castRingHom (ZMod m)`. -/
theorem exec_zmod_boolFormulaCompile_eq_intCast [DecidableEq ρ] (m : ℕ)
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (ψ : BooleanCircuit.Formula ι) (x : ι → Bool) (τ : ρ → ℤ) :
    (boolFormulaCompile (R := ZMod m) o a b hoa hob hab ψ).exec
        (boolVecToRing (ZMod m) x) (fun r ↦ (τ r : ZMod m)) =
      fun r ↦ ((boolFormulaCompile (R := ℤ) o a b hoa hob hab ψ).exec
        (boolVecToRing ℤ x) τ r : ZMod m) :=
  exec_mapRing_boolFormulaCompile (Int.castRingHom (ZMod m)) o a b hoa hob hab ψ x τ

end IntegersAndQuotients

end Program

/-! ### Non-Vacuity Examples -/

private example :
    let P : Program ℤ (Fin 2) (Fin 3) :=
      Program.boolAndCompile 0 1 2 (by decide) (by decide)
        (Program.inputProg 1 1 0) (Program.inputProg 2 1 1)
    let τ : Fin 3 → ℤ := fun | 0 => 7 | 1 => -3 | 2 => 11
    let x : Fin 2 → Bool := fun | 0 => true | 1 => true
    P.ComputesBool 0 (fun v ↦ v 0 && v 1) ∧ P.exec (boolVecToRing ℤ x) τ 0 = 8 ∧
      P.exec (boolVecToRing ℤ x) τ 1 = -3 ∧ P.exec (boolVecToRing ℤ x) τ 2 = 11 := by
  have h1 : (Program.inputProg (R := ℤ) (ρ := Fin 3) 1 1 (0 : Fin 2)).ComputesBool 1
      (fun v ↦ v 0) := Program.ComputesBool.input 1 0
  have h2 : (Program.inputProg (R := ℤ) (ρ := Fin 3) 2 1 (1 : Fin 2)).ComputesBool 2
      (fun v ↦ v 1) := Program.ComputesBool.input 2 1
  have hP := Program.ComputesBool.boolAndCompile (o := (0 : Fin 3))
    (by decide) (by decide) (by decide) h1 h2
  exact ⟨hP, by rw [hP.output_eq]; decide,
    hP.restore_aux _ _ (by decide), hP.restore_aux _ _ (by decide)⟩

private example :
    let P : Program (ZMod 2) (Fin 2) (Fin 3) :=
      Program.boolXorCompile 0 1 2 (by decide) (by decide)
        (Program.inputProg 0 1 0) (Program.inputProg 0 1 1)
        (Program.inputProg 1 1 0) (Program.inputProg 2 1 1)
    let τ : Fin 3 → ZMod 2 := fun | 0 => 1 | 1 => 1 | 2 => 0
    let x : Fin 2 → Bool := fun | 0 => true | 1 => false
    P.ComputesBool 0 (fun v ↦ xor (v 0) (v 1)) ∧
      P.exec (boolVecToRing (ZMod 2) x) τ 0 - τ 0 = 1 ∧
      P.exec (boolVecToRing (ZMod 2) x) τ 1 = 1 := by
  have h1o := Program.ComputesBool.input (R := ZMod 2) (ρ := Fin 3) 0 (0 : Fin 2)
  have h2o := Program.ComputesBool.input (R := ZMod 2) (ρ := Fin 3) 0 (1 : Fin 2)
  have h1a := Program.ComputesBool.input (R := ZMod 2) (ρ := Fin 3) 1 (0 : Fin 2)
  have h2b := Program.ComputesBool.input (R := ZMod 2) (ρ := Fin 3) 2 (1 : Fin 2)
  have hP := h1o.boolXorCompile (by decide) (by decide) (by decide) h2o h1a h2b
  exact ⟨hP, by rw [hP.eval_sub_eq_one_iff]; rfl, hP.restore_aux _ _ (by decide)⟩

private example :
    let φ : BooleanCircuit.Formula (Fin 3) :=
      .sup (.inf (.var 0) (.var 1)) (.compl (.var 2))
    let P : Program (ZMod 6) (Fin 3) (Fin 3) :=
      Program.boolFormulaCompile 0 1 2 (by decide) (by decide) (by decide) φ
    let Q : Program (ZMod 6) (Fin 2) (Fin 3) :=
      Program.boolOrCompile 0 1 2 (by decide) (by decide)
        (Program.inputProg 1 1 0) (Program.inputProg 2 1 1)
    let τ : Fin 3 → ZMod 6 := fun | 0 => 5 | 1 => 3 | 2 => 4
    let x : Fin 3 → Bool := fun | 0 => false | 1 => true | 2 => false
    φ.depth = 2 ∧ P.length ≤ 4 ^ 3 - 3 ∧
      P.exec (boolVecToRing (ZMod 6) x) τ 0 - τ 0 = 1 ∧
      P.exec (boolVecToRing (ZMod 6) x) τ 1 = 3 ∧
      Q.ComputesBool 0 (fun v ↦ v 0 || v 1) ∧
      Q.exec (boolVecToRing (ZMod 6) (fun | 0 => false | 1 => true)) τ 0 = 0 ∧
      Q.exec (boolVecToRing (ZMod 6) (fun | 0 => false | 1 => true)) τ 2 = 4 := by
  have h1 := Program.ComputesBool.input (R := ZMod 6) (ρ := Fin 3) 1 (0 : Fin 2)
  have h2 := Program.ComputesBool.input (R := ZMod 6) (ρ := Fin 3) 2 (1 : Fin 2)
  have hQ := Program.ComputesBool.boolOrCompile (o := (0 : Fin 3))
    (by decide) (by decide) (by decide) h1 h2
  refine ⟨rfl, Program.length_boolFormulaCompile_le 0 1 2 (by decide) (by decide) (by decide) _,
    ?_, ?_, hQ, by rw [hQ.output_eq]; decide, hQ.restore_aux _ _ (by decide)⟩
  · rw [Program.boolFormulaCompile_zmod_eq_one_iff (by decide)]; rfl
  · exact (Program.boolFormulaCompile_computesBool _ 0 1 2 (by decide) (by decide)
      (by decide)).restore_aux _ _ (by decide)

end PaperLib.Computability.Catalytic
