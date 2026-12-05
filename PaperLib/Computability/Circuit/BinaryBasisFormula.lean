/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Circuit.Formula
public import PaperLib.Computability.Circuit.Khrapchenko
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith

/-!
# Full Binary-Basis ($B_2$) Formulas, $U_2$ Gate Replacement, and Quadratic Separation

This module develops Boolean formulas over the full binary basis $B_2$ (all $16$ binary Boolean
connectives together with unary connectives and constants) over an arbitrary input variable type
`α : Type*`, compares them with De Morgan formulas $U_2 = \{\wedge, \vee, \neg\}$
(`BooleanCircuit.Formula`), and establishes the quadratic basis separation on $n$-variable parity
under standard Lean axioms:

- **Full binary-basis formulas** (`B2Formula α`), complexity measures (`B2Formula.leafSize`,
  `B2Formula.gateSize`, `B2Formula.depth`), input renaming (`B2Formula.mapInput`), evaluation
  (`B2Formula.eval`, `B2Formula.Computes`), and minimum leaf-size complexity (`minU2LeafSize`,
  `minB2LeafSize`).
- **Exact $U_2$-into-$B_2$ embedding and universal realizability** (`toB2Formula`,
  `minB2LeafSize_le_minU2LeafSize`, `exists_formula_computes`): every De Morgan formula embeds
  into `B2Formula` preserving evaluation, leaf size, gate size, and depth identically, and every
  Boolean function on a finite variable type attains both `minU2LeafSize` and `minB2LeafSize`.
- **Gate-by-gate $U_2$ replacement** (`b2GateToU2`, `B2Formula.toU2Direct`): replacing each $B_2$
  connective by its De Morgan multiplexer realization converts any depth-$d$ $B_2$ formula into an
  equivalent De Morgan formula of depth at most $3d$ and leaf size at most $4^d$.
- **Quadratic $U_2$ vs. $B_2$ parity separation** (`parityB2Formula`,
  `minB2LeafSize_parity_le`, `parity_u2_vs_b2_separation`): $n$-variable parity has a balanced
  `B2Formula` of leaf size $n$ and depth $\lceil \log_2 n \rceil$, whereas Khrapchenko's lower
  bound (`BooleanCircuit.parity_formula_leafSize_lower_bound`) forces $L_{U_2}(\oplus_n) \ge n^2$.

## Main definitions

- `PaperLib.Computability.B2Formula`, `PaperLib.Computability.B2Formula.leafSize`,
  `PaperLib.Computability.B2Formula.gateSize`, `PaperLib.Computability.B2Formula.depth`,
  `PaperLib.Computability.B2Formula.eval`, `PaperLib.Computability.B2Formula.Computes`.
- `PaperLib.Computability.minU2LeafSize`, `PaperLib.Computability.minB2LeafSize`.
- `PaperLib.Computability.b2GateToU2`, `PaperLib.Computability.B2Formula.toU2Direct`.
- `PaperLib.Computability.parityB2Formula`.

## Main results

- `PaperLib.Computability.minB2LeafSize_le_minU2LeafSize`: $L_{B_2}(f) \le L_{U_2}(f)$.
- `PaperLib.Computability.exists_minU2LeafSize_eq`,
  `PaperLib.Computability.exists_minB2LeafSize_eq`: attainment of minimum leaf sizes over finite
  variable types.
- `PaperLib.Computability.B2Formula.eval_toU2Direct`,
  `PaperLib.Computability.B2Formula.depth_toU2Direct_le`,
  `PaperLib.Computability.B2Formula.leafSize_toU2Direct_le`: gate-by-gate $U_2$ simulation.
- `PaperLib.Computability.minB2LeafSize_parity_le`,
  `PaperLib.Computability.parity_u2_vs_b2_separation`: quadratic separation $L_{U_2}(\oplus_n)
  \ge n^2 \ge L_{B_2}(\oplus_n)^2$.

## References

- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012,
  Sections 1.2 and 6.1, doi:10.1007/978-3-642-24508-4.
- I. Wegener, *The Complexity of Boolean Functions*, Wiley-Teubner, 1987, ISBN 0-471-91555-6.
- J. E. Savage, *Models of Computation: Exploring the Power of Computing*, Addison-Wesley, 1998,
  ISBN 0-201-89539-0.
-/

public section

namespace PaperLib.Computability

open BooleanCircuit

/-! ### Full Binary-Basis ($B_2$) Boolean Formulas -/

/-- An inductive Boolean formula over the full binary basis $B_2$ on input variable type `α`,
allowing Boolean constants (`bot`, `top`), input variable leaves (`var`), arbitrary unary Boolean
gates (`unary`), and all $16$ binary Boolean connectives (`gate op`). -/
inductive B2Formula (α : Type*) : Type _ where
  /-- Constant false leaf. -/
  | bot : B2Formula α
  /-- Constant true leaf. -/
  | top : B2Formula α
  /-- Input variable leaf `var x`. -/
  | var (x : α) : B2Formula α
  /-- Unary Boolean gate `u : Bool → Bool` applied to a subformula. -/
  | unary (u : Bool → Bool) (φ : B2Formula α) : B2Formula α
  /-- Binary Boolean gate `op : Bool → Bool → Bool` applied to two subformulas. -/
  | gate (op : Bool → Bool → Bool) (φ₁ φ₂ : B2Formula α) : B2Formula α

namespace B2Formula

section SyntaxAndMeasures

variable {α β : Type*}

/-- `B2Formula α` is nontrivial over any input type `α`. -/
instance instNontrivial : Nontrivial (B2Formula α) := ⟨⟨.bot, .top, fun h ↦ by cases h⟩⟩

/-- Constant `B2Formula` leaf for `b : Bool`. -/
@[expose] def const (b : Bool) : B2Formula α := if b then .top else .bot

/-- Definitional unfolding of `B2Formula.const`. -/
lemma const_def (b : Bool) : (const b : B2Formula α) = if b then .top else .bot := rfl

@[simp, grind =] lemma const_false : (const false : B2Formula α) = .bot := rfl

@[simp, grind =] lemma const_true : (const true : B2Formula α) = .top := rfl

/-- Unary negation in `B2Formula`. -/
@[expose] def not (φ : B2Formula α) : B2Formula α := .unary Bool.not φ

/-- Binary conjunction in `B2Formula`. -/
@[expose] def and (φ₁ φ₂ : B2Formula α) : B2Formula α := .gate Bool.and φ₁ φ₂

/-- Binary disjunction in `B2Formula`. -/
@[expose] def or (φ₁ φ₂ : B2Formula α) : B2Formula α := .gate Bool.or φ₁ φ₂

/-- Binary exclusive-or (`XOR`) in `B2Formula`. -/
@[expose] def xor (φ₁ φ₂ : B2Formula α) : B2Formula α := .gate Bool.xor φ₁ φ₂

/-- Binary equivalence (`IFF`) in `B2Formula`. -/
@[expose] def iff (φ₁ φ₂ : B2Formula α) : B2Formula α := .gate (fun a b ↦ a == b) φ₁ φ₂

/-- Syntactic leaf count of a `B2Formula`, counting `bot`, `top`, and `var`. -/
@[expose] def leafSize : B2Formula α → ℕ
  | .bot | .top | .var _ => 1
  | .unary _ φ => φ.leafSize
  | .gate _ φ₁ φ₂ => φ₁.leafSize + φ₂.leafSize

/-- Definitional unfolding of `B2Formula.leafSize`. -/
lemma leafSize_def (φ : B2Formula α) : φ.leafSize = match φ with
    | .bot | .top | .var _ => 1
    | .unary _ φ₁ => φ₁.leafSize
    | .gate _ φ₁ φ₂ => φ₁.leafSize + φ₂.leafSize := by cases φ <;> rfl

@[simp, grind =] lemma leafSize_bot : (B2Formula.bot : B2Formula α).leafSize = 1 := rfl

@[simp, grind =] lemma leafSize_top : (B2Formula.top : B2Formula α).leafSize = 1 := rfl

@[simp, grind =] lemma leafSize_var (x : α) : (B2Formula.var x).leafSize = 1 := rfl

@[simp, grind =] lemma leafSize_const (b : Bool) :
    (B2Formula.const b : B2Formula α).leafSize = 1 := by
  cases b <;> rfl

@[simp, grind =] lemma leafSize_unary (u : Bool → Bool) (φ : B2Formula α) :
    (φ.unary u).leafSize = φ.leafSize := rfl

@[simp, grind =] lemma leafSize_gate (op : Bool → Bool → Bool) (φ₁ φ₂ : B2Formula α) :
    (B2Formula.gate op φ₁ φ₂).leafSize = φ₁.leafSize + φ₂.leafSize := rfl

@[simp, grind =] lemma leafSize_not (φ : B2Formula α) : φ.not.leafSize = φ.leafSize := rfl

@[simp, grind =] lemma leafSize_and (φ₁ φ₂ : B2Formula α) :
    (φ₁.and φ₂).leafSize = φ₁.leafSize + φ₂.leafSize := rfl

@[simp, grind =] lemma leafSize_or (φ₁ φ₂ : B2Formula α) :
    (φ₁.or φ₂).leafSize = φ₁.leafSize + φ₂.leafSize := rfl

@[simp, grind =] lemma leafSize_xor (φ₁ φ₂ : B2Formula α) :
    (φ₁.xor φ₂).leafSize = φ₁.leafSize + φ₂.leafSize := rfl

@[simp, grind =] lemma leafSize_iff (φ₁ φ₂ : B2Formula α) :
    (φ₁.iff φ₂).leafSize = φ₁.leafSize + φ₂.leafSize := rfl

/-- Internal gate count of a `B2Formula` (`0` on leaves, `+1` per `unary` or `gate`). -/
@[expose] def gateSize : B2Formula α → ℕ
  | .bot | .top | .var _ => 0
  | .unary _ φ => φ.gateSize + 1
  | .gate _ φ₁ φ₂ => φ₁.gateSize + φ₂.gateSize + 1

/-- Definitional unfolding of `B2Formula.gateSize`. -/
lemma gateSize_def (φ : B2Formula α) : φ.gateSize = match φ with
    | .bot | .top | .var _ => 0
    | .unary _ φ₁ => φ₁.gateSize + 1
    | .gate _ φ₁ φ₂ => φ₁.gateSize + φ₂.gateSize + 1 := by cases φ <;> rfl

@[simp, grind =] lemma gateSize_bot : (B2Formula.bot : B2Formula α).gateSize = 0 := rfl

@[simp, grind =] lemma gateSize_top : (B2Formula.top : B2Formula α).gateSize = 0 := rfl

@[simp, grind =] lemma gateSize_var (x : α) : (B2Formula.var x).gateSize = 0 := rfl

@[simp, grind =] lemma gateSize_unary (u : Bool → Bool) (φ : B2Formula α) :
    (φ.unary u).gateSize = φ.gateSize + 1 := rfl

@[simp, grind =] lemma gateSize_gate (op : Bool → Bool → Bool) (φ₁ φ₂ : B2Formula α) :
    (B2Formula.gate op φ₁ φ₂).gateSize = φ₁.gateSize + φ₂.gateSize + 1 := rfl

/-- Syntactic tree depth of a `B2Formula`. -/
@[expose] def depth : B2Formula α → ℕ
  | .bot | .top | .var _ => 0
  | .unary _ φ => φ.depth + 1
  | .gate _ φ₁ φ₂ => max φ₁.depth φ₂.depth + 1

/-- Definitional unfolding of `B2Formula.depth`. -/
lemma depth_def (φ : B2Formula α) : φ.depth = match φ with
    | .bot | .top | .var _ => 0
    | .unary _ φ₁ => φ₁.depth + 1
    | .gate _ φ₁ φ₂ => max φ₁.depth φ₂.depth + 1 := by cases φ <;> rfl

@[simp, grind =] lemma depth_bot : (B2Formula.bot : B2Formula α).depth = 0 := rfl

@[simp, grind =] lemma depth_top : (B2Formula.top : B2Formula α).depth = 0 := rfl

@[simp, grind =] lemma depth_var (x : α) : (B2Formula.var x).depth = 0 := rfl

@[simp, grind =] lemma depth_const (b : Bool) : (B2Formula.const b : B2Formula α).depth = 0 := by
  cases b <;> rfl

@[simp, grind =] lemma depth_unary (u : Bool → Bool) (φ : B2Formula α) :
    (φ.unary u).depth = φ.depth + 1 := rfl

@[simp, grind =] lemma depth_gate (op : Bool → Bool → Bool) (φ₁ φ₂ : B2Formula α) :
    (B2Formula.gate op φ₁ φ₂).depth = max φ₁.depth φ₂.depth + 1 := rfl

@[simp, grind =] lemma depth_not (φ : B2Formula α) : φ.not.depth = φ.depth + 1 := rfl

@[simp, grind =] lemma depth_and (φ₁ φ₂ : B2Formula α) :
    (φ₁.and φ₂).depth = max φ₁.depth φ₂.depth + 1 := rfl

@[simp, grind =] lemma depth_or (φ₁ φ₂ : B2Formula α) :
    (φ₁.or φ₂).depth = max φ₁.depth φ₂.depth + 1 := rfl

@[simp, grind =] lemma depth_xor (φ₁ φ₂ : B2Formula α) :
    (φ₁.xor φ₂).depth = max φ₁.depth φ₂.depth + 1 := rfl

@[simp, grind =] lemma depth_iff (φ₁ φ₂ : B2Formula α) :
    (φ₁.iff φ₂).depth = max φ₁.depth φ₂.depth + 1 := rfl

/-- Every `B2Formula` has at least one syntactic leaf. -/
lemma one_le_leafSize (φ : B2Formula α) : 1 ≤ φ.leafSize := by
  induction φ <;> simp <;> omega

/-- Leaf count never exceeds one plus internal gate count. -/
lemma leafSize_le_gateSize_add_one (φ : B2Formula α) : φ.leafSize ≤ φ.gateSize + 1 := by
  induction φ <;> simp <;> omega

/-- Leaf count of a `B2Formula` is bounded above by `2 ^ φ.depth`. -/
lemma leafSize_le_two_pow_depth (φ : B2Formula α) : φ.leafSize ≤ 2 ^ φ.depth := by
  induction φ with
  | bot | top | var => simp
  | unary _ φ ih =>
    simpa [depth_unary, pow_succ] using le_trans ih (Nat.le_mul_of_pos_right _ (by decide))
  | gate _ φ₁ φ₂ ih₁ ih₂ =>
    simp only [leafSize_gate, depth_gate, pow_succ, mul_two]
    exact Nat.add_le_add
      (le_trans ih₁ (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      (le_trans ih₂ (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

/-- Relabels input variables along `f : α → β` at every `var` leaf of a `B2Formula`. -/
@[expose] def mapInput (f : α → β) : B2Formula α → B2Formula β
  | .bot => .bot
  | .top => .top
  | .var x => .var (f x)
  | .unary u φ => .unary u (φ.mapInput f)
  | .gate op φ₁ φ₂ => .gate op (φ₁.mapInput f) (φ₂.mapInput f)

/-- Definitional unfolding of `B2Formula.mapInput`. -/
lemma mapInput_def (f : α → β) (φ : B2Formula α) : φ.mapInput f = match φ with
    | .bot => .bot
    | .top => .top
    | .var x => .var (f x)
    | .unary u φ₁ => .unary u (φ₁.mapInput f)
    | .gate op φ₁ φ₂ => .gate op (φ₁.mapInput f) (φ₂.mapInput f) := by cases φ <;> rfl

@[simp, grind =] lemma mapInput_bot (f : α → β) :
    (B2Formula.bot : B2Formula α).mapInput f = .bot := rfl

@[simp, grind =] lemma mapInput_top (f : α → β) :
    (B2Formula.top : B2Formula α).mapInput f = .top := rfl

@[simp, grind =] lemma mapInput_var (f : α → β) (x : α) :
    (B2Formula.var x).mapInput f = .var (f x) := rfl

@[simp, grind =] lemma mapInput_unary (f : α → β) (u : Bool → Bool) (φ : B2Formula α) :
    (φ.unary u).mapInput f = (φ.mapInput f).unary u := rfl

@[simp, grind =] lemma mapInput_gate (f : α → β) (op : Bool → Bool → Bool) (φ₁ φ₂ : B2Formula α) :
    (B2Formula.gate op φ₁ φ₂).mapInput f = .gate op (φ₁.mapInput f) (φ₂.mapInput f) := rfl

@[simp, grind =] lemma leafSize_mapInput (f : α → β) (φ : B2Formula α) :
    (φ.mapInput f).leafSize = φ.leafSize := by induction φ <;> simp [*]

@[simp, grind =] lemma gateSize_mapInput (f : α → β) (φ : B2Formula α) :
    (φ.mapInput f).gateSize = φ.gateSize := by induction φ <;> simp [*]

@[simp, grind =] lemma depth_mapInput (f : α → β) (φ : B2Formula α) :
    (φ.mapInput f).depth = φ.depth := by induction φ <;> simp [*]

end SyntaxAndMeasures

section Evaluation

variable {α β : Type*}

/-- Evaluates a `B2Formula` at a Boolean assignment `v : α → Bool`. -/
@[expose] def eval (φ : B2Formula α) (v : α → Bool) : Bool := match φ with
  | .bot => false
  | .top => true
  | .var x => v x
  | .unary u φ₁ => u (φ₁.eval v)
  | .gate op φ₁ φ₂ => op (φ₁.eval v) (φ₂.eval v)

/-- Definitional unfolding of `B2Formula.eval`. -/
lemma eval_def (φ : B2Formula α) (v : α → Bool) : φ.eval v = match φ with
    | .bot => false
    | .top => true
    | .var x => v x
    | .unary u φ₁ => u (φ₁.eval v)
    | .gate op φ₁ φ₂ => op (φ₁.eval v) (φ₂.eval v) := by cases φ <;> rfl

@[simp, grind =] lemma eval_bot (v : α → Bool) : (B2Formula.bot : B2Formula α).eval v = false := rfl

@[simp, grind =] lemma eval_top (v : α → Bool) : (B2Formula.top : B2Formula α).eval v = true := rfl

@[simp, grind =] lemma eval_var (x : α) (v : α → Bool) : (B2Formula.var x).eval v = v x := rfl

@[simp, grind =] lemma eval_const (b : Bool) (v : α → Bool) :
    (B2Formula.const b : B2Formula α).eval v = b := by cases b <;> rfl

@[simp, grind =] lemma eval_unary (u : Bool → Bool) (φ : B2Formula α) (v : α → Bool) :
    (φ.unary u).eval v = u (φ.eval v) := rfl

@[simp, grind =] lemma eval_gate (op : Bool → Bool → Bool) (φ₁ φ₂ : B2Formula α) (v : α → Bool) :
    (B2Formula.gate op φ₁ φ₂).eval v = op (φ₁.eval v) (φ₂.eval v) := rfl

@[simp, grind =] lemma eval_not (φ : B2Formula α) (v : α → Bool) :
    φ.not.eval v = !(φ.eval v) := rfl

@[simp, grind =] lemma eval_and (φ₁ φ₂ : B2Formula α) (v : α → Bool) :
    (φ₁.and φ₂).eval v = (φ₁.eval v && φ₂.eval v) := rfl

@[simp, grind =] lemma eval_or (φ₁ φ₂ : B2Formula α) (v : α → Bool) :
    (φ₁.or φ₂).eval v = (φ₁.eval v || φ₂.eval v) := rfl

@[simp, grind =] lemma eval_xor (φ₁ φ₂ : B2Formula α) (v : α → Bool) :
    (φ₁.xor φ₂).eval v = Bool.xor (φ₁.eval v) (φ₂.eval v) := rfl

@[simp, grind =] lemma eval_iff (φ₁ φ₂ : B2Formula α) (v : α → Bool) :
    (φ₁.iff φ₂).eval v = (φ₁.eval v == φ₂.eval v) := rfl

@[simp, grind =] lemma eval_mapInput (f : α → β) (φ : B2Formula α) (v : β → Bool) :
    (φ.mapInput f).eval v = φ.eval (v ∘ f) := by induction φ <;> simp [*]

/-- A `B2Formula` computes `f : (α → Bool) → Bool` if `φ.eval v = f v` for all `v`. -/
@[expose] def Computes (φ : B2Formula α) (f : (α → Bool) → Bool) : Prop :=
  ∀ v, φ.eval v = f v

/-- Definitional unfolding of `B2Formula.Computes`. -/
lemma computes_def (φ : B2Formula α) (f : (α → Bool) → Bool) :
    φ.Computes f = ∀ v, φ.eval v = f v := rfl

@[grind =] lemma computes_iff {φ : B2Formula α} {f : (α → Bool) → Bool} :
    φ.Computes f ↔ ∀ v, φ.eval v = f v := Iff.rfl

/-- Positive and negative non-vacuity witness for `B2Formula.Computes`. -/
lemma exists_computes_and_not_computes :
    ∃ (φ₁ φ₂ : B2Formula α),
      φ₁.Computes (fun _ : α → Bool ↦ true) ∧ ¬ φ₂.Computes (fun _ : α → Bool ↦ true) :=
  ⟨.top, .bot, fun _ ↦ rfl, fun h ↦ Bool.false_ne_true (h fun _ ↦ false)⟩

end Evaluation

end B2Formula

/-! ### Exact $U_2$-into-$B_2$ Embedding and Minimum Leaf-Size Complexity -/

section EmbeddingAndMinComplexity

variable {α : Type*}

/-- Embeds a De Morgan formula `φ : BooleanCircuit.Formula α` into `B2Formula α` preserving
semantics and all syntactic complexity measures identically. -/
@[expose] def toB2Formula : BooleanCircuit.Formula α → B2Formula α
  | .bot => .bot
  | .top => .top
  | .var x => .var x
  | .compl φ => .unary Bool.not (toB2Formula φ)
  | .inf φ₁ φ₂ => .gate Bool.and (toB2Formula φ₁) (toB2Formula φ₂)
  | .sup φ₁ φ₂ => .gate Bool.or (toB2Formula φ₁) (toB2Formula φ₂)

/-- Definitional unfolding of `toB2Formula`. -/
lemma toB2Formula_def (φ : BooleanCircuit.Formula α) : toB2Formula φ = match φ with
    | .bot => .bot
    | .top => .top
    | .var x => .var x
    | .compl φ₁ => .unary Bool.not (toB2Formula φ₁)
    | .inf φ₁ φ₂ => .gate Bool.and (toB2Formula φ₁) (toB2Formula φ₂)
    | .sup φ₁ φ₂ => .gate Bool.or (toB2Formula φ₁) (toB2Formula φ₂) := by
  cases φ <;> rfl

@[simp, grind =] lemma eval_toB2Formula (φ : BooleanCircuit.Formula α) (v : α → Bool) :
    (toB2Formula φ).eval v = φ.eval v := by
  induction φ <;> simp [toB2Formula, *]

@[simp, grind =] lemma leafSize_toB2Formula (φ : BooleanCircuit.Formula α) :
    (toB2Formula φ).leafSize = φ.leafSize := by
  induction φ <;> simp [toB2Formula, *]

@[simp, grind =] lemma gateSize_toB2Formula (φ : BooleanCircuit.Formula α) :
    (toB2Formula φ).gateSize = φ.gateSize := by
  induction φ <;> simp [toB2Formula, *]

@[simp, grind =] lemma depth_toB2Formula (φ : BooleanCircuit.Formula α) :
    (toB2Formula φ).depth = φ.depth := by
  induction φ <;> simp [toB2Formula, *]

lemma computes_toB2Formula_iff {φ : BooleanCircuit.Formula α} {f : (α → Bool) → Bool} :
    (toB2Formula φ).Computes f ↔ φ.Computes f := by
  simp only [B2Formula.computes_iff, Formula.computes_iff, eval_toB2Formula]

/-- Minimum De Morgan ($U_2$) formula leaf size $L_{U_2}(f)$ of `f : (α → Bool) → Bool`. -/
@[expose] noncomputable def minU2LeafSize (f : (α → Bool) → Bool) : ℕ :=
  sInf {L | ∃ φ : BooleanCircuit.Formula α, φ.Computes f ∧ φ.leafSize = L}

/-- Definitional unfolding of `minU2LeafSize`. -/
lemma minU2LeafSize_def (f : (α → Bool) → Bool) :
    minU2LeafSize f =
      sInf {L | ∃ φ : BooleanCircuit.Formula α, φ.Computes f ∧ φ.leafSize = L} := rfl

/-- Minimum full binary-basis ($B_2$) formula leaf size $L_{B_2}(f)$ of `f : (α → Bool) → Bool`. -/
@[expose] noncomputable def minB2LeafSize (f : (α → Bool) → Bool) : ℕ :=
  sInf {L | ∃ φ : B2Formula α, φ.Computes f ∧ φ.leafSize = L}

/-- Definitional unfolding of `minB2LeafSize`. -/
lemma minB2LeafSize_def (f : (α → Bool) → Bool) :
    minB2LeafSize f =
      sInf {L | ∃ φ : B2Formula α, φ.Computes f ∧ φ.leafSize = L} := rfl

lemma minU2LeafSize_le {f : (α → Bool) → Bool} {φ : BooleanCircuit.Formula α}
    (hφ : φ.Computes f) : minU2LeafSize f ≤ φ.leafSize :=
  Nat.sInf_le ⟨φ, hφ, rfl⟩

lemma minB2LeafSize_le {f : (α → Bool) → Bool} {φ : B2Formula α}
    (hφ : φ.Computes f) : minB2LeafSize f ≤ φ.leafSize :=
  Nat.sInf_le ⟨φ, hφ, rfl⟩

/-- Every Boolean function on a finite variable type is computed by a De Morgan formula. -/
theorem exists_formula_computes [Finite α] (f : (α → Bool) → Bool) :
    ∃ φ : BooleanCircuit.Formula α, φ.Computes f := by
  have := Fintype.ofFinite α
  let e := Fintype.equivFin α
  refine ⟨(shannonFormula (fun u ↦ f (u ∘ e))).mapInput e.symm, fun v ↦ ?_⟩
  simp only [Formula.eval_mapInput, eval_shannonFormula]
  congr 1; funext x; simp [e]

/-- Every Boolean function on a finite variable type is computed by a $B_2$ formula. -/
theorem exists_b2Formula_computes [Finite α] (f : (α → Bool) → Bool) :
    ∃ φ : B2Formula α, φ.Computes f :=
  let ⟨φ, hφ⟩ := exists_formula_computes f
  ⟨toB2Formula φ, computes_toB2Formula_iff.mpr hφ⟩

/-- Over a finite variable type, `minU2LeafSize f` is attained by a De Morgan formula computing
`f`. -/
theorem exists_minU2LeafSize_eq [Finite α] (f : (α → Bool) → Bool) :
    ∃ φ : BooleanCircuit.Formula α, φ.Computes f ∧ φ.leafSize = minU2LeafSize f := by
  obtain ⟨φ, hφ⟩ := exists_formula_computes f
  have hne : {L | ∃ ψ : BooleanCircuit.Formula α, ψ.Computes f ∧ ψ.leafSize = L}.Nonempty :=
    ⟨φ.leafSize, φ, hφ, rfl⟩
  exact Nat.sInf_mem hne

/-- Over a finite variable type, `minB2LeafSize f` is attained by a $B_2$ formula computing `f`. -/
theorem exists_minB2LeafSize_eq [Finite α] (f : (α → Bool) → Bool) :
    ∃ φ : B2Formula α, φ.Computes f ∧ φ.leafSize = minB2LeafSize f := by
  obtain ⟨φ, hφ⟩ := exists_b2Formula_computes f
  have hne : {L | ∃ ψ : B2Formula α, ψ.Computes f ∧ ψ.leafSize = L}.Nonempty :=
    ⟨φ.leafSize, φ, hφ, rfl⟩
  exact Nat.sInf_mem hne

lemma one_le_minU2LeafSize [Finite α] (f : (α → Bool) → Bool) : 1 ≤ minU2LeafSize f := by
  obtain ⟨φ, _, hL⟩ := exists_minU2LeafSize_eq f
  rw [← hL]; exact φ.one_le_leafSize

lemma one_le_minB2LeafSize [Finite α] (f : (α → Bool) → Bool) : 1 ≤ minB2LeafSize f := by
  obtain ⟨φ, _, hL⟩ := exists_minB2LeafSize_eq f
  rw [← hL]; exact φ.one_le_leafSize

lemma le_minU2LeafSize_iff [Finite α] {f : (α → Bool) → Bool} {k : ℕ} :
    k ≤ minU2LeafSize f ↔ ∀ φ : BooleanCircuit.Formula α, φ.Computes f → k ≤ φ.leafSize := by
  refine ⟨fun h φ hφ ↦ le_trans h (minU2LeafSize_le hφ), fun h ↦ ?_⟩
  obtain ⟨φ, hφ, hL⟩ := exists_minU2LeafSize_eq f
  rw [← hL]; exact h φ hφ

lemma le_minB2LeafSize_iff [Finite α] {f : (α → Bool) → Bool} {k : ℕ} :
    k ≤ minB2LeafSize f ↔ ∀ φ : B2Formula α, φ.Computes f → k ≤ φ.leafSize := by
  refine ⟨fun h φ hφ ↦ le_trans h (minB2LeafSize_le hφ), fun h ↦ ?_⟩
  obtain ⟨φ, hφ, hL⟩ := exists_minB2LeafSize_eq f
  rw [← hL]; exact h φ hφ

/-- Since $U_2 \subseteq B_2$, $L_{B_2}(f) \le L_{U_2}(f)$ for every Boolean function on a finite
variable type. -/
theorem minB2LeafSize_le_minU2LeafSize [Finite α] (f : (α → Bool) → Bool) :
    minB2LeafSize f ≤ minU2LeafSize f := by
  obtain ⟨φ, hφ, hL⟩ := exists_minU2LeafSize_eq f
  rw [← hL, ← leafSize_toB2Formula φ]
  exact minB2LeafSize_le (computes_toB2Formula_iff.mpr hφ)

end EmbeddingAndMinComplexity

/-! ### Gate-by-Gate $U_2$ Replacement of Arbitrary Binary Connectives -/

section GateReplacement

variable {α : Type*}

/-- Realizes a unary Boolean function `u : Bool → Bool` applied to a De Morgan formula `ψ` with zero
extra leaves and at most `+1` syntactic depth. -/
@[expose] def u2Unary (u : Bool → Bool) (ψ : BooleanCircuit.Formula α) :
    BooleanCircuit.Formula α :=
  match u false, u true with
  | false, false => .bot
  | false, true => ψ
  | true, false => .compl ψ
  | true, true => .top

@[simp, grind =] lemma eval_u2Unary (u : Bool → Bool) (ψ : BooleanCircuit.Formula α)
    (v : α → Bool) : (u2Unary u ψ).eval v = u (ψ.eval v) := by
  unfold u2Unary
  cases h0 : u false <;> cases h1 : u true <;> cases hψ : ψ.eval v <;> simp [h0, h1, hψ]

lemma leafSize_u2Unary_le (u : Bool → Bool) (ψ : BooleanCircuit.Formula α) :
    (u2Unary u ψ).leafSize ≤ ψ.leafSize := by
  unfold u2Unary
  cases u false <;> cases u true <;> simp [Formula.one_le_leafSize]

lemma depth_u2Unary_le (u : Bool → Bool) (ψ : BooleanCircuit.Formula α) :
    (u2Unary u ψ).depth ≤ ψ.depth + 1 := by
  unfold u2Unary
  cases u false <;> cases u true <;> simp

/-- Uniform De Morgan multiplexer realization of any binary Boolean connective
`op : Bool → Bool → Bool` on subformulas `ψ₁, ψ₂ : BooleanCircuit.Formula α`:
`(ψ₁ ∧ u₂(op true, ψ₂)) ∨ (¬ψ₁ ∧ u₂(op false, ψ₂))`. -/
@[expose] def b2GateToU2 (op : Bool → Bool → Bool) (ψ₁ ψ₂ : BooleanCircuit.Formula α) :
    BooleanCircuit.Formula α :=
  .sup (.inf ψ₁ (u2Unary (op true) ψ₂)) (.inf (.compl ψ₁) (u2Unary (op false) ψ₂))

/-- Definitional unfolding of `b2GateToU2`. -/
lemma b2GateToU2_def (op : Bool → Bool → Bool) (ψ₁ ψ₂ : BooleanCircuit.Formula α) :
    b2GateToU2 op ψ₁ ψ₂ =
      .sup (.inf ψ₁ (u2Unary (op true) ψ₂)) (.inf (.compl ψ₁) (u2Unary (op false) ψ₂)) := rfl

@[simp, grind =] lemma eval_b2GateToU2 (op : Bool → Bool → Bool)
    (ψ₁ ψ₂ : BooleanCircuit.Formula α) (v : α → Bool) :
    (b2GateToU2 op ψ₁ ψ₂).eval v = op (ψ₁.eval v) (ψ₂.eval v) := by
  unfold b2GateToU2
  cases h1 : ψ₁.eval v <;> simp [h1]

lemma leafSize_b2GateToU2_le (op : Bool → Bool → Bool) (ψ₁ ψ₂ : BooleanCircuit.Formula α) :
    (b2GateToU2 op ψ₁ ψ₂).leafSize ≤ 2 * ψ₁.leafSize + 2 * ψ₂.leafSize := by
  unfold b2GateToU2
  have h1 := leafSize_u2Unary_le (op true) ψ₂
  have h2 := leafSize_u2Unary_le (op false) ψ₂
  simp only [Formula.leafSize_sup, Formula.leafSize_inf, Formula.leafSize_compl]
  omega

lemma depth_b2GateToU2_le (op : Bool → Bool → Bool) (ψ₁ ψ₂ : BooleanCircuit.Formula α) :
    (b2GateToU2 op ψ₁ ψ₂).depth ≤ max ψ₁.depth ψ₂.depth + 3 := by
  unfold b2GateToU2
  have h1 := depth_u2Unary_le (op true) ψ₂
  have h2 := depth_u2Unary_le (op false) ψ₂
  simp only [Formula.depth_sup, Formula.depth_inf, Formula.depth_compl]
  omega

/-- Direct gate-by-gate compilation of a `B2Formula α` into an equivalent De Morgan formula
`BooleanCircuit.Formula α`. -/
@[expose] def B2Formula.toU2Direct : B2Formula α → BooleanCircuit.Formula α
  | .bot => .bot
  | .top => .top
  | .var x => .var x
  | .unary u φ => u2Unary u φ.toU2Direct
  | .gate op φ₁ φ₂ => b2GateToU2 op φ₁.toU2Direct φ₂.toU2Direct

@[simp, grind =] lemma B2Formula.toU2Direct_bot :
    (B2Formula.bot : B2Formula α).toU2Direct = .bot := rfl

@[simp, grind =] lemma B2Formula.toU2Direct_top :
    (B2Formula.top : B2Formula α).toU2Direct = .top := rfl

@[simp, grind =] lemma B2Formula.toU2Direct_var (x : α) :
    (B2Formula.var x).toU2Direct = .var x := rfl

@[simp, grind =] lemma B2Formula.toU2Direct_unary (u : Bool → Bool) (φ : B2Formula α) :
    (φ.unary u).toU2Direct = u2Unary u φ.toU2Direct := rfl

/-- Evaluation invariance of gate-by-gate $U_2$ compilation. -/
@[simp, grind =] theorem B2Formula.eval_toU2Direct (φ : B2Formula α) (v : α → Bool) :
    φ.toU2Direct.eval v = φ.eval v := by
  induction φ <;> simp [B2Formula.toU2Direct, *]

/-- Direct gate-by-gate compilation multiplies syntactic depth by at most `3`. -/
theorem B2Formula.depth_toU2Direct_le (φ : B2Formula α) :
    φ.toU2Direct.depth ≤ 3 * φ.depth := by
  induction φ with
  | bot | top | var => simp [toU2Direct]
  | unary u φ ih =>
    have h := depth_u2Unary_le u φ.toU2Direct
    simp only [toU2Direct, depth_unary]; omega
  | gate op φ₁ φ₂ ih₁ ih₂ =>
    have h := depth_b2GateToU2_le op φ₁.toU2Direct φ₂.toU2Direct
    simp only [toU2Direct, depth_gate]
    omega

/-- Direct gate-by-gate compilation of a depth-$d$ `B2Formula` has De Morgan leaf size at most
`4 ^ d`. -/
theorem B2Formula.leafSize_toU2Direct_le (φ : B2Formula α) :
    φ.toU2Direct.leafSize ≤ 4 ^ φ.depth := by
  induction φ with
  | bot | top | var => simp [toU2Direct]
  | unary u φ ih =>
    have h := leafSize_u2Unary_le u φ.toU2Direct
    have hpow : 4 ^ φ.depth ≤ 4 ^ (φ.depth + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    simp only [toU2Direct, depth_unary]; omega
  | gate op φ₁ φ₂ ih₁ ih₂ =>
    have h := leafSize_b2GateToU2_le op φ₁.toU2Direct φ₂.toU2Direct
    have h1 : 4 ^ φ₁.depth ≤ 4 ^ max φ₁.depth φ₂.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have h2 : 4 ^ φ₂.depth ≤ 4 ^ max φ₁.depth φ₂.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    have hpow : 4 ^ (max φ₁.depth φ₂.depth + 1) = 4 * 4 ^ max φ₁.depth φ₂.depth := by
      rw [pow_succ']
    simp only [toU2Direct, depth_gate, hpow]
    omega

end GateReplacement

/-! ### Balanced $B_2$ Parity Formula and Quadratic Separation Against $U_2$ -/

section ParitySeparation

private lemma bool_xor_decide_odd_add {a b : ℕ} :
    Bool.xor (decide (Odd a)) (decide (Odd b)) = decide (Odd (a + b)) := by
  by_cases ha : Odd a <;> by_cases hb : Odd b
  · have h : ¬ Odd (a + b) := by
      rw [Nat.odd_add]; exact fun iff_h ↦ Nat.not_even_iff_odd.mpr hb (iff_h.mp ha)
    simp [ha, hb, h]
  · have h : Odd (a + b) := by
      rw [Nat.odd_add]; exact ⟨fun _ ↦ Nat.not_odd_iff_even.mp hb, fun _ ↦ ha⟩
    simp [ha, hb, h]
  · have h : Odd (a + b) := by
      rw [Nat.odd_add]
      exact ⟨fun h' ↦ absurd h' ha, fun h' ↦ absurd h' (Nat.not_even_iff_odd.mpr hb)⟩
    simp [ha, hb, h]
  · have h : ¬ Odd (a + b) := by
      rw [Nat.odd_add]; exact fun iff_h ↦ ha (iff_h.mpr (Nat.not_odd_iff_even.mp hb))
    simp [ha, hb, h]

/-- Recursive balanced binary tree of $B_2$ `XOR` gates computing the parity of the contiguous
block `[o, o + m)` inside `Fin n` (`m ≥ 1`). -/
private def parityB2Tree {n : ℕ} : (o m : ℕ) → 1 ≤ m → o + m ≤ n → B2Formula (Fin n)
  | o, 1, _, h => .var ⟨o, h⟩
  | o, m + 2, _, h =>
    let k := (m + 2) / 2
    let r := (m + 2) - k
    .xor (parityB2Tree o k (by omega) (by omega))
      (parityB2Tree (o + k) r (by omega) (by omega))

private lemma leafSize_parityB2Tree {n : ℕ} (o m : ℕ) (hm : 1 ≤ m) (h : o + m ≤ n) :
    (parityB2Tree o m hm h).leafSize = m := by
  induction m using Nat.strong_induction_on generalizing o with
  | ind m ih =>
    match m with
    | 0 => omega
    | 1 => simp [parityB2Tree]
    | m + 2 =>
      unfold parityB2Tree
      simp only [B2Formula.leafSize_xor]
      rw [ih ((m + 2) / 2) (by omega), ih (m + 2 - (m + 2) / 2) (by omega)]
      omega

private lemma eval_parityB2Tree {n : ℕ} (o m : ℕ) (hm : 1 ≤ m) (h : o + m ≤ n)
    (v : Fin n → Bool) :
    (parityB2Tree o m hm h).eval v =
      decide (Odd (∑ i ∈ Finset.Ico o (o + m),
        if hi : i < n then if v ⟨i, hi⟩ then 1 else 0 else 0)) := by
  induction m using Nat.strong_induction_on generalizing o with
  | ind m ih =>
    match m with
    | 0 => omega
    | 1 =>
      simp only [parityB2Tree, B2Formula.eval_var]
      have hico : Finset.Ico o (o + 1) = {o} := Nat.Ico_succ_singleton o
      have ho : o < n := by omega
      rw [hico, Finset.sum_singleton]
      simp only [ho, ↓reduceDIte]
      cases v ⟨o, ho⟩ <;> decide
    | m + 2 =>
      unfold parityB2Tree
      simp only [B2Formula.eval_xor]
      set k := (m + 2) / 2
      set r := (m + 2) - k
      rw [ih k (by omega) o (by omega) (by omega),
        ih r (by omega) (o + k) (by omega) (by omega)]
      rw [bool_xor_decide_odd_add]
      have hsplit :
          Finset.Ico o (o + (m + 2)) = Finset.Ico o (o + k) ∪ Finset.Ico (o + k) (o + k + r) := by
        have hk1 : o ≤ o + k := by omega
        have hk2 : o + k ≤ o + (m + 2) := by omega
        have hkr : o + k + r = o + (m + 2) := by omega
        rw [hkr, Finset.Ico_union_Ico_eq_Ico hk1 hk2]
      rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive o (o + k) (o + k + r))]

private lemma depth_parityB2Tree_le {n : ℕ} (o m : ℕ) (hm : 1 ≤ m) (h : o + m ≤ n) :
    (parityB2Tree o m hm h).depth ≤ Nat.clog 2 m := by
  induction m using Nat.strong_induction_on generalizing o with
  | ind m ih =>
    match m with
    | 0 => omega
    | 1 => simp [parityB2Tree]
    | m + 2 =>
      unfold parityB2Tree
      simp only [B2Formula.xor, B2Formula.depth_gate]
      have hk_le : (m + 2) / 2 ≤ m + 2 - (m + 2) / 2 := by omega
      have ih1 := ih ((m + 2) / 2) (by omega) o (by omega) (by omega)
      have ih2 := ih (m + 2 - (m + 2) / 2) (by omega) (o + (m + 2) / 2) (by omega) (by omega)
      have hclog_k : Nat.clog 2 ((m + 2) / 2) ≤ Nat.clog 2 (m + 2 - (m + 2) / 2) :=
        Nat.clog_mono_right 2 hk_le
      have hclog_r : Nat.clog 2 (m + 2 - (m + 2) / 2) + 1 ≤ Nat.clog 2 (m + 2) := by
        have hr_le : m + 2 - (m + 2) / 2 ≤ (m + 2 + 1) / 2 := by omega
        have hlog : Nat.clog 2 (m + 2) = Nat.clog 2 ((m + 2 + 1) / 2) + 1 :=
          Nat.clog_of_one_lt (by decide) (by omega)
        rw [hlog]
        exact Nat.add_le_add_right (Nat.clog_mono_right 2 hr_le) 1
      omega

/-- Explicit balanced `B2Formula (Fin n)` computing $n$-variable parity `parityFunc` with leaf
size `n` (for `n ≥ 1`, and `1` at `n = 0`) and depth `Nat.clog 2 n`. -/
def parityB2Formula (n : ℕ) : B2Formula (Fin n) :=
  match n with
  | 0 => .bot
  | m + 1 => parityB2Tree 0 (m + 1) (by omega) (by omega)

/-- `parityB2Formula n` computes `parityFunc` on `Fin n → Bool`. -/
theorem computes_parityB2Formula (n : ℕ) :
    (parityB2Formula n).Computes (parityFunc (α := Fin n)) := by
  intro v
  match n with
  | 0 =>
    simp only [parityB2Formula, B2Formula.eval_bot]
    rw [parityFunc_def]
    have hhw : hammingWeight v = 0 := by
      rw [hammingWeight_def]
      simp
    rw [hhw]; decide
  | m + 1 =>
    simp only [parityB2Formula]
    rw [eval_parityB2Tree 0 (m + 1) (by omega) (by omega) v, parityFunc_def]
    congr 1
    have hsum : (∑ i ∈ Finset.Ico 0 (0 + (m + 1)),
        if hi : i < m + 1 then if v ⟨i, hi⟩ then 1 else 0 else 0) = hammingWeight v := by
      rw [Nat.zero_add, Nat.Ico_zero_eq_range]
      have hfin := Finset.sum_fin_eq_sum_range (fun j : Fin (m + 1) ↦ if v j then (1 : ℕ) else 0)
      rw [← hfin, hammingWeight_def, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hsum]

/-- For every `n ≥ 1`, `(parityB2Formula n).leafSize = n`. -/
@[simp, grind =] theorem leafSize_parityB2Formula {n : ℕ} (hn : 1 ≤ n) :
    (parityB2Formula n).leafSize = n := by
  cases n with
  | zero => omega
  | succ m => exact leafSize_parityB2Tree 0 (m + 1) (by omega) (by omega)

/-- Depth of `parityB2Formula n` is at most `Nat.clog 2 n`. -/
theorem depth_parityB2Formula_le (n : ℕ) :
    (parityB2Formula n).depth ≤ Nat.clog 2 n := by
  cases n with
  | zero => simp [parityB2Formula]
  | succ m => exact depth_parityB2Tree_le 0 (m + 1) (by omega) (by omega)

/-- Exact depth of `parityB2Formula n`: `(parityB2Formula n).depth = Nat.clog 2 n`. -/
@[simp, grind =] theorem depth_parityB2Formula (n : ℕ) :
    (parityB2Formula n).depth = Nat.clog 2 n := by
  cases n with
  | zero => simp [parityB2Formula]
  | succ m =>
    have h1 : m + 1 ≤ 2 ^ (parityB2Formula (m + 1)).depth := by
      calc m + 1 = (parityB2Formula (m + 1)).leafSize :=
          (leafSize_parityB2Formula (Nat.succ_pos m)).symm
        _ ≤ 2 ^ (parityB2Formula (m + 1)).depth :=
          (parityB2Formula (m + 1)).leafSize_le_two_pow_depth
    exact Nat.le_antisymm (depth_parityB2Formula_le (m + 1)) (Nat.clog_le_of_le_pow h1)

/-- Over $B_2$, $n$-variable parity (`n ≥ 1`) has leaf size at most `n`. -/
theorem minB2LeafSize_parity_le {n : ℕ} (hn : 1 ≤ n) :
    minB2LeafSize (parityFunc (α := Fin n)) ≤ n := by
  simpa [leafSize_parityB2Formula hn] using minB2LeafSize_le (computes_parityB2Formula n)

/-- **Quadratic $U_2$ vs. $B_2$ separation on parity**: for every `n ≥ 1`, $n$-variable parity
has a $B_2$ formula of leaf size `n` (so `L_{B_2}(PARITY_n) ≤ n`), while every De Morgan ($U_2$)
formula computing it has leaf size at least `n ^ 2` (so `n ^ 2 ≤ L_{U_2}(PARITY_n)`), witnessing
`L_{U_2}(PARITY_n) ≥ (L_{B_2}(PARITY_n)) ^ 2`. -/
theorem parity_u2_vs_b2_separation {n : ℕ} (hn : 1 ≤ n) :
    minB2LeafSize (parityFunc (α := Fin n)) ≤ n ∧
      n ^ 2 ≤ minU2LeafSize (parityFunc (α := Fin n)) ∧
      (minB2LeafSize (parityFunc (α := Fin n))) ^ 2 ≤
        minU2LeafSize (parityFunc (α := Fin n)) := by
  have hb2 : minB2LeafSize (parityFunc (α := Fin n)) ≤ n := minB2LeafSize_parity_le hn
  have hu2 : n ^ 2 ≤ minU2LeafSize (parityFunc (α := Fin n)) := by
    rw [le_minU2LeafSize_iff]
    intro φ hφ
    simpa using parity_formula_leafSize_lower_bound hφ
  exact ⟨hb2, hu2, le_trans (Nat.pow_le_pow_left hb2 2) hu2⟩

end ParitySeparation

end PaperLib.Computability
