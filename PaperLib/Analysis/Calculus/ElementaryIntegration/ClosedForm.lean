/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Closed-Form Real Expressions, Straight-Line Evaluation, and AST Serialization

Syntax, real-valued evaluation, structural size, the rational-logarithmic-arctangent fragment
(`IsRatLogArctan`), straight-line program evaluation (`evalStraightLine`), and lossless prefix-code
AST serialization (`encode` / `decode?`) for closed-form real elementary expressions built from
constants, variables, arithmetic, square roots, logarithms, arctangents, sines, and cosines.

## Main declarations

* `PaperLib.ElementaryIntegration.ClosedFormExpr`: inductive syntax tree for closed-form
  expressions.
* `PaperLib.ElementaryIntegration.ClosedFormExpr.sub`,
  `PaperLib.ElementaryIntegration.ClosedFormExpr.div`,
  `PaperLib.ElementaryIntegration.ClosedFormExpr.powNat`,
  `PaperLib.ElementaryIntegration.ClosedFormExpr.ofPoly`,
  `PaperLib.ElementaryIntegration.ClosedFormExpr.subst`,
  `PaperLib.ElementaryIntegration.ClosedFormExpr.comp₁`: derived algebraic operations, polynomial
  embeddings, and expression substitution.
* `PaperLib.ElementaryIntegration.ClosedFormExpr.eval`,
  `PaperLib.ElementaryIntegration.ClosedFormExpr.eval₁`: environment-indexed and univariate real
  evaluations with full `@[simp]` equations.
* `PaperLib.ElementaryIntegration.ClosedFormExpr.size`,
  `PaperLib.ElementaryIntegration.ClosedFormExpr.IsRatLogArctan`: structural AST size and the
  rational-logarithmic-arctangent fragment omitting `sqrt`, `sin`, and `cos`.
* `PaperLib.ElementaryIntegration.evalStraightLine`,
  `PaperLib.ElementaryIntegration.ClosedFormExpr.VarsLt`,
  `PaperLib.ElementaryIntegration.IsStraightLineProgram`: sequential straight-line evaluation and
  scoping.
* `PaperLib.ElementaryIntegration.ClosedFormExpr.encode`,
  `PaperLib.ElementaryIntegration.ClosedFormExpr.decode?`,
  `PaperLib.ElementaryIntegration.ClosedFormExpr.encode_length`,
  `PaperLib.ElementaryIntegration.ClosedFormExpr.decode?_encode`: prefix AST serialization and
  roundtrip.
* `PaperLib.ElementaryIntegration.hasDerivAt_eval₁_ofPoly`,
  `PaperLib.ElementaryIntegration.continuous_eval₁_ofPoly`: polynomial differentiability and
  continuity.

## References

* Manuel Bronstein, *Symbolic Integration I: Transcendental Functions*, Springer, 1997,
  doi:10.1007/978-3-662-03386-9.
* Walter Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987.
-/

public section

namespace PaperLib.ElementaryIntegration

open Polynomial

/-- Syntax trees for closed-form elementary real expressions built from real constants, indexed
variables, ring/field operations, square roots, logarithms, arctangents, sines, and cosines. -/
inductive ClosedFormExpr : Type where
  | const (c : ℝ)
  | var (idx : ℕ)
  | neg (e : ClosedFormExpr)
  | add (e₁ e₂ : ClosedFormExpr)
  | mul (e₁ e₂ : ClosedFormExpr)
  | inv (e : ClosedFormExpr)
  | sqrt (e : ClosedFormExpr)
  | log (e : ClosedFormExpr)
  | arctan (e : ClosedFormExpr)
  | sin (e : ClosedFormExpr)
  | cos (e : ClosedFormExpr)

instance : Inhabited ClosedFormExpr := ⟨.const 0⟩

namespace ClosedFormExpr

section DerivedConstructors

/-- Difference `e₁ - e₂` in `ClosedFormExpr`. -/
@[expose] def sub (e₁ e₂ : ClosedFormExpr) : ClosedFormExpr := .add e₁ (.neg e₂)

/-- Definitional unfolding of `ClosedFormExpr.sub`. -/
theorem sub_def (e₁ e₂ : ClosedFormExpr) : sub e₁ e₂ = .add e₁ (.neg e₂) := rfl

/-- Quotient `e₁ / e₂` in `ClosedFormExpr`. -/
@[expose] def div (e₁ e₂ : ClosedFormExpr) : ClosedFormExpr := .mul e₁ (.inv e₂)

/-- Definitional unfolding of `ClosedFormExpr.div`. -/
theorem div_def (e₁ e₂ : ClosedFormExpr) : div e₁ e₂ = .mul e₁ (.inv e₂) := rfl

/-- Natural-number power `e ^ n` in `ClosedFormExpr`. -/
@[expose] def powNat (e : ClosedFormExpr) : ℕ → ClosedFormExpr
  | 0 => .const 1
  | n + 1 => .mul (e.powNat n) e

/-- Zeroth power in `ClosedFormExpr`. -/
@[simp, grind =]
theorem powNat_zero (e : ClosedFormExpr) : e.powNat 0 = .const 1 := rfl

/-- Successor power in `ClosedFormExpr`. -/
@[simp, grind =]
theorem powNat_succ (e : ClosedFormExpr) (n : ℕ) :
    e.powNat (n + 1) = .mul (e.powNat n) e := rfl

/-- Recursive helper constructing the prefix sum of `p` up to degree `n`. -/
noncomputable def ofPolyAux (p : Polynomial ℝ) : ℕ → ClosedFormExpr
  | 0 => .const (p.coeff 0)
  | n + 1 => .add (ofPolyAux p n) (.mul (.const (p.coeff (n + 1))) (.powNat (.var 0) (n + 1)))

/-- Embedding of a real polynomial `p : ℝ[X]` into `ClosedFormExpr` in variable `0`. -/
noncomputable def ofPoly (p : Polynomial ℝ) : ClosedFormExpr :=
  ofPolyAux p p.natDegree

/-- Definitional unfolding of `ClosedFormExpr.ofPoly`. -/
theorem ofPoly_def (p : Polynomial ℝ) : ofPoly p = ofPolyAux p p.natDegree := by rfl

/-- Simultaneous variable substitution in `ClosedFormExpr`. -/
@[expose] def subst (σ : ℕ → ClosedFormExpr) : ClosedFormExpr → ClosedFormExpr
  | .const c => .const c
  | .var idx => σ idx
  | .neg e => .neg (e.subst σ)
  | .add e₁ e₂ => .add (e₁.subst σ) (e₂.subst σ)
  | .mul e₁ e₂ => .mul (e₁.subst σ) (e₂.subst σ)
  | .inv e => .inv (e.subst σ)
  | .sqrt e => .sqrt (e.subst σ)
  | .log e => .log (e.subst σ)
  | .arctan e => .arctan (e.subst σ)
  | .sin e => .sin (e.subst σ)
  | .cos e => .cos (e.subst σ)

@[simp] theorem subst_const (σ : ℕ → ClosedFormExpr) (c : ℝ) :
    (const c).subst σ = .const c := rfl

@[simp] theorem subst_var (σ : ℕ → ClosedFormExpr) (idx : ℕ) :
    (var idx).subst σ = σ idx := rfl

@[simp] theorem subst_neg (σ : ℕ → ClosedFormExpr) (e : ClosedFormExpr) :
    (neg e).subst σ = .neg (e.subst σ) := rfl

@[simp] theorem subst_add (σ : ℕ → ClosedFormExpr) (e₁ e₂ : ClosedFormExpr) :
    (add e₁ e₂).subst σ = .add (e₁.subst σ) (e₂.subst σ) := rfl

@[simp] theorem subst_mul (σ : ℕ → ClosedFormExpr) (e₁ e₂ : ClosedFormExpr) :
    (mul e₁ e₂).subst σ = .mul (e₁.subst σ) (e₂.subst σ) := rfl

@[simp] theorem subst_inv (σ : ℕ → ClosedFormExpr) (e : ClosedFormExpr) :
    (inv e).subst σ = .inv (e.subst σ) := rfl

@[simp] theorem subst_sqrt (σ : ℕ → ClosedFormExpr) (e : ClosedFormExpr) :
    (sqrt e).subst σ = .sqrt (e.subst σ) := rfl

@[simp] theorem subst_log (σ : ℕ → ClosedFormExpr) (e : ClosedFormExpr) :
    (log e).subst σ = .log (e.subst σ) := rfl

@[simp] theorem subst_arctan (σ : ℕ → ClosedFormExpr) (e : ClosedFormExpr) :
    (arctan e).subst σ = .arctan (e.subst σ) := rfl

@[simp] theorem subst_sin (σ : ℕ → ClosedFormExpr) (e : ClosedFormExpr) :
    (sin e).subst σ = .sin (e.subst σ) := rfl

@[simp] theorem subst_cos (σ : ℕ → ClosedFormExpr) (e : ClosedFormExpr) :
    (cos e).subst σ = .cos (e.subst σ) := rfl

/-- Univariate expression composition replacing every variable occurrence in `e` by `u`. -/
@[expose] def comp₁ (e u : ClosedFormExpr) : ClosedFormExpr := e.subst (fun _ ↦ u)

/-- Definitional unfolding of `ClosedFormExpr.comp₁`. -/
theorem comp₁_def (e u : ClosedFormExpr) : comp₁ e u = e.subst (fun _ ↦ u) := rfl

end DerivedConstructors

section Evaluation

/-- Environment-indexed real evaluation of a `ClosedFormExpr`. -/
noncomputable def eval (env : ℕ → ℝ) : ClosedFormExpr → ℝ
  | .const c => c
  | .var idx => env idx
  | .neg e => -(e.eval env)
  | .add e₁ e₂ => e₁.eval env + e₂.eval env
  | .mul e₁ e₂ => e₁.eval env * e₂.eval env
  | .inv e => (e.eval env)⁻¹
  | .sqrt e => Real.sqrt (e.eval env)
  | .log e => Real.log (e.eval env)
  | .arctan e => Real.arctan (e.eval env)
  | .sin e => Real.sin (e.eval env)
  | .cos e => Real.cos (e.eval env)

@[simp] theorem eval_const (env : ℕ → ℝ) (c : ℝ) : (const c).eval env = c := by rfl

@[simp] theorem eval_var (env : ℕ → ℝ) (idx : ℕ) : (var idx).eval env = env idx := by rfl

@[simp] theorem eval_neg (env : ℕ → ℝ) (e : ClosedFormExpr) :
    (neg e).eval env = -(e.eval env) := by rfl

@[simp] theorem eval_add (env : ℕ → ℝ) (e₁ e₂ : ClosedFormExpr) :
    (add e₁ e₂).eval env = e₁.eval env + e₂.eval env := by rfl

@[simp] theorem eval_mul (env : ℕ → ℝ) (e₁ e₂ : ClosedFormExpr) :
    (mul e₁ e₂).eval env = e₁.eval env * e₂.eval env := by rfl

@[simp] theorem eval_inv (env : ℕ → ℝ) (e : ClosedFormExpr) :
    (inv e).eval env = (e.eval env)⁻¹ := by rfl

@[simp] theorem eval_sqrt (env : ℕ → ℝ) (e : ClosedFormExpr) :
    (sqrt e).eval env = Real.sqrt (e.eval env) := by rfl

@[simp] theorem eval_log (env : ℕ → ℝ) (e : ClosedFormExpr) :
    (log e).eval env = Real.log (e.eval env) := by rfl

@[simp] theorem eval_arctan (env : ℕ → ℝ) (e : ClosedFormExpr) :
    (arctan e).eval env = Real.arctan (e.eval env) := by rfl

@[simp] theorem eval_sin (env : ℕ → ℝ) (e : ClosedFormExpr) :
    (sin e).eval env = Real.sin (e.eval env) := by rfl

@[simp] theorem eval_cos (env : ℕ → ℝ) (e : ClosedFormExpr) :
    (cos e).eval env = Real.cos (e.eval env) := by rfl

@[simp] theorem eval_sub (env : ℕ → ℝ) (e₁ e₂ : ClosedFormExpr) :
    (sub e₁ e₂).eval env = e₁.eval env - e₂.eval env := by
  simp [sub_def, sub_eq_add_neg]

@[simp] theorem eval_div (env : ℕ → ℝ) (e₁ e₂ : ClosedFormExpr) :
    (div e₁ e₂).eval env = e₁.eval env / e₂.eval env := by
  simp [div_def, div_eq_mul_inv]

@[simp] theorem eval_powNat (env : ℕ → ℝ) (e : ClosedFormExpr) (n : ℕ) :
    (e.powNat n).eval env = (e.eval env) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

private theorem eval_ofPolyAux (p : Polynomial ℝ) (env : ℕ → ℝ) (n : ℕ) :
    (ofPolyAux p n).eval env = ∑ i ∈ Finset.range (n + 1), p.coeff i * (env 0) ^ i := by
  induction n with
  | zero => simp [ofPolyAux]
  | succ n ih =>
    rw [ofPolyAux, eval_add, eval_mul, eval_const, eval_powNat, eval_var, ih,
      ← Finset.sum_range_succ]

@[simp] theorem eval_ofPoly (p : Polynomial ℝ) (env : ℕ → ℝ) :
    (ofPoly p).eval env = p.eval (env 0) := by
  rw [ofPoly_def, eval_ofPolyAux, Polynomial.eval_eq_sum_range]

@[simp] theorem eval_subst (env : ℕ → ℝ) (σ : ℕ → ClosedFormExpr) (e : ClosedFormExpr) :
    (e.subst σ).eval env = e.eval (fun k ↦ (σ k).eval env) := by
  induction e <;> simp [*]

@[simp] theorem eval_comp₁ (env : ℕ → ℝ) (e u : ClosedFormExpr) :
    (e.comp₁ u).eval env = e.eval (fun _ ↦ u.eval env) := by
  simp [comp₁_def]

/-- Univariate real evaluation of a `ClosedFormExpr`, assigning `x` to every variable index. -/
noncomputable def eval₁ (e : ClosedFormExpr) (x : ℝ) : ℝ := e.eval (fun _ ↦ x)

/-- Definitional unfolding of `ClosedFormExpr.eval₁`. -/
theorem eval₁_def (e : ClosedFormExpr) (x : ℝ) : e.eval₁ x = e.eval (fun _ ↦ x) := by rfl

@[simp] theorem eval₁_const (c x : ℝ) : (const c).eval₁ x = c := by rfl

@[simp] theorem eval₁_var (idx : ℕ) (x : ℝ) : (var idx).eval₁ x = x := by rfl

@[simp] theorem eval₁_neg (e : ClosedFormExpr) (x : ℝ) :
    (neg e).eval₁ x = -(e.eval₁ x) := by rfl

@[simp] theorem eval₁_add (e₁ e₂ : ClosedFormExpr) (x : ℝ) :
    (add e₁ e₂).eval₁ x = e₁.eval₁ x + e₂.eval₁ x := by rfl

@[simp] theorem eval₁_mul (e₁ e₂ : ClosedFormExpr) (x : ℝ) :
    (mul e₁ e₂).eval₁ x = e₁.eval₁ x * e₂.eval₁ x := by rfl

@[simp] theorem eval₁_inv (e : ClosedFormExpr) (x : ℝ) :
    (inv e).eval₁ x = (e.eval₁ x)⁻¹ := by rfl

@[simp] theorem eval₁_sqrt (e : ClosedFormExpr) (x : ℝ) :
    (sqrt e).eval₁ x = Real.sqrt (e.eval₁ x) := by rfl

@[simp] theorem eval₁_log (e : ClosedFormExpr) (x : ℝ) :
    (log e).eval₁ x = Real.log (e.eval₁ x) := by rfl

@[simp] theorem eval₁_arctan (e : ClosedFormExpr) (x : ℝ) :
    (arctan e).eval₁ x = Real.arctan (e.eval₁ x) := by rfl

@[simp] theorem eval₁_sin (e : ClosedFormExpr) (x : ℝ) :
    (sin e).eval₁ x = Real.sin (e.eval₁ x) := by rfl

@[simp] theorem eval₁_cos (e : ClosedFormExpr) (x : ℝ) :
    (cos e).eval₁ x = Real.cos (e.eval₁ x) := by rfl

@[simp] theorem eval₁_sub (e₁ e₂ : ClosedFormExpr) (x : ℝ) :
    (sub e₁ e₂).eval₁ x = e₁.eval₁ x - e₂.eval₁ x := by
  simp [eval₁_def]

@[simp] theorem eval₁_div (e₁ e₂ : ClosedFormExpr) (x : ℝ) :
    (div e₁ e₂).eval₁ x = e₁.eval₁ x / e₂.eval₁ x := by
  simp [eval₁_def]

@[simp] theorem eval₁_powNat (e : ClosedFormExpr) (n : ℕ) (x : ℝ) :
    (e.powNat n).eval₁ x = (e.eval₁ x) ^ n := by
  simp [eval₁_def]

@[simp] theorem eval₁_ofPoly (p : Polynomial ℝ) (x : ℝ) :
    (ofPoly p).eval₁ x = p.eval x := by
  simp [eval₁_def]

@[simp] theorem eval₁_comp₁ (e u : ClosedFormExpr) (x : ℝ) :
    (e.comp₁ u).eval₁ x = e.eval₁ (u.eval₁ x) := by
  simp [eval₁_def]

end Evaluation

section SizeAndFragment

/-- Node count (structural AST size) of a `ClosedFormExpr`. -/
@[expose] def size : ClosedFormExpr → ℕ
  | .const _ => 1
  | .var _ => 1
  | .neg e => 1 + e.size
  | .add e₁ e₂ => 1 + e₁.size + e₂.size
  | .mul e₁ e₂ => 1 + e₁.size + e₂.size
  | .inv e => 1 + e.size
  | .sqrt e => 1 + e.size
  | .log e => 1 + e.size
  | .arctan e => 1 + e.size
  | .sin e => 1 + e.size
  | .cos e => 1 + e.size

@[simp] theorem size_const (c : ℝ) : (const c).size = 1 := rfl

@[simp] theorem size_var (idx : ℕ) : (var idx).size = 1 := rfl

@[simp] theorem size_neg (e : ClosedFormExpr) : (neg e).size = 1 + e.size := rfl

@[simp] theorem size_add (e₁ e₂ : ClosedFormExpr) :
    (add e₁ e₂).size = 1 + e₁.size + e₂.size := rfl

@[simp] theorem size_mul (e₁ e₂ : ClosedFormExpr) :
    (mul e₁ e₂).size = 1 + e₁.size + e₂.size := rfl

@[simp] theorem size_inv (e : ClosedFormExpr) : (inv e).size = 1 + e.size := rfl

@[simp] theorem size_sqrt (e : ClosedFormExpr) : (sqrt e).size = 1 + e.size := rfl

@[simp] theorem size_log (e : ClosedFormExpr) : (log e).size = 1 + e.size := rfl

@[simp] theorem size_arctan (e : ClosedFormExpr) : (arctan e).size = 1 + e.size := rfl

@[simp] theorem size_sin (e : ClosedFormExpr) : (sin e).size = 1 + e.size := rfl

@[simp] theorem size_cos (e : ClosedFormExpr) : (cos e).size = 1 + e.size := rfl

@[simp] theorem size_sub (e₁ e₂ : ClosedFormExpr) :
    (sub e₁ e₂).size = 2 + e₁.size + e₂.size := by
  simp [sub_def]; omega

@[simp] theorem size_div (e₁ e₂ : ClosedFormExpr) :
    (div e₁ e₂).size = 2 + e₁.size + e₂.size := by
  simp [div_def]; omega

/-- Every `ClosedFormExpr` has strictly positive AST size. -/
theorem size_pos (e : ClosedFormExpr) : 0 < e.size := by
  cases e <;> simp [size]

/-- Fragment predicate characterizing expressions built strictly from constants, variables,
arithmetic (`neg`, `add`, `mul`, `inv`), logarithms (`log`), and arctangents (`arctan`), with no
`sqrt`, `sin`, or `cos` nodes. -/
@[expose] def IsRatLogArctan : ClosedFormExpr → Prop
  | .const _ => True
  | .var _ => True
  | .neg e => e.IsRatLogArctan
  | .add e₁ e₂ => e₁.IsRatLogArctan ∧ e₂.IsRatLogArctan
  | .mul e₁ e₂ => e₁.IsRatLogArctan ∧ e₂.IsRatLogArctan
  | .inv e => e.IsRatLogArctan
  | .sqrt _ => False
  | .log e => e.IsRatLogArctan
  | .arctan e => e.IsRatLogArctan
  | .sin _ => False
  | .cos _ => False

@[simp, grind =] theorem isRatLogArctan_const (c : ℝ) : (const c).IsRatLogArctan ↔ True :=
  Iff.rfl

@[simp, grind =] theorem isRatLogArctan_var (idx : ℕ) : (var idx).IsRatLogArctan ↔ True :=
  Iff.rfl

@[simp, grind =] theorem isRatLogArctan_neg (e : ClosedFormExpr) :
    (neg e).IsRatLogArctan ↔ e.IsRatLogArctan := Iff.rfl

@[simp, grind =] theorem isRatLogArctan_add (e₁ e₂ : ClosedFormExpr) :
    (add e₁ e₂).IsRatLogArctan ↔ e₁.IsRatLogArctan ∧ e₂.IsRatLogArctan := Iff.rfl

@[simp, grind =] theorem isRatLogArctan_mul (e₁ e₂ : ClosedFormExpr) :
    (mul e₁ e₂).IsRatLogArctan ↔ e₁.IsRatLogArctan ∧ e₂.IsRatLogArctan := Iff.rfl

@[simp, grind =] theorem isRatLogArctan_inv (e : ClosedFormExpr) :
    (inv e).IsRatLogArctan ↔ e.IsRatLogArctan := Iff.rfl

@[simp, grind =] theorem isRatLogArctan_sqrt (e : ClosedFormExpr) :
    (sqrt e).IsRatLogArctan ↔ False := Iff.rfl

@[simp, grind =] theorem isRatLogArctan_log (e : ClosedFormExpr) :
    (log e).IsRatLogArctan ↔ e.IsRatLogArctan := Iff.rfl

@[simp, grind =] theorem isRatLogArctan_arctan (e : ClosedFormExpr) :
    (arctan e).IsRatLogArctan ↔ e.IsRatLogArctan := Iff.rfl

@[simp, grind =] theorem isRatLogArctan_sin (e : ClosedFormExpr) :
    (sin e).IsRatLogArctan ↔ False := Iff.rfl

@[simp, grind =] theorem isRatLogArctan_cos (e : ClosedFormExpr) :
    (cos e).IsRatLogArctan ↔ False := Iff.rfl

@[simp] theorem isRatLogArctan_sub (e₁ e₂ : ClosedFormExpr) :
    (sub e₁ e₂).IsRatLogArctan ↔ e₁.IsRatLogArctan ∧ e₂.IsRatLogArctan := by
  simp [sub_def]

@[simp] theorem isRatLogArctan_div (e₁ e₂ : ClosedFormExpr) :
    (div e₁ e₂).IsRatLogArctan ↔ e₁.IsRatLogArctan ∧ e₂.IsRatLogArctan := by
  simp [div_def]

/-- Natural-number powers preserve membership in `IsRatLogArctan`. -/
theorem isRatLogArctan_powNat {e : ClosedFormExpr} (he : e.IsRatLogArctan) (n : ℕ) :
    (e.powNat n).IsRatLogArctan := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, he]

private theorem isRatLogArctan_ofPolyAux (p : Polynomial ℝ) (n : ℕ) :
    (ofPolyAux p n).IsRatLogArctan := by
  induction n with
  | zero => simp [ofPolyAux]
  | succ n ih => simp [ofPolyAux, ih, isRatLogArctan_powNat]

@[simp] theorem isRatLogArctan_ofPoly (p : Polynomial ℝ) : (ofPoly p).IsRatLogArctan :=
  isRatLogArctan_ofPolyAux p p.natDegree

/-- Univariate composition preserves membership in `IsRatLogArctan`. -/
theorem isRatLogArctan_comp₁ {e u : ClosedFormExpr} (he : e.IsRatLogArctan)
    (hu : u.IsRatLogArctan) : (e.comp₁ u).IsRatLogArctan := by
  induction e <;> simp_all [comp₁_def]

end SizeAndFragment

section StraightLine

/-- Well-scopedness predicate `VarsLt n e` asserting that every variable reference `var k`
occurring inside `e` satisfies `k < n`. -/
@[expose] def VarsLt (n : ℕ) : ClosedFormExpr → Prop
  | .const _ => True
  | .var k => k < n
  | .neg e => e.VarsLt n
  | .add e₁ e₂ => e₁.VarsLt n ∧ e₂.VarsLt n
  | .mul e₁ e₂ => e₁.VarsLt n ∧ e₂.VarsLt n
  | .inv e => e.VarsLt n
  | .sqrt e => e.VarsLt n
  | .log e => e.VarsLt n
  | .arctan e => e.VarsLt n
  | .sin e => e.VarsLt n
  | .cos e => e.VarsLt n

@[simp, grind =] theorem varsLt_const (n : ℕ) (c : ℝ) : (const c).VarsLt n ↔ True := Iff.rfl

@[simp, grind =] theorem varsLt_var (n k : ℕ) : (var k).VarsLt n ↔ k < n := Iff.rfl

@[simp, grind =] theorem varsLt_neg (n : ℕ) (e : ClosedFormExpr) :
    (neg e).VarsLt n ↔ e.VarsLt n := Iff.rfl

@[simp, grind =] theorem varsLt_add (n : ℕ) (e₁ e₂ : ClosedFormExpr) :
    (add e₁ e₂).VarsLt n ↔ e₁.VarsLt n ∧ e₂.VarsLt n := Iff.rfl

@[simp, grind =] theorem varsLt_mul (n : ℕ) (e₁ e₂ : ClosedFormExpr) :
    (mul e₁ e₂).VarsLt n ↔ e₁.VarsLt n ∧ e₂.VarsLt n := Iff.rfl

@[simp, grind =] theorem varsLt_inv (n : ℕ) (e : ClosedFormExpr) :
    (inv e).VarsLt n ↔ e.VarsLt n := Iff.rfl

@[simp, grind =] theorem varsLt_sqrt (n : ℕ) (e : ClosedFormExpr) :
    (sqrt e).VarsLt n ↔ e.VarsLt n := Iff.rfl

@[simp, grind =] theorem varsLt_log (n : ℕ) (e : ClosedFormExpr) :
    (log e).VarsLt n ↔ e.VarsLt n := Iff.rfl

@[simp, grind =] theorem varsLt_arctan (n : ℕ) (e : ClosedFormExpr) :
    (arctan e).VarsLt n ↔ e.VarsLt n := Iff.rfl

@[simp, grind =] theorem varsLt_sin (n : ℕ) (e : ClosedFormExpr) :
    (sin e).VarsLt n ↔ e.VarsLt n := Iff.rfl

@[simp, grind =] theorem varsLt_cos (n : ℕ) (e : ClosedFormExpr) :
    (cos e).VarsLt n ↔ e.VarsLt n := Iff.rfl

/-- Evaluation of an expression with `VarsLt n e` depends only on `env k` for `k < n`. -/
theorem eval_congr_of_varsLt {n : ℕ} {e : ClosedFormExpr} (he : e.VarsLt n)
    {env₁ env₂ : ℕ → ℝ} (henv : ∀ k < n, env₁ k = env₂ k) :
    e.eval env₁ = e.eval env₂ := by
  induction e with
  | const c => rfl
  | var k => exact henv k he
  | neg e ih => simp [ih he]
  | add e₁ e₂ ih₁ ih₂ => simp [ih₁ he.1, ih₂ he.2]
  | mul e₁ e₂ ih₁ ih₂ => simp [ih₁ he.1, ih₂ he.2]
  | inv e ih => simp [ih he]
  | sqrt e ih => simp [ih he]
  | log e ih => simp [ih he]
  | arctan e ih => simp [ih he]
  | sin e ih => simp [ih he]
  | cos e ih => simp [ih he]

end StraightLine

end ClosedFormExpr

/-- Well-scopedness of a straight-line program `prog : List ClosedFormExpr`: every step `i`
references only earlier steps `k < i`. -/
@[expose] def IsStraightLineProgram (prog : List ClosedFormExpr) : Prop :=
  ∀ (i : ℕ) (hi : i < prog.length), prog[i].VarsLt i

/-- Definitional unfolding of `IsStraightLineProgram`. -/
theorem isStraightLineProgram_def (prog : List ClosedFormExpr) :
    IsStraightLineProgram prog = ∀ (i : ℕ) (hi : i < prog.length), prog[i].VarsLt i := rfl

/-- Auxiliary straight-line evaluator carrying the prefix list `acc` of previously computed values,
where variable index `k < acc.length` reads `acc[k]` and out-of-range indices read `0`. -/
noncomputable def evalStraightLineAux (acc : List ℝ) : List ClosedFormExpr → List ℝ
  | [] => acc
  | e :: rest => evalStraightLineAux (acc ++ [e.eval (fun k ↦ acc.getD k 0)]) rest

/-- Sequential straight-line evaluation of a list of `ClosedFormExpr` steps, where step `i`
evaluates `prog[i]` with variable `k < i` bound to the output of step `k` (and `0` for `k ≥ i`).
-/
noncomputable def evalStraightLine (prog : List ClosedFormExpr) : List ℝ :=
  evalStraightLineAux [] prog

/-- Definitional unfolding of `evalStraightLine`. -/
theorem evalStraightLine_def (prog : List ClosedFormExpr) :
    evalStraightLine prog = evalStraightLineAux [] prog := by rfl

@[simp] theorem evalStraightLineAux_nil (acc : List ℝ) :
    evalStraightLineAux acc [] = acc := by rfl

@[simp] theorem evalStraightLineAux_cons (acc : List ℝ) (e : ClosedFormExpr)
    (rest : List ClosedFormExpr) :
    evalStraightLineAux acc (e :: rest) =
      evalStraightLineAux (acc ++ [e.eval (fun k ↦ acc.getD k 0)]) rest := by rfl

@[simp] theorem evalStraightLine_nil : evalStraightLine [] = [] := by
  simp [evalStraightLine_def]

private theorem length_evalStraightLineAux (acc : List ℝ) (prog : List ClosedFormExpr) :
    (evalStraightLineAux acc prog).length = acc.length + prog.length := by
  induction prog generalizing acc with
  | nil => simp [evalStraightLineAux]
  | cons e rest ih =>
    simp only [evalStraightLineAux, ih, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Straight-line evaluation preserves list length. -/
@[simp] theorem length_evalStraightLine (prog : List ClosedFormExpr) :
    (evalStraightLine prog).length = prog.length := by
  simp [evalStraightLine_def, length_evalStraightLineAux]

private theorem getElem_evalStraightLineAux_prefix (acc : List ℝ) (prog : List ClosedFormExpr)
    {i : ℕ} (hi : i < acc.length) :
    (evalStraightLineAux acc prog)[i]'(by
      rw [length_evalStraightLineAux]; omega) = acc[i] := by
  induction prog generalizing acc with
  | nil => rfl
  | cons e rest ih =>
    simp only [evalStraightLineAux]
    rw [ih (acc ++ [_]) (by simp; omega)]
    exact List.getElem_append_left hi

private theorem getElem_evalStraightLineAux_step (acc : List ℝ) (prog : List ClosedFormExpr)
    {j : ℕ} (hj : j < prog.length) :
    (evalStraightLineAux acc prog)[acc.length + j]'(by
      rw [length_evalStraightLineAux]; omega) =
      prog[j].eval (fun k ↦ if hk : k < acc.length + j then
        (evalStraightLineAux acc prog)[k]'(by
          rw [length_evalStraightLineAux]; omega) else 0) := by
  induction prog generalizing acc j with
  | nil => cases hj
  | cons e rest ih =>
    cases j with
    | zero =>
      simp only [evalStraightLineAux, Nat.add_zero, List.getElem_cons_zero]
      have hlen : acc.length < (acc ++ [e.eval (fun k ↦ acc.getD k 0)]).length := by
        simp
      rw [getElem_evalStraightLineAux_prefix (acc ++ [_]) rest hlen, List.getElem_append_right
        le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      congr 1
      funext k
      split_ifs with hk
      · rw [getElem_evalStraightLineAux_prefix (acc ++ [_]) rest (by simp; omega)]
        rw [List.getElem_append_left hk]
        simp [List.getD, hk]
      · simp [List.getD, hk]
    | succ j =>
      simp only [evalStraightLineAux, List.getElem_cons_succ]
      have hj' : j < rest.length := by simpa using hj
      have hsub := ih (acc ++ [e.eval (fun k ↦ acc.getD k 0)]) hj'
      convert hsub using 1
      · congr 1; simp; omega
      · congr 1
        funext k
        split_ifs with hk₁ hk₂ hk₂
        · rfl
        · exfalso; simp at hk₂; omega
        · exfalso; simp at hk₂; omega
        · rfl

/-- Step `i` of `evalStraightLine prog` evaluates `prog[i]` using the outputs of steps `k < i`. -/
theorem evalStraightLine_getElem (prog : List ClosedFormExpr) {i : ℕ} (hi : i < prog.length) :
    (evalStraightLine prog)[i]'(by simpa using hi) =
      prog[i].eval (fun k ↦ if hk : k < i then
        (evalStraightLine prog)[k]'(by simpa using hk.trans hi) else 0) := by
  simpa [evalStraightLine_def] using getElem_evalStraightLineAux_step [] prog hi

/-- When `IsStraightLineProgram prog` holds, modifying the out-of-range fallback value leaves
every step evaluation invariant (each step depends only on earlier steps `k < i`). -/
theorem evalStraightLine_getElem_congr {prog : List ClosedFormExpr}
    (hprog : IsStraightLineProgram prog) {i : ℕ} (hi : i < prog.length) (g : ℕ → ℝ) :
    (evalStraightLine prog)[i]'(by simpa using hi) =
      prog[i].eval (fun k ↦ if hk : k < i then
        (evalStraightLine prog)[k]'(by simpa using hk.trans hi) else g k) := by
  rw [evalStraightLine_getElem prog hi]
  refine ClosedFormExpr.eval_congr_of_varsLt (hprog i hi) fun k hk ↦ ?_
  simp [hk]

section ASTCodec

namespace ClosedFormExpr

/-- Prefix-code AST serialization of a `ClosedFormExpr` as a list of `(tag, arg, unused, val)`
quadruples in `ℤ × ℤ × ℤ × ℝ`. -/
@[expose] def encode : ClosedFormExpr → List (ℤ × ℤ × ℤ × ℝ)
  | .const c => [(0, 0, 0, c)]
  | .var idx => [(1, (idx : ℤ), 0, 0)]
  | .neg e => (2, 0, 0, 0) :: e.encode
  | .add e₁ e₂ => (3, 0, 0, 0) :: (e₁.encode ++ e₂.encode)
  | .mul e₁ e₂ => (4, 0, 0, 0) :: (e₁.encode ++ e₂.encode)
  | .inv e => (5, 0, 0, 0) :: e.encode
  | .sqrt e => (6, 0, 0, 0) :: e.encode
  | .log e => (7, 0, 0, 0) :: e.encode
  | .arctan e => (8, 0, 0, 0) :: e.encode
  | .sin e => (9, 0, 0, 0) :: e.encode
  | .cos e => (10, 0, 0, 0) :: e.encode

/-- The prefix serialization `e.encode` has length equal to `e.size`. -/
@[simp] theorem encode_length (e : ClosedFormExpr) : e.encode.length = e.size := by
  induction e <;> simp [encode, size, List.length_append, *] <;> omega

/-- Fuel-bounded prefix decoder returning the parsed expression and unconsumed token suffix. -/
@[expose] def decodeAux : ℕ → List (ℤ × ℤ × ℤ × ℝ) →
    Option (ClosedFormExpr × List (ℤ × ℤ × ℤ × ℝ))
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, (tag, k, _, c) :: rest =>
    if tag == 0 then some (.const c, rest)
    else if tag == 1 then
      match k with
      | Int.ofNat idx => some (.var idx, rest)
      | Int.negSucc _ => none
    else if tag == 2 then (decodeAux n rest).map fun p ↦ (.neg p.1, p.2)
    else if tag == 3 then
      match decodeAux n rest with
      | some (e₁, r₁) => (decodeAux n r₁).map fun p ↦ (.add e₁ p.1, p.2)
      | none => none
    else if tag == 4 then
      match decodeAux n rest with
      | some (e₁, r₁) => (decodeAux n r₁).map fun p ↦ (.mul e₁ p.1, p.2)
      | none => none
    else if tag == 5 then (decodeAux n rest).map fun p ↦ (.inv p.1, p.2)
    else if tag == 6 then (decodeAux n rest).map fun p ↦ (.sqrt p.1, p.2)
    else if tag == 7 then (decodeAux n rest).map fun p ↦ (.log p.1, p.2)
    else if tag == 8 then (decodeAux n rest).map fun p ↦ (.arctan p.1, p.2)
    else if tag == 9 then (decodeAux n rest).map fun p ↦ (.sin p.1, p.2)
    else if tag == 10 then (decodeAux n rest).map fun p ↦ (.cos p.1, p.2)
    else none

/-- Inverse parser for `ClosedFormExpr.encode`. -/
@[expose] def decode? (tokens : List (ℤ × ℤ × ℤ × ℝ)) : Option ClosedFormExpr :=
  match decodeAux tokens.length tokens with
  | some (e, []) => some e
  | _ => none

/-- Definitional unfolding of `ClosedFormExpr.decode?`. -/
theorem decode?_def (tokens : List (ℤ × ℤ × ℤ × ℝ)) :
    decode? tokens = match decodeAux tokens.length tokens with
      | some (e, []) => some e
      | _ => none := rfl

private theorem decodeAux_encode_append (e : ClosedFormExpr) (n : ℕ)
    (hn : e.size ≤ n) (tail : List (ℤ × ℤ × ℤ × ℝ)) :
    decodeAux n (e.encode ++ tail) = some (e, tail) := by
  induction e generalizing n tail with
  | const c =>
    cases n with
    | zero => simp [size] at hn
    | succ m => simp [encode, decodeAux]
  | var idx =>
    cases n with
    | zero => simp [size] at hn
    | succ m => simp [encode, decodeAux]
  | neg e ih =>
    cases n with
    | zero => simp [size] at hn
    | succ m =>
      simp only [size_neg] at hn
      simp [encode, decodeAux, ih m (by omega) tail]
  | add e₁ e₂ ih₁ ih₂ =>
    cases n with
    | zero => simp [size] at hn
    | succ m =>
      simp only [size_add] at hn
      simp [encode, decodeAux, List.append_assoc, ih₁ m (by omega) (e₂.encode ++ tail),
        ih₂ m (by omega) tail]
  | mul e₁ e₂ ih₁ ih₂ =>
    cases n with
    | zero => simp [size] at hn
    | succ m =>
      simp only [size_mul] at hn
      simp [encode, decodeAux, List.append_assoc, ih₁ m (by omega) (e₂.encode ++ tail),
        ih₂ m (by omega) tail]
  | inv e ih =>
    cases n with
    | zero => simp [size] at hn
    | succ m =>
      simp only [size_inv] at hn
      simp [encode, decodeAux, ih m (by omega) tail]
  | sqrt e ih =>
    cases n with
    | zero => simp [size] at hn
    | succ m =>
      simp only [size_sqrt] at hn
      simp [encode, decodeAux, ih m (by omega) tail]
  | log e ih =>
    cases n with
    | zero => simp [size] at hn
    | succ m =>
      simp only [size_log] at hn
      simp [encode, decodeAux, ih m (by omega) tail]
  | arctan e ih =>
    cases n with
    | zero => simp [size] at hn
    | succ m =>
      simp only [size_arctan] at hn
      simp [encode, decodeAux, ih m (by omega) tail]
  | sin e ih =>
    cases n with
    | zero => simp [size] at hn
    | succ m =>
      simp only [size_sin] at hn
      simp [encode, decodeAux, ih m (by omega) tail]
  | cos e ih =>
    cases n with
    | zero => simp [size] at hn
    | succ m =>
      simp only [size_cos] at hn
      simp [encode, decodeAux, ih m (by omega) tail]

/-- Exact lossless roundtrip `decode? e.encode = some e`. -/
@[simp] theorem decode?_encode (e : ClosedFormExpr) : decode? e.encode = some e := by
  have h := decodeAux_encode_append e e.encode.length (by simp) []
  simp only [List.append_nil] at h
  rw [decode?_def, h]

end ClosedFormExpr

end ASTCodec

section Witnesses

/-- Every polynomial expression `ClosedFormExpr.ofPoly p` is everywhere differentiable on `ℝ` with
derivative `p.derivative.eval x`. -/
theorem hasDerivAt_eval₁_ofPoly (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t ↦ (ClosedFormExpr.ofPoly p).eval₁ t) (p.derivative.eval x) x := by
  simpa only [ClosedFormExpr.eval₁_ofPoly] using p.hasDerivAt x

/-- Every polynomial expression `ClosedFormExpr.ofPoly p` defines a continuous function on `ℝ`. -/
theorem continuous_eval₁_ofPoly (p : Polynomial ℝ) :
    Continuous (fun t ↦ (ClosedFormExpr.ofPoly p).eval₁ t) := by
  simpa only [ClosedFormExpr.eval₁_ofPoly] using p.continuous

-- Concrete derivative, continuity, straight-line evaluation, and fragment-separation witnesses
-- for `ClosedFormExpr`.
example :
    (ClosedFormExpr.arctan (.var 0)).IsRatLogArctan ∧
    (∀ x : ℝ, HasDerivAt (fun t ↦ (ClosedFormExpr.arctan (.var 0)).eval₁ t)
      (1 / (1 + x ^ 2)) x) ∧
    ¬ (ClosedFormExpr.sin (.var 0)).IsRatLogArctan ∧
    (∀ x : ℝ, HasDerivAt (fun t ↦ (ClosedFormExpr.sin (.var 0)).eval₁ t) (Real.cos x) x) ∧
    ¬ (ClosedFormExpr.sqrt (.add ((ClosedFormExpr.var 0).powNat 2) (.const 1))).IsRatLogArctan ∧
    (∀ x : ℝ, HasDerivAt
      (fun t ↦ (ClosedFormExpr.sqrt (.add ((ClosedFormExpr.var 0).powNat 2) (.const 1))).eval₁ t)
      (x / Real.sqrt (x ^ 2 + 1)) x) ∧
    Continuous (fun t ↦
      (ClosedFormExpr.sqrt (.add ((ClosedFormExpr.var 0).powNat 2) (.const 1))).eval₁ t) ∧
    evalStraightLine [.const 3, .add (.var 0) (.const 1), .mul (.var 1) (.var 1)] = [3, 4, 16] := by
  refine ⟨by simp, fun x ↦ ?_, by simp, fun x ↦ ?_, by simp, fun x ↦ ?_, ?_, ?_⟩
  · simpa using Real.hasDerivAt_arctan x
  · simpa using Real.hasDerivAt_sin x
  · have hpos : x ^ 2 + 1 ≠ 0 := by positivity
    have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).add_const 1)
    convert hinner.sqrt hpos using 1
    · ext t; simp [sq]
    · have h2 : (2 : ℝ) * Real.sqrt (x ^ 2 + 1) ≠ 0 := by positivity
      field_simp [h2]
  · simp only [ClosedFormExpr.eval₁_sqrt, ClosedFormExpr.eval₁_add, ClosedFormExpr.eval₁_powNat,
      ClosedFormExpr.eval₁_var, ClosedFormExpr.eval₁_const]
    fun_prop
  · simp [evalStraightLine_def, evalStraightLineAux]
    norm_num

end Witnesses

end PaperLib.ElementaryIntegration
