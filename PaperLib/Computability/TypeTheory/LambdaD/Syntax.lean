/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

import Mathlib.Data.Nat.Notation

/-!
# Syntax, Environments, and Leibniz Equality in $\lambda D$

This module formalizes the base expression syntax, free-variable tracking, canonical fresh bound
variables, non-dependent arrow expressions, statements, variable declarations, parameterized
descriptive and primitive definitions, typing judgements, sorts, and both object-level impredicative
and meta-level intensional Leibniz equality for the dependent type theory $\lambda D$ (the Calculus
of Constructions with Definitions of Nederpelt and Geuvers).

All declarations live in `namespace PaperLib.LambdaD` and are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.LambdaD.Expr`, `PaperLib.LambdaD.Expr.freeVars`, `PaperLib.LambdaD.Expr.FreeVar`,
  `PaperLib.LambdaD.Expr.maxFreeVar`, `PaperLib.LambdaD.Expr.freshVar`,
  `PaperLib.LambdaD.Expr.arrow`: $\lambda D$ expressions, free-variable lists and occurrences,
  canonical fresh bound variables, and non-dependent arrow expressions.
- `PaperLib.LambdaD.Stmt`, `PaperLib.LambdaD.Decl`, `PaperLib.LambdaD.DescriptiveDef`,
  `PaperLib.LambdaD.PrimitiveDef`, `PaperLib.LambdaD.Def`, `PaperLib.LambdaD.Def.IsDescriptive`,
  `PaperLib.LambdaD.Def.IsPrimitive`, `PaperLib.LambdaD.Judgement`, `PaperLib.LambdaD.IsSort`:
  statements, declarations, parameterized descriptive and primitive definitions, typing
  judgements, and sorts.
- `PaperLib.LambdaD.Expr.leibnizEq`, `PaperLib.LambdaD.Expr.leibnizRefl`,
  `PaperLib.LambdaD.LeibnizEq`: object-level impredicative Leibniz equality and reflexivity
  witnesses in $\lambda D$, and meta-level universe-polymorphic intensional Leibniz equality.

## Main results

- `PaperLib.LambdaD.Expr.le_maxFreeVar_of_mem_freeVars`,
  `PaperLib.LambdaD.Expr.le_maxFreeVar_of_freeVar`, `PaperLib.LambdaD.Expr.maxFreeVar_app`,
  `PaperLib.LambdaD.Expr.not_mem_freeVars_freshVar`,
  `PaperLib.LambdaD.Expr.not_freeVar_freshVar`, `PaperLib.LambdaD.Expr.freeVars_arrow`,
  `PaperLib.LambdaD.Expr.freeVar_arrow_iff`, `PaperLib.LambdaD.Expr.maxFreeVar_arrow`:
  free-variable bounds, canonical freshness, and variable laws for non-dependent arrows.
- `PaperLib.LambdaD.Def.isDescriptive_iff_not_isPrimitive`: partition of definition entries into
  descriptive and primitive definitions.
- `PaperLib.LambdaD.leibnizEq_refl`, `PaperLib.LambdaD.leibnizEq_subs`,
  `PaperLib.LambdaD.leibnizEq_congr_arg`, `PaperLib.LambdaD.leibnizEq_symm`,
  `PaperLib.LambdaD.leibnizEq_trans`, `PaperLib.LambdaD.equivalence_leibnizEq`,
  `PaperLib.LambdaD.leibnizEq_iff_eq`: equivalence properties of meta-level intensional Leibniz
  equality and its equivalence with propositional equality.

## References

* Rob Nederpelt and Herman Geuvers, *Type Theory and Formal Proof: An Introduction*,
  Cambridge University Press, 2014, doi:10.1017/cbo9781139567725, ISBN 978-1-107-03650-5,
  Zbl 1317.03001.
* Morten Heine Sørensen and Paweł Urzyczyn, *Lectures on the Curry–Howard Isomorphism*,
  Elsevier, 2006, ISBN 978-0-444-52077-7, Zbl 1183.03004.

## Tags

lambda D, dependent type theory, calculus of constructions, syntax, Leibniz equality
-/

public section

namespace PaperLib.LambdaD

section Syntax

/-- Expressions of the dependent type theory $\lambda D$, with $\mathbb{N}$-indexed variable and
constant identifiers: variables $\mathrm{var}(x)$, atomic constants $\mathrm{const}(c)$, the sort
constants $*$ and $\square$, binary application $A\,B$, $\lambda$-abstraction
$\lambda x : A.\, B$, dependent product $\Pi x : A.\, B$, and parameterized constant application
$c(A_1, \dots, A_n)$. -/
inductive Expr : Type
  /-- Variable expression $\mathrm{var}(x)$ for $x \in \mathbb{N}$. -/
  | var : ℕ → Expr
  /-- Atomic constant expression $\mathrm{const}(c)$ for $c \in \mathbb{N}$. -/
  | const : ℕ → Expr
  /-- The sort $*$ of types and propositions. -/
  | star : Expr
  /-- The sort $\square$ of kinds. -/
  | box : Expr
  /-- Binary application $A\,B$. -/
  | app : Expr → Expr → Expr
  /-- $\lambda$-abstraction $\lambda x : A.\, B$. -/
  | lam : ℕ → Expr → Expr → Expr
  /-- Dependent product $\Pi x : A.\, B$. -/
  | pi : ℕ → Expr → Expr → Expr
  /-- Parameterized constant application $c(A_1, \dots, A_n)$. -/
  | constApp : ℕ → List Expr → Expr
  deriving Repr, Inhabited

namespace Expr

/-- The list of free variable indices occurring in a $\lambda D$ expression, computed by
structural recursion and filtering out bound variables in $\lambda$-abstractions and
$\Pi$-types. -/
@[expose]
def freeVars : Expr → List ℕ
  | .var x => [x]
  | .const _ => []
  | .star => []
  | .box => []
  | .app A B => A.freeVars ++ B.freeVars
  | .lam x A B => A.freeVars ++ B.freeVars.filter (· != x)
  | .pi x A B => A.freeVars ++ B.freeVars.filter (· != x)
  | .constApp _ args => (args.map freeVars).flatten

/-- The free-variable list of $\mathrm{var}(x)$ is $[x]$. -/
@[simp, grind =]
lemma freeVars_var (x : ℕ) : (Expr.var x).freeVars = [x] := by rw [freeVars]

/-- An atomic constant $\mathrm{const}(c)$ has no free variables. -/
@[simp, grind =]
lemma freeVars_const (c : ℕ) : (Expr.const c).freeVars = [] := by rw [freeVars]

/-- The sort $*$ has no free variables. -/
@[simp, grind =]
lemma freeVars_star : Expr.star.freeVars = [] := by rw [freeVars]

/-- The sort $\square$ has no free variables. -/
@[simp, grind =]
lemma freeVars_box : Expr.box.freeVars = [] := by rw [freeVars]

/-- The free-variable list of $A\,B$ is $\mathrm{FV}(A) \mathbin{+\!+} \mathrm{FV}(B)$. -/
@[simp, grind =]
lemma freeVars_app (A B : Expr) : (Expr.app A B).freeVars = A.freeVars ++ B.freeVars := by
  rw [freeVars]

/-- The free-variable list of $\lambda x : A.\, B$ appends $\mathrm{FV}(A)$ and $\mathrm{FV}(B)$
with $x$ filtered out. -/
@[simp, grind =]
lemma freeVars_lam (x : ℕ) (A B : Expr) :
    (Expr.lam x A B).freeVars = A.freeVars ++ B.freeVars.filter (· != x) := by rw [freeVars]

/-- The free-variable list of $\Pi x : A.\, B$ appends $\mathrm{FV}(A)$ and $\mathrm{FV}(B)$ with
$x$ filtered out. -/
@[simp, grind =]
lemma freeVars_pi (x : ℕ) (A B : Expr) :
    (Expr.pi x A B).freeVars = A.freeVars ++ B.freeVars.filter (· != x) := by rw [freeVars]

/-- The free-variable list of $c(A_1, \dots, A_n)$ flattens the free-variable lists of its
arguments. -/
@[simp, grind =]
lemma freeVars_constApp (c : ℕ) (args : List Expr) :
    (Expr.constApp c args).freeVars = (args.map freeVars).flatten := by rw [freeVars]

/-- Predicate asserting that variable index $x \in \mathbb{N}$ occurs free in a $\lambda D$
expression $e$. -/
@[expose]
def FreeVar (e : Expr) (x : ℕ) : Prop :=
  x ∈ e.freeVars

/-- Definitional unfolding of `PaperLib.LambdaD.Expr.FreeVar`. -/
lemma freeVar_def (e : Expr) (x : ℕ) : e.FreeVar x = (x ∈ e.freeVars) := rfl

/-- Equivalence characterization of `PaperLib.LambdaD.Expr.FreeVar`. -/
@[simp, grind =]
lemma freeVar_iff {e : Expr} {x : ℕ} : e.FreeVar x ↔ x ∈ e.freeVars := Iff.rfl

/-- Variable $x$ occurs free in $\mathrm{var}(y)$ if and only if $x = y$. -/
lemma freeVar_var_iff {y x : ℕ} : (Expr.var y).FreeVar x ↔ x = y := by
  simp

/-- No variable occurs free in an atomic constant $\mathrm{const}(c)$. -/
lemma not_freeVar_const (c x : ℕ) : ¬ (Expr.const c).FreeVar x := by
  simp

/-- No variable occurs free in the sort $*$. -/
lemma not_freeVar_star (x : ℕ) : ¬ Expr.star.FreeVar x := by
  simp

/-- No variable occurs free in the sort $\square$. -/
lemma not_freeVar_box (x : ℕ) : ¬ Expr.box.FreeVar x := by
  simp

/-- Variable $x$ occurs free in $A\,B$ if and only if $x$ occurs free in $A$ or in $B$. -/
lemma freeVar_app_iff {A B : Expr} {x : ℕ} :
    (Expr.app A B).FreeVar x ↔ A.FreeVar x ∨ B.FreeVar x := by
  simp

/-- Variable $x$ occurs free in $\lambda y : A.\, B$ if and only if $x$ occurs free in $A$, or
$x$ occurs free in $B$ with $x \ne y$. -/
lemma freeVar_lam_iff {y : ℕ} {A B : Expr} {x : ℕ} :
    (Expr.lam y A B).FreeVar x ↔ A.FreeVar x ∨ B.FreeVar x ∧ x ≠ y := by
  simp

/-- Variable $x$ occurs free in $\Pi y : A.\, B$ if and only if $x$ occurs free in $A$, or $x$
occurs free in $B$ with $x \ne y$. -/
lemma freeVar_pi_iff {y : ℕ} {A B : Expr} {x : ℕ} :
    (Expr.pi y A B).FreeVar x ↔ A.FreeVar x ∨ B.FreeVar x ∧ x ≠ y := by
  simp

/-- Variable $x$ occurs free in $c(A_1, \dots, A_n)$ if and only if $x$ occurs free in some
argument $e \in [A_1, \dots, A_n]$. -/
lemma freeVar_constApp_iff {c : ℕ} {args : List Expr} {x : ℕ} :
    (Expr.constApp c args).FreeVar x ↔ ∃ e ∈ args, e.FreeVar x := by
  simp only [freeVar_iff, freeVars_constApp, List.mem_flatten, List.mem_map]
  exact ⟨fun ⟨_, ⟨e, he, rfl⟩, hx⟩ ↦ ⟨e, he, hx⟩, fun ⟨e, he, hx⟩ ↦ ⟨e.freeVars, ⟨e, he, rfl⟩, hx⟩⟩

private lemma foldr_max_append (l₁ l₂ : List ℕ) :
    (l₁ ++ l₂).foldr max 0 = max (l₁.foldr max 0) (l₂.foldr max 0) := by
  induction l₁ with
  | nil => exact (Nat.max_eq_right (Nat.zero_le _)).symm
  | cons y ys ih =>
    simp only [List.cons_append, List.foldr_cons, ih, Nat.max_assoc]

/-- Maximum variable index occurring free in a $\lambda D$ expression $e$, or $0$ if $e$ is
closed. -/
@[expose]
def maxFreeVar (e : Expr) : ℕ :=
  e.freeVars.foldr max 0

/-- Definitional unfolding of `PaperLib.LambdaD.Expr.maxFreeVar`. -/
lemma maxFreeVar_def (e : Expr) : e.maxFreeVar = e.freeVars.foldr max 0 := rfl

/-- The maximum free variable of $\mathrm{var}(x)$ is $x$. -/
@[simp, grind =]
lemma maxFreeVar_var (x : ℕ) : (Expr.var x).maxFreeVar = x := by
  simp [maxFreeVar_def]

/-- The maximum free variable of an atomic constant $\mathrm{const}(c)$ is $0$. -/
@[simp, grind =]
lemma maxFreeVar_const (c : ℕ) : (Expr.const c).maxFreeVar = 0 := by
  simp [maxFreeVar_def]

/-- The maximum free variable of the sort $*$ is $0$. -/
@[simp, grind =]
lemma maxFreeVar_star : Expr.star.maxFreeVar = 0 := by
  simp [maxFreeVar_def]

/-- The maximum free variable of the sort $\square$ is $0$. -/
@[simp, grind =]
lemma maxFreeVar_box : Expr.box.maxFreeVar = 0 := by
  simp [maxFreeVar_def]

/-- The maximum free variable of $A\,B$ is $\max(m(A), m(B))$. -/
@[simp, grind =]
lemma maxFreeVar_app (A B : Expr) :
    (Expr.app A B).maxFreeVar = max A.maxFreeVar B.maxFreeVar := by
  simp only [maxFreeVar_def, freeVars_app, foldr_max_append]

/-- Canonical fresh bound variable index $\nu(e) = m(e) + 1$, strictly greater than every free
variable of $e$. -/
@[expose]
def freshVar (e : Expr) : ℕ :=
  e.maxFreeVar + 1

/-- Definitional unfolding of `PaperLib.LambdaD.Expr.freshVar`. -/
lemma freshVar_def (e : Expr) : e.freshVar = e.maxFreeVar + 1 := rfl

/-- The canonical fresh variable index $\nu(e)$ is strictly positive. -/
lemma freshVar_pos (e : Expr) : 0 < e.freshVar :=
  Nat.succ_pos e.maxFreeVar

/-- Every variable index $x \in \mathrm{FV}(e)$ satisfies $x \le m(e)$. -/
lemma le_maxFreeVar_of_mem_freeVars {e : Expr} {x : ℕ} (hx : x ∈ e.freeVars) :
    x ≤ e.maxFreeVar := by
  rw [maxFreeVar_def]
  generalize e.freeVars = l at hx ⊢
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hmem
    · exact Nat.le_max_left x (ys.foldr max 0)
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right y (ys.foldr max 0))

/-- Every variable index $x$ occurring free in $e$ satisfies $x \le m(e)$. -/
lemma le_maxFreeVar_of_freeVar {e : Expr} {x : ℕ} (hx : e.FreeVar x) :
    x ≤ e.maxFreeVar :=
  le_maxFreeVar_of_mem_freeVars hx

/-- The canonical fresh variable $\nu(e)$ never belongs to $\mathrm{FV}(e)$. -/
@[simp]
lemma not_mem_freeVars_freshVar (e : Expr) : e.freshVar ∉ e.freeVars :=
  fun hmem ↦ Nat.not_succ_le_self e.maxFreeVar (le_maxFreeVar_of_mem_freeVars hmem)

/-- The canonical fresh variable $\nu(e)$ does not occur free in $e$. -/
lemma not_freeVar_freshVar (e : Expr) : ¬ e.FreeVar e.freshVar :=
  not_mem_freeVars_freshVar e

/-- The non-dependent arrow expression $A \to B$ in $\lambda D$, defined as the dependent product
$\Pi \nu(B) : A.\, B$ where $\nu(B)$ does not occur free in $B$. -/
@[expose]
def arrow (A B : Expr) : Expr :=
  .pi B.freshVar A B

/-- Definitional unfolding of `PaperLib.LambdaD.Expr.arrow`. -/
lemma arrow_def (A B : Expr) : A.arrow B = .pi B.freshVar A B := rfl

/-- The free-variable list of $A \to B$ is $\mathrm{FV}(A) \mathbin{+\!+} \mathrm{FV}(B)$. -/
@[simp, grind =]
lemma freeVars_arrow (A B : Expr) : (A.arrow B).freeVars = A.freeVars ++ B.freeVars := by
  rw [arrow_def, freeVars_pi]
  congr 1
  exact List.filter_eq_self.mpr fun y hy ↦
    bne_iff_ne.mpr fun hEq ↦ not_mem_freeVars_freshVar B (hEq ▸ hy)

/-- A variable $x$ occurs free in $A \to B$ if and only if $x$ occurs free in $A$ or in $B$. -/
lemma freeVar_arrow_iff {A B : Expr} {x : ℕ} :
    (A.arrow B).FreeVar x ↔ A.FreeVar x ∨ B.FreeVar x := by
  simp

/-- The maximum free variable of $A \to B$ is $\max(m(A), m(B))$. -/
@[simp, grind =]
lemma maxFreeVar_arrow (A B : Expr) :
    (A.arrow B).maxFreeVar = max A.maxFreeVar B.maxFreeVar := by
  rw [maxFreeVar_def, freeVars_arrow]
  exact foldr_max_append A.freeVars B.freeVars

end Expr

end Syntax

section Environments

/-- A typing statement $M : N$ in $\lambda D$, pairing a subject expression $M$ with a type
expression $N$. -/
@[ext]
structure Stmt : Type where
  /-- The subject expression $M$ of the statement $M : N$. -/
  term : Expr
  /-- The type expression $N$ of the statement $M : N$. -/
  ty : Expr
  deriving Repr, Inhabited

/-- A variable declaration $x : A$ in $\lambda D$, assigning a type expression $A$ to a variable
identifier $x \in \mathbb{N}$. -/
@[ext]
structure Decl : Type where
  /-- The declared variable index $x \in \mathbb{N}$. -/
  var : ℕ
  /-- The type expression $A$ assigned to `var`. -/
  ty : Expr
  deriving Repr, Inhabited

/-- A parameterized descriptive definition $\bar{x} : \bar{A} \rhd c(\bar{x}) := M : N$ in
$\lambda D$. -/
@[ext]
structure DescriptiveDef : Type where
  /-- The parameter declaration list $[x_1 : A_1, \dots, x_n : A_n]$. -/
  params : List Decl
  /-- The defined constant identifier $c \in \mathbb{N}$. -/
  const : ℕ
  /-- The definiens expression $M$. -/
  definiens : Expr
  /-- The type expression $N$ of the definiens. -/
  ty : Expr
  deriving Repr, Inhabited

/-- A parameterized primitive definition $\bar{x} : \bar{A} \rhd c(\bar{x}) := \bot : N$ in
$\lambda D$, introducing an axiomatic constant $c$ of type $N$ without a definiens. -/
@[ext]
structure PrimitiveDef : Type where
  /-- The parameter declaration list $[x_1 : A_1, \dots, x_n : A_n]$. -/
  params : List Decl
  /-- The primitive constant identifier $c \in \mathbb{N}$. -/
  const : ℕ
  /-- The type expression $N$ of the primitive constant. -/
  ty : Expr
  deriving Repr, Inhabited

/-- An environment definition entry in $\lambda D$, either descriptive or primitive. -/
inductive Def : Type
  /-- A parameterized descriptive definition entry. -/
  | descriptive : DescriptiveDef → Def
  /-- A parameterized primitive definition entry. -/
  | primitive : PrimitiveDef → Def
  deriving Repr, Inhabited

namespace Def

/-- Predicate asserting that a $\lambda D$ definition entry is descriptive. -/
@[expose]
def IsDescriptive : Def → Prop
  | .descriptive _ => True
  | .primitive _ => False

/-- A descriptive definition entry satisfies `PaperLib.LambdaD.Def.IsDescriptive`. -/
@[simp, grind .]
lemma isDescriptive_descriptive (desc : DescriptiveDef) :
    (Def.descriptive desc).IsDescriptive := by
  cases desc
  trivial

/-- A primitive definition entry does not satisfy `PaperLib.LambdaD.Def.IsDescriptive`. -/
@[simp, grind .]
lemma not_isDescriptive_primitive (prim : PrimitiveDef) :
    ¬ (Def.primitive prim).IsDescriptive := by
  cases prim
  exact fun h ↦ h

/-- Predicate asserting that a $\lambda D$ definition entry is primitive. -/
@[expose]
def IsPrimitive : Def → Prop
  | .descriptive _ => False
  | .primitive _ => True

/-- A primitive definition entry satisfies `PaperLib.LambdaD.Def.IsPrimitive`. -/
@[simp, grind .]
lemma isPrimitive_primitive (prim : PrimitiveDef) :
    (Def.primitive prim).IsPrimitive := by
  cases prim
  trivial

/-- A descriptive definition entry does not satisfy `PaperLib.LambdaD.Def.IsPrimitive`. -/
@[simp, grind .]
lemma not_isPrimitive_descriptive (desc : DescriptiveDef) :
    ¬ (Def.descriptive desc).IsPrimitive := by
  cases desc
  exact fun h ↦ h

/-- A $\lambda D$ definition entry is descriptive if and only if it is not primitive. -/
lemma isDescriptive_iff_not_isPrimitive (d : Def) :
    d.IsDescriptive ↔ ¬ d.IsPrimitive := by
  cases d <;> simp

end Def

/-- A typing judgement $\Delta; \Gamma \vdash M : N$ in $\lambda D$, bundling an environment
$\Delta$, a context $\Gamma$, a subject expression $M$, and a type expression $N$. -/
@[ext]
structure Judgement : Type where
  /-- The environment $\Delta$ of descriptive and primitive definitions. -/
  env : List Def
  /-- The context $\Gamma$ of variable declarations. -/
  ctx : List Decl
  /-- The subject expression $M$. -/
  term : Expr
  /-- The type expression $N$. -/
  ty : Expr
  deriving Repr, Inhabited

/-- Predicate asserting that a $\lambda D$ expression is one of the two sorts $*$ or $\square$. -/
@[expose]
def IsSort (e : Expr) : Prop :=
  e = .star ∨ e = .box

/-- Definitional unfolding of `PaperLib.LambdaD.IsSort`. -/
lemma isSort_def (e : Expr) : IsSort e = (e = .star ∨ e = .box) := rfl

/-- Equivalence characterization of `PaperLib.LambdaD.IsSort`. -/
@[simp, grind =]
lemma isSort_iff {e : Expr} : IsSort e ↔ e = .star ∨ e = .box := Iff.rfl

/-- The expression $*$ is a sort in $\lambda D$. -/
lemma isSort_star : IsSort .star :=
  Or.inl rfl

/-- The expression $\square$ is a sort in $\lambda D$. -/
lemma isSort_box : IsSort .box :=
  Or.inr rfl

end Environments

section LeibnizEquality

/-- Object-level impredicative Leibniz equality expression
$\mathrm{Eq}_{\lambda D}(S, x, y) = \Pi p : (S \to *).\, (\mathrm{var}(p)\,x \to
\mathrm{var}(p)\,y)$ in $\lambda D$, where $p = \nu((S\,x)\,y)$ is canonically fresh for $S$, $x$,
and $y$. -/
@[expose]
def Expr.leibnizEq (S x y : Expr) : Expr :=
  let p := ((S.app x).app y).freshVar
  .pi p (S.arrow .star) (((Expr.var p).app x).arrow ((Expr.var p).app y))

/-- Definitional unfolding of `PaperLib.LambdaD.Expr.leibnizEq`. -/
lemma Expr.leibnizEq_def (S x y : Expr) :
    S.leibnizEq x y =
      let p := ((S.app x).app y).freshVar
      .pi p (S.arrow .star) (((Expr.var p).app x).arrow ((Expr.var p).app y)) := rfl

/-- Object-level impredicative Leibniz reflexivity witness
$\mathrm{refl}_{\lambda D}(S, x) = \lambda p : (S \to *).\, \lambda u : \mathrm{var}(p)\,x.\,
\mathrm{var}(u)$ in $\lambda D$, with $p = \nu((S\,x)\,x)$ and $u = \nu(\mathrm{var}(p)\,x)$. -/
@[expose]
def Expr.leibnizRefl (S x : Expr) : Expr :=
  let p := ((S.app x).app x).freshVar
  let u := ((Expr.var p).app x).freshVar
  .lam p (S.arrow .star) (.lam u ((Expr.var p).app x) (.var u))

/-- Definitional unfolding of `PaperLib.LambdaD.Expr.leibnizRefl`. -/
lemma Expr.leibnizRefl_def (S x : Expr) :
    S.leibnizRefl x =
      let p := ((S.app x).app x).freshVar
      let u := ((Expr.var p).app x).freshVar
      .lam p (S.arrow .star) (.lam u ((Expr.var p).app x) (.var u)) := rfl

/-- Meta-level universe-polymorphic intensional (Leibniz) equality $x =_S y$ on a type $S$,
asserting that every predicate $P : S \to \mathrm{Prop}$ holding at $x$ also holds at $y$. -/
@[expose]
def LeibnizEq (S : Type*) (x y : S) : Prop :=
  ∀ P : S → Prop, P x → P y

/-- Definitional unfolding of `PaperLib.LambdaD.LeibnizEq`. -/
lemma leibnizEq_def {S : Type*} (x y : S) :
    LeibnizEq S x y = (∀ P : S → Prop, P x → P y) := rfl

/-- Equivalence characterization of `PaperLib.LambdaD.LeibnizEq`. -/
lemma leibnizEq_iff {S : Type*} {x y : S} :
    LeibnizEq S x y ↔ ∀ P : S → Prop, P x → P y := Iff.rfl

/-- Reflexivity of intensional (Leibniz) equality on $S$. -/
theorem leibnizEq_refl {S : Type*} (x : S) : LeibnizEq S x x :=
  fun _ u ↦ u

/-- Substitutivity of intensional (Leibniz) equality for predicates $P : S \to \mathrm{Prop}$. -/
theorem leibnizEq_subs {S : Type*} (P : S → Prop) {x y : S} (u : LeibnizEq S x y) (v : P x) :
    P y :=
  u P v

/-- Congruence of intensional (Leibniz) equality under any function $f : Q \to S$. -/
theorem leibnizEq_congr_arg {Q S : Type*} (f : Q → S) {x y : Q} (u : LeibnizEq Q x y) :
    LeibnizEq S (f x) (f y) :=
  fun P v ↦ leibnizEq_subs (fun z ↦ P (f z)) u v

/-- Symmetry of intensional (Leibniz) equality on $S$. -/
theorem leibnizEq_symm {S : Type*} {x y : S} (u : LeibnizEq S x y) : LeibnizEq S y x :=
  leibnizEq_subs (fun z ↦ LeibnizEq S z x) u (leibnizEq_refl x)

/-- Transitivity of intensional (Leibniz) equality on $S$. -/
theorem leibnizEq_trans {S : Type*} {x y z : S} (u : LeibnizEq S x y) (v : LeibnizEq S y z) :
    LeibnizEq S x z :=
  leibnizEq_subs (fun t ↦ LeibnizEq S x t) v u

/-- Intensional (Leibniz) equality `PaperLib.LambdaD.LeibnizEq S` forms an equivalence relation on
$S$. -/
theorem equivalence_leibnizEq (S : Type*) : Equivalence (LeibnizEq S) :=
  ⟨leibnizEq_refl, leibnizEq_symm, leibnizEq_trans⟩

/-- Intensional (Leibniz) equality on $S$ is logically equivalent to propositional equality
$x = y$. -/
theorem leibnizEq_iff_eq {S : Type*} {x y : S} : LeibnizEq S x y ↔ x = y :=
  ⟨fun h ↦ leibnizEq_subs (fun z ↦ x = z) h rfl, fun h _ hx ↦ h ▸ hx⟩

end LeibnizEquality

section BoundaryChecks

example : (Expr.star : Expr) ≠ .box := by intro h; cases h

example : (⟨.star, .box⟩ : Stmt) ≠ ⟨.box, .box⟩ := by intro h; cases h

example : (⟨0, .star⟩ : Decl) ≠ ⟨1, .star⟩ := by intro h; cases h

example : (⟨[], 0, .star, .box⟩ : DescriptiveDef) ≠ ⟨[], 1, .star, .box⟩ := by
  intro h; cases h

example : (⟨[], 0, .star⟩ : PrimitiveDef) ≠ ⟨[], 1, .star⟩ := by intro h; cases h

example :
    Def.descriptive ⟨[], 0, .star, .box⟩ ≠ Def.primitive ⟨[], 0, .star⟩ := by
  intro h; cases h

example : (⟨[], [], .star, .box⟩ : Judgement) ≠ ⟨[], [], .box, .box⟩ := by
  intro h; cases h

example : (Expr.var 0).FreeVar 0 := by simp

example : ¬ Expr.star.FreeVar 0 := by simp

example : (Def.descriptive ⟨[], 0, .star, .box⟩).IsDescriptive := by simp

example : ¬ (Def.primitive ⟨[], 0, .star⟩).IsDescriptive := by simp

example : (Def.primitive ⟨[], 0, .star⟩).IsPrimitive := by simp

example : ¬ (Def.descriptive ⟨[], 0, .star, .box⟩).IsPrimitive := by simp

example : IsSort .star := isSort_star

example : ¬ IsSort (.var 0) := by simp

example : LeibnizEq ℕ 0 0 := leibnizEq_refl 0

example : ¬ LeibnizEq ℕ 0 1 := fun h ↦ absurd (leibnizEq_iff_eq.mp h) (by decide)

end BoundaryChecks

end PaperLib.LambdaD
