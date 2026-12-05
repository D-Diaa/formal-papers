module

/-!
# Regular Recursion Process Expressions: Syntax, Substitution, and Guardedness

This module defines the syntax of regular recursion process expressions (`RecExpr A`) over an
arbitrary action alphabet `A : Type u` in de Bruijn representation (`nil` for `0`, `var k` for
process variables, `pre a e` for action prefix `a.e`, `sum e₁ e₂` for nondeterministic sum
`e₁ + e₂`, and `mu e` for recursion `μ. e`), together with:

- Structural size (`RecExpr.size`) and head height (`RecExpr.headHeight`).
- Parallel renaming (`RecExpr.rename`), capture-avoiding parallel substitution (`RecExpr.subst`),
  zero-index unfolding substitution (`RecExpr.subst0`), and complete composition laws.
- Syntactic closedness (`RecExpr.IsClosedAt`, `RecExpr.IsClosed`), decidability, and closedness
  preservation under renaming and substitution.
- Variable and expression guardedness (`RecExpr.IsGuardedAt`, `RecExpr.IsGuarded`), decidability,
  guardedness preservation under unfolding, and strict head-height decrease under guarded
  `μ`-unfolding (`RecExpr.headHeight_subst0_mu_lt`).

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.RecursionExpr.RecExpr`, `PaperLib.RecursionExpr.RecExpr.size`,
  `PaperLib.RecursionExpr.RecExpr.headHeight`: expression syntax and structural measures.
- `PaperLib.RecursionExpr.liftRen`, `PaperLib.RecursionExpr.RecExpr.rename`,
  `PaperLib.RecursionExpr.liftSubst`, `PaperLib.RecursionExpr.RecExpr.subst`,
  `PaperLib.RecursionExpr.RecExpr.subst0`: parallel renaming, substitution, and unfolding.
- `PaperLib.RecursionExpr.RecExpr.IsClosedAt`, `PaperLib.RecursionExpr.RecExpr.IsClosed`:
  closedness predicates.
- `PaperLib.RecursionExpr.RecExpr.IsGuardedAt`, `PaperLib.RecursionExpr.RecExpr.IsGuarded`:
  guardedness predicates.

## Main results

- `PaperLib.RecursionExpr.RecExpr.rename_id`, `PaperLib.RecursionExpr.RecExpr.rename_rename`,
  `PaperLib.RecursionExpr.RecExpr.subst_var`, `PaperLib.RecursionExpr.RecExpr.rename_subst`,
  `PaperLib.RecursionExpr.RecExpr.subst_rename`, `PaperLib.RecursionExpr.RecExpr.subst_subst`,
  `PaperLib.RecursionExpr.RecExpr.subst0_rename_succ`,
  `PaperLib.RecursionExpr.RecExpr.subst_subst0`: renaming and substitution calculus.
- `PaperLib.RecursionExpr.RecExpr.isClosedAt_subst`,
  `PaperLib.RecursionExpr.RecExpr.isClosed_subst`: closedness preservation and invariance.
- `PaperLib.RecursionExpr.RecExpr.isGuardedAt_subst0_mu`,
  `PaperLib.RecursionExpr.RecExpr.isGuarded_subst0`,
  `PaperLib.RecursionExpr.RecExpr.headHeight_subst0_mu_lt`: guardedness preservation and
  head-height decrease on unfolding.

## References

* Robin Milner, *A complete inference system for a class of regular behaviours*, Journal of
  Computer and System Sciences 28(3), 439--466, 1984, DOI `10.1016/0022-0000(84)90023-0`.
* Robin Milner, *Communication and Concurrency*, Prentice Hall, 1989, ISBN `978-0-13-115007-2`.
-/

public section

namespace PaperLib

namespace RecursionExpr

universe u

/-! ### 1. Syntax and Structural Measures -/

/-- Regular recursion process expressions over action alphabet `A` in de Bruijn
representation: inactive process `0` (`nil`), process variable `var idx`, action prefix
`pre act body`, nondeterministic choice `sum left right`, and recursion `mu body` binding
variable index `0`. -/
inductive RecExpr (A : Type u) : Type u where
  | nil : RecExpr A
  | var (idx : Nat) : RecExpr A
  | pre (act : A) (body : RecExpr A) : RecExpr A
  | sum (left right : RecExpr A) : RecExpr A
  | mu (body : RecExpr A) : RecExpr A
  deriving DecidableEq

namespace RecExpr

variable {A : Type u}

/-- Structural size of a regular recursion expression. -/
@[expose] def size : RecExpr A → Nat
  | .nil => 1
  | .var _ => 1
  | .pre _ body => body.size + 1
  | .sum left right => left.size + right.size + 1
  | .mu body => body.size + 1

theorem size_def (e : RecExpr A) :
    e.size = match e with
      | .nil => 1
      | .var _ => 1
      | .pre _ body => body.size + 1
      | .sum left right => left.size + right.size + 1
      | .mu body => body.size + 1 := by
  cases e <;> rfl

@[simp, grind =] theorem size_nil : (RecExpr.nil : RecExpr A).size = 1 := rfl

@[simp, grind =] theorem size_var (k : Nat) : (RecExpr.var k : RecExpr A).size = 1 := rfl

@[simp, grind =] theorem size_pre (a : A) (e : RecExpr A) :
    (RecExpr.pre a e).size = e.size + 1 := rfl

@[simp, grind =] theorem size_sum (e₁ e₂ : RecExpr A) :
    (RecExpr.sum e₁ e₂).size = e₁.size + e₂.size + 1 := rfl

@[simp, grind =] theorem size_mu (e : RecExpr A) :
    (RecExpr.mu e).size = e.size + 1 := rfl

/-- Every regular recursion expression has strictly positive structural size. -/
theorem size_pos (e : RecExpr A) : 0 < e.size := by
  cases e <;> simp

/-- Head height: maximum nesting depth of unguarded `μ`-binders above all action prefixes. -/
@[expose] def headHeight : RecExpr A → Nat
  | .nil => 0
  | .var _ => 0
  | .pre _ _ => 0
  | .sum left right => max left.headHeight right.headHeight
  | .mu body => 1 + body.headHeight

theorem headHeight_def (e : RecExpr A) :
    e.headHeight = match e with
      | .nil => 0
      | .var _ => 0
      | .pre _ _ => 0
      | .sum left right => max left.headHeight right.headHeight
      | .mu body => 1 + body.headHeight := by
  cases e <;> rfl

@[simp, grind =] theorem headHeight_nil : (RecExpr.nil : RecExpr A).headHeight = 0 := rfl

@[simp, grind =] theorem headHeight_var (k : Nat) :
    (RecExpr.var k : RecExpr A).headHeight = 0 := rfl

@[simp, grind =] theorem headHeight_pre (a : A) (e : RecExpr A) :
    (RecExpr.pre a e).headHeight = 0 := rfl

@[simp, grind =] theorem headHeight_sum (e₁ e₂ : RecExpr A) :
    (RecExpr.sum e₁ e₂).headHeight = max e₁.headHeight e₂.headHeight := rfl

@[simp, grind =] theorem headHeight_mu (e : RecExpr A) :
    (RecExpr.mu e).headHeight = 1 + e.headHeight := rfl

end RecExpr

/-! ### 2. Renaming and Capture-Avoiding Substitution -/

/-- Lift a variable renaming under one `μ`-binder (`0 ↦ 0`, `k + 1 ↦ ρ k + 1`). -/
@[expose] def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => ρ k + 1

theorem liftRen_def (ρ : Nat → Nat) (k : Nat) :
    liftRen ρ k = match k with | 0 => 0 | j + 1 => ρ j + 1 := by
  cases k <;> rfl

@[simp, grind =] theorem liftRen_zero (ρ : Nat → Nat) : liftRen ρ 0 = 0 := rfl

@[simp, grind =] theorem liftRen_succ (ρ : Nat → Nat) (k : Nat) :
    liftRen ρ (k + 1) = ρ k + 1 := rfl

@[simp] theorem liftRen_id : liftRen id = id := by
  funext k; cases k <;> rfl

theorem liftRen_comp (ρ₁ ρ₂ : Nat → Nat) : liftRen (ρ₁ ∘ ρ₂) = liftRen ρ₁ ∘ liftRen ρ₂ := by
  funext k; cases k <;> rfl

namespace RecExpr

variable {A : Type u}

/-- Parallel variable renaming on `RecExpr A`. -/
@[expose] def rename (ρ : Nat → Nat) : RecExpr A → RecExpr A
  | .nil => .nil
  | .var k => .var (ρ k)
  | .pre a body => .pre a (body.rename ρ)
  | .sum left right => .sum (left.rename ρ) (right.rename ρ)
  | .mu body => .mu (body.rename (liftRen ρ))

theorem rename_def (ρ : Nat → Nat) (e : RecExpr A) :
    e.rename ρ = match e with
      | .nil => .nil
      | .var k => .var (ρ k)
      | .pre a body => .pre a (body.rename ρ)
      | .sum left right => .sum (left.rename ρ) (right.rename ρ)
      | .mu body => .mu (body.rename (liftRen ρ)) := by
  cases e <;> rfl

@[simp, grind =] theorem rename_nil (ρ : Nat → Nat) : (RecExpr.nil : RecExpr A).rename ρ = .nil :=
  rfl

@[simp, grind =] theorem rename_var (ρ : Nat → Nat) (k : Nat) :
    (RecExpr.var k : RecExpr A).rename ρ = .var (ρ k) := rfl

@[simp, grind =] theorem rename_pre (ρ : Nat → Nat) (a : A) (e : RecExpr A) :
    (RecExpr.pre a e).rename ρ = .pre a (e.rename ρ) := rfl

@[simp, grind =] theorem rename_sum (ρ : Nat → Nat) (e₁ e₂ : RecExpr A) :
    (RecExpr.sum e₁ e₂).rename ρ = .sum (e₁.rename ρ) (e₂.rename ρ) := rfl

@[simp, grind =] theorem rename_mu (ρ : Nat → Nat) (e : RecExpr A) :
    (RecExpr.mu e).rename ρ = .mu (e.rename (liftRen ρ)) := rfl

@[simp] theorem rename_id (e : RecExpr A) : e.rename id = e := by
  induction e with
  | nil | var _ => rfl
  | pre a body ih => simp [ih]
  | sum l r ihl ihr => simp [ihl, ihr]
  | mu body ih => simp [ih]

theorem rename_rename (ρ₁ ρ₂ : Nat → Nat) (e : RecExpr A) :
    (e.rename ρ₂).rename ρ₁ = e.rename (ρ₁ ∘ ρ₂) := by
  induction e generalizing ρ₁ ρ₂ with
  | nil | var _ => rfl
  | pre a body ih => simp [ih]
  | sum l r ihl ihr => simp [ihl, ihr]
  | mu body ih => simp [ih, liftRen_comp]

@[simp] theorem headHeight_rename (ρ : Nat → Nat) (e : RecExpr A) :
    (e.rename ρ).headHeight = e.headHeight := by
  induction e generalizing ρ with
  | nil | var _ | pre _ _ => rfl
  | sum l r ihl ihr => simp [ihl, ihr]
  | mu body ih => simp [ih]

end RecExpr

/-- Lift a parallel substitution under one `μ`-binder (`0 ↦ var 0`, `k + 1 ↦ (σ k).rename succ`).
-/
@[expose] def liftSubst {A : Type u} (σ : Nat → RecExpr A) : Nat → RecExpr A
  | 0 => .var 0
  | k + 1 => (σ k).rename Nat.succ

theorem liftSubst_def {A : Type u} (σ : Nat → RecExpr A) (k : Nat) :
    liftSubst σ k = match k with | 0 => .var 0 | j + 1 => (σ j).rename Nat.succ := by
  cases k <;> rfl

@[simp, grind =] theorem liftSubst_zero {A : Type u} (σ : Nat → RecExpr A) :
    liftSubst σ 0 = .var 0 := rfl

@[simp, grind =] theorem liftSubst_succ {A : Type u} (σ : Nat → RecExpr A) (k : Nat) :
    liftSubst σ (k + 1) = (σ k).rename Nat.succ := rfl

@[simp] theorem liftSubst_var {A : Type u} :
    liftSubst (RecExpr.var : Nat → RecExpr A) = RecExpr.var := by
  funext k; cases k <;> rfl

namespace RecExpr

variable {A : Type u}

/-- Parallel capture-avoiding substitution on `RecExpr A`. -/
@[expose] def subst (σ : Nat → RecExpr A) : RecExpr A → RecExpr A
  | .nil => .nil
  | .var k => σ k
  | .pre a body => .pre a (body.subst σ)
  | .sum left right => .sum (left.subst σ) (right.subst σ)
  | .mu body => .mu (body.subst (liftSubst σ))

theorem subst_def (σ : Nat → RecExpr A) (e : RecExpr A) :
    e.subst σ = match e with
      | .nil => .nil
      | .var k => σ k
      | .pre a body => .pre a (body.subst σ)
      | .sum left right => .sum (left.subst σ) (right.subst σ)
      | .mu body => .mu (body.subst (liftSubst σ)) := by
  cases e <;> rfl

@[simp, grind =] theorem subst_nil (σ : Nat → RecExpr A) :
    (RecExpr.nil : RecExpr A).subst σ = .nil := rfl

@[simp, grind =] theorem subst_var_apply (σ : Nat → RecExpr A) (k : Nat) :
    (RecExpr.var k).subst σ = σ k := rfl

@[simp, grind =] theorem subst_pre (σ : Nat → RecExpr A) (a : A) (e : RecExpr A) :
    (RecExpr.pre a e).subst σ = .pre a (e.subst σ) := rfl

@[simp, grind =] theorem subst_sum (σ : Nat → RecExpr A) (e₁ e₂ : RecExpr A) :
    (RecExpr.sum e₁ e₂).subst σ = .sum (e₁.subst σ) (e₂.subst σ) := rfl

@[simp, grind =] theorem subst_mu (σ : Nat → RecExpr A) (e : RecExpr A) :
    (RecExpr.mu e).subst σ = .mu (e.subst (liftSubst σ)) := rfl

@[simp] theorem subst_var (e : RecExpr A) : e.subst RecExpr.var = e := by
  induction e with
  | nil | var _ => rfl
  | pre a body ih => simp [ih]
  | sum l r ihl ihr => simp [ihl, ihr]
  | mu body ih => simp [ih]

private theorem liftSubst_comp_liftRen (σ : Nat → RecExpr A) (ρ : Nat → Nat) :
    liftSubst (σ ∘ ρ) = liftSubst σ ∘ liftRen ρ := by
  funext k; cases k <;> rfl

theorem subst_rename (σ : Nat → RecExpr A) (ρ : Nat → Nat) (e : RecExpr A) :
    (e.rename ρ).subst σ = e.subst (σ ∘ ρ) := by
  induction e generalizing σ ρ with
  | nil | var _ => rfl
  | pre a body ih => simp [ih]
  | sum l r ihl ihr => simp [ihl, ihr]
  | mu body ih => simp [ih, liftSubst_comp_liftRen]

private theorem liftRen_comp_liftSubst (ρ : Nat → Nat) (σ : Nat → RecExpr A) :
    liftSubst (fun k ↦ (σ k).rename ρ) = fun k ↦ (liftSubst σ k).rename (liftRen ρ) := by
  funext k
  cases k with
  | zero => rfl
  | succ j =>
    simp only [liftSubst_succ, rename_rename]
    rfl

theorem rename_subst (ρ : Nat → Nat) (σ : Nat → RecExpr A) (e : RecExpr A) :
    (e.subst σ).rename ρ = e.subst (fun k ↦ (σ k).rename ρ) := by
  induction e generalizing ρ σ with
  | nil | var _ => rfl
  | pre a body ih => simp [ih]
  | sum l r ihl ihr => simp [ihl, ihr]
  | mu body ih => simp [ih, liftRen_comp_liftSubst]

private theorem liftSubst_comp (σ₁ σ₂ : Nat → RecExpr A) :
    liftSubst (fun k ↦ (σ₂ k).subst σ₁) = fun k ↦ (liftSubst σ₂ k).subst (liftSubst σ₁) := by
  funext k
  cases k with
  | zero => rfl
  | succ j =>
    simp only [liftSubst_succ, subst_rename, rename_subst]
    rfl

theorem subst_subst (σ₁ σ₂ : Nat → RecExpr A) (e : RecExpr A) :
    (e.subst σ₂).subst σ₁ = e.subst (fun k ↦ (σ₂ k).subst σ₁) := by
  induction e generalizing σ₁ σ₂ with
  | nil | var _ => rfl
  | pre a body ih => simp [ih]
  | sum l r ihl ihr => simp [ihl, ihr]
  | mu body ih => simp [ih, liftSubst_comp]

/-- Zero-index unfolding substitution `e.subst0 g` (`e[g / X₀]`), mapping `0` to `g` and
`k + 1` to `var k`. -/
@[expose] def subst0 (e g : RecExpr A) : RecExpr A :=
  e.subst (fun k ↦ match k with | 0 => g | j + 1 => .var j)

theorem subst0_def (e g : RecExpr A) :
    e.subst0 g = e.subst (fun k ↦ match k with | 0 => g | j + 1 => .var j) := rfl

@[simp, grind =] theorem subst0_nil (g : RecExpr A) :
    (RecExpr.nil : RecExpr A).subst0 g = .nil := rfl

@[simp, grind =] theorem subst0_var_zero (g : RecExpr A) : (RecExpr.var 0).subst0 g = g := rfl

@[simp, grind =] theorem subst0_var_succ (g : RecExpr A) (k : Nat) :
    (RecExpr.var (k + 1) : RecExpr A).subst0 g = .var k := rfl

@[simp, grind =] theorem subst0_pre (g : RecExpr A) (a : A) (e : RecExpr A) :
    (RecExpr.pre a e).subst0 g = .pre a (e.subst0 g) := rfl

@[simp, grind =] theorem subst0_sum (g : RecExpr A) (e₁ e₂ : RecExpr A) :
    (RecExpr.sum e₁ e₂).subst0 g = .sum (e₁.subst0 g) (e₂.subst0 g) := rfl

@[simp] theorem subst0_rename_succ (g e : RecExpr A) : (e.rename Nat.succ).subst0 g = e := by
  simp only [subst0, subst_rename]
  have h : (fun k ↦ match k with | 0 => g | j + 1 => RecExpr.var j) ∘ Nat.succ = RecExpr.var :=
    rfl
  rw [h, subst_var]

theorem subst_subst0 (σ : Nat → RecExpr A) (e g : RecExpr A) :
    (e.subst (liftSubst σ)).subst0 (g.subst σ) = (e.subst0 g).subst σ := by
  simp only [subst0, subst_subst]
  congr 1
  funext k
  cases k with
  | zero => rfl
  | succ j => exact subst0_rename_succ (g.subst σ) (σ j)

/-! ### 3. Closedness Predicates -/

/-- `e.IsClosedAt n` holds when every free variable in `e` has de Bruijn index strictly below
`n`. -/
@[expose] def IsClosedAt (n : Nat) : RecExpr A → Prop
  | .nil => True
  | .var k => k < n
  | .pre _ body => body.IsClosedAt n
  | .sum left right => left.IsClosedAt n ∧ right.IsClosedAt n
  | .mu body => body.IsClosedAt (n + 1)

theorem isClosedAt_def (n : Nat) (e : RecExpr A) :
    e.IsClosedAt n = match e with
      | .nil => True
      | .var k => k < n
      | .pre _ body => body.IsClosedAt n
      | .sum left right => left.IsClosedAt n ∧ right.IsClosedAt n
      | .mu body => body.IsClosedAt (n + 1) := by
  cases e <;> rfl

@[simp] theorem isClosedAt_nil (n : Nat) : (RecExpr.nil : RecExpr A).IsClosedAt n :=
  trivial

@[simp, grind =] theorem isClosedAt_var (n k : Nat) :
    (RecExpr.var k : RecExpr A).IsClosedAt n ↔ k < n := Iff.rfl

@[simp, grind =] theorem isClosedAt_pre (n : Nat) (a : A) (e : RecExpr A) :
    (RecExpr.pre a e).IsClosedAt n ↔ e.IsClosedAt n := Iff.rfl

@[grind =] theorem isClosedAt_sum (n : Nat) (e₁ e₂ : RecExpr A) :
    (RecExpr.sum e₁ e₂).IsClosedAt n ↔ e₁.IsClosedAt n ∧ e₂.IsClosedAt n := Iff.rfl

@[simp, grind =] theorem isClosedAt_mu (n : Nat) (e : RecExpr A) :
    (RecExpr.mu e).IsClosedAt n ↔ e.IsClosedAt (n + 1) := Iff.rfl

instance instDecidableIsClosedAt (n : Nat) : (e : RecExpr A) → Decidable (e.IsClosedAt n)
  | .nil => isTrue trivial
  | .var k => inferInstanceAs (Decidable (k < n))
  | .pre _ body => instDecidableIsClosedAt n body
  | .sum l r => @instDecidableAnd _ _ (instDecidableIsClosedAt n l) (instDecidableIsClosedAt n r)
  | .mu body => instDecidableIsClosedAt (n + 1) body

/-- `e.IsClosed` holds when `e` contains no free variables (`e.IsClosedAt 0`). -/
@[expose] def IsClosed (e : RecExpr A) : Prop :=
  e.IsClosedAt 0

theorem isClosed_def (e : RecExpr A) : e.IsClosed = e.IsClosedAt 0 := rfl

@[grind =] theorem isClosed_iff {e : RecExpr A} : e.IsClosed ↔ e.IsClosedAt 0 := Iff.rfl

instance instDecidableIsClosed (e : RecExpr A) : Decidable e.IsClosed :=
  instDecidableIsClosedAt 0 e

@[simp] theorem isClosed_nil : (RecExpr.nil : RecExpr A).IsClosed := trivial

@[simp] theorem not_isClosed_var (k : Nat) : ¬ (RecExpr.var k : RecExpr A).IsClosed := by
  simp [IsClosed]

@[simp] theorem isClosed_pre_iff (a : A) (e : RecExpr A) :
    (RecExpr.pre a e).IsClosed ↔ e.IsClosed := Iff.rfl

theorem isClosed_sum_iff (e₁ e₂ : RecExpr A) :
    (RecExpr.sum e₁ e₂).IsClosed ↔ e₁.IsClosed ∧ e₂.IsClosed := Iff.rfl

@[simp] theorem isClosed_mu_iff (e : RecExpr A) :
    (RecExpr.mu e).IsClosed ↔ e.IsClosedAt 1 := Iff.rfl

theorem IsClosedAt.mono {n m : Nat} (hnm : n ≤ m) {e : RecExpr A} (h : e.IsClosedAt n) :
    e.IsClosedAt m := by
  induction e generalizing n m with
  | nil => trivial
  | var k => exact Nat.lt_of_lt_of_le h hnm
  | pre _ _ ih => exact ih hnm h
  | sum _ _ ihl ihr => exact ⟨ihl hnm h.1, ihr hnm h.2⟩
  | mu _ ih => exact ih (Nat.succ_le_succ hnm) h

theorem isClosedAt_rename {n m : Nat} {ρ : Nat → Nat} (hρ : ∀ k < n, ρ k < m)
    {e : RecExpr A} (he : e.IsClosedAt n) : (e.rename ρ).IsClosedAt m := by
  induction e generalizing n m ρ with
  | nil => trivial
  | var k => exact hρ k he
  | pre _ _ ih => exact ih hρ he
  | sum _ _ ihl ihr => exact ⟨ihl hρ he.1, ihr hρ he.2⟩
  | mu _ ih =>
    refine ih (fun k hk ↦ ?_) he
    cases k with
    | zero => exact Nat.zero_lt_succ m
    | succ j => exact Nat.succ_lt_succ (hρ j (Nat.lt_of_succ_lt_succ hk))

theorem isClosedAt_subst {n m : Nat} {σ : Nat → RecExpr A}
    (hσ : ∀ k < n, (σ k).IsClosedAt m) {e : RecExpr A} (he : e.IsClosedAt n) :
    (e.subst σ).IsClosedAt m := by
  induction e generalizing n m σ with
  | nil => trivial
  | var k => exact hσ k he
  | pre _ _ ih => exact ih hσ he
  | sum _ _ ihl ihr => exact ⟨ihl hσ he.1, ihr hσ he.2⟩
  | mu _ ih =>
    refine ih (fun k hk ↦ ?_) he
    cases k with
    | zero => exact Nat.zero_lt_succ m
    | succ j =>
      exact isClosedAt_rename (ρ := Nat.succ) (fun _ hlt ↦ Nat.succ_lt_succ hlt)
        (hσ j (Nat.lt_of_succ_lt_succ hk))

theorem isClosedAt_subst0 {n : Nat} {g e : RecExpr A}
    (hg : g.IsClosedAt n) (he : e.IsClosedAt (n + 1)) : (e.subst0 g).IsClosedAt n := by
  refine isClosedAt_subst (fun k hk ↦ ?_) he
  cases k with
  | zero => exact hg
  | succ j => exact Nat.lt_of_succ_lt_succ hk

theorem isClosed_subst0 {g e : RecExpr A} (hg : g.IsClosed) (he : e.IsClosedAt 1) :
    (e.subst0 g).IsClosed :=
  isClosedAt_subst0 hg he

theorem subst_eq_of_isClosedAt {n : Nat} {σ₁ σ₂ : Nat → RecExpr A}
    (hσ : ∀ k < n, σ₁ k = σ₂ k) {e : RecExpr A} (he : e.IsClosedAt n) :
    e.subst σ₁ = e.subst σ₂ := by
  induction e generalizing n σ₁ σ₂ with
  | nil => rfl
  | var k => exact hσ k he
  | pre _ _ ih => exact congrArg _ (ih hσ he)
  | sum _ _ ihl ihr =>
    simp only [subst_sum, ihl hσ he.1, ihr hσ he.2]
  | mu _ ih =>
    refine congrArg RecExpr.mu (ih (fun k hk ↦ ?_) he)
    cases k with
    | zero => rfl
    | succ j => simp [hσ j (Nat.lt_of_succ_lt_succ hk)]

@[simp] theorem isClosed_subst {e : RecExpr A} (he : e.IsClosed) (σ : Nat → RecExpr A) :
    e.subst σ = e := by
  have h : e.subst σ = e.subst RecExpr.var :=
    subst_eq_of_isClosedAt (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) he
  simpa using h

/-! ### 4. Guardedness Predicates -/

/-- `e.IsGuardedAt k` holds when variable index `k` does not occur unguarded (outside any action
prefix) in `e`. -/
@[expose] def IsGuardedAt (k : Nat) : RecExpr A → Prop
  | .nil => True
  | .var j => j ≠ k
  | .pre _ _ => True
  | .sum left right => left.IsGuardedAt k ∧ right.IsGuardedAt k
  | .mu body => body.IsGuardedAt (k + 1)

theorem isGuardedAt_def (k : Nat) (e : RecExpr A) :
    e.IsGuardedAt k = match e with
      | .nil => True
      | .var j => j ≠ k
      | .pre _ _ => True
      | .sum left right => left.IsGuardedAt k ∧ right.IsGuardedAt k
      | .mu body => body.IsGuardedAt (k + 1) := by
  cases e <;> rfl

@[simp] theorem isGuardedAt_nil (k : Nat) : (RecExpr.nil : RecExpr A).IsGuardedAt k :=
  trivial

@[simp, grind =] theorem isGuardedAt_var (k j : Nat) :
    (RecExpr.var j : RecExpr A).IsGuardedAt k ↔ j ≠ k := Iff.rfl

@[simp] theorem isGuardedAt_pre (k : Nat) (a : A) (e : RecExpr A) :
    (RecExpr.pre a e).IsGuardedAt k := trivial

@[grind =] theorem isGuardedAt_sum (k : Nat) (e₁ e₂ : RecExpr A) :
    (RecExpr.sum e₁ e₂).IsGuardedAt k ↔ e₁.IsGuardedAt k ∧ e₂.IsGuardedAt k := Iff.rfl

@[simp, grind =] theorem isGuardedAt_mu (k : Nat) (e : RecExpr A) :
    (RecExpr.mu e).IsGuardedAt k ↔ e.IsGuardedAt (k + 1) := Iff.rfl

instance instDecidableIsGuardedAt (k : Nat) : (e : RecExpr A) → Decidable (e.IsGuardedAt k)
  | .nil => isTrue trivial
  | .var j => inferInstanceAs (Decidable (j ≠ k))
  | .pre _ _ => isTrue trivial
  | .sum l r => @instDecidableAnd _ _ (instDecidableIsGuardedAt k l) (instDecidableIsGuardedAt k r)
  | .mu body => instDecidableIsGuardedAt (k + 1) body

/-- `e.IsGuarded` holds when every `μ`-subexpression `μ. body` in `e` has its bound variable
guarded (`body.IsGuardedAt 0`). -/
@[expose] def IsGuarded : RecExpr A → Prop
  | .nil => True
  | .var _ => True
  | .pre _ body => body.IsGuarded
  | .sum left right => left.IsGuarded ∧ right.IsGuarded
  | .mu body => body.IsGuardedAt 0 ∧ body.IsGuarded

theorem isGuarded_def (e : RecExpr A) :
    e.IsGuarded = match e with
      | .nil => True
      | .var _ => True
      | .pre _ body => body.IsGuarded
      | .sum left right => left.IsGuarded ∧ right.IsGuarded
      | .mu body => body.IsGuardedAt 0 ∧ body.IsGuarded := by
  cases e <;> rfl

@[simp] theorem isGuarded_nil : (RecExpr.nil : RecExpr A).IsGuarded := trivial

@[simp] theorem isGuarded_var (k : Nat) : (RecExpr.var k : RecExpr A).IsGuarded := trivial

@[simp, grind =] theorem isGuarded_pre (a : A) (e : RecExpr A) :
    (RecExpr.pre a e).IsGuarded ↔ e.IsGuarded := Iff.rfl

@[grind =] theorem isGuarded_sum (e₁ e₂ : RecExpr A) :
    (RecExpr.sum e₁ e₂).IsGuarded ↔ e₁.IsGuarded ∧ e₂.IsGuarded := Iff.rfl

@[grind =] theorem isGuarded_mu (e : RecExpr A) :
    (RecExpr.mu e).IsGuarded ↔ e.IsGuardedAt 0 ∧ e.IsGuarded := Iff.rfl

instance instDecidableIsGuarded : (e : RecExpr A) → Decidable e.IsGuarded
  | .nil => isTrue trivial
  | .var _ => isTrue trivial
  | .pre _ body => instDecidableIsGuarded body
  | .sum l r => @instDecidableAnd _ _ (instDecidableIsGuarded l) (instDecidableIsGuarded r)
  | .mu body =>
    @instDecidableAnd _ _ (instDecidableIsGuardedAt 0 body) (instDecidableIsGuarded body)

theorem isGuardedAt_rename {i k : Nat} {ρ : Nat → Nat} (hρ : ∀ j, j ≠ i → ρ j ≠ k)
    {e : RecExpr A} (he : e.IsGuardedAt i) : (e.rename ρ).IsGuardedAt k := by
  induction e generalizing i k ρ with
  | nil | pre _ _ => trivial
  | var j => exact hρ j he
  | sum _ _ ihl ihr => exact ⟨ihl hρ he.1, ihr hρ he.2⟩
  | mu _ ih =>
    refine ih (fun j hj ↦ ?_) he
    cases j with
    | zero => simp
    | succ m =>
      exact Nat.succ_ne_succ_iff.mpr (hρ m (fun hm ↦ hj (congrArg Nat.succ hm)))

theorem isGuardedAt_rename_of_ne {k : Nat} {ρ : Nat → Nat} (hρ : ∀ j, ρ j ≠ k) (e : RecExpr A) :
    (e.rename ρ).IsGuardedAt k := by
  induction e generalizing k ρ with
  | nil | pre _ _ => trivial
  | var j => exact hρ j
  | sum _ _ ihl ihr => exact ⟨ihl hρ, ihr hρ⟩
  | mu _ ih =>
    refine ih (fun j ↦ ?_)
    cases j with
    | zero => exact Nat.zero_ne_add_one k
    | succ m => exact Nat.succ_ne_succ_iff.mpr (hρ m)

theorem isGuardedAt_rename_succ (e : RecExpr A) : (e.rename Nat.succ).IsGuardedAt 0 :=
  isGuardedAt_rename_of_ne (fun _ ↦ Nat.succ_ne_zero _) e

theorem isGuardedAt_subst {i k : Nat} {σ : Nat → RecExpr A}
    (hσ : ∀ j, j ≠ i → (σ j).IsGuardedAt k) {e : RecExpr A} (he : e.IsGuardedAt i) :
    (e.subst σ).IsGuardedAt k := by
  induction e generalizing i k σ with
  | nil | pre _ _ => trivial
  | var j => exact hσ j he
  | sum _ _ ihl ihr => exact ⟨ihl hσ he.1, ihr hσ he.2⟩
  | mu _ ih =>
    refine ih (fun j hj ↦ ?_) he
    cases j with
    | zero => simp
    | succ m =>
      exact isGuardedAt_rename (ρ := Nat.succ) (fun _ hne ↦ Nat.succ_ne_succ_iff.mpr hne)
        (hσ m (fun hm ↦ hj (congrArg Nat.succ hm)))

theorem isGuardedAt_subst0_mu {k : Nat} {e : RecExpr A} (he : e.IsGuardedAt (k + 1)) :
    (e.subst0 (.mu e)).IsGuardedAt k := by
  refine isGuardedAt_subst (fun j hj ↦ ?_) he
  cases j with
  | zero => exact he
  | succ m => exact fun hm ↦ hj (congrArg Nat.succ hm)

theorem isGuarded_rename (ρ : Nat → Nat) {e : RecExpr A} (he : e.IsGuarded) :
    (e.rename ρ).IsGuarded := by
  induction e generalizing ρ with
  | nil | var _ => trivial
  | pre _ _ ih => exact ih ρ he
  | sum _ _ ihl ihr => exact ⟨ihl ρ he.1, ihr ρ he.2⟩
  | mu _ ih =>
    refine ⟨isGuardedAt_rename (fun j hj ↦ ?_) he.1, ih (liftRen ρ) he.2⟩
    cases j with
    | zero => exact absurd rfl hj
    | succ m => exact Nat.succ_ne_zero _

theorem isGuarded_subst {σ : Nat → RecExpr A} (hσ : ∀ k, (σ k).IsGuarded)
    {e : RecExpr A} (he : e.IsGuarded) : (e.subst σ).IsGuarded := by
  induction e generalizing σ with
  | nil => trivial
  | var k => exact hσ k
  | pre _ _ ih => exact ih hσ he
  | sum _ _ ihl ihr => exact ⟨ihl hσ he.1, ihr hσ he.2⟩
  | mu _ ih =>
    refine ⟨?_, ih (fun k ↦ ?_) he.2⟩
    · refine isGuardedAt_subst (fun j hj ↦ ?_) he.1
      cases j with
      | zero => exact absurd rfl hj
      | succ m => exact isGuardedAt_rename_succ (σ m)
    · cases k with
      | zero => trivial
      | succ m => exact isGuarded_rename Nat.succ (hσ m)

theorem isGuarded_subst0 {g e : RecExpr A} (hg : g.IsGuarded) (he : e.IsGuarded) :
    (e.subst0 g).IsGuarded := by
  refine isGuarded_subst (fun k ↦ ?_) he
  cases k with
  | zero => exact hg
  | succ _ => trivial

theorem headHeight_subst_of_isGuardedAt {k : Nat} {σ : Nat → RecExpr A}
    (hσ : ∀ j, j ≠ k → (σ j).headHeight = 0) {e : RecExpr A} (he : e.IsGuardedAt k) :
    (e.subst σ).headHeight = e.headHeight := by
  induction e generalizing k σ with
  | nil | pre _ _ => rfl
  | var j => exact hσ j he
  | sum _ _ ihl ihr => simp [ihl hσ he.1, ihr hσ he.2]
  | mu _ ih =>
    simp only [subst_mu, headHeight_mu]
    congr 1
    refine ih (fun j hj ↦ ?_) he
    cases j with
    | zero => rfl
    | succ m => simp [hσ m (fun hm ↦ hj (congrArg Nat.succ hm))]

theorem headHeight_subst0_mu_lt {e : RecExpr A} (he : e.IsGuardedAt 0) :
    (e.subst0 (.mu e)).headHeight < (RecExpr.mu e).headHeight := by
  have h : (e.subst0 (.mu e)).headHeight = e.headHeight := by
    refine headHeight_subst_of_isGuardedAt (fun j hj ↦ ?_) he
    cases j with
    | zero => exact absurd rfl hj
    | succ _ => rfl
  rw [h, headHeight_mu]
  exact Nat.lt_one_add_iff.mpr (Nat.le_refl _)

end RecExpr

section Witnesses

private theorem exists_nontrivial_guarded_and_unguarded :
    ∃ (g u : RecExpr Bool),
      g.IsClosed ∧ g.IsGuarded ∧ u.IsClosed ∧ ¬ u.IsGuarded ∧ g ≠ u := by
  refine ⟨.mu (.sum (.pre true (.var 0)) (.pre false .nil)),
    .mu (.sum (.var 0) (.pre true (.var 0))), ?_⟩
  decide

end Witnesses

end RecursionExpr

end PaperLib
