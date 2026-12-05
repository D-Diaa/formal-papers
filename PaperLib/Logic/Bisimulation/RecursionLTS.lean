module

public import PaperLib.Logic.Bisimulation.RecursionSyntax
public import PaperLib.Logic.Bisimulation.OneChart
public import PaperLib.Logic.TransitionSystem.Defs

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation

/-!
# Operational Semantics and Finite-State Charts for Regular Recursion Expressions

This module defines Milner's structural operational semantics (`Step`) and labelled transition
system (`stepLTS`) for regular recursion process expressions (`PaperLib.RecursionExpr.RecExpr`),
proves exact transition characterizations under substitution and `μ`-recursion, constructs
computable derivative lists (`RecExpr.stepDerivs`) and finite reachability closures
(`RecExpr.reachBound`), and builds a finite-state rooted chart (`Chart`, `chartOf`) strongly
bisimilar to every expression.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.RecursionExpr.Step`, `PaperLib.RecursionExpr.stepLTS`: single-step operational
  transition relation and induced labelled transition system.
- `PaperLib.RecursionExpr.RecExpr.stepDerivs`, `PaperLib.RecursionExpr.Reachable`,
  `PaperLib.RecursionExpr.RecExpr.reachBound`, `PaperLib.RecursionExpr.ReachableVert`:
  computable derivatives and finite syntactic reachability closure.
- `PaperLib.RecursionExpr.Chart`, `PaperLib.RecursionExpr.Chart.toOneChart`,
  `PaperLib.RecursionExpr.chartOf`: finite rooted charts, embedding into $1$-free `OneChart`s,
  and chart generation for regular recursion expressions.

## Main results

- `PaperLib.RecursionExpr.step_subst_iff`, `PaperLib.RecursionExpr.step_subst0_iff`,
  `PaperLib.RecursionExpr.step_mu_iff`: exact transition inversion laws for substitution and
  recursion (both guarded and unguarded).
- `PaperLib.RecursionExpr.RecExpr.mem_stepDerivs_iff`,
  `PaperLib.RecursionExpr.isImageFiniteLTS_stepLTS`: completeness of `stepDerivs` and
  image-finiteness of `stepLTS`.
- `PaperLib.RecursionExpr.mem_reachBound_of_reachable`,
  `PaperLib.RecursionExpr.reachable_finite`: finiteness of reachable states for every expression.
- `PaperLib.RecursionExpr.Chart.labeledBisimilar_iff_oneBisimilar`,
  `PaperLib.RecursionExpr.chartOf_labeledBisimilar`: bisimulation correspondence with `OneChart`
  and adequacy of `chartOf`.

## References

* Robin Milner, *A complete inference system for a class of regular behaviours*, Journal of
  Computer and System Sciences 28(3), 439--466, 1984, DOI `10.1016/0022-0000(84)90023-0`.
* Robin Milner, *Communication and Concurrency*, Prentice Hall, 1989, ISBN `978-0-13-115007-2`.
-/

public section

namespace PaperLib

namespace RecursionExpr

universe u w w₁ w₂

/-! ### 1. Operational Semantics and Transition Inversion -/

/-- Milner's structural operational semantics for regular recursion expressions:
`pre` executes an action prefix, `sumL`/`sumR` choose nondeterministically, and `mu` unfolds
recursion once via `subst0`. -/
inductive Step {A : Type u} : RecExpr A → A → RecExpr A → Prop where
  | pre (a : A) (body : RecExpr A) : Step (.pre a body) a body
  | sumL {e₁ e₁' e₂ : RecExpr A} {a : A} : Step e₁ a e₁' → Step (.sum e₁ e₂) a e₁'
  | sumR {e₁ e₂ e₂' : RecExpr A} {a : A} : Step e₂ a e₂' → Step (.sum e₁ e₂) a e₂'
  | mu {body : RecExpr A} {a : A} {e' : RecExpr A} :
      Step (body.subst0 (.mu body)) a e' → Step (.mu body) a e'

section StepAPI

variable {A : Type u}

@[simp] theorem not_step_nil (a : A) (e' : RecExpr A) :
    ¬ Step (RecExpr.nil : RecExpr A) a e' := by
  intro h; cases h

@[simp] theorem not_step_var (k : Nat) (a : A) (e' : RecExpr A) :
    ¬ Step (RecExpr.var k : RecExpr A) a e' := by
  intro h; cases h

@[grind =] theorem step_pre_iff (b : A) (body : RecExpr A) (a : A) (e' : RecExpr A) :
    Step (.pre b body) a e' ↔ a = b ∧ e' = body :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ by subst h₁ h₂; exact .pre a e'⟩

@[grind =] theorem step_sum_iff (e₁ e₂ : RecExpr A) (a : A) (e' : RecExpr A) :
    Step (.sum e₁ e₂) a e' ↔ Step e₁ a e' ∨ Step e₂ a e' :=
  ⟨fun h ↦ by cases h with | sumL h₁ => exact Or.inl h₁ | sumR h₂ => exact Or.inr h₂,
   fun h ↦ h.elim Step.sumL Step.sumR⟩

@[grind =] theorem step_mu_unfold_iff (body : RecExpr A) (a : A) (e' : RecExpr A) :
    Step (.mu body) a e' ↔ Step (body.subst0 (.mu body)) a e' :=
  ⟨fun h ↦ by cases h with | mu h₁ => exact h₁, Step.mu⟩

theorem Step.isClosedAt {n : Nat} {e e' : RecExpr A} {a : A}
    (h : Step e a e') (he : e.IsClosedAt n) : e'.IsClosedAt n := by
  induction h with
  | pre _ _ => exact he
  | sumL _ ih => exact ih he.1
  | sumR _ ih => exact ih he.2
  | mu _ ih => exact ih (RecExpr.isClosedAt_subst0 he he)

theorem Step.isClosed {e e' : RecExpr A} {a : A}
    (h : Step e a e') (he : e.IsClosed) : e'.IsClosed :=
  h.isClosedAt he

theorem Step.rename (ρ : Nat → Nat) {e e' : RecExpr A} {a : A} (h : Step e a e') :
    Step (e.rename ρ) a (e'.rename ρ) := by
  induction h generalizing ρ with
  | pre a body => exact .pre a (body.rename ρ)
  | sumL _ ih => exact .sumL (ih ρ)
  | sumR _ ih => exact .sumR (ih ρ)
  | @mu body _ _ _ ih =>
    rw [RecExpr.rename_mu]
    refine .mu ?_
    have hEq : (body.rename (liftRen ρ)).subst0 (.mu (body.rename (liftRen ρ))) =
        (body.subst0 (.mu body)).rename ρ := by
      rw [RecExpr.subst0_def, RecExpr.subst0_def]
      rw [RecExpr.subst_rename, RecExpr.rename_subst]
      congr 1
      funext k
      cases k with
      | zero => rfl
      | succ j => rfl
    rw [hEq]
    exact ih ρ

theorem Step.subst (σ : Nat → RecExpr A) {e e' : RecExpr A} {a : A} (h : Step e a e') :
    Step (e.subst σ) a (e'.subst σ) := by
  induction h generalizing σ with
  | pre a body => exact .pre a (body.subst σ)
  | sumL _ ih => exact .sumL (ih σ)
  | sumR _ ih => exact .sumR (ih σ)
  | @mu body _ _ _ ih =>
    rw [RecExpr.subst_mu]
    refine .mu ?_
    have hEq : (body.subst (liftSubst σ)).subst0 (.mu (body.subst (liftSubst σ))) =
        (body.subst0 (.mu body)).subst σ := by
      simpa [RecExpr.subst_mu] using RecExpr.subst_subst0 σ body (.mu body)
    rw [hEq]
    exact ih σ

private theorem step_subst_aux {x : RecExpr A} {a : A} {e' : RecExpr A} (h : Step x a e') :
    ∀ (σ : Nat → RecExpr A) (e : RecExpr A), x = e.subst σ →
      (∃ f, Step e a f ∧ e' = f.subst σ) ∨
      (∃ k, ¬ e.IsGuardedAt k ∧ Step (σ k) a e') := by
  induction h with
  | pre b body =>
    intro σ e heq
    cases e with
    | nil | sum _ _ | mu _ => simp at heq
    | var k =>
      refine Or.inr ⟨k, fun hk ↦ hk rfl, ?_⟩
      rw [← RecExpr.subst_var_apply σ k, ← heq]
      exact .pre b body
    | pre c e₁ =>
      simp only [RecExpr.subst_pre, RecExpr.pre.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact Or.inl ⟨e₁, .pre b e₁, rfl⟩
  | sumL h₁ ih =>
    intro σ e heq
    cases e with
    | nil | pre _ _ | mu _ => simp at heq
    | var k =>
      refine Or.inr ⟨k, fun hk ↦ hk rfl, ?_⟩
      rw [← RecExpr.subst_var_apply σ k, ← heq]
      exact .sumL h₁
    | sum e₁ e₂ =>
      simp only [RecExpr.subst_sum, RecExpr.sum.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rcases ih σ e₁ rfl with ⟨f, hf, hEq⟩ | ⟨k, hk, hσ⟩
      · exact Or.inl ⟨f, .sumL hf, hEq⟩
      · exact Or.inr ⟨k, fun h ↦ hk h.1, hσ⟩
  | sumR h₂ ih =>
    intro σ e heq
    cases e with
    | nil | pre _ _ | mu _ => simp at heq
    | var k =>
      refine Or.inr ⟨k, fun hk ↦ hk rfl, ?_⟩
      rw [← RecExpr.subst_var_apply σ k, ← heq]
      exact .sumR h₂
    | sum e₁ e₂ =>
      simp only [RecExpr.subst_sum, RecExpr.sum.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rcases ih σ e₂ rfl with ⟨f, hf, hEq⟩ | ⟨k, hk, hσ⟩
      · exact Or.inl ⟨f, .sumR hf, hEq⟩
      · exact Or.inr ⟨k, fun h ↦ hk h.2, hσ⟩
  | mu h₁ ih =>
    intro σ e heq
    cases e with
    | nil | pre _ _ | sum _ _ => simp at heq
    | var k =>
      refine Or.inr ⟨k, fun hk ↦ hk rfl, ?_⟩
      rw [← RecExpr.subst_var_apply σ k, ← heq]
      exact .mu h₁
    | mu e₁ =>
      simp only [RecExpr.subst_mu, RecExpr.mu.injEq] at heq
      subst heq
      have hsub : (e₁.subst (liftSubst σ)).subst0 (.mu (e₁.subst (liftSubst σ))) =
          (e₁.subst0 (.mu e₁)).subst σ := by
        simpa [RecExpr.subst_mu] using RecExpr.subst_subst0 σ e₁ (.mu e₁)
      rcases ih σ (e₁.subst0 (.mu e₁)) hsub with ⟨f, hf, hEq⟩ | ⟨k, hk, hσ⟩
      · exact Or.inl ⟨f, .mu hf, hEq⟩
      · exact Or.inr ⟨k, fun h ↦ hk (RecExpr.isGuardedAt_subst0_mu h), hσ⟩

private theorem step_subst_of_not_isGuardedAt :
    ∀ (e : RecExpr A) (k : Nat) (σ : Nat → RecExpr A) (a : A) (e' : RecExpr A),
      ¬ e.IsGuardedAt k → Step (σ k) a e' → Step (e.subst σ) a e'
  | .nil, _, _, _, _, h, _ => absurd trivial h
  | .var j, k, σ, _, _, h, hσ => by
    have hj : j = k := by
      by_contra hne
      exact h hne
    subst hj
    exact hσ
  | .pre _ _, _, _, _, _, h, _ => absurd trivial h
  | .sum e₁ e₂, k, σ, a, e', h, hσ => by
    by_cases h1 : e₁.IsGuardedAt k
    · have h2 : ¬ e₂.IsGuardedAt k := fun h2 ↦ h ⟨h1, h2⟩
      exact .sumR (step_subst_of_not_isGuardedAt e₂ k σ a e' h2 hσ)
    · exact .sumL (step_subst_of_not_isGuardedAt e₁ k σ a e' h1 hσ)
  | .mu body, k, σ, a, e', h, hσ => by
    refine .mu ?_
    let τ : Nat → RecExpr A := fun j ↦ match j with
      | 0 => .mu (body.subst (liftSubst σ))
      | m + 1 => σ m
    have hτ : (body.subst (liftSubst σ)).subst0 (.mu (body.subst (liftSubst σ))) =
        body.subst τ := by
      rw [RecExpr.subst0_def, RecExpr.subst_subst]
      congr 1
      funext j
      cases j with
      | zero => rfl
      | succ m =>
        rw [liftSubst_succ]
        exact RecExpr.subst0_rename_succ (.mu (body.subst (liftSubst σ))) (σ m)
    rw [hτ]
    exact step_subst_of_not_isGuardedAt body (k + 1) τ a e' h hσ

theorem step_subst_iff (σ : Nat → RecExpr A) (e : RecExpr A) (a : A) (e' : RecExpr A) :
    Step (e.subst σ) a e' ↔
      (∃ f, Step e a f ∧ e' = f.subst σ) ∨
      (∃ k, ¬ e.IsGuardedAt k ∧ Step (σ k) a e') := by
  constructor
  · intro h
    exact step_subst_aux h σ e rfl
  · rintro (⟨f, hf, rfl⟩ | ⟨k, hk, hσ⟩)
    · exact hf.subst σ
    · exact step_subst_of_not_isGuardedAt e k σ a e' hk hσ

theorem step_subst0_iff (g e : RecExpr A) (a : A) (e' : RecExpr A) :
    Step (e.subst0 g) a e' ↔
      (∃ f, Step e a f ∧ e' = f.subst0 g) ∨
      (¬ e.IsGuardedAt 0 ∧ Step g a e') := by
  rw [RecExpr.subst0_def, step_subst_iff]
  constructor
  · rintro (h | ⟨k, hk, hstep⟩)
    · exact Or.inl h
    · cases k with
      | zero => exact Or.inr ⟨hk, hstep⟩
      | succ j => exact absurd hstep (not_step_var j a e')
  · rintro (h | ⟨h0, hstep⟩)
    · exact Or.inl h
    · exact Or.inr ⟨0, h0, hstep⟩

private theorem step_mu_aux (e₀ : RecExpr A) {x : RecExpr A} {a : A} {e' : RecExpr A}
    (h : Step x a e') :
    ∀ H : RecExpr A, x = H.subst0 (.mu e₀) →
      (∃ f, Step H a f ∧ e' = f.subst0 (.mu e₀)) ∨
      (¬ H.IsGuardedAt 0 ∧ ∃ f, Step e₀ a f ∧ e' = f.subst0 (.mu e₀)) := by
  induction h with
  | pre b body =>
    intro H heq
    cases H with
    | nil | sum _ _ | mu _ =>
      rw [RecExpr.subst0_def] at heq
      simp at heq
    | var k =>
      cases k with
      | zero => simp at heq
      | succ j => simp at heq
    | pre c H₁ =>
      simp only [RecExpr.subst0_pre, RecExpr.pre.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact Or.inl ⟨H₁, .pre b H₁, rfl⟩
  | sumL h₁ ih =>
    intro H heq
    cases H with
    | nil | pre _ _ | mu _ =>
      rw [RecExpr.subst0_def] at heq
      simp at heq
    | var k =>
      cases k with
      | zero => simp at heq
      | succ j => simp at heq
    | sum H₁ H₂ =>
      simp only [RecExpr.subst0_sum, RecExpr.sum.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rcases ih H₁ rfl with ⟨f, hf, hEq⟩ | ⟨hng, f, hf, hEq⟩
      · exact Or.inl ⟨f, .sumL hf, hEq⟩
      · exact Or.inr ⟨fun h ↦ hng h.1, f, hf, hEq⟩
  | sumR h₂ ih =>
    intro H heq
    cases H with
    | nil | pre _ _ | mu _ =>
      rw [RecExpr.subst0_def] at heq
      simp at heq
    | var k =>
      cases k with
      | zero => simp at heq
      | succ j => simp at heq
    | sum H₁ H₂ =>
      simp only [RecExpr.subst0_sum, RecExpr.sum.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rcases ih H₂ rfl with ⟨f, hf, hEq⟩ | ⟨hng, f, hf, hEq⟩
      · exact Or.inl ⟨f, .sumR hf, hEq⟩
      · exact Or.inr ⟨fun h ↦ hng h.2, f, hf, hEq⟩
  | @mu body _ _ _ ih =>
    intro H heq
    cases H with
    | nil | pre _ _ | sum _ _ =>
      rw [RecExpr.subst0_def] at heq
      simp at heq
    | var k =>
      cases k with
      | zero =>
        simp only [RecExpr.subst0_var_zero, RecExpr.mu.injEq] at heq
        subst heq
        rcases ih body rfl with ⟨f, hf, hEq⟩ | ⟨_, f, hf, hEq⟩
        · exact Or.inr ⟨fun h ↦ h rfl, f, hf, hEq⟩
        · exact Or.inr ⟨fun h ↦ h rfl, f, hf, hEq⟩
      | succ j => simp at heq
    | mu H₁ =>
      rw [RecExpr.subst0_def, RecExpr.subst_mu] at heq
      simp only [RecExpr.mu.injEq] at heq
      subst heq
      let σ₀ : Nat → RecExpr A := fun k ↦ match k with | 0 => .mu e₀ | j + 1 => .var j
      have hsub : (H₁.subst (liftSubst σ₀)).subst0 (.mu (H₁.subst (liftSubst σ₀))) =
          (H₁.subst0 (.mu H₁)).subst σ₀ := by
        rw [← RecExpr.subst_mu σ₀ H₁]
        exact RecExpr.subst_subst0 σ₀ H₁ (.mu H₁)
      rcases ih (H₁.subst0 (.mu H₁)) hsub with ⟨f, hf, hEq⟩ | ⟨hng, f, hf, hEq⟩
      · exact Or.inl ⟨f, .mu hf, hEq⟩
      · exact Or.inr ⟨fun h ↦ hng (RecExpr.isGuardedAt_subst0_mu h), f, hf, hEq⟩

@[grind =] theorem step_mu_iff (e : RecExpr A) (a : A) (e' : RecExpr A) :
    Step (.mu e) a e' ↔ ∃ f, Step e a f ∧ e' = f.subst0 (.mu e) := by
  constructor
  · intro h
    rcases step_mu_aux e h (.var 0) rfl with ⟨f, hf, _⟩ | ⟨_, f, hf, hEq⟩
    · exact absurd hf (not_step_var 0 a f)
    · exact ⟨f, hf, hEq⟩
  · rintro ⟨f, hf, rfl⟩
    exact .mu ((step_subst0_iff (.mu e) e a (f.subst0 (.mu e))).mpr (Or.inl ⟨f, hf, rfl⟩))

@[simp] theorem not_step_mu_var_zero (a : A) (e' : RecExpr A) :
    ¬ Step (RecExpr.mu (.var 0) : RecExpr A) a e' := by
  rw [step_mu_iff]
  rintro ⟨f, hf, _⟩
  exact not_step_var 0 a f hf

/-- The labelled transition system on `RecExpr A` induced by `Step`. -/
@[expose] def stepLTS : A → SetRel (RecExpr A) (RecExpr A) :=
  fun a ↦ { p | Step p.1 a p.2 }

lemma stepLTS_def :
    (stepLTS : A → SetRel (RecExpr A) (RecExpr A)) = fun a ↦ { p | Step p.1 a p.2 } := rfl

@[simp, grind =] theorem mem_stepLTS_iff {e e' : RecExpr A} {a : A} :
    (e, e') ∈ (stepLTS : A → SetRel (RecExpr A) (RecExpr A)) a ↔ Step e a e' :=
  Iff.rfl

end StepAPI

/-! ### 2. Computable Derivatives, Image-Finiteness, and Reachability Closure -/

namespace RecExpr

variable {A : Type u}

/-- Computable finite list of one-step `(action, target)` derivatives of `e`. -/
@[expose] def stepDerivs : RecExpr A → List (A × RecExpr A)
  | .nil => []
  | .var _ => []
  | .pre a body => [(a, body)]
  | .sum left right => left.stepDerivs ++ right.stepDerivs
  | .mu body => body.stepDerivs.map (fun p ↦ (p.1, p.2.subst0 (.mu body)))

lemma stepDerivs_def (e : RecExpr A) :
    e.stepDerivs = match e with
      | .nil => []
      | .var _ => []
      | .pre a body => [(a, body)]
      | .sum left right => left.stepDerivs ++ right.stepDerivs
      | .mu body => body.stepDerivs.map (fun p ↦ (p.1, p.2.subst0 (.mu body))) := by
  cases e <;> rfl

@[simp, grind =] theorem stepDerivs_nil : (RecExpr.nil : RecExpr A).stepDerivs = [] := rfl

@[simp, grind =] theorem stepDerivs_var (k : Nat) :
    (RecExpr.var k : RecExpr A).stepDerivs = [] := rfl

@[simp, grind =] theorem stepDerivs_pre (a : A) (e : RecExpr A) :
    (RecExpr.pre a e).stepDerivs = [(a, e)] := rfl

@[simp, grind =] theorem stepDerivs_sum (e₁ e₂ : RecExpr A) :
    (RecExpr.sum e₁ e₂).stepDerivs = e₁.stepDerivs ++ e₂.stepDerivs := rfl

@[simp, grind =] theorem stepDerivs_mu (e : RecExpr A) :
    (RecExpr.mu e).stepDerivs = e.stepDerivs.map (fun p ↦ (p.1, p.2.subst0 (.mu e))) := rfl

theorem mem_stepDerivs_iff (e : RecExpr A) (a : A) (e' : RecExpr A) :
    (a, e') ∈ e.stepDerivs ↔ Step e a e' := by
  induction e generalizing a e' with
  | nil => simp
  | var k => simp
  | pre b body => simp [step_pre_iff, eq_comm]
  | sum e₁ e₂ ih₁ ih₂ => simp [step_sum_iff, ih₁, ih₂]
  | mu body ih =>
    simp only [stepDerivs_mu, List.mem_map, Prod.exists, step_mu_iff]
    constructor
    · rintro ⟨b, f, hf, hEq⟩
      injection hEq with hba hsub
      subst hba
      exact ⟨f, (ih b f).mp hf, hsub.symm⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨a, f, (ih a f).mpr hf, rfl⟩

end RecExpr

private lemma finite_set_mem_list {α : Type*} (L : List α) :
    ({ x : α | x ∈ L } : Set α).Finite := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hEq : ({ x : α | x ∈ a :: t } : Set α) = insert a { x : α | x ∈ t } := by
      ext x; simp
    rw [hEq]
    exact ih.insert a

/-- Every regular recursion expression LTS `stepLTS` is image-finite without any decidability
or finiteness assumptions on `A`. -/
theorem isImageFiniteLTS_stepLTS {A : Type u} :
    SetRel.IsImageFiniteLTS (stepLTS (A := A)) := by
  intro a e
  have hsub : (stepLTS a).succ e ⊆ { x : RecExpr A | x ∈ e.stepDerivs.map Prod.snd } := by
    intro e' he'
    rw [SetRel.mem_succ_iff, mem_stepLTS_iff] at he'
    exact List.mem_map.mpr ⟨(a, e'), (e.mem_stepDerivs_iff a e').mpr he', rfl⟩
  exact (finite_set_mem_list (e.stepDerivs.map Prod.snd)).subset hsub

/-- State `v` is reachable from `e` in zero or more operational steps. -/
@[expose] def Reachable {A : Type u} (e v : RecExpr A) : Prop :=
  Relation.ReflTransGen (fun x y : RecExpr A ↦ ∃ a, Step x a y) e v

lemma reachable_def {A : Type u} (e v : RecExpr A) :
    Reachable e v = Relation.ReflTransGen (fun x y : RecExpr A ↦ ∃ a, Step x a y) e v := rfl

@[grind =] theorem reachable_iff {A : Type u} {e v : RecExpr A} :
    Reachable e v ↔ Relation.ReflTransGen (fun x y : RecExpr A ↦ ∃ a, Step x a y) e v := Iff.rfl

@[simp] theorem reachable_self {A : Type u} (e : RecExpr A) : Reachable e e :=
  Relation.ReflTransGen.refl

theorem Reachable.step {A : Type u} {e u v : RecExpr A} {a : A}
    (hu : Reachable e u) (huv : Step u a v) : Reachable e v :=
  Relation.ReflTransGen.tail hu ⟨a, huv⟩

theorem Reachable.trans {A : Type u} {e u v : RecExpr A}
    (h₁ : Reachable e u) (h₂ : Reachable u v) : Reachable e v :=
  Relation.ReflTransGen.trans h₁ h₂

namespace RecExpr

variable {A : Type u}

/-- Computable finite syntactic superset of all states reachable from `e`. -/
@[expose] def reachBound : RecExpr A → List (RecExpr A)
  | .nil => [.nil]
  | .var k => [.var k]
  | .pre a body => .pre a body :: body.reachBound
  | .sum left right => .sum left right :: (left.reachBound ++ right.reachBound)
  | .mu body => .mu body :: body.reachBound.map (fun x ↦ x.subst0 (.mu body))

lemma reachBound_def (e : RecExpr A) :
    e.reachBound = match e with
      | .nil => [.nil]
      | .var k => [.var k]
      | .pre a body => .pre a body :: body.reachBound
      | .sum left right => .sum left right :: (left.reachBound ++ right.reachBound)
      | .mu body => .mu body :: body.reachBound.map (fun x ↦ x.subst0 (.mu body)) := by
  cases e <;> rfl

@[simp, grind =] theorem reachBound_nil : (RecExpr.nil : RecExpr A).reachBound = [.nil] := rfl

@[simp, grind =] theorem reachBound_var (k : Nat) :
    (RecExpr.var k : RecExpr A).reachBound = [.var k] := rfl

@[simp, grind =] theorem reachBound_pre (a : A) (e : RecExpr A) :
    (RecExpr.pre a e).reachBound = .pre a e :: e.reachBound := rfl

@[simp, grind =] theorem reachBound_sum (e₁ e₂ : RecExpr A) :
    (RecExpr.sum e₁ e₂).reachBound = .sum e₁ e₂ :: (e₁.reachBound ++ e₂.reachBound) := rfl

@[simp, grind =] theorem reachBound_mu (e : RecExpr A) :
    (RecExpr.mu e).reachBound = .mu e :: e.reachBound.map (fun x ↦ x.subst0 (.mu e)) := rfl

theorem self_mem_reachBound (e : RecExpr A) : e ∈ e.reachBound := by
  cases e <;> simp

private theorem transGen_head_decomp {α : Type*} {r : α → α → Prop} {x y : α}
    (h : Relation.TransGen r x y) : ∃ z, r x z ∧ Relation.ReflTransGen r z y := by
  induction h with
  | single hxy => exact ⟨_, hxy, .refl⟩
  | tail _ hbc ih =>
    obtain ⟨z, hxz, hzb⟩ := ih
    exact ⟨z, hxz, .tail hzb hbc⟩

private theorem transGen_of_head_reflTransGen {α : Type*} {r : α → α → Prop} {x y z : α}
    (hxy : r x y) (hyz : Relation.ReflTransGen r y z) : Relation.TransGen r x z := by
  induction hyz with
  | refl => exact .single hxy
  | tail _ hbc ih => exact .tail ih hbc

private theorem mem_tail_reachBound_of_transGen :
    ∀ (e v : RecExpr A),
      Relation.TransGen (fun x y : RecExpr A ↦ ∃ a, Step x a y) e v →
      v ∈ e.reachBound.tail
  | .nil, v, h => by
    obtain ⟨u, ⟨a, ha⟩, _⟩ := transGen_head_decomp h
    exact absurd ha (not_step_nil a u)
  | .var k, v, h => by
    obtain ⟨u, ⟨a, ha⟩, _⟩ := transGen_head_decomp h
    exact absurd ha (not_step_var k a u)
  | .pre a body, v, h => by
    obtain ⟨u, ⟨b, hb⟩, huv⟩ := transGen_head_decomp h
    rcases (step_pre_iff a body b u).mp hb with ⟨_, hub⟩
    rw [hub] at huv
    rcases Relation.ReflTransGen.cases_head huv with rfl | ⟨w, hw, hwv⟩
    · exact self_mem_reachBound body
    · exact List.mem_of_mem_tail
        (mem_tail_reachBound_of_transGen body v (transGen_of_head_reflTransGen hw hwv))
  | .sum e₁ e₂, v, h => by
    obtain ⟨u, ⟨a, ha⟩, huv⟩ := transGen_head_decomp h
    rcases (step_sum_iff e₁ e₂ a u).mp ha with h1 | h2
    · have htr := transGen_of_head_reflTransGen ⟨a, h1⟩ huv
      exact List.mem_append_left _
        (List.mem_of_mem_tail (mem_tail_reachBound_of_transGen e₁ v htr))
    · have htr := transGen_of_head_reflTransGen ⟨a, h2⟩ huv
      exact List.mem_append_right _
        (List.mem_of_mem_tail (mem_tail_reachBound_of_transGen e₂ v htr))
  | .mu body, v, h => by
    have hinv : ∃ f : RecExpr A, Reachable body f ∧ v = f.subst0 (.mu body) := by
      induction h with
      | single hmu =>
        obtain ⟨a, ha⟩ := hmu
        obtain ⟨f, hf, rfl⟩ := (step_mu_iff body a _).mp ha
        exact ⟨f, Relation.ReflTransGen.single ⟨a, hf⟩, rfl⟩
      | tail _ hstep ih =>
        obtain ⟨f, hbf, rfl⟩ := ih
        obtain ⟨a, ha⟩ := hstep
        rcases (step_subst0_iff (.mu body) f a _).mp ha with
          ⟨f', hf', rfl⟩ | ⟨_, hmu⟩
        · exact ⟨f', hbf.step hf', rfl⟩
        · obtain ⟨f', hf', rfl⟩ := (step_mu_iff body a _).mp hmu
          exact ⟨f', Relation.ReflTransGen.single ⟨a, hf'⟩, rfl⟩
    obtain ⟨f, hbf, rfl⟩ := hinv
    have hfmem : f ∈ body.reachBound := by
      rcases Relation.ReflTransGen.cases_head hbf with rfl | ⟨w, hw, hwv⟩
      · exact self_mem_reachBound body
      · exact List.mem_of_mem_tail
          (mem_tail_reachBound_of_transGen body f (transGen_of_head_reflTransGen hw hwv))
    exact List.mem_map.mpr ⟨f, hfmem, rfl⟩

end RecExpr

theorem mem_reachBound_of_reachable {A : Type u} {e v : RecExpr A} (h : Reachable e v) :
    v ∈ e.reachBound := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨u, hu, huv⟩
  · exact e.self_mem_reachBound
  · exact List.mem_of_mem_tail
      (RecExpr.mem_tail_reachBound_of_transGen e v (RecExpr.transGen_of_head_reflTransGen hu huv))

theorem reachable_finite {A : Type u} (e : RecExpr A) :
    ({ v : RecExpr A | Reachable e v } : Set (RecExpr A)).Finite :=
  (finite_set_mem_list e.reachBound).subset (fun _ hv ↦ mem_reachBound_of_reachable hv)

/-- Subtype of states reachable from `e` in zero or more operational steps. -/
abbrev ReachableVert {A : Type u} (e : RecExpr A) : Type u :=
  { v : RecExpr A // Reachable e v }

instance instFiniteReachableVert {A : Type u} (e : RecExpr A) : Finite (ReachableVert e) :=
  (reachable_finite e).to_subtype

/-! ### 3. Finite Rooted Charts and Chart Generation -/

/-- A finite rooted chart (labelled transition system) over state type `Q` and action type `A`.
-/
structure Chart (Q : Type w) (A : Type u) where
  /-- Distinguished initial state of the chart. -/
  start : Q
  /-- Action-labelled transition relations on `Q`. -/
  trans : A → SetRel Q Q
  /-- Finiteness of the state space. -/
  finiteStates : Finite Q
  /-- Finiteness of the transition relation. -/
  finiteTrans : Finite { t : Q × A × Q // (t.1, t.2.2) ∈ trans t.2.1 }

section ChartBridge

/-- Equivalence between homogeneous `SetRel.LabeledBisimilar` and `SetRel.StrongBisim`. -/
theorem labeledBisimilar_self_iff_strongBisim {Q : Type w} {A : Type u}
    {T : A → SetRel Q Q} {x y : Q} :
    SetRel.LabeledBisimilar T x T y ↔ SetRel.StrongBisim T x y := by
  constructor
  · rintro ⟨B, ⟨hfwd, hbwd⟩, hxy⟩
    refine ⟨B ∪ B.inv, ⟨⟨fun u v h ↦ h.elim Or.inr Or.inl⟩, ?_⟩, Or.inl hxy⟩
    intro u v huv a u' hstep
    rcases huv with huv | huv
    · obtain ⟨v', hv', huv'⟩ := hfwd u v huv a u' hstep
      exact ⟨v', hv', Or.inl huv'⟩
    · obtain ⟨v', hv', huv'⟩ := hbwd u v huv a u' hstep
      exact ⟨v', hv', Or.inr huv'⟩
  · rintro ⟨R, hR, hxy⟩
    refine ⟨R, ⟨hR.2, ?_⟩, hxy⟩
    intro u v huv a u' hstep
    exact hR.step (hR.symm huv) hstep |>.imp fun v' ⟨hv', h⟩ ↦ ⟨hv', hR.symm h⟩

namespace Chart

/-- Embed a finite rooted `Chart Q A` as a $1$-free `Bisimulation.OneChart Q A` with empty
termination predicate. -/
@[expose] def toOneChart {Q : Type w} {A : Type u} (C : Chart Q A) :
    Bisimulation.OneChart Q A where
  start := C.start
  transSet := { t : Q × Option A × Q |
    match t.2.1 with
    | none => False
    | some a => (t.1, t.2.2) ∈ C.trans a }
  terminatesSet := ∅
  finiteVerts := C.finiteStates
  finiteTrans := by
    have := C.finiteTrans
    let f : { t : Q × Option A × Q //
        (t.1, t.2.1, t.2.2) ∈ { t : Q × Option A × Q |
          match t.2.1 with
          | none => False
          | some a => (t.1, t.2.2) ∈ C.trans a } } →
        { t : Q × A × Q // (t.1, t.2.2) ∈ C.trans t.2.1 }
      | ⟨⟨u, none, _⟩, h⟩ => False.elim h
      | ⟨⟨u, some a, v⟩, h⟩ => ⟨(u, a, v), h⟩
    refine Finite.of_injective f ?_
    rintro ⟨⟨u₁, α₁, v₁⟩, h₁⟩ ⟨⟨u₂, α₂, v₂⟩, h₂⟩ heq
    cases α₁ with
    | none => exact False.elim h₁
    | some a₁ =>
      cases α₂ with
      | none => exact False.elim h₂
      | some a₂ =>
        simp only [f, Subtype.mk.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        rfl

@[simp] theorem toOneChart_start {Q : Type w} {A : Type u} (C : Chart Q A) :
    C.toOneChart.start = C.start := rfl

@[simp, grind =] theorem toOneChart_trans_none {Q : Type w} {A : Type u} (C : Chart Q A)
    (u v : Q) : C.toOneChart.trans u none v ↔ False := Iff.rfl

@[simp, grind =] theorem toOneChart_trans_some {Q : Type w} {A : Type u} (C : Chart Q A)
    (a : A) (u v : Q) : C.toOneChart.trans u (some a) v ↔ (u, v) ∈ C.trans a := Iff.rfl

@[simp] theorem toOneChart_terminates {Q : Type w} {A : Type u} (C : Chart Q A) (u : Q) :
    C.toOneChart.terminates u ↔ False := Iff.rfl

theorem toOneChart_isOneFree {Q : Type w} {A : Type u} (C : Chart Q A) :
    C.toOneChart.IsOneFree :=
  fun _ _ h ↦ h

theorem labeledBisimilar_iff_oneBisimilar {Q₁ : Type w₁} {Q₂ : Type w₂} {A : Type u}
    (C₁ : Chart Q₁ A) (C₂ : Chart Q₂ A) :
    SetRel.LabeledBisimilar C₁.trans C₁.start C₂.trans C₂.start ↔
      C₁.toOneChart.OneBisimilar C₂.toOneChart := by
  constructor
  · rintro ⟨B, ⟨hfwd, hbwd⟩, hstart⟩
    refine ⟨fun q₁ q₂ ↦ (q₁, q₂) ∈ B,
      (Bisimulation.OneChart.IsOneBisimulation.of_isOneFree
        C₁.toOneChart_isOneFree C₂.toOneChart_isOneFree).mpr ⟨hstart, ?_⟩⟩
    intro q₁ q₂ hq
    refine ⟨?_, ?_, by simp⟩
    · intro q₁' a hstep
      exact hfwd q₁ q₂ hq a q₁' hstep
    · intro q₂' a hstep
      exact hbwd q₂ q₁ hq a q₂' hstep
  · rintro ⟨R, hR⟩
    rw [Bisimulation.OneChart.IsOneBisimulation.of_isOneFree
      C₁.toOneChart_isOneFree C₂.toOneChart_isOneFree] at hR
    refine ⟨{ p | R p.1 p.2 }, ⟨?_, ?_⟩, hR.1⟩
    · intro q₁ q₂ hq a q₁' hstep
      exact (hR.2 q₁ q₂ hq).1 q₁' a hstep
    · intro q₂ q₁ hq a q₂' hstep
      exact (hR.2 q₁ q₂ hq).2.1 q₂' a hstep

end Chart

private lemma le_list_sum_map {α : Type*} (f : α → Nat) :
    ∀ (L : List α) {x : α}, x ∈ L → f x ≤ (L.map f).sum
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: ys, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (le_list_sum_map f ys hx) (Nat.le_add_left _ _)

/-- The finite-state rooted chart generated from `e : RecExpr A`, whose vertices are
`ReachableVert e`. -/
@[expose] def chartOf {A : Type u} (e : RecExpr A) : Chart (ReachableVert e) A where
  start := ⟨e, reachable_self e⟩
  trans a := { p | Step p.1.1 a p.2.1 }
  finiteStates := instFiniteReachableVert e
  finiteTrans := by
    have : Finite (ReachableVert e) := instFiniteReachableVert e
    let bound := (e.reachBound.map (fun x ↦ x.stepDerivs.length)).sum
    let proj : { t : ReachableVert e × A × ReachableVert e // Step t.1.1 t.2.1 t.2.2.1 } →
        ReachableVert e × Fin bound := fun t ↦
      let hmem : (t.1.2.1, t.1.2.2.1) ∈ t.1.1.1.stepDerivs :=
        (t.1.1.1.mem_stepDerivs_iff t.1.2.1 t.1.2.2.1).mpr t.2
      let idx := Classical.choose (List.mem_iff_get.mp hmem)
      let hle : t.1.1.1.stepDerivs.length ≤ bound :=
        le_list_sum_map (fun x ↦ x.stepDerivs.length) e.reachBound
          (mem_reachBound_of_reachable t.1.1.2)
      (t.1.1, Fin.castLE hle idx)
    refine Finite.of_injective proj ?_
    rintro ⟨⟨u₁, a₁, v₁⟩, h₁⟩ ⟨⟨u₂, a₂, v₂⟩, h₂⟩ heq
    have hu : u₁ = u₂ := congrArg Prod.fst heq
    subst hu
    have hidx : Classical.choose (List.mem_iff_get.mp
          ((u₁.1.mem_stepDerivs_iff a₁ v₁.1).mpr h₁)) =
        Classical.choose (List.mem_iff_get.mp
          ((u₁.1.mem_stepDerivs_iff a₂ v₂.1).mpr h₂)) :=
      Fin.ext (congrArg (fun x : ReachableVert e × Fin bound ↦ x.2.val) heq)
    have hget₁ : u₁.1.stepDerivs.get (Classical.choose (List.mem_iff_get.mp
        ((u₁.1.mem_stepDerivs_iff a₁ v₁.1).mpr h₁))) = (a₁, v₁.1) :=
      Classical.choose_spec (List.mem_iff_get.mp ((u₁.1.mem_stepDerivs_iff a₁ v₁.1).mpr h₁))
    have hget₂ : u₁.1.stepDerivs.get (Classical.choose (List.mem_iff_get.mp
        ((u₁.1.mem_stepDerivs_iff a₂ v₂.1).mpr h₂))) = (a₂, v₂.1) :=
      Classical.choose_spec (List.mem_iff_get.mp ((u₁.1.mem_stepDerivs_iff a₂ v₂.1).mpr h₂))
    have hpair : (a₁, v₁.1) = (a₂, v₂.1) := by
      rw [← hget₁, ← hget₂, hidx]
    injection hpair with ha hv
    subst ha
    have hvsub : v₁ = v₂ := Subtype.ext hv
    subst hvsub
    rfl

@[simp] theorem chartOf_start {A : Type u} (e : RecExpr A) :
    (chartOf e).start = ⟨e, reachable_self e⟩ := rfl

@[simp, grind =] theorem mem_chartOf_trans_iff {A : Type u} (e : RecExpr A) (a : A)
    {u v : ReachableVert e} :
    (u, v) ∈ (chartOf e).trans a ↔ Step u.1 a v.1 := Iff.rfl

/-- Chart generation adequacy: the finite-state chart `chartOf e` is strongly bisimilar at its
start state to `e` in `stepLTS`. -/
theorem chartOf_labeledBisimilar {A : Type u} (e : RecExpr A) :
    SetRel.LabeledBisimilar (chartOf e).trans (chartOf e).start stepLTS e := by
  refine ⟨{ p : ReachableVert e × RecExpr A | p.1.1 = p.2 }, ⟨?_, ?_⟩, rfl⟩
  · rintro u x hux a v huv
    change u.1 = x at hux
    subst hux
    exact ⟨v.1, huv, rfl⟩
  · rintro x u hux a x' hstep
    change u.1 = x at hux
    subst hux
    exact ⟨⟨x', u.2.step hstep⟩, hstep, rfl⟩

end ChartBridge

section Witnesses

private theorem exists_nontrivial_chartOf_loop_and_unguarded :
    ∃ (e₁ e₂ : RecExpr Bool),
      Step e₁ true e₁ ∧
      Step e₁ false .nil ∧
      e₁ ≠ .nil ∧
      (∀ a e', ¬ Step e₂ a e') ∧
      e₁ ≠ e₂ ∧
      SetRel.LabeledBisimilar (chartOf e₁).trans (chartOf e₁).start stepLTS e₁ := by
  refine ⟨.mu (.sum (.pre true (.var 0)) (.pre false .nil)), .mu (.var 0),
    ?_, ?_, ?_, ?_, ?_, chartOf_labeledBisimilar _⟩
  · exact (step_mu_iff _ true _).mpr ⟨.var 0, .sumL (.pre true _), rfl⟩
  · exact (step_mu_iff _ false _).mpr ⟨.nil, .sumR (.pre false .nil), rfl⟩
  · intro h; cases h
  · intro a e' h
    exact not_step_mu_var_zero a e' h
  · intro h; cases h

end Witnesses

end RecursionExpr

end PaperLib
