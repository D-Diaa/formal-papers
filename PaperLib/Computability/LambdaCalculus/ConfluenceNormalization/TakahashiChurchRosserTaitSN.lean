module

public import PaperLib.Computability.TermRewriting.AbstractRewriting
public import PaperLib.Logic.ProofTheory.Rewriting

/-!
# Takahashi's Church–Rosser Theorem, Standardization, and Tait Strong Normalization

Develops the metatheory of the de Bruijn λ-calculus with unit and product types (`→, ×, 1`) in
`namespace Computability.RewritingLambda` using standard Lean axioms:

1. **Syntax and de Bruijn substitution algebra**: `LambdaTerm`, the pure fragment `isPure`,
   parallel renaming (`rename`, `shift`, `upRename`), and parallel substitution (`subst`,
   `upSubst`, `consSubst`, `subst0`) with full composition and commutation identities.
2. **Church–Rosser via Takahashi's complete development**: one-step `β`-reduction `BetaStep`,
   parallel reduction `parallelBeta`, complete development `completeDev`, Takahashi's triangle
   property `parallelBeta_completeDev`, diamond property, confluence, Church–Rosser
   (`takahashi_completeDev_churchRosser`), and normal-form uniqueness.
3. **Standardization via marked developments**: weak-head reduction `WeakHeadStep`, internal
   parallel reduction `InternalPar`, inductive standard reduction `StandardRed`, redex-marked
   terms `MarkedTerm` with de Vrijer's decreasing substitution weight `norm`, Takahashi
   factorization `parallelBeta_factor_weakHead_internal`, `InternalPar`–`WeakHeadStep`
   postponement, full standardization (`standardization_of_reflTransGen`), and weak-head
   normalization corollaries.
4. **Simply-typed λ-calculus and Tait strong normalization**: `SimpleType`, `HasType`, subject
   reduction, logical relations (`Red`, Girard–Tait CR1–CR3), the fundamental lemma, Tait's
   strong normalization theorem (`simplyTyped_tait_strongNormalization`), normal-form existence
   and uniqueness, and concrete witnesses including untypability of the `Ω` combinator.
-/

public section

namespace Computability.RewritingLambda

open Relation

/-! ### 1. De Bruijn Lambda Terms and Substitution Algebra -/

/-- De Bruijn lambda terms with unit and binary products (`→, ×, 1`). -/
inductive LambdaTerm : Type
  | var (n : ℕ) : LambdaTerm
  | lam (body : LambdaTerm) : LambdaTerm
  | app (fn arg : LambdaTerm) : LambdaTerm
  | unit : LambdaTerm
  | pair (fst snd : LambdaTerm) : LambdaTerm
  | fst (t : LambdaTerm) : LambdaTerm
  | snd (t : LambdaTerm) : LambdaTerm
  deriving DecidableEq

/-- The pure untyped λ-calculus fragment consisting only of `var`, `lam`, and `app`. -/
def LambdaTerm.isPure : LambdaTerm → Prop
  | .var _ => True
  | .lam body => body.isPure
  | .app fn arg => fn.isPure ∧ arg.isPure
  | .unit => False
  | .pair _ _ => False
  | .fst _ => False
  | .snd _ => False

@[simp] theorem LambdaTerm.isPure_var (n : ℕ) :
    (LambdaTerm.var n).isPure ↔ True := by exact Iff.rfl

@[simp] theorem LambdaTerm.isPure_lam (b : LambdaTerm) :
    (LambdaTerm.lam b).isPure ↔ b.isPure := by exact Iff.rfl

@[simp] theorem LambdaTerm.isPure_app (f a : LambdaTerm) :
    (LambdaTerm.app f a).isPure ↔ f.isPure ∧ a.isPure := by exact Iff.rfl

@[simp] theorem LambdaTerm.isPure_unit : LambdaTerm.unit.isPure ↔ False := by exact Iff.rfl

@[simp] theorem LambdaTerm.isPure_pair (a b : LambdaTerm) :
    (LambdaTerm.pair a b).isPure ↔ False := by exact Iff.rfl

@[simp] theorem LambdaTerm.isPure_fst (t : LambdaTerm) :
    (LambdaTerm.fst t).isPure ↔ False := by exact Iff.rfl

@[simp] theorem LambdaTerm.isPure_snd (t : LambdaTerm) :
    (LambdaTerm.snd t).isPure ↔ False := by exact Iff.rfl

/-- Lift a variable renaming under a λ-binder. -/
def upRename (ξ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ξ n + 1

@[simp] theorem upRename_zero (ξ : ℕ → ℕ) : upRename ξ 0 = 0 := by rfl

@[simp] theorem upRename_succ (ξ : ℕ → ℕ) (n : ℕ) : upRename ξ (n + 1) = ξ n + 1 := by rfl

@[simp] theorem upRename_id : upRename id = id := by funext n; cases n <;> rfl

theorem upRename_comp (η ξ : ℕ → ℕ) : upRename (η ∘ ξ) = upRename η ∘ upRename ξ := by
  funext n; cases n <;> rfl

/-- Parallel variable renaming on `LambdaTerm`. -/
def LambdaTerm.rename : LambdaTerm → (ℕ → ℕ) → LambdaTerm
  | .var n, ξ => .var (ξ n)
  | .lam body, ξ => .lam (body.rename (upRename ξ))
  | .app fn arg, ξ => .app (fn.rename ξ) (arg.rename ξ)
  | .unit, _ => .unit
  | .pair a b, ξ => .pair (a.rename ξ) (b.rename ξ)
  | .fst t, ξ => .fst (t.rename ξ)
  | .snd t, ξ => .snd (t.rename ξ)

@[simp] theorem rename_var (n : ℕ) (ξ : ℕ → ℕ) :
    (LambdaTerm.var n).rename ξ = .var (ξ n) := by rfl

@[simp] theorem rename_lam (b : LambdaTerm) (ξ : ℕ → ℕ) :
    (LambdaTerm.lam b).rename ξ = .lam (b.rename (upRename ξ)) := by rfl

@[simp] theorem rename_app (f a : LambdaTerm) (ξ : ℕ → ℕ) :
    (LambdaTerm.app f a).rename ξ = .app (f.rename ξ) (a.rename ξ) := by rfl

@[simp] theorem rename_unit (ξ : ℕ → ℕ) : LambdaTerm.unit.rename ξ = .unit := by rfl

@[simp] theorem rename_pair (a b : LambdaTerm) (ξ : ℕ → ℕ) :
    (LambdaTerm.pair a b).rename ξ = .pair (a.rename ξ) (b.rename ξ) := by rfl

@[simp] theorem rename_fst (t : LambdaTerm) (ξ : ℕ → ℕ) :
    (LambdaTerm.fst t).rename ξ = .fst (t.rename ξ) := by rfl

@[simp] theorem rename_snd (t : LambdaTerm) (ξ : ℕ → ℕ) :
    (LambdaTerm.snd t).rename ξ = .snd (t.rename ξ) := by rfl

/-- Shift all free de Bruijn indices up by one. -/
def LambdaTerm.shift (t : LambdaTerm) : LambdaTerm := t.rename Nat.succ

theorem LambdaTerm.shift_def (t : LambdaTerm) : t.shift = t.rename Nat.succ := by rfl

theorem rename_ext {ξ₁ ξ₂ : ℕ → ℕ} (h : ∀ n, ξ₁ n = ξ₂ n) (t : LambdaTerm) :
    t.rename ξ₁ = t.rename ξ₂ := by
  induction t generalizing ξ₁ ξ₂ with
  | var n => simp [h n]
  | lam b ih => exact congrArg LambdaTerm.lam (ih fun n ↦ by cases n <;> simp [h])
  | app f a ihf iha => simp [ihf h, iha h]
  | unit => rfl
  | pair a b iha ihb => simp [iha h, ihb h]
  | fst t ih => simp [ih h]
  | snd t ih => simp [ih h]

@[simp] theorem rename_id (t : LambdaTerm) : t.rename id = t := by
  induction t <;> simp [*]

theorem rename_rename (t : LambdaTerm) (ξ η : ℕ → ℕ) :
    (t.rename ξ).rename η = t.rename (η ∘ ξ) := by
  induction t generalizing ξ η with
  | lam b ih => simp [ih, upRename_comp]
  | _ => simp [*]

/-- Lift a parallel substitution under a λ-binder. -/
def upSubst (σ : ℕ → LambdaTerm) : ℕ → LambdaTerm
  | 0 => .var 0
  | n + 1 => (σ n).shift

@[simp] theorem upSubst_zero (σ : ℕ → LambdaTerm) : upSubst σ 0 = .var 0 := by rfl

@[simp] theorem upSubst_succ (σ : ℕ → LambdaTerm) (n : ℕ) :
    upSubst σ (n + 1) = (σ n).shift := by rfl

/-- Parallel substitution on `LambdaTerm`. -/
def LambdaTerm.subst : LambdaTerm → (ℕ → LambdaTerm) → LambdaTerm
  | .var n, σ => σ n
  | .lam body, σ => .lam (body.subst (upSubst σ))
  | .app fn arg, σ => .app (fn.subst σ) (arg.subst σ)
  | .unit, _ => .unit
  | .pair a b, σ => .pair (a.subst σ) (b.subst σ)
  | .fst t, σ => .fst (t.subst σ)
  | .snd t, σ => .snd (t.subst σ)

@[simp] theorem subst_var_apply (n : ℕ) (σ : ℕ → LambdaTerm) :
    (LambdaTerm.var n).subst σ = σ n := by rfl

@[simp] theorem subst_lam (b : LambdaTerm) (σ : ℕ → LambdaTerm) :
    (LambdaTerm.lam b).subst σ = .lam (b.subst (upSubst σ)) := by rfl

@[simp] theorem subst_app (f a : LambdaTerm) (σ : ℕ → LambdaTerm) :
    (LambdaTerm.app f a).subst σ = .app (f.subst σ) (a.subst σ) := by rfl

@[simp] theorem subst_unit (σ : ℕ → LambdaTerm) : LambdaTerm.unit.subst σ = .unit := by rfl

@[simp] theorem subst_pair (a b : LambdaTerm) (σ : ℕ → LambdaTerm) :
    (LambdaTerm.pair a b).subst σ = .pair (a.subst σ) (b.subst σ) := by rfl

@[simp] theorem subst_fst (t : LambdaTerm) (σ : ℕ → LambdaTerm) :
    (LambdaTerm.fst t).subst σ = .fst (t.subst σ) := by rfl

@[simp] theorem subst_snd (t : LambdaTerm) (σ : ℕ → LambdaTerm) :
    (LambdaTerm.snd t).subst σ = .snd (t.subst σ) := by rfl

/-- Prepend a term `u` at index `0` to a substitution `σ`. -/
def consSubst (u : LambdaTerm) (σ : ℕ → LambdaTerm) : ℕ → LambdaTerm
  | 0 => u
  | n + 1 => σ n

@[simp] theorem consSubst_zero (u : LambdaTerm) (σ : ℕ → LambdaTerm) :
    consSubst u σ 0 = u := by rfl

@[simp] theorem consSubst_succ (u : LambdaTerm) (σ : ℕ → LambdaTerm) (n : ℕ) :
    consSubst u σ (n + 1) = σ n := by rfl

/-- Substitute `u` for de Bruijn index `0` and shift remaining free variables down by one. -/
def LambdaTerm.subst0 (t u : LambdaTerm) : LambdaTerm := t.subst (consSubst u .var)

theorem LambdaTerm.subst0_def (t u : LambdaTerm) :
    t.subst0 u = t.subst (consSubst u .var) := by rfl

theorem subst_ext {σ₁ σ₂ : ℕ → LambdaTerm} (h : ∀ n, σ₁ n = σ₂ n) (t : LambdaTerm) :
    t.subst σ₁ = t.subst σ₂ := by
  induction t generalizing σ₁ σ₂ with
  | var n => exact h n
  | lam b ih =>
      exact congrArg LambdaTerm.lam (ih fun n ↦ by cases n <;> simp [h, LambdaTerm.shift])
  | app f a ihf iha => simp [ihf h, iha h]
  | unit => rfl
  | pair a b iha ihb => simp [iha h, ihb h]
  | fst t ih => simp [ih h]
  | snd t ih => simp [ih h]

@[simp] theorem upSubst_var : upSubst LambdaTerm.var = LambdaTerm.var := by
  funext n; cases n <;> rfl

@[simp] theorem subst_var (t : LambdaTerm) : t.subst LambdaTerm.var = t := by
  induction t <;> simp [*]

theorem rename_subst (t : LambdaTerm) (ξ : ℕ → ℕ) (σ : ℕ → LambdaTerm) :
    (t.rename ξ).subst σ = t.subst (σ ∘ ξ) := by
  induction t generalizing ξ σ with
  | lam b ih =>
      refine congrArg LambdaTerm.lam ((ih (upRename ξ) (upSubst σ)).trans (subst_ext ?_ b))
      intro n; cases n <;> rfl
  | _ => simp [*]

theorem subst_rename (t : LambdaTerm) (σ : ℕ → LambdaTerm) (ξ : ℕ → ℕ) :
    (t.subst σ).rename ξ = t.subst (fun k ↦ (σ k).rename ξ) := by
  induction t generalizing σ ξ with
  | lam b ih =>
      refine congrArg LambdaTerm.lam ((ih (upSubst σ) (upRename ξ)).trans (subst_ext ?_ b))
      intro n; cases n with
      | zero => rfl
      | succ k =>
          simp only [upSubst_succ, LambdaTerm.shift_def, rename_rename]
          exact rename_ext (fun _ ↦ rfl) (σ k)
  | _ => simp [*]

theorem subst_subst (t : LambdaTerm) (σ τ : ℕ → LambdaTerm) :
    (t.subst σ).subst τ = t.subst (fun k ↦ (σ k).subst τ) := by
  induction t generalizing σ τ with
  | lam b ih =>
      refine congrArg LambdaTerm.lam ((ih (upSubst σ) (upSubst τ)).trans (subst_ext ?_ b))
      intro n; cases n with
      | zero => rfl
      | succ k =>
          simp only [upSubst_succ, LambdaTerm.shift_def, rename_subst, subst_rename]
          exact subst_ext (fun _ ↦ rfl) (σ k)
  | _ => simp [*]

@[simp] theorem subst0_shift (t u : LambdaTerm) : t.shift.subst0 u = t := by
  simp only [LambdaTerm.subst0_def, LambdaTerm.shift_def, rename_subst]
  exact (subst_ext (fun _ ↦ rfl) t).trans (subst_var t)

theorem subst_upSubst_subst0 (t u : LambdaTerm) (σ : ℕ → LambdaTerm) :
    (t.subst (upSubst σ)).subst0 u = t.subst (consSubst u σ) := by
  simp only [LambdaTerm.subst0_def, subst_subst]
  refine subst_ext (fun n ↦ ?_) t
  cases n with
  | zero => rfl
  | succ k =>
      simp only [upSubst_succ, LambdaTerm.shift_def, rename_subst]
      exact (subst_ext (fun _ ↦ rfl) (σ k)).trans (subst_var (σ k))

theorem subst_subst0 (t u : LambdaTerm) (σ : ℕ → LambdaTerm) :
    (t.subst0 u).subst σ = (t.subst (upSubst σ)).subst0 (u.subst σ) := by
  rw [LambdaTerm.subst0_def, subst_subst, subst_upSubst_subst0]
  refine subst_ext (fun n ↦ ?_) t
  cases n <;> rfl

theorem rename_subst0 (t u : LambdaTerm) (ξ : ℕ → ℕ) :
    (t.subst0 u).rename ξ = (t.rename (upRename ξ)).subst0 (u.rename ξ) := by
  simp only [LambdaTerm.subst0_def, subst_rename, rename_subst]
  refine subst_ext (fun n ↦ ?_) t
  cases n <;> rfl

theorem LambdaTerm.isPure_rename {t : LambdaTerm} (ht : t.isPure) (ξ : ℕ → ℕ) :
    (t.rename ξ).isPure := by
  induction t generalizing ξ with
  | var _ => trivial
  | lam b ih => exact ih ht _
  | app f a ihf iha => exact ⟨ihf ht.1 _, iha ht.2 _⟩
  | unit | pair _ _ | fst _ | snd _ => exact False.elim ht

theorem LambdaTerm.isPure_shift {t : LambdaTerm} (ht : t.isPure) : t.shift.isPure :=
  t.isPure_rename ht Nat.succ

theorem LambdaTerm.isPure_subst {t : LambdaTerm} (ht : t.isPure) {σ : ℕ → LambdaTerm}
    (hσ : ∀ n, (σ n).isPure) : (t.subst σ).isPure := by
  induction t generalizing σ with
  | var n => exact hσ n
  | lam b ih =>
      refine ih ht (fun n ↦ ?_)
      cases n with
      | zero => trivial
      | succ k => exact LambdaTerm.isPure_shift (hσ k)
  | app f a ihf iha => exact ⟨ihf ht.1 hσ, iha ht.2 hσ⟩
  | unit | pair _ _ | fst _ | snd _ => exact False.elim ht

theorem LambdaTerm.isPure_subst0 {t u : LambdaTerm} (ht : t.isPure) (hu : u.isPure) :
    (t.subst0 u).isPure :=
  t.isPure_subst ht fun n ↦ by cases n <;> [exact hu; trivial]

/-! ### 2. Beta Reduction, Parallel Reduction, Complete Development, and Church–Rosser -/

/-- One-step `β`-reduction (function `β`, product `β₁`/`β₂`, and structural congruence). -/
inductive BetaStep : LambdaTerm → LambdaTerm → Prop
  | beta (body arg : LambdaTerm) : BetaStep (.app (.lam body) arg) (body.subst0 arg)
  | betaFst (a b : LambdaTerm) : BetaStep (.fst (.pair a b)) a
  | betaSnd (a b : LambdaTerm) : BetaStep (.snd (.pair a b)) b
  | lam {body body' : LambdaTerm} : BetaStep body body' → BetaStep (.lam body) (.lam body')
  | appLeft {fn fn' arg : LambdaTerm} :
      BetaStep fn fn' → BetaStep (.app fn arg) (.app fn' arg)
  | appRight {fn arg arg' : LambdaTerm} :
      BetaStep arg arg' → BetaStep (.app fn arg) (.app fn arg')
  | pairLeft {a a' b : LambdaTerm} :
      BetaStep a a' → BetaStep (.pair a b) (.pair a' b)
  | pairRight {a b b' : LambdaTerm} :
      BetaStep b b' → BetaStep (.pair a b) (.pair a b')
  | fst {t t' : LambdaTerm} : BetaStep t t' → BetaStep (.fst t) (.fst t')
  | snd {t t' : LambdaTerm} : BetaStep t t' → BetaStep (.snd t) (.snd t')

theorem BetaStep.isPure {t u : LambdaTerm} (h : BetaStep t u) (ht : t.isPure) : u.isPure := by
  induction h with
  | beta _ _ => exact LambdaTerm.isPure_subst0 ht.1 ht.2
  | betaFst _ _ | betaSnd _ _ | pairLeft _ | pairRight _ | fst _ | snd _ => exact False.elim ht
  | lam _ ih => exact ih ht
  | appLeft _ ih => exact ⟨ih ht.1, ht.2⟩
  | appRight _ ih => exact ⟨ht.1, ih ht.2⟩

theorem BetaStep.rename {t u : LambdaTerm} (h : BetaStep t u) (ξ : ℕ → ℕ) :
    BetaStep (t.rename ξ) (u.rename ξ) := by
  induction h generalizing ξ with
  | beta _ _ => rw [rename_subst0]; exact .beta _ _
  | betaFst _ _ => exact .betaFst _ _
  | betaSnd _ _ => exact .betaSnd _ _
  | lam _ ih => exact .lam (ih (upRename ξ))
  | appLeft _ ih => exact .appLeft (ih ξ)
  | appRight _ ih => exact .appRight (ih ξ)
  | pairLeft _ ih => exact .pairLeft (ih ξ)
  | pairRight _ ih => exact .pairRight (ih ξ)
  | fst _ ih => exact .fst (ih ξ)
  | snd _ ih => exact .snd (ih ξ)

theorem BetaStep.shift {t u : LambdaTerm} (h : BetaStep t u) : BetaStep t.shift u.shift :=
  h.rename Nat.succ

theorem BetaStep.subst {t u : LambdaTerm} (h : BetaStep t u) (σ : ℕ → LambdaTerm) :
    BetaStep (t.subst σ) (u.subst σ) := by
  induction h generalizing σ with
  | beta _ _ => rw [subst_subst0]; exact .beta _ _
  | betaFst _ _ => exact .betaFst _ _
  | betaSnd _ _ => exact .betaSnd _ _
  | lam _ ih => exact .lam (ih (upSubst σ))
  | appLeft _ ih => exact .appLeft (ih σ)
  | appRight _ ih => exact .appRight (ih σ)
  | pairLeft _ ih => exact .pairLeft (ih σ)
  | pairRight _ ih => exact .pairRight (ih σ)
  | fst _ ih => exact .fst (ih σ)
  | snd _ ih => exact .snd (ih σ)

theorem BetaStep.subst0 {t t' u : LambdaTerm} (h : BetaStep t t') :
    BetaStep (t.subst0 u) (t'.subst0 u) :=
  h.subst (consSubst u .var)

theorem reflTransGen_beta_lam {b b' : LambdaTerm} (h : ReflTransGen BetaStep b b') :
    ReflTransGen BetaStep (.lam b) (.lam b') := by
  induction h with | refl => exact .refl | tail _ hs ih => exact .tail ih (.lam hs)

theorem reflTransGen_beta_app {f f' a a' : LambdaTerm}
    (hf : ReflTransGen BetaStep f f') (ha : ReflTransGen BetaStep a a') :
    ReflTransGen BetaStep (.app f a) (.app f' a') := by
  refine ReflTransGen.trans (b := .app f' a) ?_ ?_
  · induction hf with | refl => exact .refl | tail _ hs ih => exact .tail ih (.appLeft hs)
  · induction ha with | refl => exact .refl | tail _ hs ih => exact .tail ih (.appRight hs)

theorem reflTransGen_beta_pair {a a' b b' : LambdaTerm}
    (ha : ReflTransGen BetaStep a a') (hb : ReflTransGen BetaStep b b') :
    ReflTransGen BetaStep (.pair a b) (.pair a' b') := by
  refine ReflTransGen.trans (b := .pair a' b) ?_ ?_
  · induction ha with | refl => exact .refl | tail _ hs ih => exact .tail ih (.pairLeft hs)
  · induction hb with | refl => exact .refl | tail _ hs ih => exact .tail ih (.pairRight hs)

theorem reflTransGen_beta_fst {t t' : LambdaTerm} (h : ReflTransGen BetaStep t t') :
    ReflTransGen BetaStep (.fst t) (.fst t') := by
  induction h with | refl => exact .refl | tail _ hs ih => exact .tail ih (.fst hs)

theorem reflTransGen_beta_snd {t t' : LambdaTerm} (h : ReflTransGen BetaStep t t') :
    ReflTransGen BetaStep (.snd t) (.snd t') := by
  induction h with | refl => exact .refl | tail _ hs ih => exact .tail ih (.snd hs)

/-- Takahashi's parallel `β`-reduction on `LambdaTerm`. -/
inductive parallelBeta : LambdaTerm → LambdaTerm → Prop
  | var (n : ℕ) : parallelBeta (.var n) (.var n)
  | unit : parallelBeta .unit .unit
  | lam {body body' : LambdaTerm} :
      parallelBeta body body' → parallelBeta (.lam body) (.lam body')
  | app {fn fn' arg arg' : LambdaTerm} :
      parallelBeta fn fn' → parallelBeta arg arg' → parallelBeta (.app fn arg) (.app fn' arg')
  | beta {body body' arg arg' : LambdaTerm} :
      parallelBeta body body' → parallelBeta arg arg' →
      parallelBeta (.app (.lam body) arg) (body'.subst0 arg')
  | pair {a a' b b' : LambdaTerm} :
      parallelBeta a a' → parallelBeta b b' → parallelBeta (.pair a b) (.pair a' b')
  | fst {t t' : LambdaTerm} : parallelBeta t t' → parallelBeta (.fst t) (.fst t')
  | snd {t t' : LambdaTerm} : parallelBeta t t' → parallelBeta (.snd t) (.snd t')
  | betaFst {a a' b : LambdaTerm} :
      parallelBeta a a' → parallelBeta (.fst (.pair a b)) a'
  | betaSnd {a b b' : LambdaTerm} :
      parallelBeta b b' → parallelBeta (.snd (.pair a b)) b'

theorem parallelBeta_refl (t : LambdaTerm) : parallelBeta t t := by
  induction t <;> constructor <;> assumption

theorem BetaStep.toParallelBeta {t u : LambdaTerm} (h : BetaStep t u) : parallelBeta t u := by
  induction h with
  | beta b a => exact .beta (parallelBeta_refl b) (parallelBeta_refl a)
  | betaFst a _ => exact .betaFst (parallelBeta_refl a)
  | betaSnd _ b => exact .betaSnd (parallelBeta_refl b)
  | lam _ ih => exact .lam ih
  | appLeft _ ih => exact .app ih (parallelBeta_refl _)
  | appRight _ ih => exact .app (parallelBeta_refl _) ih
  | pairLeft _ ih => exact .pair ih (parallelBeta_refl _)
  | pairRight _ ih => exact .pair (parallelBeta_refl _) ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih

theorem parallelBeta.toReflTransGen {t u : LambdaTerm} (h : parallelBeta t u) :
    ReflTransGen BetaStep t u := by
  induction h with
  | var _ | unit => exact .refl
  | lam _ ih => exact reflTransGen_beta_lam ih
  | app _ _ ihf iha => exact reflTransGen_beta_app ihf iha
  | beta _ _ ihb iha =>
      exact .trans (reflTransGen_beta_app (reflTransGen_beta_lam ihb) iha) (.single (.beta _ _))
  | pair _ _ iha ihb => exact reflTransGen_beta_pair iha ihb
  | fst _ ih => exact reflTransGen_beta_fst ih
  | snd _ ih => exact reflTransGen_beta_snd ih
  | betaFst _ ih => exact .head (.betaFst _ _) ih
  | betaSnd _ ih => exact .head (.betaSnd _ _) ih

theorem reflTransGen_parallelBeta_iff {t u : LambdaTerm} :
    ReflTransGen parallelBeta t u ↔ ReflTransGen BetaStep t u := by
  constructor <;> intro h
  · induction h with | refl => exact .refl | tail _ hs ih => exact ih.trans hs.toReflTransGen
  · induction h with | refl => exact .refl | tail _ hs ih => exact .tail ih hs.toParallelBeta

theorem parallelBeta.isPure {t u : LambdaTerm} (h : parallelBeta t u) (ht : t.isPure) :
    u.isPure := by
  induction h with
  | var _ => trivial
  | unit | pair _ _ | fst _ | snd _ | betaFst _ | betaSnd _ => exact False.elim ht
  | lam _ ih => exact ih ht
  | app _ _ ihf iha => exact ⟨ihf ht.1, iha ht.2⟩
  | beta _ _ ihb iha => exact LambdaTerm.isPure_subst0 (ihb ht.1) (iha ht.2)

theorem parallelBeta.rename {t u : LambdaTerm} (h : parallelBeta t u) (ξ : ℕ → ℕ) :
    parallelBeta (t.rename ξ) (u.rename ξ) := by
  induction h generalizing ξ with
  | lam _ ih => exact .lam (ih (upRename ξ))
  | beta _ _ ihb iha => rw [rename_subst0]; exact .beta (ihb (upRename ξ)) (iha ξ)
  | _ => constructor <;> simp_all

theorem parallelBeta.shift {t u : LambdaTerm} (h : parallelBeta t u) :
    parallelBeta t.shift u.shift :=
  h.rename Nat.succ

theorem parallelBeta.subst {t u : LambdaTerm} (h : parallelBeta t u)
    {σ τ : ℕ → LambdaTerm} (hστ : ∀ n, parallelBeta (σ n) (τ n)) :
    parallelBeta (t.subst σ) (u.subst τ) := by
  induction h generalizing σ τ with
  | var n => exact hστ n
  | unit => exact .unit
  | lam _ ih =>
      exact .lam (ih fun n ↦ by cases n with | zero => exact .var 0 | succ k => exact (hστ k).shift)
  | app _ _ ihf iha => exact .app (ihf hστ) (iha hστ)
  | beta _ _ ihb iha =>
      rw [subst_subst0]
      exact .beta (ihb fun n ↦ by
        cases n with | zero => exact .var 0 | succ k => exact (hστ k).shift) (iha hστ)
  | pair _ _ iha ihb => exact .pair (iha hστ) (ihb hστ)
  | fst _ ih => exact .fst (ih hστ)
  | snd _ ih => exact .snd (ih hστ)
  | betaFst _ ih => exact .betaFst (ih hστ)
  | betaSnd _ ih => exact .betaSnd (ih hστ)

theorem parallelBeta.subst0 {t t' u u' : LambdaTerm}
    (ht : parallelBeta t t') (hu : parallelBeta u u') :
    parallelBeta (t.subst0 u) (t'.subst0 u') :=
  ht.subst fun n ↦ by cases n <;> [exact hu; exact .var _]

/-- Takahashi's complete development `t*` contracting all redexes present in `t`. -/
def completeDev : LambdaTerm → LambdaTerm
  | .var n => .var n
  | .unit => .unit
  | .lam body => .lam (completeDev body)
  | .app (.lam body) arg => (completeDev body).subst0 (completeDev arg)
  | .app fn arg => .app (completeDev fn) (completeDev arg)
  | .pair a b => .pair (completeDev a) (completeDev b)
  | .fst (.pair a _) => completeDev a
  | .fst t => .fst (completeDev t)
  | .snd (.pair _ b) => completeDev b
  | .snd t => .snd (completeDev t)

@[simp] theorem completeDev_var (n : ℕ) : completeDev (.var n) = .var n := by rfl

@[simp] theorem completeDev_unit : completeDev .unit = .unit := by rfl

@[simp] theorem completeDev_lam (b : LambdaTerm) :
    completeDev (.lam b) = .lam (completeDev b) := by rfl

@[simp] theorem completeDev_app_lam (b a : LambdaTerm) :
    completeDev (.app (.lam b) a) = (completeDev b).subst0 (completeDev a) := by rfl

@[simp] theorem completeDev_pair (a b : LambdaTerm) :
    completeDev (.pair a b) = .pair (completeDev a) (completeDev b) := by rfl

@[simp] theorem completeDev_fst_pair (a b : LambdaTerm) :
    completeDev (.fst (.pair a b)) = completeDev a := by rfl

@[simp] theorem completeDev_snd_pair (a b : LambdaTerm) :
    completeDev (.snd (.pair a b)) = completeDev b := by rfl

theorem completeDev_isPure {t : LambdaTerm} (ht : t.isPure) : (completeDev t).isPure := by
  induction t with
  | var _ => trivial
  | lam _ ih => exact ih ht
  | app f a ihf iha =>
      cases f with
      | lam b => exact LambdaTerm.isPure_subst0 (ihf ht.1) (iha ht.2)
      | _ => exact ⟨ihf ht.1, iha ht.2⟩
  | unit | pair _ _ | fst _ | snd _ => exact False.elim ht

/-- Takahashi's triangle property: every parallel reduct `u` of `t` reduces in one parallel
step to the complete development `completeDev t`. -/
theorem parallelBeta_completeDev {t u : LambdaTerm} (h : parallelBeta t u) :
    parallelBeta u (completeDev t) := by
  induction h with
  | var n => exact .var n
  | unit => exact .unit
  | lam _ ih => exact .lam ih
  | app hf ha ihf iha =>
      cases hf with
      | lam _ =>
          dsimp [completeDev] at ihf
          cases ihf with | lam ihb => exact .beta ihb iha
      | _ => exact .app ihf iha
  | beta _ _ ihb iha => exact ihb.subst0 iha
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst ht iht =>
      cases ht with
      | pair _ _ =>
          dsimp [completeDev] at iht
          cases iht with | pair iha _ => exact .betaFst iha
      | _ => exact .fst iht
  | snd ht iht =>
      cases ht with
      | pair _ _ =>
          dsimp [completeDev] at iht
          cases iht with | pair _ ihb => exact .betaSnd ihb
      | _ => exact .snd iht
  | betaFst _ ih => exact ih
  | betaSnd _ ih => exact ih

/-- `parallelBeta` satisfies the diamond property. -/
theorem parallelBeta_diamond : IsDiamond parallelBeta := by
  rw [isDiamond_iff]
  intro t u₁ u₂ h₁ h₂
  exact Or.inr ⟨completeDev t, parallelBeta_completeDev h₁, parallelBeta_completeDev h₂⟩

/-- One-step `β`-reduction is confluent. -/
theorem betaStep_isConfluent : IsConfluent BetaStep := by
  intro t u₁ u₂ h₁ h₂
  have hc := parallelBeta_diamond.isConfluent
  obtain ⟨v, hv₁, hv₂⟩ := hc t u₁ u₂
    (reflTransGen_parallelBeta_iff.mpr h₁) (reflTransGen_parallelBeta_iff.mpr h₂)
  exact ⟨v, reflTransGen_parallelBeta_iff.mp hv₁, reflTransGen_parallelBeta_iff.mp hv₂⟩

/-- Full Church–Rosser theorem for `BetaStep` via Takahashi's complete development. -/
theorem takahashi_completeDev_churchRosser : IsChurchRosser BetaStep :=
  betaStep_isConfluent.isChurchRosser

/-- Uniqueness of `β`-normal forms. -/
theorem betaNormalForm_unique {t u v : LambdaTerm}
    (hu : HasNormalForm BetaStep t u) (hv : HasNormalForm BetaStep t v) : u = v :=
  normalForm_unique_of_isConfluent betaStep_isConfluent hu hv

/-! ### 3. Weak-Head Reduction, Marked Developments, and Standardization -/

/-- One-step weak-head `β`-reduction. -/
inductive WeakHeadStep : LambdaTerm → LambdaTerm → Prop
  | beta (body arg : LambdaTerm) : WeakHeadStep (.app (.lam body) arg) (body.subst0 arg)
  | betaFst (a b : LambdaTerm) : WeakHeadStep (.fst (.pair a b)) a
  | betaSnd (a b : LambdaTerm) : WeakHeadStep (.snd (.pair a b)) b
  | app {fn fn' arg : LambdaTerm} :
      WeakHeadStep fn fn' → WeakHeadStep (.app fn arg) (.app fn' arg)
  | fst {t t' : LambdaTerm} : WeakHeadStep t t' → WeakHeadStep (.fst t) (.fst t')
  | snd {t t' : LambdaTerm} : WeakHeadStep t t' → WeakHeadStep (.snd t) (.snd t')

theorem WeakHeadStep.toBetaStep {t u : LambdaTerm} (h : WeakHeadStep t u) : BetaStep t u := by
  induction h with
  | beta b a => exact .beta b a
  | betaFst a b => exact .betaFst a b
  | betaSnd a b => exact .betaSnd a b
  | app _ ih => exact .appLeft ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih

theorem reflTransGen_weakHead_toBeta {t u : LambdaTerm} (h : ReflTransGen WeakHeadStep t u) :
    ReflTransGen BetaStep t u := by
  induction h with | refl => exact .refl | tail _ hs ih => exact .tail ih hs.toBetaStep

private theorem reflTransGen_weakHead_app {f f' a : LambdaTerm}
    (h : ReflTransGen WeakHeadStep f f') :
    ReflTransGen WeakHeadStep (.app f a) (.app f' a) := by
  induction h with | refl => exact .refl | tail _ hs ih => exact .tail ih (.app hs)

private theorem reflTransGen_weakHead_fst {t t' : LambdaTerm}
    (h : ReflTransGen WeakHeadStep t t') :
    ReflTransGen WeakHeadStep (.fst t) (.fst t') := by
  induction h with | refl => exact .refl | tail _ hs ih => exact .tail ih (.fst hs)

private theorem reflTransGen_weakHead_snd {t t' : LambdaTerm}
    (h : ReflTransGen WeakHeadStep t t') :
    ReflTransGen WeakHeadStep (.snd t) (.snd t') := by
  induction h with | refl => exact .refl | tail _ hs ih => exact .tail ih (.snd hs)

/-- Internal parallel reduction: parallel steps that do not contract the weak-head redex. -/
inductive InternalPar : LambdaTerm → LambdaTerm → Prop
  | var (n : ℕ) : InternalPar (.var n) (.var n)
  | unit : InternalPar .unit .unit
  | lam {body body' : LambdaTerm} :
      parallelBeta body body' → InternalPar (.lam body) (.lam body')
  | pair {a a' b b' : LambdaTerm} :
      parallelBeta a a' → parallelBeta b b' → InternalPar (.pair a b) (.pair a' b')
  | app {fn fn' arg arg' : LambdaTerm} :
      InternalPar fn fn' → parallelBeta arg arg' → InternalPar (.app fn arg) (.app fn' arg')
  | fst {t t' : LambdaTerm} : InternalPar t t' → InternalPar (.fst t) (.fst t')
  | snd {t t' : LambdaTerm} : InternalPar t t' → InternalPar (.snd t) (.snd t')

theorem InternalPar.toParallelBeta {t u : LambdaTerm} (h : InternalPar t u) :
    parallelBeta t u := by
  induction h <;> constructor <;> assumption

/-- Inductive standard reduction on `LambdaTerm`. -/
inductive StandardRed : LambdaTerm → LambdaTerm → Prop
  | var (n : ℕ) : StandardRed (.var n) (.var n)
  | unit : StandardRed .unit .unit
  | lam {body body' : LambdaTerm} :
      StandardRed body body' → StandardRed (.lam body) (.lam body')
  | app {fn fn' arg arg' : LambdaTerm} :
      StandardRed fn fn' → StandardRed arg arg' → StandardRed (.app fn arg) (.app fn' arg')
  | pair {a a' b b' : LambdaTerm} :
      StandardRed a a' → StandardRed b b' → StandardRed (.pair a b) (.pair a' b')
  | fst {t t' : LambdaTerm} : StandardRed t t' → StandardRed (.fst t) (.fst t')
  | snd {t t' : LambdaTerm} : StandardRed t t' → StandardRed (.snd t) (.snd t')
  | head {t u v : LambdaTerm} : WeakHeadStep t u → StandardRed u v → StandardRed t v

theorem StandardRed.refl (t : LambdaTerm) : StandardRed t t := by
  induction t <;> constructor! <;> assumption

theorem StandardRed.toReflTransGen {t u : LambdaTerm} (h : StandardRed t u) :
    ReflTransGen BetaStep t u := by
  induction h with
  | var _ | unit => exact .refl
  | lam _ ih => exact reflTransGen_beta_lam ih
  | app _ _ ihf iha => exact reflTransGen_beta_app ihf iha
  | pair _ _ iha ihb => exact reflTransGen_beta_pair iha ihb
  | fst _ ih => exact reflTransGen_beta_fst ih
  | snd _ ih => exact reflTransGen_beta_snd ih
  | head hw _ ih => exact .head hw.toBetaStep ih

theorem StandardRed.prepend_weakHeadStar {t u v : LambdaTerm}
    (hw : ReflTransGen WeakHeadStep t u) (hs : StandardRed u v) : StandardRed t v := by
  induction hw using ReflTransGen.head_induction_on with
  | refl => exact hs
  | head hstep _ ih => exact .head hstep ih

/-- Redex-marked lambda terms representing parallel reduction derivations. -/
inductive MarkedTerm : Type
  | var (n : ℕ) : MarkedTerm
  | lam (body : MarkedTerm) : MarkedTerm
  | app (fn arg : MarkedTerm) : MarkedTerm
  | beta (body arg : MarkedTerm) : MarkedTerm
  | unit : MarkedTerm
  | pair (fst snd : MarkedTerm) : MarkedTerm
  | fst (t : MarkedTerm) : MarkedTerm
  | snd (t : MarkedTerm) : MarkedTerm
  | betaFst (a b : MarkedTerm) : MarkedTerm
  | betaSnd (a b : MarkedTerm) : MarkedTerm
  deriving DecidableEq

/-- Erase all redex marks to recover the source term. -/
def MarkedTerm.erase : MarkedTerm → LambdaTerm
  | .var n => .var n
  | .lam body => .lam body.erase
  | .app fn arg => .app fn.erase arg.erase
  | .beta body arg => .app (.lam body.erase) arg.erase
  | .unit => .unit
  | .pair a b => .pair a.erase b.erase
  | .fst t => .fst t.erase
  | .snd t => .snd t.erase
  | .betaFst a b => .fst (.pair a.erase b.erase)
  | .betaSnd a b => .snd (.pair a.erase b.erase)

/-- Contract all marked redexes to obtain the complete development of a marked term. -/
def MarkedTerm.dev : MarkedTerm → LambdaTerm
  | .var n => .var n
  | .lam body => .lam body.dev
  | .app fn arg => .app fn.dev arg.dev
  | .beta body arg => body.dev.subst0 arg.dev
  | .unit => .unit
  | .pair a b => .pair a.dev b.dev
  | .fst t => .fst t.dev
  | .snd t => .snd t.dev
  | .betaFst a _ => a.dev
  | .betaSnd _ b => b.dev

/-- Embed an unmarked `LambdaTerm` as a `MarkedTerm` with no marked redexes. -/
def MarkedTerm.ofTerm : LambdaTerm → MarkedTerm
  | .var n => .var n
  | .lam b => .lam (ofTerm b)
  | .app f a => .app (ofTerm f) (ofTerm a)
  | .unit => .unit
  | .pair a b => .pair (ofTerm a) (ofTerm b)
  | .fst t => .fst (ofTerm t)
  | .snd t => .snd (ofTerm t)

@[simp] theorem MarkedTerm.erase_ofTerm (t : LambdaTerm) : (MarkedTerm.ofTerm t).erase = t := by
  induction t <;> simp [MarkedTerm.ofTerm, MarkedTerm.erase, *]

@[simp] theorem MarkedTerm.dev_ofTerm (t : LambdaTerm) : (MarkedTerm.ofTerm t).dev = t := by
  induction t <;> simp [MarkedTerm.ofTerm, MarkedTerm.dev, *]

theorem MarkedTerm.parallelBeta (M : MarkedTerm) : parallelBeta M.erase M.dev := by
  induction M with
  | var n => exact .var n
  | unit => exact .unit
  | lam _ ih => exact .lam ih
  | app _ _ ihf iha => exact .app ihf iha
  | beta _ _ ihb iha => exact .beta ihb iha
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | betaFst _ _ iha _ => exact .betaFst iha
  | betaSnd _ _ _ ihb => exact .betaSnd ihb

private theorem exists_markedTerm_of_parallelBeta {t u : LambdaTerm} (h : parallelBeta t u) :
    ∃ M : MarkedTerm, M.erase = t ∧ M.dev = u := by
  induction h with
  | var n => exact ⟨.var n, rfl, rfl⟩
  | unit => exact ⟨.unit, rfl, rfl⟩
  | lam _ ih => obtain ⟨B, rfl, rfl⟩ := ih; exact ⟨.lam B, rfl, rfl⟩
  | app _ _ ihf iha =>
      obtain ⟨F, rfl, rfl⟩ := ihf; obtain ⟨A, rfl, rfl⟩ := iha; exact ⟨.app F A, rfl, rfl⟩
  | beta _ _ ihb iha =>
      obtain ⟨B, rfl, rfl⟩ := ihb; obtain ⟨A, rfl, rfl⟩ := iha; exact ⟨.beta B A, rfl, rfl⟩
  | pair _ _ iha ihb =>
      obtain ⟨A, rfl, rfl⟩ := iha; obtain ⟨B, rfl, rfl⟩ := ihb; exact ⟨.pair A B, rfl, rfl⟩
  | fst _ ih => obtain ⟨T, rfl, rfl⟩ := ih; exact ⟨.fst T, rfl, rfl⟩
  | snd _ ih => obtain ⟨T, rfl, rfl⟩ := ih; exact ⟨.snd T, rfl, rfl⟩
  | @betaFst _ _ b _ ih =>
      obtain ⟨A, rfl, rfl⟩ := ih
      exact ⟨.betaFst A (MarkedTerm.ofTerm b), by simp [MarkedTerm.erase], rfl⟩
  | @betaSnd a _ _ _ ih =>
      obtain ⟨B, rfl, rfl⟩ := ih
      exact ⟨.betaSnd (MarkedTerm.ofTerm a) B, by simp [MarkedTerm.erase], rfl⟩

/-- Parallel renaming on `MarkedTerm`. -/
def MarkedTerm.rename : MarkedTerm → (ℕ → ℕ) → MarkedTerm
  | .var n, ξ => .var (ξ n)
  | .lam body, ξ => .lam (body.rename (upRename ξ))
  | .app fn arg, ξ => .app (fn.rename ξ) (arg.rename ξ)
  | .beta body arg, ξ => .beta (body.rename (upRename ξ)) (arg.rename ξ)
  | .unit, _ => .unit
  | .pair a b, ξ => .pair (a.rename ξ) (b.rename ξ)
  | .fst t, ξ => .fst (t.rename ξ)
  | .snd t, ξ => .snd (t.rename ξ)
  | .betaFst a b, ξ => .betaFst (a.rename ξ) (b.rename ξ)
  | .betaSnd a b, ξ => .betaSnd (a.rename ξ) (b.rename ξ)

/-- Shift all free variables in a `MarkedTerm` up by one. -/
def MarkedTerm.shift (M : MarkedTerm) : MarkedTerm := M.rename Nat.succ

/-- Lift a substitution on `MarkedTerm` under a λ-binder. -/
def MarkedTerm.upSubst (σ : ℕ → MarkedTerm) : ℕ → MarkedTerm
  | 0 => .var 0
  | n + 1 => (σ n).shift

/-- Parallel substitution on `MarkedTerm`. -/
def MarkedTerm.subst : MarkedTerm → (ℕ → MarkedTerm) → MarkedTerm
  | .var n, σ => σ n
  | .lam body, σ => .lam (body.subst (MarkedTerm.upSubst σ))
  | .app fn arg, σ => .app (fn.subst σ) (arg.subst σ)
  | .beta body arg, σ => .beta (body.subst (MarkedTerm.upSubst σ)) (arg.subst σ)
  | .unit, _ => .unit
  | .pair a b, σ => .pair (a.subst σ) (b.subst σ)
  | .fst t, σ => .fst (t.subst σ)
  | .snd t, σ => .snd (t.subst σ)
  | .betaFst a b, σ => .betaFst (a.subst σ) (b.subst σ)
  | .betaSnd a b, σ => .betaSnd (a.subst σ) (b.subst σ)

/-- Prepend a marked term `N` at index `0` to a marked substitution `σ`. -/
def MarkedTerm.consSubst (N : MarkedTerm) (σ : ℕ → MarkedTerm) : ℕ → MarkedTerm
  | 0 => N
  | n + 1 => σ n

/-- Substitute `N` for de Bruijn index `0` in a `MarkedTerm`. -/
def MarkedTerm.subst0 (M N : MarkedTerm) : MarkedTerm := M.subst (MarkedTerm.consSubst N .var)

theorem MarkedTerm.erase_rename (M : MarkedTerm) (ξ : ℕ → ℕ) :
    (M.rename ξ).erase = M.erase.rename ξ := by
  induction M generalizing ξ <;> simp [MarkedTerm.rename, MarkedTerm.erase, *]

theorem MarkedTerm.dev_rename (M : MarkedTerm) (ξ : ℕ → ℕ) :
    (M.rename ξ).dev = M.dev.rename ξ := by
  induction M generalizing ξ with
  | beta _ _ ihb iha => simp [MarkedTerm.rename, MarkedTerm.dev, rename_subst0, ihb, iha]
  | _ => simp [MarkedTerm.rename, MarkedTerm.dev, *]

private theorem markedErase_upSubst (σ : ℕ → MarkedTerm) (n : ℕ) :
    (MarkedTerm.upSubst σ n).erase = upSubst (fun k ↦ (σ k).erase) n := by
  cases n with
  | zero => rfl
  | succ k => exact MarkedTerm.erase_rename (σ k) Nat.succ

private theorem markedDev_upSubst (σ : ℕ → MarkedTerm) (n : ℕ) :
    (MarkedTerm.upSubst σ n).dev = upSubst (fun k ↦ (σ k).dev) n := by
  cases n with
  | zero => rfl
  | succ k => exact MarkedTerm.dev_rename (σ k) Nat.succ

theorem MarkedTerm.erase_subst (M : MarkedTerm) (σ : ℕ → MarkedTerm) :
    (M.subst σ).erase = M.erase.subst (fun k ↦ (σ k).erase) := by
  induction M generalizing σ with
  | var _ => rfl
  | lam _ ih =>
      simp only [MarkedTerm.subst, MarkedTerm.erase, subst_lam]
      exact congrArg LambdaTerm.lam ((ih _).trans (subst_ext (markedErase_upSubst σ) _))
  | beta _ _ ihb iha =>
      simp only [MarkedTerm.subst, MarkedTerm.erase, subst_app, subst_lam]
      exact congrArg₂ LambdaTerm.app
        (congrArg LambdaTerm.lam ((ihb _).trans (subst_ext (markedErase_upSubst σ) _))) (iha σ)
  | _ => simp [MarkedTerm.subst, MarkedTerm.erase, *]

theorem MarkedTerm.dev_subst (M : MarkedTerm) (σ : ℕ → MarkedTerm) :
    (M.subst σ).dev = M.dev.subst (fun k ↦ (σ k).dev) := by
  induction M generalizing σ with
  | var _ => rfl
  | lam _ ih =>
      simp only [MarkedTerm.subst, MarkedTerm.dev, subst_lam]
      exact congrArg LambdaTerm.lam ((ih _).trans (subst_ext (markedDev_upSubst σ) _))
  | beta _ _ ihb iha =>
      simp only [MarkedTerm.subst, MarkedTerm.dev, subst_subst0]
      exact congrArg₂ LambdaTerm.subst0
        ((ihb _).trans (subst_ext (markedDev_upSubst σ) _)) (iha σ)
  | _ => simp [MarkedTerm.subst, MarkedTerm.dev, *]

theorem MarkedTerm.erase_subst0 (M N : MarkedTerm) :
    (M.subst0 N).erase = M.erase.subst0 N.erase :=
  (M.erase_subst _).trans (subst_ext (fun n ↦ by cases n <;> rfl) M.erase)

theorem MarkedTerm.dev_subst0 (M N : MarkedTerm) :
    (M.subst0 N).dev = M.dev.subst0 N.dev :=
  (M.dev_subst _).trans (subst_ext (fun n ↦ by cases n <;> rfl) M.dev)

private def consNat (a : ℕ) (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 => w n

/-- De Vrijer's substitution-invariant weight `norm` on `MarkedTerm`. -/
def MarkedTerm.norm : MarkedTerm → (ℕ → ℕ) → ℕ
  | .var n, w => w n
  | .lam body, w => body.norm (consNat 1 w) + 1
  | .app fn arg, w => fn.norm w + arg.norm w + 1
  | .beta body arg, w => body.norm (consNat (arg.norm w) w) + 1
  | .unit, _ => 1
  | .pair a b, w => a.norm w + b.norm w + 1
  | .fst t, w => t.norm w + 1
  | .snd t, w => t.norm w + 1
  | .betaFst a b, w => a.norm w + b.norm w + 1
  | .betaSnd a b, w => a.norm w + b.norm w + 1

private theorem MarkedTerm.norm_ext {w₁ w₂ : ℕ → ℕ} (h : ∀ n, w₁ n = w₂ n) (M : MarkedTerm) :
    M.norm w₁ = M.norm w₂ := by
  induction M generalizing w₁ w₂ with
  | var n => exact h n
  | lam _ ih => exact congrArg (· + 1) (ih fun n ↦ by cases n <;> simp [consNat, h])
  | app _ _ ihf iha => simp [MarkedTerm.norm, ihf h, iha h]
  | beta _ _ ihb iha =>
      exact congrArg (· + 1) (ihb fun n ↦ by cases n <;> simp [consNat, h, iha h])
  | unit => rfl
  | pair _ _ iha ihb => simp [MarkedTerm.norm, iha h, ihb h]
  | fst _ ih => simp [MarkedTerm.norm, ih h]
  | snd _ ih => simp [MarkedTerm.norm, ih h]
  | betaFst _ _ iha ihb => simp [MarkedTerm.norm, iha h, ihb h]
  | betaSnd _ _ iha ihb => simp [MarkedTerm.norm, iha h, ihb h]

theorem MarkedTerm.norm_rename (M : MarkedTerm) (ξ : ℕ → ℕ) (w : ℕ → ℕ) :
    (M.rename ξ).norm w = M.norm (w ∘ ξ) := by
  induction M generalizing ξ w with
  | var _ => rfl
  | lam _ ih =>
      exact congrArg (· + 1) ((ih (upRename ξ) (consNat 1 w)).trans
        (norm_ext (fun n ↦ by cases n <;> rfl) _))
  | beta _ _ ihb iha =>
      exact congrArg (· + 1) ((ihb (upRename ξ) _).trans
        (norm_ext (fun n ↦ by cases n <;> simp [consNat, iha]) _))
  | _ => simp [MarkedTerm.rename, MarkedTerm.norm, *]

/-- Exact substitution norm identity for de Vrijer's measure. -/
theorem MarkedTerm.norm_subst (M : MarkedTerm) (σ : ℕ → MarkedTerm) (w : ℕ → ℕ) :
    (M.subst σ).norm w = M.norm (fun k ↦ (σ k).norm w) := by
  induction M generalizing σ w with
  | var _ => rfl
  | lam _ ih =>
      refine congrArg (· + 1) ((ih _ _).trans (norm_ext (fun n ↦ ?_) _))
      cases n <;> simp [MarkedTerm.upSubst, MarkedTerm.shift, MarkedTerm.norm_rename,
        MarkedTerm.norm, consNat, Function.comp_def]
  | beta _ _ ihb iha =>
      refine congrArg (· + 1) ((ihb _ _).trans (norm_ext (fun n ↦ ?_) _))
      cases n <;> simp [MarkedTerm.upSubst, MarkedTerm.shift, MarkedTerm.norm_rename,
        MarkedTerm.norm, consNat, iha, Function.comp_def]
  | _ => simp [MarkedTerm.subst, MarkedTerm.norm, *]

theorem MarkedTerm.norm_subst0_lt_beta (B A : MarkedTerm) (w : ℕ → ℕ) :
    (B.subst0 A).norm w < (MarkedTerm.beta B A).norm w := by
  simp only [MarkedTerm.subst0, MarkedTerm.norm_subst, MarkedTerm.norm]
  have heq : B.norm (fun k ↦ (MarkedTerm.consSubst A MarkedTerm.var k).norm w) =
      B.norm (consNat (A.norm w) w) :=
    MarkedTerm.norm_ext (fun k ↦ by cases k <;> rfl) B
  omega

private theorem markedTerm_factor_aux :
    ∀ n : ℕ, ∀ M : MarkedTerm, M.norm (fun _ ↦ 0) = n →
      ∃ w, ReflTransGen WeakHeadStep M.erase w ∧ InternalPar w M.dev := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro M hM
      cases M with
      | var k => exact ⟨.var k, .refl, .var k⟩
      | unit => exact ⟨.unit, .refl, .unit⟩
      | lam B => exact ⟨.lam B.erase, .refl, .lam B.parallelBeta⟩
      | pair A B => exact ⟨.pair A.erase B.erase, .refl, .pair A.parallelBeta B.parallelBeta⟩
      | app F A =>
          have hlt : F.norm (fun _ ↦ 0) < n := by rw [← hM]; simp [MarkedTerm.norm]; omega
          obtain ⟨wF, hwh, hint⟩ := ih _ hlt F rfl
          exact ⟨.app wF A.erase, reflTransGen_weakHead_app hwh, .app hint A.parallelBeta⟩
      | fst T =>
          have hlt : T.norm (fun _ ↦ 0) < n := by rw [← hM]; simp [MarkedTerm.norm]
          obtain ⟨wT, hwh, hint⟩ := ih _ hlt T rfl
          exact ⟨.fst wT, reflTransGen_weakHead_fst hwh, .fst hint⟩
      | snd T =>
          have hlt : T.norm (fun _ ↦ 0) < n := by rw [← hM]; simp [MarkedTerm.norm]
          obtain ⟨wT, hwh, hint⟩ := ih _ hlt T rfl
          exact ⟨.snd wT, reflTransGen_weakHead_snd hwh, .snd hint⟩
      | beta B A =>
          have hlt : (B.subst0 A).norm (fun _ ↦ 0) < n := by
            rw [← hM]; exact MarkedTerm.norm_subst0_lt_beta B A (fun _ ↦ 0)
          obtain ⟨w, hwh, hint⟩ := ih _ hlt (B.subst0 A) rfl
          rw [MarkedTerm.erase_subst0] at hwh; rw [MarkedTerm.dev_subst0] at hint
          exact ⟨w, .head (.beta B.erase A.erase) hwh, hint⟩
      | betaFst A B =>
          have hlt : A.norm (fun _ ↦ 0) < n := by rw [← hM]; simp [MarkedTerm.norm]; omega
          obtain ⟨w, hwh, hint⟩ := ih _ hlt A rfl
          exact ⟨w, .head (.betaFst A.erase B.erase) hwh, hint⟩
      | betaSnd A B =>
          have hlt : B.norm (fun _ ↦ 0) < n := by rw [← hM]; simp [MarkedTerm.norm]; omega
          obtain ⟨w, hwh, hint⟩ := ih _ hlt B rfl
          exact ⟨w, .head (.betaSnd A.erase B.erase) hwh, hint⟩

/-- Takahashi factorization: every parallel step `parallelBeta t u` factors into a weak-head
reduction sequence followed by an internal parallel step. -/
theorem parallelBeta_factor_weakHead_internal {t u : LambdaTerm} (h : parallelBeta t u) :
    ∃ w, ReflTransGen WeakHeadStep t w ∧ InternalPar w u := by
  obtain ⟨M, hMe, hMd⟩ := exists_markedTerm_of_parallelBeta h
  rw [← hMe, ← hMd]
  exact markedTerm_factor_aux (M.norm (fun _ ↦ 0)) M rfl

/-- Postponement of `InternalPar` past `WeakHeadStep`. -/
theorem internalPar_weakHeadStep_postpone {w u v : LambdaTerm}
    (hi : InternalPar w u) (hw : WeakHeadStep u v) :
    ∃ w', ReflTransGen WeakHeadStep w w' ∧ InternalPar w' v := by
  induction hw generalizing w with
  | beta b' a' =>
      cases hi with | app hf ha => cases hf with | lam hb =>
        obtain ⟨w', hwh, hint⟩ := parallelBeta_factor_weakHead_internal (hb.subst0 ha)
        exact ⟨w', .head (.beta _ _) hwh, hint⟩
  | betaFst a' b' =>
      cases hi with | fst ht => cases ht with | pair ha _ =>
        obtain ⟨w', hwh, hint⟩ := parallelBeta_factor_weakHead_internal ha
        exact ⟨w', .head (.betaFst _ _) hwh, hint⟩
  | betaSnd a' b' =>
      cases hi with | snd ht => cases ht with | pair _ hb =>
        obtain ⟨w', hwh, hint⟩ := parallelBeta_factor_weakHead_internal hb
        exact ⟨w', .head (.betaSnd _ _) hwh, hint⟩
  | app _ ih =>
      cases hi with | app hf ha =>
        obtain ⟨f', hwh, hint⟩ := ih hf
        exact ⟨.app f' _, reflTransGen_weakHead_app hwh, .app hint ha⟩
  | fst _ ih =>
      cases hi with | fst ht =>
        obtain ⟨t', hwh, hint⟩ := ih ht
        exact ⟨.fst t', reflTransGen_weakHead_fst hwh, .fst hint⟩
  | snd _ ih =>
      cases hi with | snd ht =>
        obtain ⟨t', hwh, hint⟩ := ih ht
        exact ⟨.snd t', reflTransGen_weakHead_snd hwh, .snd hint⟩

private theorem standardRed_prepend_aux {u v : LambdaTerm} (huv : StandardRed u v) :
    (∀ t, InternalPar t u → StandardRed t v) ∧
      (∀ t, parallelBeta t u → StandardRed t v) := by
  have mkPar {x y : LambdaTerm} (h : ∀ t, InternalPar t x → StandardRed t y) :
      ∀ t, parallelBeta t x → StandardRed t y := by
    intro t hp
    obtain ⟨w, hwh, hint⟩ := parallelBeta_factor_weakHead_internal hp
    exact StandardRed.prepend_weakHeadStar hwh (h w hint)
  induction huv with
  | var n =>
      have h : ∀ t, InternalPar t (.var n) → StandardRed t (.var n) := by
        intro t ht; cases ht; exact .var n
      exact ⟨h, mkPar h⟩
  | unit =>
      have h : ∀ t, InternalPar t .unit → StandardRed t .unit := by
        intro t ht; cases ht; exact .unit
      exact ⟨h, mkPar h⟩
  | @lam b b' _ ih =>
      have h : ∀ t, InternalPar t (.lam b) → StandardRed t (.lam b') := by
        intro t ht; cases ht with | lam hb => exact .lam (ih.2 _ hb)
      exact ⟨h, mkPar h⟩
  | @app f f' a a' _ _ ihf iha =>
      have h : ∀ t, InternalPar t (.app f a) → StandardRed t (.app f' a') := by
        intro t ht; cases ht with | app hf ha => exact .app (ihf.1 _ hf) (iha.2 _ ha)
      exact ⟨h, mkPar h⟩
  | @pair a a' b b' _ _ iha ihb =>
      have h : ∀ t, InternalPar t (.pair a b) → StandardRed t (.pair a' b') := by
        intro t ht; cases ht with | pair ha hb => exact .pair (iha.2 _ ha) (ihb.2 _ hb)
      exact ⟨h, mkPar h⟩
  | @fst u₀ u₀' _ ih =>
      have h : ∀ t, InternalPar t (.fst u₀) → StandardRed t (.fst u₀') := by
        intro t ht; cases ht with | fst ht' => exact .fst (ih.1 _ ht')
      exact ⟨h, mkPar h⟩
  | @snd u₀ u₀' _ ih =>
      have h : ∀ t, InternalPar t (.snd u₀) → StandardRed t (.snd u₀') := by
        intro t ht; cases ht with | snd ht' => exact .snd (ih.1 _ ht')
      exact ⟨h, mkPar h⟩
  | @head x u₁ y hw _ ih =>
      have h : ∀ t, InternalPar t x → StandardRed t y := by
        intro t ht
        obtain ⟨t', hwh, hint⟩ := internalPar_weakHeadStep_postpone ht hw
        exact StandardRed.prepend_weakHeadStar hwh (ih.1 t' hint)
      exact ⟨h, mkPar h⟩

/-- Prepend an internal parallel reduction to a standard reduction. -/
theorem StandardRed.prepend_internalPar {t u v : LambdaTerm}
    (hi : InternalPar t u) (hs : StandardRed u v) : StandardRed t v :=
  (standardRed_prepend_aux hs).1 t hi

/-- Prepend a parallel `β`-reduction step to a standard reduction. -/
theorem StandardRed.prepend_parallelBeta {t u v : LambdaTerm}
    (hp : parallelBeta t u) (hs : StandardRed u v) : StandardRed t v :=
  (standardRed_prepend_aux hs).2 t hp

/-- Full Standardization Theorem: every `β`-reduction sequence admits a standard reduction. -/
theorem standardization_of_reflTransGen {t u : LambdaTerm} (h : ReflTransGen BetaStep t u) :
    StandardRed t u := by
  have hp : ReflTransGen parallelBeta t u := reflTransGen_parallelBeta_iff.mpr h
  clear h
  induction hp using ReflTransGen.head_induction_on with
  | refl => exact StandardRed.refl u
  | head hstep _ ih => exact ih.prepend_parallelBeta hstep

/-- Exact equivalence between `StandardRed` and multi-step `β`-reduction. -/
theorem standardization_iff {t u : LambdaTerm} :
    StandardRed t u ↔ ReflTransGen BetaStep t u :=
  ⟨StandardRed.toReflTransGen, standardization_of_reflTransGen⟩

private theorem standardRed_lam_weakHead {t v : LambdaTerm} (h : StandardRed t (.lam v)) :
    ∃ v', ReflTransGen WeakHeadStep t (.lam v') := by
  generalize hu : LambdaTerm.lam v = u at h
  induction h generalizing v with
  | lam _ => cases hu; exact ⟨_, .refl⟩
  | head hw _ ih =>
      obtain ⟨v', hwh⟩ := ih hu
      exact ⟨v', .head hw hwh⟩
  | var _ | unit | app _ _ | pair _ _ | fst _ | snd _ => cases hu

private theorem standardRed_pair_weakHead {t a b : LambdaTerm}
    (h : StandardRed t (.pair a b)) :
    ∃ a' b', ReflTransGen WeakHeadStep t (.pair a' b') := by
  generalize hu : LambdaTerm.pair a b = u at h
  induction h generalizing a b with
  | pair _ _ => cases hu; exact ⟨_, _, .refl⟩
  | head hw _ ih =>
      obtain ⟨a', b', hwh⟩ := ih hu
      exact ⟨a', b', .head hw hwh⟩
  | var _ | unit | lam _ | app _ _ | fst _ | snd _ => cases hu

private theorem standardRed_unit_weakHead {t : LambdaTerm} (h : StandardRed t .unit) :
    ReflTransGen WeakHeadStep t .unit := by
  generalize hu : LambdaTerm.unit = u at h
  induction h with
  | unit => exact .refl
  | head hw _ ih => exact .head hw (ih hu)
  | var _ | lam _ | app _ _ | pair _ _ | fst _ | snd _ => cases hu

/-- Weak-head normalization corollary for abstractions. -/
theorem weakHead_lam_of_reflTransGen {t v : LambdaTerm}
    (h : ReflTransGen BetaStep t (.lam v)) :
    ∃ v', ReflTransGen WeakHeadStep t (.lam v') :=
  standardRed_lam_weakHead (standardization_of_reflTransGen h)

/-- Weak-head normalization corollary for pairs. -/
theorem weakHead_pair_of_reflTransGen {t a b : LambdaTerm}
    (h : ReflTransGen BetaStep t (.pair a b)) :
    ∃ a' b', ReflTransGen WeakHeadStep t (.pair a' b') :=
  standardRed_pair_weakHead (standardization_of_reflTransGen h)

/-- Weak-head normalization corollary for unit. -/
theorem weakHead_unit_of_reflTransGen {t : LambdaTerm}
    (h : ReflTransGen BetaStep t .unit) :
    ReflTransGen WeakHeadStep t .unit :=
  standardRed_unit_weakHead (standardization_of_reflTransGen h)

/-! ### 4. Simply-Typed Lambda Calculus, Subject Reduction, and Tait Strong Normalization -/

/-- Simple types with base types, unit, function arrows, and binary products (`→, ×, 1`). -/
inductive SimpleType : Type
  | base (k : ℕ) : SimpleType
  | unit : SimpleType
  | arrow (dom cod : SimpleType) : SimpleType
  | prod (fst snd : SimpleType) : SimpleType
  deriving DecidableEq

/-- De Bruijn typing judgment `Γ ⊢ t : τ` for the simply-typed λ-calculus. -/
inductive HasType : List SimpleType → LambdaTerm → SimpleType → Prop
  | var {Γ : List SimpleType} {n : ℕ} {τ : SimpleType} :
      Γ[n]? = some τ → HasType Γ (.var n) τ
  | unit {Γ : List SimpleType} : HasType Γ .unit .unit
  | lam {Γ : List SimpleType} {body : LambdaTerm} {σ τ : SimpleType} :
      HasType (σ :: Γ) body τ → HasType Γ (.lam body) (.arrow σ τ)
  | app {Γ : List SimpleType} {fn arg : LambdaTerm} {σ τ : SimpleType} :
      HasType Γ fn (.arrow σ τ) → HasType Γ arg σ → HasType Γ (.app fn arg) τ
  | pair {Γ : List SimpleType} {a b : LambdaTerm} {σ τ : SimpleType} :
      HasType Γ a σ → HasType Γ b τ → HasType Γ (.pair a b) (.prod σ τ)
  | fst {Γ : List SimpleType} {t : LambdaTerm} {σ τ : SimpleType} :
      HasType Γ t (.prod σ τ) → HasType Γ (.fst t) σ
  | snd {Γ : List SimpleType} {t : LambdaTerm} {σ τ : SimpleType} :
      HasType Γ t (.prod σ τ) → HasType Γ (.snd t) τ

theorem HasType.rename {Γ Δ : List SimpleType} {t : LambdaTerm} {τ : SimpleType}
    (ht : HasType Γ t τ) {ξ : ℕ → ℕ}
    (hξ : ∀ n σ, Γ[n]? = some σ → Δ[ξ n]? = some σ) :
    HasType Δ (t.rename ξ) τ := by
  induction ht generalizing Δ ξ with
  | var hn => exact .var (hξ _ _ hn)
  | unit => exact .unit
  | @lam Γ b σ τ _ ih =>
      refine .lam (ih fun n α hn ↦ ?_)
      cases n with
      | zero => exact hn
      | succ k => exact hξ k α hn
  | app _ _ ihf iha => exact .app (ihf hξ) (iha hξ)
  | pair _ _ iha ihb => exact .pair (iha hξ) (ihb hξ)
  | fst _ ih => exact .fst (ih hξ)
  | snd _ ih => exact .snd (ih hξ)

theorem HasType.shift {Γ : List SimpleType} {t : LambdaTerm} {σ τ : SimpleType}
    (ht : HasType Γ t τ) : HasType (σ :: Γ) t.shift τ :=
  ht.rename fun _ _ hn ↦ hn

theorem HasType.subst {Γ Δ : List SimpleType} {t : LambdaTerm} {τ : SimpleType}
    (ht : HasType Γ t τ) {sub : ℕ → LambdaTerm}
    (hsub : ∀ n σ, Γ[n]? = some σ → HasType Δ (sub n) σ) :
    HasType Δ (t.subst sub) τ := by
  induction ht generalizing Δ sub with
  | var hn => exact hsub _ _ hn
  | unit => exact .unit
  | @lam Γ b σ τ _ ih =>
      refine .lam (ih fun n α hn ↦ ?_)
      cases n with
      | zero => exact .var hn
      | succ k => exact (hsub k α hn).shift
  | app _ _ ihf iha => exact .app (ihf hsub) (iha hsub)
  | pair _ _ iha ihb => exact .pair (iha hsub) (ihb hsub)
  | fst _ ih => exact .fst (ih hsub)
  | snd _ ih => exact .snd (ih hsub)

theorem HasType.subst0 {Γ : List SimpleType} {body u : LambdaTerm} {σ τ : SimpleType}
    (hb : HasType (σ :: Γ) body τ) (hu : HasType Γ u σ) :
    HasType Γ (body.subst0 u) τ :=
  hb.subst fun n _ hn ↦ by
    cases n with
    | zero => cases hn; exact hu
    | succ k => exact .var hn

/-- Subject reduction for one-step `β`-reduction. -/
theorem HasType.betaStep {Γ : List SimpleType} {t t' : LambdaTerm} {τ : SimpleType}
    (ht : HasType Γ t τ) (hstep : BetaStep t t') : HasType Γ t' τ := by
  induction hstep generalizing Γ τ with
  | beta _ _ => cases ht with | app hf ha => cases hf with | lam hb => exact hb.subst0 ha
  | betaFst _ _ => cases ht with | fst hp => cases hp with | pair ha _ => exact ha
  | betaSnd _ _ => cases ht with | snd hp => cases hp with | pair _ hb => exact hb
  | lam _ ih => cases ht with | lam hb => exact .lam (ih hb)
  | appLeft _ ih => cases ht with | app hf ha => exact .app (ih hf) ha
  | appRight _ ih => cases ht with | app hf ha => exact .app hf (ih ha)
  | pairLeft _ ih => cases ht with | pair ha hb => exact .pair (ih ha) hb
  | pairRight _ ih => cases ht with | pair ha hb => exact .pair ha (ih hb)
  | fst _ ih => cases ht with | fst hp => exact .fst (ih hp)
  | snd _ ih => cases ht with | snd hp => exact .snd (ih hp)

/-- Subject reduction for multi-step `β`-reduction. -/
theorem HasType.reflTransGen {Γ : List SimpleType} {t u : LambdaTerm} {τ : SimpleType}
    (ht : HasType Γ t τ) (hred : ReflTransGen BetaStep t u) : HasType Γ u τ := by
  induction hred with
  | refl => exact ht
  | tail _ hstep ih => exact ih.betaStep hstep

/-- A term is `β`-strongly normalizing (`Relation.IsStronglyNormalizing BetaStep t`). -/
def IsBetaSN (t : LambdaTerm) : Prop := IsStronglyNormalizing BetaStep t

theorem isBetaSN_def (t : LambdaTerm) : IsBetaSN t = IsStronglyNormalizing BetaStep t := by rfl

private theorem isBetaSN_back_sim {f : LambdaTerm → LambdaTerm}
    (hstep : ∀ {a b}, BetaStep a b → BetaStep (f a) (f b)) {t : LambdaTerm}
    (hf : IsBetaSN (f t)) : IsBetaSN t := by
  rw [isBetaSN_def, isStronglyNormalizing_iff] at hf ⊢
  generalize hu : f t = u at hf
  induction hf generalizing t with
  | intro _ _ ih =>
      refine Acc.intro t (fun t' ht' ↦ ?_)
      subst hu
      exact ih (f t') (hstep ht') rfl

private theorem isBetaSN_unit : IsBetaSN .unit := by
  refine isStronglyNormalizing_of_isNormalForm (fun b hb ↦ ?_)
  cases hb

/-- Neutral terms (variables, applications, projections): non-introduction forms. -/
def IsNeutral : LambdaTerm → Prop
  | .var _ => True
  | .app _ _ => True
  | .fst _ => True
  | .snd _ => True
  | .lam _ => False
  | .unit => False
  | .pair _ _ => False

@[simp] theorem isNeutral_var (n : ℕ) : IsNeutral (.var n) ↔ True := by exact Iff.rfl

@[simp] theorem isNeutral_app (f a : LambdaTerm) : IsNeutral (.app f a) ↔ True := by exact Iff.rfl

@[simp] theorem isNeutral_fst (t : LambdaTerm) : IsNeutral (.fst t) ↔ True := by exact Iff.rfl

@[simp] theorem isNeutral_snd (t : LambdaTerm) : IsNeutral (.snd t) ↔ True := by exact Iff.rfl

@[simp] theorem isNeutral_lam (b : LambdaTerm) : IsNeutral (.lam b) ↔ False := by exact Iff.rfl

@[simp] theorem isNeutral_unit : IsNeutral .unit ↔ False := by exact Iff.rfl

@[simp] theorem isNeutral_pair (a b : LambdaTerm) :
    IsNeutral (.pair a b) ↔ False := by exact Iff.rfl

/-- Tait's reducibility predicate (logical relation) indexed by `SimpleType`. -/
def Red : SimpleType → LambdaTerm → Prop
  | .base _ => IsBetaSN
  | .unit => IsBetaSN
  | .arrow σ τ => fun t ↦ ∀ u, Red σ u → Red τ (.app t u)
  | .prod σ τ => fun t ↦ Red σ (.fst t) ∧ Red τ (.snd t)

private theorem red_candidates (τ : SimpleType) :
    (∀ t, Red τ t → IsBetaSN t) ∧
    (∀ t t', Red τ t → BetaStep t t' → Red τ t') ∧
    (∀ t, IsNeutral t → (∀ t', BetaStep t t' → Red τ t') → Red τ t) := by
  induction τ with
  | base k =>
      refine ⟨fun _ h ↦ h, fun _ _ ht hstep ↦ ht.step hstep, fun t _ h ↦ ?_⟩
      exact isStronglyNormalizing_iff_forall_step.mpr h
  | unit =>
      refine ⟨fun _ h ↦ h, fun _ _ ht hstep ↦ ht.step hstep, fun t _ h ↦ ?_⟩
      exact isStronglyNormalizing_iff_forall_step.mpr h
  | arrow σ τ ihσ ihτ =>
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        have hvar : Red σ (.var 0) :=
          ihσ.2.2 (.var 0) trivial (fun _ hstep ↦ by cases hstep)
        have hsn : IsBetaSN (.app t (.var 0)) := ihτ.1 _ (ht (.var 0) hvar)
        exact isBetaSN_back_sim BetaStep.appLeft hsn
      · intro t t' ht hstep u hu
        exact ihτ.2.1 _ _ (ht u hu) (.appLeft hstep)
      · intro t hneut ht u hu
        have hsnU : IsBetaSN u := ihσ.1 u hu
        rw [isBetaSN_def, isStronglyNormalizing_iff] at hsnU
        induction hsnU with
        | intro u _ ihu =>
            refine ihτ.2.2 (.app t u) trivial (fun v hv ↦ ?_)
            cases hv with
            | beta _ _ => exact False.elim hneut
            | appLeft ht' => exact ht _ ht' u hu
            | appRight hu' => exact ihu _ hu' (ihσ.2.1 _ _ hu hu')
  | prod σ τ ihσ ihτ =>
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        exact isBetaSN_back_sim BetaStep.fst (ihσ.1 _ ht.1)
      · intro t t' ht hstep
        exact ⟨ihσ.2.1 _ _ ht.1 (.fst hstep), ihτ.2.1 _ _ ht.2 (.snd hstep)⟩
      · intro t hneut ht
        refine ⟨ihσ.2.2 (.fst t) trivial (fun v hv ↦ ?_),
          ihτ.2.2 (.snd t) trivial (fun v hv ↦ ?_)⟩
        · cases hv with
          | betaFst _ _ => exact False.elim hneut
          | fst ht' => exact (ht _ ht').1
        · cases hv with
          | betaSnd _ _ => exact False.elim hneut
          | snd ht' => exact (ht _ ht').2

/-- Girard–Tait CR1: reducible terms are `β`-strongly normalizing. -/
theorem red_sn {τ : SimpleType} {t : LambdaTerm} (h : Red τ t) : IsBetaSN t :=
  (red_candidates τ).1 t h

/-- Girard–Tait CR2: reducibility is preserved under `BetaStep`. -/
theorem red_step {τ : SimpleType} {t t' : LambdaTerm} (h : Red τ t) (hs : BetaStep t t') :
    Red τ t' :=
  (red_candidates τ).2.1 t t' h hs

/-- Girard–Tait CR3: neutral terms whose one-step reducts are reducible are reducible. -/
theorem red_neutral {τ : SimpleType} {t : LambdaTerm} (hneut : IsNeutral t)
    (h : ∀ t', BetaStep t t' → Red τ t') : Red τ t :=
  (red_candidates τ).2.2 t hneut h

theorem red_var (τ : SimpleType) (n : ℕ) : Red τ (.var n) :=
  red_neutral trivial (fun _ h ↦ by cases h)

theorem red_unit : Red .unit .unit := isBetaSN_unit

theorem red_pair {σ τ : SimpleType} {a b : LambdaTerm} (ha : Red σ a) (hb : Red τ b) :
    Red (.prod σ τ) (.pair a b) := by
  have hsna : IsBetaSN a := red_sn ha
  have hsnb : IsBetaSN b := red_sn hb
  rw [isBetaSN_def, isStronglyNormalizing_iff] at hsna hsnb
  have hfst : ∀ x, Acc (fun y z ↦ BetaStep z y) x → Red σ x →
      ∀ y, Acc (fun u v ↦ BetaStep v u) y → Red τ y → Red σ (.fst (.pair x y)) := by
    intro x hax; induction hax with
    | intro x _ ihx =>
        intro hrx y hay; induction hay with
        | intro y _ ihy =>
            intro hry; refine red_neutral trivial (fun v hv ↦ ?_)
            cases hv with
            | betaFst _ _ => exact hrx
            | fst hp => cases hp with
              | pairLeft hx' => exact ihx _ hx' (red_step hrx hx') y (Acc.intro y ‹_›) hry
              | pairRight hy' => exact ihy _ hy' (red_step hry hy')
  have hsnd : ∀ x, Acc (fun y z ↦ BetaStep z y) x → Red σ x →
      ∀ y, Acc (fun u v ↦ BetaStep v u) y → Red τ y → Red τ (.snd (.pair x y)) := by
    intro x hax; induction hax with
    | intro x _ ihx =>
        intro hrx y hay; induction hay with
        | intro y _ ihy =>
            intro hry; refine red_neutral trivial (fun v hv ↦ ?_)
            cases hv with
            | betaSnd _ _ => exact hry
            | snd hp => cases hp with
              | pairLeft hx' => exact ihx _ hx' (red_step hrx hx') y (Acc.intro y ‹_›) hry
              | pairRight hy' => exact ihy _ hy' (red_step hry hy')
  exact ⟨hfst a hsna ha b hsnb hb, hsnd a hsna ha b hsnb hb⟩

theorem red_lam {σ τ : SimpleType} {body : LambdaTerm}
    (h : ∀ u, Red σ u → Red τ (body.subst0 u)) : Red (.arrow σ τ) (.lam body) := by
  intro u hu
  have hsnB : IsBetaSN body :=
    isBetaSN_back_sim BetaStep.subst0 (red_sn (h (.var 0) (red_var σ 0)))
  have hsnU : IsBetaSN u := red_sn hu
  rw [isBetaSN_def, isStronglyNormalizing_iff] at hsnB hsnU
  revert h u hu hsnU
  induction hsnB with
  | intro body _ ihb =>
      intro h u hu hsnU
      revert hu
      induction hsnU with
      | intro u _ ihu =>
          intro hu
          refine red_neutral trivial (fun v hv ↦ ?_)
          cases hv with
          | beta _ _ => exact h u hu
          | appLeft hf' => cases hf' with | lam hb' =>
              exact ihb _ hb' (fun w hw ↦ red_step (h w hw) (BetaStep.subst0 hb'))
                u hu (Acc.intro u ‹_›)
          | appRight hu' => exact ihu _ hu' (red_step hu hu')

/-- Fundamental Lemma of Logical Relations: well-typed substitutions preserve reducibility. -/
theorem hasType_red_subst {Γ : List SimpleType} {t : LambdaTerm} {τ : SimpleType}
    (ht : HasType Γ t τ) {sub : ℕ → LambdaTerm}
    (hsub : ∀ n σ, Γ[n]? = some σ → Red σ (sub n)) : Red τ (t.subst sub) := by
  induction ht generalizing sub with
  | var hn => exact hsub _ _ hn
  | unit => exact red_unit
  | @lam Γ body σ τ _ ih =>
      refine red_lam (fun u hu ↦ ?_)
      rw [subst_upSubst_subst0]
      refine ih (fun n α hn ↦ ?_)
      cases n with
      | zero => cases hn; exact hu
      | succ k => exact hsub k α hn
  | app _ _ ihf iha => exact ihf hsub _ (iha hsub)
  | pair _ _ iha ihb => exact red_pair (iha hsub) (ihb hsub)
  | fst _ ih => exact (ih hsub).1
  | snd _ ih => exact (ih hsub).2

/-- Tait's Strong Normalization Theorem: every simply-typed lambda term is `β`-strongly
normalizing. -/
theorem simplyTyped_tait_strongNormalization {Γ : List SimpleType} {t : LambdaTerm}
    {τ : SimpleType} (ht : HasType Γ t τ) : IsStronglyNormalizing BetaStep t := by
  have hred : Red τ (t.subst LambdaTerm.var) :=
    hasType_red_subst ht (fun n σ _ ↦ red_var σ n)
  rw [subst_var] at hred
  exact red_sn hred

/-- Existence and uniqueness of `β`-normal forms for simply-typed terms. -/
theorem existsUnique_betaNormalForm_of_hasType {Γ : List SimpleType} {t : LambdaTerm}
    {τ : SimpleType} (ht : HasType Γ t τ) : ∃! v, HasNormalForm BetaStep t v := by
  have hwn := (simplyTyped_tait_strongNormalization ht).isWeaklyNormalizing
  rw [isWeaklyNormalizing_iff] at hwn
  obtain ⟨v, hv⟩ := hwn
  exact ⟨v, hv, fun u hu ↦ betaNormalForm_unique hu hv⟩

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- Church identity combinator `λx. x`. -/
def combI : LambdaTerm := .lam (.var 0)

/-- Church K combinator `λx. λy. x`. -/
def combK : LambdaTerm := .lam (.lam (.var 1))

/-- Church S combinator `λx. λy. λz. (x z)(y z)`. -/
def combS : LambdaTerm :=
    .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))

/-- Untyped self-application loop `Ω = (λx. x x)(λx. x x)`. -/
def omega : LambdaTerm :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))

theorem combI_hasType (σ : SimpleType) : HasType [] combI (.arrow σ σ) := by
  exact .lam (.var rfl)

theorem combK_hasType (σ τ : SimpleType) : HasType [] combK (.arrow σ (.arrow τ σ)) := by
  exact .lam (.lam (.var rfl))

theorem combS_hasType (α β γ : SimpleType) :
    HasType [] combS (.arrow (.arrow α (.arrow β γ)) (.arrow (.arrow α β) (.arrow α γ))) := by
  exact .lam (.lam (.lam (.app (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl)))))

theorem betaStep_app_combI_unit : BetaStep (.app combI .unit) .unit := by
  exact .beta (.var 0) .unit

theorem parallelBeta_app_combI_unit : parallelBeta (.app combI .unit) .unit := by
  exact .beta (.var 0) .unit

theorem standardRed_pair_proj_witness :
    StandardRed (.fst (.pair (.app combI .unit) combI)) .unit := by
  exact .head (.betaFst (.app combI .unit) combI) (.head (.beta (.var 0) .unit) .unit)

theorem betaStep_omega : BetaStep omega omega := by
  exact .beta (.app (.var 0) (.var 0)) (.lam (.app (.var 0) (.var 0)))

theorem not_isStronglyNormalizing_omega : ¬ IsStronglyNormalizing BetaStep omega := by
  rw [isStronglyNormalizing_iff_no_infinite_seq]
  push Not
  exact ⟨fun _ ↦ omega, rfl, fun _ ↦ betaStep_omega⟩

theorem not_hasType_omega : ¬ ∃ Γ τ, HasType Γ omega τ := by
  rintro ⟨Γ, τ, ht⟩
  exact not_isStronglyNormalizing_omega (simplyTyped_tait_strongNormalization ht)

end Computability.RewritingLambda
