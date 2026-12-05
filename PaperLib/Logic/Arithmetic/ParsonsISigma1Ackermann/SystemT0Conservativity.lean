module

public import PaperLib.Logic.Arithmetic.ParsonsISigma1Ackermann.ArithmeticHierarchy
public import Mathlib.Computability.Primrec.Basic

import PaperLib.ModelTheory.Arithmetic.EndExtension
import PaperLib.ModelTheory.Arithmetic.GodelCoding
import PaperLib.ModelTheory.Arithmetic.NonstandardModel
import PaperLib.ModelTheory.Arithmetic.PeanoTheory
import PaperLib.ModelTheory.Arithmetic.RobinsonSemiring
import PaperLib.ModelTheory.Arithmetic.SemiringLanguage
import PaperLib.ModelTheory.SequentialTheory.ExpCoding
import PaperLib.ModelTheory.SequentialTheory.Hierarchy
import PaperLib.ModelTheory.SequentialTheory.IDelta0Exp
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.ModelTheory.Semantics

/-!
# System $\mathsf{T}_0$ Normalization and Friedman's $\Pi^0_2$-Conservativity of
$\mathrm{B}\Sigma_2$

Formalizes Gödel's primitive-recursive finite-type fragment System $\mathsf{T}_0$ (recursor
restricted to base type $\mathbb{N}$) with normalization by evaluation (`t0_beta_normalization`) and
primitive-recursive extraction (`primrec_eval_of_t0Term`), together with Friedman's theorem
(`friedman_bSigma2_equiv_iSigma1_pi2Conserv`) that $\mathrm{B}\Sigma_2$ is $\Pi^0_2$-conservative
over $\mathrm{I}\Sigma_1$, using standard Lean axioms.
-/

public section

namespace Logic.ParsonsGLDialectica

open FirstOrder Language Structure BoundedFormula FirstOrder.Arithmetic

private abbrev ATerm (k : ℕ) := Language.arithmetic.Term (Empty ⊕ Fin k)

private abbrev AForm (k : ℕ) := Language.arithmetic.BoundedFormula Empty k

private abbrev bf {M : Type*} [Language.arithmetic.Structure M] (c i r : M) : Prop :=
  betaFormula.Realize Empty.elim ![c, i, r]

private abbrev p2m {M : Type*} [Add M] [Mul M] (a b : M) : M := (a + b) * (a + b) + a

private lemma rsub {M : Type*} [Language.arithmetic.Structure M] {k m : ℕ} (φ : AForm k)
    (σ : Fin k → ATerm m) {xs : Fin m → M} {ys : Fin k → M}
    (h : ∀ i, (σ i).realize (Sum.elim Empty.elim xs) = ys i) :
    (φ.substBound σ).Realize Empty.elim xs ↔ φ.Realize Empty.elim ys := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (funext h))

private lemma rvar {M : Type*} [Language.arithmetic.Structure M] {n : ℕ} (xs : Fin n → M)
    (i : Fin n) : Term.realize (Sum.elim Empty.elim xs) (&i : ATerm n) = xs i := rfl

private lemma rsub2 {M : Type*} [Language.arithmetic.Structure M] {n : ℕ} (φ : AForm 2)
    (t₀ t₁ : ATerm n) (xs : Fin n → M) : (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] := rsub φ _ (fun k ↦ by fin_cases k <;> rfl)

private lemma rsub3 {M : Type*} [Language.arithmetic.Structure M] {n : ℕ} (φ : AForm 3)
    (t₀ t₁ t₂ : ATerm n) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs)] := rsub φ _ (fun k ↦ by fin_cases k <;> rfl)

private lemma d0_eq {k : ℕ} (a b : ATerm k) : (a =' b).IsOrderDelta0 :=
  (BoundedFormula.IsAtomic.equal a b).isOrderDelta0

private lemma d0_le {k : ℕ} (a b : ATerm k) : (a.le b).IsOrderDelta0 :=
  (BoundedFormula.IsAtomic.rel leSymb ![a, b]).isOrderDelta0

private lemma d0_lt {k : ℕ} (a b : ATerm k) : (a.lt b).IsOrderDelta0 :=
  (d0_le a b).inf (d0_le b a).not

private lemma one_le_pos {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ paMinusTheory] {x : M} (hx : 0 < x) : (1 : M) ≤ x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  simpa only [zero_add] using Order.add_one_le_iff.mpr hx

private lemma pos_nz {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ paMinusTheory] {x : M} (hx : x ≠ 0) : (0 : M) < x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact lt_of_le_of_ne zero_le hx.symm

private lemma realize_sigma_ind_c {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] {n k : ℕ} [M ⊨ iSigmaTheory n] {φ : AForm (k + 1)}
    (hφ : φ.IsArithSigma n) (u : Fin k → M) (h0 : φ.Realize Empty.elim (Fin.snoc u 0))
    (hs : ∀ x : M, φ.Realize Empty.elim (Fin.snoc u x) → φ.Realize Empty.elim (Fin.snoc u (x + 1)))
    (x : M) : φ.Realize Empty.elim (Fin.snoc u x) := by
  have hind := Theory.realize_sentence_of_mem (iSigmaTheory n)
    (mem_iSigmaTheory_iff.mpr (Or.inr (mem_sigmaInductionSchema_iff.mpr ⟨k, φ, hφ, rfl⟩))) (M := M)
  rw [realize_inductionSentence, Subsingleton.elim (default : Empty → M) Empty.elim] at hind
  exact hind u ⟨h0, hs⟩ x

private lemma realize_alls_iff {L : Language} {M : Type*} [L.Structure M] :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k), M ⊨ φ.alls ↔ ∀ xs : Fin k → M, φ.Realize Empty.elim xs
  | 0, φ => by
    have he : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.alls, he]
    exact ⟨fun h xs ↦ by simpa [Subsingleton.elim xs default] using h, fun h ↦ h default⟩
  | k + 1, φ => by
    change M ⊨ (φ.all).alls ↔ _; rw [realize_alls_iff φ.all]
    exact ⟨fun h xs ↦ by simpa [Fin.snoc_init_self] using h (Fin.init xs) (xs (Fin.last k)),
      fun h xs a ↦ h (Fin.snoc xs a)⟩

section SystemT0

/-- Simple types of Gödel's System $\mathsf{T}_0$ (`nat` and function arrows). -/
inductive T0Type : Type
  | nat : T0Type
  | arrow : T0Type → T0Type → T0Type
  deriving DecidableEq

/-- Standard set-theoretic interpretation of `T0Type` over `ℕ`. -/
abbrev T0Type.eval : T0Type → Type
  | .nat => ℕ
  | .arrow α β => α.eval → β.eval

/-- Well-typed de Bruijn variables in context `Γ`. -/
inductive T0Var : List T0Type → T0Type → Type
  | vz {Γ α} : T0Var (α :: Γ) α
  | vs {Γ α β} : T0Var Γ α → T0Var (β :: Γ) α

/-- Well-typed terms of System $\mathsf{T}_0$ with base-type primitive recursion `rec0`. -/
inductive T0Term : List T0Type → T0Type → Type
  | var {Γ α} : T0Var Γ α → T0Term Γ α
  | zero {Γ} : T0Term Γ .nat
  | succ {Γ} : T0Term Γ .nat → T0Term Γ .nat
  | rec0 {Γ} : T0Term Γ .nat → T0Term Γ (.arrow .nat (.arrow .nat .nat)) → T0Term Γ .nat →
    T0Term Γ .nat
  | lam {Γ α β} : T0Term (α :: Γ) β → T0Term Γ (.arrow α β)
  | app {Γ α β} : T0Term Γ (.arrow α β) → T0Term Γ α → T0Term Γ β

/-- Runtime environments matching a typing context `Γ`. -/
inductive T0Env : List T0Type → Type
  | nil : T0Env []
  | cons {Γ α} : α.eval → T0Env Γ → T0Env (α :: Γ)

/-- The empty environment for closed `T0Term`s. -/
@[expose] def envEmpty : T0Env [] := .nil

theorem envEmpty_def : envEmpty = T0Env.nil := by rfl

/-- Variable lookup in a `T0Env`. -/
@[expose] def T0Var.eval : ∀ {Γ α}, T0Var Γ α → T0Env Γ → α.eval
  | _, _, .vz, .cons x _ => x
  | _, _, .vs v, .cons _ ρ => v.eval ρ

/-- Denotational semantics of `T0Term` over `ℕ`. -/
@[expose] def T0Term.eval : ∀ {Γ α}, T0Term Γ α → T0Env Γ → α.eval
  | _, _, .var v, ρ => v.eval ρ
  | _, _, .zero, _ => 0
  | _, _, .succ t, ρ => t.eval ρ + 1
  | _, _, .rec0 b s n, ρ => Nat.rec (b.eval ρ) (fun k ih ↦ s.eval ρ k ih) (n.eval ρ)
  | _, _, .lam body, ρ => fun x ↦ body.eval (.cons x ρ)
  | _, _, .app f a, ρ => (f.eval ρ) (a.eval ρ)

@[simp, grind =] theorem T0Var.eval_vz {Γ α} (x : α.eval) (ρ : T0Env Γ) :
    (T0Var.vz : T0Var (α :: Γ) α).eval (.cons x ρ) = x := rfl

@[simp, grind =] theorem T0Var.eval_vs {Γ α β} (v : T0Var Γ α) (x : β.eval) (ρ : T0Env Γ) :
    (T0Var.vs v : T0Var (β :: Γ) α).eval (.cons x ρ) = v.eval ρ := rfl

@[simp, grind =] theorem T0Term.eval_var {Γ α} (v : T0Var Γ α) (ρ : T0Env Γ) :
    (T0Term.var v).eval ρ = v.eval ρ := rfl

@[simp, grind =] theorem T0Term.eval_zero {Γ} (ρ : T0Env Γ) : (T0Term.zero : T0Term Γ .nat).eval ρ =
  0 := rfl

@[simp, grind =] theorem T0Term.eval_succ {Γ} (t : T0Term Γ .nat) (ρ : T0Env Γ) :
    (T0Term.succ t).eval ρ = t.eval ρ + 1 := rfl

@[simp, grind =] theorem T0Term.eval_lam {Γ α β} (t : T0Term (α :: Γ) β) (ρ : T0Env Γ) (x : α.eval)
  :
    (T0Term.lam t).eval ρ x = t.eval (.cons x ρ) := rfl

@[simp, grind =] theorem T0Term.eval_app {Γ α β} (f : T0Term Γ (.arrow α β)) (a : T0Term Γ α)
  (ρ : T0Env Γ) :
    (T0Term.app f a).eval ρ = (f.eval ρ) (a.eval ρ) := rfl

@[simp, grind =] theorem T0Term.eval_rec0 {Γ} (b : T0Term Γ .nat)
    (s : T0Term Γ (.arrow .nat (.arrow .nat .nat))) (n : T0Term Γ .nat) (ρ : T0Env Γ) :
    (T0Term.rec0 b s n).eval ρ = Nat.rec (b.eval ρ) (fun k ih ↦ s.eval ρ k ih) (n.eval ρ) := rfl

/-- Context renaming between System $T_0$ variable contexts. -/
abbrev T0Ren (Γ Δ : List T0Type) := ∀ {α}, T0Var Γ α → T0Var Δ α

private def renId {Γ} : T0Ren Γ Γ := fun v ↦ v

private def renComp {Γ Δ Ξ} (r₂ : T0Ren Δ Ξ) (r₁ : T0Ren Γ Δ) : T0Ren Γ Ξ := fun v ↦ r₂ (r₁ v)

/-- Weakening renaming shifting variables into an extended context. -/
@[expose] def t0RenWk {Γ α} : T0Ren Γ (α :: Γ) := fun v ↦ .vs v

private def renLift {Γ Δ α} (r : T0Ren Γ Δ) : T0Ren (α :: Γ) (α :: Δ)
  | _, .vz => .vz | _, .vs v => .vs (r v)

/-- Pull back a System $T_0$ environment along a context renaming. -/
@[expose] def t0RenEnv : ∀ {Γ Δ}, T0Ren Γ Δ → T0Env Δ → T0Env Γ
  | [], _, _, _ => .nil
  | _ :: _, _, r, ρ => .cons ((r .vz).eval ρ) (t0RenEnv (fun v ↦ r (.vs v)) ρ)

private lemma eval_renEnv {Γ Δ α} (r : T0Ren Γ Δ) (v : T0Var Γ α) (ρ : T0Env Δ) :
    v.eval (t0RenEnv r ρ) = (r v).eval ρ := by
  induction v with | vz => rfl | vs v ih => exact ih (fun w ↦ r (.vs w))

/-- Pulling back an extended environment along a shifted renaming ignores the head entry. -/
theorem t0RenEnv_cons_vs {Γ Δ} {α : T0Type} (r : T0Ren Γ Δ) (x : α.eval) (ρ : T0Env Δ) :
    t0RenEnv (fun v ↦ T0Var.vs (r v)) (T0Env.cons x ρ) = t0RenEnv r ρ := by
  induction Γ with | nil => rfl | cons _ _ ih => exact congrArg (T0Env.cons _) (ih _)

private lemma renEnv_id {Γ} (ρ : T0Env Γ) : t0RenEnv renId ρ = ρ := by
  induction ρ with | nil => rfl | cons x ρ ih =>
    change T0Env.cons x (t0RenEnv (fun v ↦ T0Var.vs (renId v)) (.cons x ρ)) =
      .cons x ρ; rw [t0RenEnv_cons_vs, ih]

/-- Pulling back an extended environment along `t0RenWk` drops the head entry. -/
theorem t0RenEnv_wk {Γ} {α : T0Type} (x : α.eval) (ρ : T0Env Γ) :
    t0RenEnv (t0RenWk (α := α)) (.cons x ρ) = ρ := by
  change t0RenEnv (fun v ↦ T0Var.vs (renId v)) (.cons x ρ) = ρ; rw [t0RenEnv_cons_vs, renEnv_id]

private lemma renEnv_comp {Γ Δ Ξ} (r₂ : T0Ren Δ Ξ) (r₁ : T0Ren Γ Δ) (ρ : T0Env Ξ) :
    t0RenEnv r₁ (t0RenEnv r₂ ρ) = t0RenEnv (renComp r₂ r₁) ρ := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact congrArg₂ T0Env.cons (eval_renEnv r₂ _ ρ) (ih (fun v ↦ r₁ (.vs v)))

private lemma renEnv_lift {Γ Δ} {α : T0Type} (r : T0Ren Γ Δ) (x : α.eval) (ρ : T0Env Δ) :
    t0RenEnv (renLift r) (.cons x ρ) = .cons x (t0RenEnv r ρ) := by
  change T0Env.cons x (t0RenEnv (fun v ↦ T0Var.vs (r v)) (.cons x ρ)) = _; rw [t0RenEnv_cons_vs]

/-- Variable renaming of a `T0Term`. -/
def T0Term.ren : ∀ {Γ Δ α}, (∀ {β}, T0Var Γ β → T0Var Δ β) → T0Term Γ α → T0Term Δ α
  | _, _, _, r, .var v => .var (r v) | _, _, _, _, .zero => .zero | _, _, _, r,
    .succ t => .succ (t.ren r)
  | _, _, _, r, .rec0 b s n => .rec0 (b.ren r) (s.ren r) (n.ren r)
  | _, _, _, r, .lam t => .lam (t.ren (renLift r)) | _, _, _, r,
    .app f a => .app (f.ren r) (a.ren r)

/-- Semantics of renamed System $T_0$ terms. -/
theorem eval_renTerm {Γ Δ α} (r : T0Ren Γ Δ) (t : T0Term Γ α) (ρ : T0Env Δ) :
    (t.ren r).eval ρ = t.eval (t0RenEnv r ρ) := by
  induction t generalizing Δ with
  | var v => exact (eval_renEnv r v ρ).symm
  | zero => rfl
  | succ t ih => exact congrArg (· + 1) (ih r ρ)
  | rec0 b s n ihb ihs ihn => simp only [T0Term.ren, T0Term.eval, ihb r ρ, ihs r ρ, ihn r ρ]
  | lam t ih => funext x; exact (ih (renLift r) (.cons x ρ)).trans (congrArg _ (renEnv_lift r x ρ))
  | app f a ihf iha => exact congrArg₂ (· ·) (ihf r ρ) (iha r ρ)

private abbrev Subst (Γ Δ : List T0Type) := ∀ {α}, T0Var Γ α → T0Term Δ α

private def substLift {Γ Δ α} (σ : Subst Γ Δ) : Subst (α :: Γ) (α :: Δ)
  | _, .vz => .var .vz | _, .vs v => (σ v).ren t0RenWk

private def t0Subst : ∀ {Γ Δ α}, Subst Γ Δ → T0Term Γ α → T0Term Δ α
  | _, _, _, σ, .var v => σ v | _, _, _, _, .zero => .zero | _, _, _, σ,
    .succ t => .succ (t0Subst σ t)
  | _, _, _, σ, .rec0 b s n => .rec0 (t0Subst σ b) (t0Subst σ s) (t0Subst σ n)
  | _, _, _, σ, .lam t => .lam (t0Subst (substLift σ) t) | _, _, _, σ,
    .app f a => .app (t0Subst σ f) (t0Subst σ a)

private def substEnv : ∀ {Γ Δ}, Subst Γ Δ → T0Env Δ → T0Env Γ
  | [], _, _, _ => .nil
  | _ :: _, _, σ, ρ => .cons ((σ .vz).eval ρ) (substEnv (fun v ↦ σ (.vs v)) ρ)

private lemma eval_substEnv {Γ Δ α} (σ : Subst Γ Δ) (v : T0Var Γ α) (ρ : T0Env Δ) :
    v.eval (substEnv σ ρ) = (σ v).eval ρ := by
  induction v with | vz => rfl | vs v ih => exact ih (fun w ↦ σ (.vs w))

private lemma substEnv_wk {Γ Δ} {α : T0Type} (σ : Subst Γ Δ) (x : α.eval) (ρ : T0Env Δ) :
    substEnv (fun v ↦ (σ v).ren (t0RenWk (α := α))) (.cons x ρ) = substEnv σ ρ := by
  induction Γ with | nil => rfl | cons _ _ ih =>
    refine congrArg₂ T0Env.cons ?_ (ih (fun v ↦ σ (.vs v))); rw [eval_renTerm, t0RenEnv_wk]

private lemma eval_t0Subst {Γ Δ α} (σ : Subst Γ Δ) (t : T0Term Γ α) (ρ : T0Env Δ) :
    (t0Subst σ t).eval ρ = t.eval (substEnv σ ρ) := by
  induction t generalizing Δ with
  | var v => exact (eval_substEnv σ v ρ).symm
  | zero => rfl
  | succ t ih => exact congrArg (· + 1) (ih σ ρ)
  | rec0 b s n ihb ihs ihn => simp only [t0Subst, T0Term.eval, ihb σ ρ, ihs σ ρ, ihn σ ρ]
  | lam t ih =>
    funext x; exact (ih (substLift σ) (.cons x ρ)).trans (congrArg _ (by
      change T0Env.cons x (substEnv (fun v ↦ (σ v).ren t0RenWk) (.cons x ρ)) = _; rw [substEnv_wk]))
  | app f a ihf iha => exact congrArg₂ (· ·) (ihf σ ρ) (iha σ ρ)

private def subst0Map {Γ α} (u : T0Term Γ α) : Subst (α :: Γ) Γ
  | _, .vz => u | _, .vs w => .var w

/-- Single top-variable substitution `t[u/0]` in `T0Term`. -/
def T0Term.subst0 {Γ α β} (t : T0Term (α :: Γ) β) (u : T0Term Γ α) : T0Term Γ β :=
    t0Subst (subst0Map u) t

/-- One-step $\beta$-reduction on `T0Term`. -/
inductive T0BetaStep : ∀ {Γ α}, T0Term Γ α → T0Term Γ α → Prop
  | beta {Γ α β} (t : T0Term (α :: Γ) β) (u : T0Term Γ α) : T0BetaStep (.app (.lam t) u)
    (t.subst0 u)
  | succ {Γ} {t₁ t₂ : T0Term Γ .nat} : T0BetaStep t₁ t₂ → T0BetaStep (.succ t₁) (.succ t₂)
  | rec0_base {Γ} {b₁ b₂ s n} : T0BetaStep b₁ b₂ → T0BetaStep (Γ := Γ) (.rec0 b₁ s n) (.rec0 b₂ s n)
  | rec0_step {Γ} {b s₁ s₂ n} : T0BetaStep s₁ s₂ → T0BetaStep (Γ := Γ) (.rec0 b s₁ n) (.rec0 b s₂ n)
  | rec0_arg {Γ} {b s n₁ n₂} : T0BetaStep n₁ n₂ → T0BetaStep (Γ := Γ) (.rec0 b s n₁) (.rec0 b s n₂)
  | lam {Γ α β} {t₁ t₂ : T0Term (α :: Γ) β} : T0BetaStep t₁ t₂ → T0BetaStep (.lam t₁) (.lam t₂)
  | appL {Γ α β} {f₁ f₂ : T0Term Γ (.arrow α β)} {a} : T0BetaStep f₁ f₂ →
    T0BetaStep (.app f₁ a) (.app f₂ a)
  | appR {Γ α β} {f : T0Term Γ (.arrow α β)} {a₁ a₂} : T0BetaStep a₁ a₂ →
    T0BetaStep (.app f a₁) (.app f a₂)

/-- Soundness of $\beta$-reduction with respect to `T0Term.eval`. -/
theorem T0BetaStep.eval_eq {Γ α} {t₁ t₂ : T0Term Γ α} (h : T0BetaStep t₁ t₂) (ρ : T0Env Γ) :
    t₁.eval ρ = t₂.eval ρ := by
  induction h with
  | beta t u =>
    change t.eval (.cons (u.eval ρ) ρ) =
      (t.subst0 u).eval ρ; rw [T0Term.subst0, eval_t0Subst]; congr 1
    change T0Env.cons (u.eval ρ) ρ = T0Env.cons (u.eval ρ) (substEnv (fun v ↦ .var v) ρ)
    congr 1; clear t u; induction ρ with | nil => rfl | cons x ρ ih =>
      refine congrArg (T0Env.cons x) ?_; change ρ =
        substEnv (fun v ↦ (T0Term.var v).ren t0RenWk) (.cons x ρ)
      rw [substEnv_wk]; exact ih
  | succ _ ih => exact congrArg (· + 1) (ih ρ)
  | rec0_base _ ih | rec0_step _ ih | rec0_arg _ ih => simp only [T0Term.eval, ih ρ]
  | lam _ ih => funext x; exact ih (.cons x ρ)
  | appL _ ih => exact congrFun (ih ρ) _
  | appR _ ih => exact congrArg _ (ih ρ)

/-- Simultaneous structural predicate for neutral (`true`) and $\beta$-normal (`false`) terms. -/
@[expose] def isNormalAux : ∀ {Γ α}, Bool → T0Term Γ α → Prop
  | _, _, _, .var _ => True | _, _, true, .zero => False | _, _, false, .zero => True
  | _, _, true, .succ _ => False | _, _, false, .succ t => isNormalAux false t
  | _, _, _, .rec0 b s n => isNormalAux false b ∧ isNormalAux false s ∧ isNormalAux false n
  | _, _, true, .lam _ => False | _, _, false, .lam t => isNormalAux false t
  | _, _, _, .app f a => isNormalAux true f ∧ isNormalAux false a

/-- Neutral terms (no top-level $\lambda$-abstraction, $\beta$-normal subterms). -/
abbrev IsNeutral {Γ α} (t : T0Term Γ α) : Prop := isNormalAux true t

/-- $\beta$-normal terms of System $\mathsf{T}_0$. -/
abbrev IsBetaNormal {Γ α} (t : T0Term Γ α) : Prop := isNormalAux false t

private lemma isNeutral_imp_isBetaNormal {Γ α} {t : T0Term Γ α} (h : IsNeutral t)
    : IsBetaNormal t := by
  cases t with
  | var _ | rec0 _ _ _ | app _ _ => exact h
  | zero | succ _ | lam _ => exact False.elim h

private lemma isNormalAux_ren {Γ Δ α} (r : T0Ren Γ Δ) (t : T0Term Γ α) (b : Bool) :
    isNormalAux b t → isNormalAux b (t.ren r) := by
  induction t generalizing Δ b with
  | var _ => intro _; trivial
  | zero => cases b <;> exact id
  | succ t ih => cases b with | true => exact False.elim | false => exact ih r false
  | rec0 b' s n ihb ihs ihn => intro ⟨h1, h2, h3⟩; exact ⟨ihb r false h1, ihs r false h2,
    ihn r false h3⟩
  | lam t ih => cases b with | true => exact False.elim | false => exact ih (renLift r) false
  | app f a ihf iha => intro ⟨h1, h2⟩; exact ⟨ihf r true h1, iha r false h2⟩

private def NbEVal : (α : T0Type) → (Γ : List T0Type) → (T0Env Γ → α.eval) → Type
  | .nat, Γ, f => { t : T0Term Γ .nat // IsBetaNormal t ∧ ∀ ρ, t.eval ρ = f ρ }
  | .arrow α β, Γ, f => ∀ (Δ : List T0Type) (r : T0Ren Γ Δ) (g : T0Env Δ → α.eval),
      NbEVal α Δ g → NbEVal β Δ (fun ρ ↦ f (t0RenEnv r ρ) (g ρ))

private def renNbEVal : ∀ {α Γ Δ} {f : T0Env Γ → α.eval} (r : T0Ren Γ Δ),
    NbEVal α Γ f → NbEVal α Δ (fun ρ ↦ f (t0RenEnv r ρ))
  | .nat, _, _, _, r, ⟨t, ht, he⟩ => ⟨t.ren r, isNormalAux_ren r t false ht,
    fun ρ ↦ by rw [eval_renTerm, he]⟩
  | .arrow _ _, _, _, _, r, vf => fun Ξ r' g va ↦ by
      have h := vf Ξ (renComp r' r) g va; simpa only [renEnv_comp] using h

mutual
private def nbeReify : ∀ {α Γ} {f : T0Env Γ → α.eval},
    NbEVal α Γ f → { t : T0Term Γ α // IsBetaNormal t ∧ ∀ ρ, t.eval ρ = f ρ }
  | .nat, _, _, v => v
  | .arrow α _, Γ, f, vf =>
      let v0 : NbEVal α (α :: Γ) (fun ρ ↦ (T0Term.var .vz).eval ρ) := nbeReflect (.var .vz) trivial
      let ⟨body, hbody, heq⟩ := nbeReify (vf (α :: Γ) t0RenWk _ v0)
      ⟨.lam body, hbody, fun ρ ↦ funext fun x ↦
        (heq (.cons x ρ)).trans (congrArg (fun ρ' ↦ f ρ' x) (t0RenEnv_wk x ρ))⟩

private def nbeReflect : ∀ {α Γ} (t : T0Term Γ α), IsNeutral t → NbEVal α Γ (fun ρ ↦ t.eval ρ)
  | .nat, _, t, ht => ⟨t, isNeutral_imp_isBetaNormal ht, fun _ ↦ rfl⟩
  | .arrow _ _, _, t, ht => fun Δ r g va ↦
      let ⟨a, ha, hae⟩ := nbeReify va
      let res := nbeReflect (.app (t.ren r) a) ⟨isNormalAux_ren r t true ht, ha⟩
      (funext fun ρ ↦ by simp only [T0Term.eval, eval_renTerm, hae] :
        (fun ρ ↦ (T0Term.app (t.ren r) a).eval ρ) = fun ρ ↦ t.eval (t0RenEnv r ρ) (g ρ)) ▸ res
end

private abbrev NbEEnv (Γ Δ : List T0Type) (γ : T0Env Δ → T0Env Γ) :=
  ∀ {α} (v : T0Var Γ α), NbEVal α Δ (fun ρ ↦ v.eval (γ ρ))

private def nbeEnvCons {Γ Δ Ξ α} {γ : T0Env Δ → T0Env Γ} {g : T0Env Ξ → α.eval}
    (r : T0Ren Δ Ξ) (va : NbEVal α Ξ g) (η : NbEEnv Γ Δ γ) :
    NbEEnv (α :: Γ) Ξ (fun ρ ↦ .cons (g ρ) (γ (t0RenEnv r ρ)))
  | _, .vz => va | _, .vs v => renNbEVal r (η v)

private def nbeEval : ∀ {Γ Δ α} (t : T0Term Γ α) {γ : T0Env Δ → T0Env Γ},
    NbEEnv Γ Δ γ → NbEVal α Δ (fun ρ ↦ t.eval (γ ρ))
  | _, _, _, .var v, _, η => η v | _, _, _, .zero, _, _ => ⟨.zero, trivial, fun _ ↦ rfl⟩
  | _, _, _, .succ t, _, η =>
      let ⟨t', ht', he⟩ := nbeEval t η
      ⟨.succ t', ht', fun ρ ↦ congrArg (· + 1) (he ρ)⟩
  | _, _, _, .rec0 b s n, _, η =>
      let ⟨b', hb', hbe⟩ := nbeEval b η
      let ⟨s', hs', hse⟩ := nbeReify (α := .arrow .nat (.arrow .nat .nat)) (nbeEval s η)
      let ⟨n', hn', hne⟩ := nbeEval n η
      ⟨.rec0 b' s' n', ⟨hb', hs', hn'⟩, fun ρ ↦ by simp only [T0Term.eval, hbe, hse, hne]⟩
  | _, _, _, .lam body, _, η => fun _ r _ va ↦ nbeEval body (nbeEnvCons r va η)
  | _, Δ, _, .app f a, γ, η => by
      change NbEVal _ Δ (fun ρ ↦ f.eval (γ ρ) (a.eval (γ ρ)))
      simpa only [renEnv_id] using nbeEval f η Δ renId _ (nbeEval a η)

/-- **$\beta$-normalization for System $\mathsf{T}_0$** via normalization by evaluation: every
`T0Term` is semantically equal to a $\beta$-normal term. -/
theorem t0_beta_normalization {Γ α} (t : T0Term Γ α) :
    ∃ nf : T0Term Γ α, IsBetaNormal nf ∧ ∀ ρ : T0Env Γ, nf.eval ρ = t.eval ρ :=
  let ⟨nf, hnf, heq⟩ := nbeReify (nbeEval t (γ := id) fun v ↦ nbeReflect (.var v) trivial)
  ⟨nf, hnf, heq⟩

private def natEnv : ∀ {Γ : List T0Type}, (∀ α ∈ Γ, α = .nat) → List ℕ → T0Env Γ
  | [], _, _ => .nil
  | .nat :: _, h, xs => .cons xs.headI (natEnv (fun _ hα ↦ h _ (.tail _ hα)) xs.tail)
  | .arrow _ _ :: _, h, _ => T0Type.noConfusion (h _ (.head _))

private lemma isNeutral_nat_only {Γ α} (hΓ : ∀ τ ∈ Γ, τ =
    .nat) {t : T0Term Γ α} (ht : IsNeutral t) : α = .nat := by
  induction t with
  | var v =>
    clear ht
    induction v with
    | vz => exact hΓ _ (.head _)
    | vs v ih => exact ih (fun _ h ↦ hΓ _ (.tail _ h))
  | app _ _ ihf _ => exact T0Type.noConfusion (ihf hΓ ht.1) | rec0 _ _ _ => rfl
  | zero | succ _ | lam _ => exact False.elim ht

private lemma primrec_var_natEnv : ∀ {Γ : List T0Type} (hΓ : ∀ α ∈ Γ, α = .nat)
    (v : T0Var Γ .nat), _root_.Primrec (fun xs : List ℕ ↦ v.eval (natEnv hΓ xs))
  | .nat :: _, _, .vz => Primrec.list_headI
  | .nat :: _, hΓ,
    .vs v => (primrec_var_natEnv (fun _ h ↦ hΓ _ (.tail _ h)) v).comp Primrec.list_tail
  | .arrow _ _ :: _, hΓ, _ => T0Type.noConfusion (hΓ _ (.head _))

private lemma primrec_isBetaNormal_nat {Γ : List T0Type} (hΓ : ∀ α ∈ Γ, α = .nat)
    {t : T0Term Γ .nat} (ht : IsBetaNormal t)
      : _root_.Primrec (fun xs : List ℕ ↦ t.eval (natEnv hΓ xs)) := by
  cases t with
  | var v => exact primrec_var_natEnv hΓ v | zero => exact Primrec.const 0
  | succ u => exact Primrec.succ.comp (primrec_isBetaNormal_nat hΓ ht)
  | app _ _ => exact T0Type.noConfusion (isNeutral_nat_only hΓ ht.1)
  | rec0 b s n =>
    have hnb := primrec_isBetaNormal_nat hΓ ht.1; have hnn := primrec_isBetaNormal_nat hΓ ht.2.2
    cases s with
    | lam s₁ =>
      have hΓ1 : ∀ α ∈ T0Type.nat :: Γ, α = .nat := fun _ h ↦ (List.mem_cons.mp h).elim id (hΓ _)
      cases s₁ with
      | lam body =>
        have hΓ2 : ∀ α ∈ T0Type.nat :: T0Type.nat :: Γ, α = .nat :=
          fun _ h ↦ (List.mem_cons.mp h).elim id (hΓ1 _)
        exact Primrec.nat_rec' hnn hnb (Primrec.to₂ ((primrec_isBetaNormal_nat hΓ2 ht.2.1).comp
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd)
            (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) Primrec.fst))))
      | var v => exact T0Type.noConfusion (isNeutral_nat_only hΓ1 (t := .var v) trivial)
      | app _ _ => exact T0Type.noConfusion (isNeutral_nat_only hΓ1 ht.2.1.1)
    | var v => exact T0Type.noConfusion (isNeutral_nat_only hΓ (t := .var v) trivial)
    | app _ _ => exact T0Type.noConfusion (isNeutral_nat_only hΓ ht.2.1.1)

/-- Every closed System $\mathsf{T}_0$ term of type `nat → nat` computes a primitive recursive
function on `ℕ`. -/
theorem primrec_eval_of_t0Term (t : T0Term [] (.arrow .nat .nat)) : _root_.Primrec (t.eval envEmpty)
    := by
  obtain ⟨nf, hnf, heq⟩ := t0_beta_normalization t
  have hnil : ∀ α ∈ ([] : List T0Type), α = .nat := fun _ h ↦ absurd h List.not_mem_nil
  cases nf with
  | lam body =>
    have h1 : ∀ α ∈ ([T0Type.nat] : List T0Type), α = .nat := fun _ h ↦ List.mem_singleton.mp h
    exact ((primrec_isBetaNormal_nat h1 hnf).comp
      (Primrec.list_cons.comp Primrec.id (Primrec.const []))).of_eq fun x ↦ by
      have := congrFun (heq envEmpty) x; simpa [T0Term.eval, natEnv, envEmpty] using this
  | var v => exact T0Type.noConfusion (isNeutral_nat_only hnil (t := .var v) trivial)
  | app _ _ => exact T0Type.noConfusion (isNeutral_nat_only hnil hnf.1)

end SystemT0

section FriedmanConservativity

private lemma delta0_least_elem {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0Theory] {k : ℕ} {δ : AForm (k + 1)} (hδ : δ.IsOrderDelta0)
    (u : Fin k → M) {a : M} (ha : δ.Realize Empty.elim (Fin.snoc u a)) :
    ∃ b ≤ a, δ.Realize Empty.elim (Fin.snoc u b) ∧
      ∀ c < b, ¬ δ.Realize Empty.elim (Fin.snoc u c) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  by_contra hnone; push Not at hnone
  let Ψ : AForm (k + 2) := Term.le (L := Language.arithmetic) (&(Fin.last (k + 1)))
    (&(Fin.castSucc (Fin.last k))) ⟹ bdAllLe (&(Fin.last (k + 1))) (δ.substBound
      (Fin.snoc (fun i : Fin k ↦ &(i.castSucc.castSucc.castSucc)) (&(Fin.last (k + 2))))).not
  have hΨr : ∀ x : M, Ψ.Realize Empty.elim (Fin.snoc (Fin.snoc u a) x) ↔
      x ≤ a → ∀ c ≤ x, ¬ δ.Realize Empty.elim (Fin.snoc u c) := fun x ↦ by
    simp only [Ψ, BoundedFormula.realize_imp, Term.realize_le, realize_bdAllLe,
      BoundedFormula.realize_not, rvar, Fin.snoc_last, Fin.snoc_castSucc]
    exact imp_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ not_congr (rsub δ _ (Fin.lastCases
      (by simp) fun i ↦ by simp [Fin.snoc_castSucc]))
  have hall := (hΨr a).mp (realize_delta0_induction
    ((d0_le _ _).imp (.bdAllLe _ (hδ.substBound _).not))
    (Fin.snoc u a)
    ((hΨr 0).mpr fun _ c hc h0 ↦ by
      obtain rfl : c = 0 := le_antisymm hc zero_le
      obtain ⟨d, hd, _⟩ := hnone 0 zero_le h0; exact (not_lt_of_ge zero_le) hd)
    (fun x hx ↦ (hΨr (x + 1)).mpr fun hxa c hc hδc ↦ by
      have hx' := (hΨr x).mp hx (le_self_add.trans hxa)
      rcases lt_or_eq_of_le hc with hlt | rfl
      · exact hx' c (Order.lt_add_one_iff.mp hlt) hδc
      · obtain ⟨d, hd, hδd⟩ :=
        hnone (x + 1) hxa hδc; exact hx' d (Order.lt_add_one_iff.mp hd) hδd) a) le_rfl
  exact hall a le_rfl ha

private lemma strongSigma1Collection_of_models_iSigma1 {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iSigma1Theory] {k : ℕ} {θ : AForm (k + 2)} (hθ : θ.IsOrderDelta0)
    (u : Fin k → M) (m : M) :
    ∃ b : M, ∀ x ≤ m, (∃ y : M, θ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) y)) →
      ∃ y ≤ b, θ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) y) := by
  let _ : M ⊨ iSigmaTheory 1 := iSigmaTheory_one ▸ ‹M ⊨ iSigma1Theory›
  have hID0 : M ⊨ iDelta0Theory := instModelsIDelta0OfISigma1 M
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let σθ : Fin (k + 2) → ATerm (k + 7) := Fin.snoc (Fin.snoc
    (fun i : Fin k ↦ &(i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc))
    (&(Fin.castSucc (Fin.last (k + 5))))) (&(Fin.last (k + 6)))
  let Ebody : AForm (k + 4) := bdAllLe (&(Fin.castSucc (Fin.castSucc (Fin.last (k + 1)))))
    (Term.lt (L := Language.arithmetic) (&(Fin.last (k + 4)))
        (&(Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last (k + 1)))))) ⟹
      bdExLe (&((Fin.last k).castSucc.castSucc.castSucc.castSucc))
        (bdExLe (&((Fin.last (k + 3)).castSucc.castSucc))
          (betaFormula.substBound ![&((Fin.last (k + 2)).castSucc.castSucc.castSucc.castSucc),
              &((Fin.last (k + 4)).castSucc.castSucc), &(Fin.castSucc (Fin.last (k + 5)))] ⊓
            θ.substBound σθ)) ⊓
      bdAllLe (&(Fin.last (k + 4))) (Term.lt (L := Language.arithmetic) (&(Fin.last (k + 5)))
          (&(Fin.castSucc (Fin.last (k + 4)))) ⟹
        bdAllLe (&((Fin.last k).castSucc.castSucc.castSucc.castSucc.castSucc))
          (bdAllLe (&((Fin.last k).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc))
            ((betaFormula.substBound ![&((Fin.last (k +
                2)).castSucc.castSucc.castSucc.castSucc.castSucc),
                &((Fin.last (k + 5)).castSucc.castSucc), &(Fin.castSucc (Fin.last (k + 6)))] ⊓
              betaFormula.substBound ![&((Fin.last (k +
                2)).castSucc.castSucc.castSucc.castSucc.castSucc),
                &((Fin.last (k + 4)).castSucc.castSucc.castSucc), &(Fin.last (k + 7))]) ⟹
              Term.lt (L := Language.arithmetic) (&(Fin.castSucc (Fin.last (k + 6))))
                (&(Fin.last (k + 7)))))))
  let E : AForm (k + 2) := ∃' ∃' Ebody
  have hEs : E.IsArithSigma 1 :=
    ((IsOrderDelta0.bdAllLe _ ((d0_lt _ _).imp ((IsOrderDelta0.bdExLe _ (IsOrderDelta0.bdExLe _
      ((isOrderDelta0_betaFormula.substBound _).inf (hθ.substBound _)))).inf
      (IsOrderDelta0.bdAllLe _ ((d0_lt _ _).imp (IsOrderDelta0.bdAllLe _ (IsOrderDelta0.bdAllLe _
        (((isOrderDelta0_betaFormula.substBound _).inf
          (isOrderDelta0_betaFormula.substBound _)).imp (d0_lt _ _))))))))).isArithSigma 1).ex.ex
  have hEr : ∀ s : M, E.Realize Empty.elim (Fin.snoc (Fin.snoc u m) s) ↔
      ∃ c d : M, ∀ i < s, (∃ x ≤ m, ∃ y ≤ d, bf c i x ∧
        θ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) y)) ∧
        ∀ j < i, ∀ x₁ ≤ m, ∀ x₂ ≤ m, bf c j x₁ → bf c i x₂ → x₁ < x₂ := fun s ↦ by
    simp only [E, Ebody, bf, BoundedFormula.realize_ex, realize_bdAllLe, BoundedFormula.realize_imp,
      Term.realize_lt, BoundedFormula.realize_inf, realize_bdExLe, rsub3, rvar, Fin.snoc_last,
      Fin.snoc_castSucc]
    refine exists_congr fun c ↦ exists_congr fun d ↦ ⟨fun h i hi ↦ ?_, fun h i _ hi ↦ ?_⟩
    · obtain ⟨⟨x, hxm, y, hyd, hbx, hθxy⟩, h2⟩ := h i hi.le hi
      exact ⟨⟨x, hxm, y, hyd, hbx, (rsub θ σθ (Fin.lastCases (by simp [σθ]) (Fin.lastCases
        (by simp [σθ, Fin.snoc_castSucc]) fun l ↦ by simp [σθ, Fin.snoc_castSucc]))).mp hθxy⟩,
        fun j hj x₁ hx₁ x₂ hx₂ hb1 hb2 ↦ h2 j hj.le hj x₁ hx₁ x₂ hx₂ ⟨hb1, hb2⟩⟩
    · obtain ⟨⟨x, hxm, y, hyd, hbx, hθxy⟩, h2⟩ := h i hi
      exact ⟨⟨x, hxm, y, hyd, hbx, (rsub θ σθ (Fin.lastCases (by simp [σθ]) (Fin.lastCases
        (by simp [σθ, Fin.snoc_castSucc]) fun l ↦ by simp [σθ, Fin.snoc_castSucc]))).mpr hθxy⟩,
        fun j _ hj x₁ hx₁ x₂ hx₂ ⟨hb1, hb2⟩ ↦ h2 j hj x₁ hx₁ x₂ hx₂ hb1 hb2⟩
  have hnE : ¬ E.Realize Empty.elim (Fin.snoc (Fin.snoc u m) (m + 1 + 1)) := by
    intro h; obtain ⟨c, _, hc⟩ := (hEr _).mp h
    let G : AForm 3 := Term.le (L := Language.arithmetic) (&2) (&1 + 1) ⟹
      bdExLe (&1) (betaFormula.substBound ![&0, &2, &3] ⊓
        Term.le (L := Language.arithmetic) (&2) (&3))
    have hGr : ∀ i : M, G.Realize Empty.elim (Fin.snoc ![c, m] i) ↔ i ≤ m + 1 →
        ∃ x ≤ m, bf c i x ∧ i ≤ x := fun i ↦ by
      simp only [G, bf, BoundedFormula.realize_imp, Term.realize_le, realize_bdExLe,
        BoundedFormula.realize_inf, rsub3, realize_add, realize_one, rvar]; rfl
    obtain ⟨x, hxm, _, hle⟩ := (hGr (m + 1)).mp (realize_delta0_induction ((d0_le _ _).imp
      (.bdExLe _ ((isOrderDelta0_betaFormula.substBound _).inf (d0_le _ _)))) ![c, m]
      ((hGr 0).mpr fun _ ↦ by
        obtain ⟨⟨x, hxm, _, _, hbx, _⟩, _⟩ := hc 0 (add_pos_of_nonneg_of_pos zero_le zero_lt_one)
        exact ⟨x, hxm, hbx, zero_le⟩)
      (fun i hi ↦ (hGr (i + 1)).mpr fun hi1 ↦ by
        obtain ⟨x₁, hx₁m, hbx₁, hix₁⟩ := (hGr i).mp hi (le_self_add.trans hi1)
        obtain ⟨⟨x₂, hx₂m, _, _, hbx₂, _⟩, hinc⟩ := hc (i + 1) (Order.lt_add_one_iff.mpr hi1)
        exact ⟨x₂, hx₂m, hbx₂, Order.add_one_le_iff.mpr
          (lt_of_le_of_lt hix₁ (hinc i (lt_add_one i) x₁ hx₁m x₂ hx₂m hbx₁ hbx₂))⟩)
      (m + 1)) le_rfl
    exact (lt_add_one m).not_ge (hle.trans hxm)
  have hex_max : ∃ s₀ : M, E.Realize Empty.elim (Fin.snoc (Fin.snoc u m) s₀) ∧
      ¬ E.Realize Empty.elim (Fin.snoc (Fin.snoc u m) (s₀ + 1)) := by
    by_contra hall; push Not at hall
    exact hnE (realize_sigma_ind_c (n := 1) hEs (Fin.snoc u m)
      ((hEr 0).mpr ⟨0, 0, fun _ hi ↦ absurd hi (not_lt_of_ge zero_le)⟩) hall (m + 1 + 1))
  obtain ⟨s₀, hEs₀, hnEs₀⟩ := hex_max; obtain ⟨c, d, hc⟩ := (hEr s₀).mp hEs₀
  refine ⟨d, fun x hxm ⟨y, hθxy⟩ ↦ ?_⟩
  by_cases hmem : ∃ i < s₀, bf c i x
  · obtain ⟨i, hi, hbi⟩ := hmem; obtain ⟨⟨x', _, y', hy'd, hbx', hθ'⟩, _⟩ := hc i hi
    obtain ⟨_, _, hu⟩ := existsUnique_betaFormula_of_models_iSigma1 c i
    exact ⟨y', hy'd, ((hu x' hbx').trans (hu x hbi).symm) ▸ hθ'⟩
  · exfalso; push Not at hmem
    let Q' : AForm 5 := bdAllLe (&2) (Term.lt (L := Language.arithmetic) (&5) (&2) ⟹
      Term.le (L := Language.arithmetic) (&4) (&5) ⟹ bdAllLe (&1)
        (betaFormula.substBound ![&0, &5, &6] ⟹ Term.lt (L := Language.arithmetic) (&3) (&6)))
    have hQ'r : ∀ p : M, Q'.Realize Empty.elim (Fin.snoc ![c, m, s₀, x] p) ↔
        ∀ i < s₀, p ≤ i → ∀ xi ≤ m, bf c i xi → x < xi := fun p ↦ by
      simp only [Q', bf, realize_bdAllLe, BoundedFormula.realize_imp, Term.realize_lt,
        Term.realize_le, rsub3, rvar]
      exact ⟨fun h i hi hpi xi hxim hbi ↦ h i hi.le hi hpi xi hxim hbi,
        fun h i _ hi hpi xi hxim hbi ↦ h i hi hpi xi hxim hbi⟩
    obtain ⟨p, hps₀, hQp, hQp_min⟩ :=
      delta0_least_elem (.bdAllLe _ ((d0_lt _ _).imp ((d0_le _ _).imp
      (.bdAllLe _ ((isOrderDelta0_betaFormula.substBound _).imp (d0_lt _ _)))))) ![c, m, s₀, x]
      ((hQ'r s₀).mpr fun i hi hle _ _ _ ↦ absurd hi (not_lt_of_ge hle))
    have hQp' := (hQ'r p).mp hQp
    have hlt_p : ∀ i < p, ∀ xi ≤ m, bf c i xi → xi < x := fun i hip xi hxim hbi ↦ by
      rcases lt_trichotomy xi x with hlt | rfl | hgt
      · exact hlt
      · exact absurd hbi (hmem i (hip.trans_le hps₀))
      · exfalso; refine hQp_min i hip ((hQ'r i).mpr fun j hjs hij xj hxjm hbj ↦ ?_)
        rcases eq_or_lt_of_le hij with rfl | hlt
        · obtain ⟨_, _, hu⟩ := existsUnique_betaFormula_of_models_iSigma1 c i
          exact ((hu xj hbj).trans (hu xi hbi).symm) ▸ hgt
        · exact hgt.trans ((hc j hjs).2 i hlt xi hxim xj hxjm hbi hbj)
    let Ins : AForm 4 := ∃' (bdAllLe (&3) (Term.lt (L := Language.arithmetic) (&5) (&3) ⟹
      (Term.lt (L := Language.arithmetic) (&5) (&1) ⟹ bdAllLe (&0)
        (betaFormula.substBound ![&0, &5, &6] ⟹ betaFormula.substBound ![&4, &5, &6])) ⊓
      ((&5 =' &1) ⟹ betaFormula.substBound ![&4, &5, &2]) ⊓
      (Term.lt (L := Language.arithmetic) (&1) (&5) ⟹ bdAllLe (&5)
        ((&5 =' (&6 + 1)) ⟹ bdAllLe (&0)
          (betaFormula.substBound ![&0, &6, &7] ⟹ betaFormula.substBound ![&4, &5, &7])))))
    have hIns_s : Ins.IsArithSigma 1 :=
      ((IsOrderDelta0.bdAllLe _ ((d0_lt _ _).imp (((d0_lt _ _).imp (IsOrderDelta0.bdAllLe _
        ((isOrderDelta0_betaFormula.substBound _).imp
          (isOrderDelta0_betaFormula.substBound _)))).inf
        ((d0_eq _ _).imp (isOrderDelta0_betaFormula.substBound _)) |>.inf
        ((d0_lt _ _).imp (IsOrderDelta0.bdAllLe _ ((d0_eq _ _).imp (IsOrderDelta0.bdAllLe _
          ((isOrderDelta0_betaFormula.substBound _).imp
            (isOrderDelta0_betaFormula.substBound _))))))))).isArithSigma 1).ex
    have hIns_r : ∀ l : M, Ins.Realize Empty.elim (Fin.snoc ![c, p, x] l) ↔
        ∃ c' : M, ∀ i < l, (i < p → ∀ r ≤ c, bf c i r → bf c' i r) ∧
          (i = p → bf c' i x) ∧ (p < i → ∀ j ≤ i, i = j + 1 → ∀ r ≤ c, bf c j r → bf c' i r) :=
        fun l ↦ by
      simp only [Ins, bf, BoundedFormula.realize_ex, realize_bdAllLe, BoundedFormula.realize_imp,
        Term.realize_lt, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, rsub3,
        realize_add, realize_one, rvar]
      exact exists_congr fun _ ↦ ⟨fun h i hi ↦ let ⟨⟨h1, h2⟩, h3⟩ := h i hi.le hi; ⟨h1, h2, h3⟩,
        fun h i _ hi ↦ let ⟨h1, h2, h3⟩ := h i hi; ⟨⟨h1, h2⟩, h3⟩⟩
    obtain ⟨c', hc'⟩ := (hIns_r (s₀ + 1)).mp (realize_sigma_ind_c (n := 1) hIns_s ![c, p, x]
      ((hIns_r 0).mpr ⟨0, fun _ hi ↦ absurd hi (not_lt_of_ge zero_le)⟩)
      (fun l hl ↦ (hIns_r (l + 1)).mpr <| by
        obtain ⟨c₁, hc₁⟩ := (hIns_r l).mp hl
        have hval : ∃ v : M, (l < p → bf c l v) ∧ (l = p → v = x) ∧
            (p < l → ∀ j, l = j + 1 → bf c j v) := by
          rcases lt_trichotomy l p with hlt | rfl | hgt
          · obtain ⟨v, hv, _⟩ := existsUnique_betaFormula_of_models_iSigma1 c l
            exact ⟨v, fun _ ↦ hv, fun h ↦ absurd h hlt.ne, fun h ↦ absurd h hlt.asymm⟩
          · exact ⟨x, fun h ↦ absurd h (lt_irrefl _), fun _ ↦ rfl, fun h ↦ absurd h (lt_irrefl _)⟩
          · obtain ⟨j, hj⟩ := exists_add_of_le (one_le_pos (lt_of_le_of_lt zero_le hgt))
            obtain ⟨v, hv, _⟩ := existsUnique_betaFormula_of_models_iSigma1 c j
            refine ⟨v, fun h ↦ absurd h hgt.asymm, fun h ↦ absurd h hgt.ne', fun _ j' hj' ↦ ?_⟩
            obtain rfl : j' = j := add_right_cancel (hj'.symm.trans (hj.trans (add_comm 1 j)))
            exact hv
        obtain ⟨v, hv1, hv2, hv3⟩ := hval
        obtain ⟨c₂, hce, hcn⟩ := exists_betaFormula_extend_of_models_iSigma1 c₁ l v
        refine ⟨c₂, fun i hi ↦ ?_⟩
        rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hi) with hlt | rfl
        · obtain ⟨h1, h2, h3⟩ := hc₁ i hlt
          exact ⟨fun hip r hr hbr ↦ (hce i hlt r).mpr (h1 hip r hr hbr),
            fun hip ↦ (hce i hlt x).mpr (h2 hip),
            fun hpi j hj hij r hr hbr ↦ (hce i hlt r).mpr (h3 hpi j hj hij r hr hbr)⟩
        · refine ⟨fun hip r _ hbr ↦ ?_, fun hip ↦ by rw [← hv2 hip]; exact hcn,
            fun hpi j _ hij r _ hbr ↦ ?_⟩
          · obtain ⟨_, _, hu⟩ := existsUnique_betaFormula_of_models_iSigma1 c i
            rw [(hu r hbr).trans (hu v (hv1 hip)).symm]; exact hcn
          · obtain ⟨_, _, hu⟩ := existsUnique_betaFormula_of_models_iSigma1 c j
            rw [(hu r hbr).trans (hu v (hv3 hpi j hij)).symm]; exact hcn) (s₀ + 1))
    refine hnEs₀ ((hEr (s₀ + 1)).mpr ⟨c', max d y, fun i hi ↦ ?_⟩)
    have hval' : ∀ i' < s₀ + 1, ∀ z ≤ m, bf c' i' z →
        (i' < p ∧ bf c i' z) ∨ (i' = p ∧ z = x) ∨ (p < i' ∧ ∃ j < s₀, i' = j + 1 ∧ bf c j z) :=
        fun i' hi' z _ hbz ↦ by
      obtain ⟨_, _, hu⟩ := existsUnique_betaFormula_of_models_iSigma1 c' i'
      rcases lt_trichotomy i' p with hlt | rfl | hgt
      · obtain ⟨r, hr, _⟩ := existsUnique_betaFormula_of_models_iSigma1 c i'
        exact Or.inl ⟨hlt,
          ((hu z hbz).trans (hu r ((hc' i' hi').1 hlt r (betaFormula_le hr) hr)).symm) ▸ hr⟩
      · exact Or.inr (Or.inl ⟨rfl, (hu z hbz).trans (hu x ((hc' i' hi').2.1 rfl)).symm⟩)
      · obtain ⟨j, hj⟩ := exists_add_of_le (one_le_pos (lt_of_le_of_lt zero_le hgt))
        have hij : i' = j + 1 := hj.trans (add_comm 1 j)
        have hjs : j < s₀ := Order.add_one_le_iff.mp (hij ▸ Order.lt_add_one_iff.mp hi')
        obtain ⟨r, hr, _⟩ := existsUnique_betaFormula_of_models_iSigma1 c j
        exact Or.inr (Or.inr ⟨hgt, j, hjs, hij, ((hu z hbz).trans (hu r
          ((hc' i' hi').2.2 hgt j (hij ▸ le_self_add) hij r (betaFormula_le hr) hr)).symm) ▸ hr⟩)
    constructor
    · rcases lt_trichotomy i p with hlt | rfl | hgt
      · obtain ⟨⟨xi, hxim, yi, hyid, hbi, hθi⟩, _⟩ := hc i (hlt.trans_le hps₀)
        exact ⟨xi, hxim, yi, hyid.trans (le_max_left _ _),
          (hc' i hi).1 hlt xi (betaFormula_le hbi) hbi, hθi⟩
      · exact ⟨x, hxm, y, le_max_right _ _, (hc' i hi).2.1 rfl, hθxy⟩
      · obtain ⟨j, hj⟩ := exists_add_of_le (one_le_pos (lt_of_le_of_lt zero_le hgt))
        have hij : i = j + 1 := hj.trans (add_comm 1 j)
        have hjs : j < s₀ := Order.add_one_le_iff.mp (hij ▸ Order.lt_add_one_iff.mp hi)
        obtain ⟨⟨xj, hxjm, yj, hyjd, hbj, hθj⟩, _⟩ := hc j hjs
        exact ⟨xj, hxjm, yj, hyjd.trans (le_max_left _ _),
          (hc' i hi).2.2 hgt j (hij ▸ le_self_add) hij xj (betaFormula_le hbj) hbj, hθj⟩
    · intro j hji x₁ hx₁ x₂ hx₂ hb1 hb2
      rcases hval' j (hji.trans hi) x₁ hx₁ hb1 with ⟨hjp, h1⟩ | ⟨rfl, rfl⟩ |
          ⟨hpj, j', hj's, hje, h1⟩ <;>
        rcases hval' i hi x₂ hx₂ hb2 with ⟨hip, h2⟩ | ⟨rfl, rfl⟩ | ⟨hpi, i', hi's, hie, h2⟩
      · exact (hc i (hip.trans_le hps₀)).2 j hji x₁ hx₁ x₂ hx₂ h1 h2
      · exact hlt_p j hjp x₁ hx₁ h1
      · exact (hlt_p j hjp x₁ hx₁ h1).trans
          (hQp' i' hi's (Order.lt_add_one_iff.mp (hie ▸ hpi)) x₂ hx₂ h2)
      · exact absurd hji hip.asymm
      · exact absurd hji (lt_irrefl _)
      · exact hQp' i' hi's (Order.lt_add_one_iff.mp (hie ▸ hpi)) x₂ hx₂ h2
      · exact absurd (hpj.trans hji) hip.asymm
      · exact absurd (hpj.trans hji) (lt_irrefl _)
      · exact (hc i' hi's).2 j' (lt_of_add_lt_add_right (hje ▸ hie ▸ hji)) x₁ hx₁ x₂ hx₂ h1 h2

private def packVal {M : Type*} [CommSemiring M] : ∀ {k : ℕ}, (Fin k → M) → M
  | 0, _ => 0 | _ + 1, xs => p2m (packVal (Fin.init xs)) (xs (Fin.last _))

private lemma exists_unpackDelta0.{u} {k : ℕ} {θ : AForm (k + 1)} (hθ : θ.IsOrderDelta0) :
    ∃ ψ : AForm 2, ψ.IsOrderDelta0 ∧ ∀ (M : Type u) [CommSemiring M] [LinearOrder M]
      [CompatibleArithmetic M] [M ⊨ paMinusTheory] (u : Fin k → M) (y : M),
      ψ.Realize Empty.elim ![packVal u, y] ↔ θ.Realize Empty.elim (Fin.snoc u y) := by
  suffices h : ∀ (k m : ℕ) (θ : AForm (k + m)), θ.IsOrderDelta0 →
      ∃ ψ : AForm (m + 1), ψ.IsOrderDelta0 ∧ ∀ (M : Type u) [CommSemiring M] [LinearOrder M]
        [CompatibleArithmetic M] [M ⊨ paMinusTheory] (u : Fin k → M) (v : Fin m → M),
        ψ.Realize Empty.elim (Fin.snoc v (packVal u)) ↔ θ.Realize Empty.elim (Fin.append u v) by
    obtain ⟨ψ, hψd, hψr⟩ := h k 1 θ hθ
    refine ⟨ψ.substBound ![&1, &0], hψd.substBound _, fun M _ _ _ _ u y ↦ ?_⟩
    simp only [rsub2, rvar]
    have h1 : ![![packVal u, y] 1, ![packVal u, y] 0] = Fin.snoc ![y] (packVal u) := by
      ext i; fin_cases i <;> rfl
    have h2 : Fin.snoc u y = Fin.append u ![y] := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last, show Fin.last k =
          Fin.natAdd k (0 : Fin 1) from Fin.ext (by simp), Fin.append_right]; rfl
      · rw [Fin.snoc_castSucc, show Fin.castSucc j =
          Fin.castAdd 1 j from Fin.ext rfl, Fin.append_left]
    rw [h1, h2]; exact hψr M u ![y]
  intro k; induction k with
  | zero =>
    intro m θ hθ
    refine ⟨θ.substBound (fun i ↦ &(Fin.castSucc (i.cast (Nat.zero_add m)))), hθ.substBound _,
      fun M _ _ _ _ u v ↦ rsub θ _ fun i ↦ by simp [Fin.snoc_castSucc, Fin.append, Fin.addCases]⟩
  | succ k ih =>
    intro m θ hθ
    let σ₀ : Fin ((k + 1) + m) → ATerm (k + (m + 1)) := fun i ↦ &(i.cast (by omega))
    obtain ⟨ψ₀, hψ₀d, hψ₀r⟩ := ih (m + 1) (θ.substBound σ₀) (hθ.substBound σ₀)
    let ψ : AForm (m + 1) := bdExLe (&(Fin.last m)) (bdExLe (&(Fin.castSucc (Fin.last m)))
      (polyPairFormula.substBound ![&(Fin.castSucc (Fin.last (m + 1))), &(Fin.last (m + 2)),
          &((Fin.last m).castSucc.castSucc)] ⊓
        ψ₀.substBound (Fin.snoc (Fin.cons (&(Fin.last (m + 2)))
          (fun i : Fin m ↦ &(i.castSucc.castSucc.castSucc))) (&(Fin.castSucc (Fin.last (m + 1)))))))
    refine ⟨ψ, .bdExLe _ (.bdExLe _ ((isOrderDelta0_polyPairFormula.substBound _).inf
      (hψ₀d.substBound _))), fun M _ _ _ _ u v ↦ ?_⟩
    simp only [ψ, realize_bdExLe, BoundedFormula.realize_inf, rsub3, realize_polyPairFormula_iff,
      rvar, Fin.snoc_last, Fin.snoc_castSucc]
    have hstep : ∀ p₁ x₁ : M, (ψ₀.substBound (Fin.snoc (Fin.cons (&(Fin.last (m + 2)))
        (fun i : Fin m ↦ &(i.castSucc.castSucc.castSucc)))
        (&(Fin.castSucc (Fin.last (m + 1)))))).Realize Empty.elim
        (Fin.snoc (Fin.snoc (Fin.snoc v (packVal u)) p₁) x₁) ↔
        ψ₀.Realize Empty.elim (Fin.snoc (Fin.cons x₁ v) p₁) := fun p₁ x₁ ↦
      rsub ψ₀ _ (Fin.lastCases (by simp [Fin.snoc_castSucc])
        (Fin.cases (by simp) fun i ↦ by
          simp only [Fin.snoc_castSucc, Fin.cons_succ, rvar]))
    have hθeq : (θ.substBound σ₀).Realize Empty.elim
        (Fin.append (Fin.init u) (Fin.cons (u (Fin.last k)) v)) ↔
        θ.Realize Empty.elim (Fin.append u v) := rsub θ σ₀ fun i ↦ by
      simp only [σ₀, rvar]; by_cases hi : i.1 < k
      · let j : Fin k := ⟨i.1, hi⟩
        rw [show i.cast (by omega) = Fin.castAdd (m + 1) j from Fin.ext rfl, Fin.append_left,
          show i = Fin.castAdd m j.castSucc from Fin.ext rfl, Fin.append_left]; rfl
      · by_cases hi' : i.1 = k
        · rw [show i.cast (by omega) = Fin.natAdd k (0 : Fin (m + 1)) from Fin.ext (by simp [hi']),
            Fin.append_right, Fin.cons_zero,
            show i = Fin.castAdd m (Fin.last k) from Fin.ext (by simp [hi']), Fin.append_left]
        · let j : Fin m := ⟨i.1 - (k + 1), by omega⟩
          rw [show i.cast (by omega) = Fin.natAdd k j.succ from Fin.ext (by simp [j]; omega),
            Fin.append_right, Fin.cons_succ,
            show i = Fin.natAdd (k + 1) j from Fin.ext (by simp [j]; omega), Fin.append_right]
    constructor
    · rintro ⟨p₁, _, x₁, _, hp, hψ₀⟩
      have ⟨hp1, hx1⟩ := polyPairFormula_injective ((realize_polyPairFormula_iff p₁ x₁ _).mpr hp)
        ((realize_polyPairFormula_iff (packVal (Fin.init u)) (u (Fin.last k)) _).mpr rfl)
      subst hp1 hx1
      exact hθeq.mp ((hψ₀r M (Fin.init u) (Fin.cons (u (Fin.last k)) v)).mp ((hstep _ _).mp hψ₀))
    · intro hθu
      have hle := polyPairFormula_le
        ((realize_polyPairFormula_iff (packVal (Fin.init u)) (u (Fin.last k)) (packVal u)).mpr rfl)
      exact ⟨packVal (Fin.init u), hle.1, u (Fin.last k), hle.2, rfl,
        (hstep _ _).mpr ((hψ₀r M (Fin.init u) (Fin.cons (u (Fin.last k)) v)).mpr (hθeq.mpr hθu))⟩

private lemma exists_proper_elem_ext (M₀ : Type) [Language.arithmetic.Structure M₀]
    [M₀ ⊨ paMinusTheory] :
    ∃ (M : Type) (_ : Language.arithmetic.Structure M) (_ : M ⊨ paMinusTheory)
      (emb : M₀ ↪ₑ[Language.arithmetic] M) (c : M), ∀ m : M₀,
        @LT.lt M (linearOrderOfPaMinus M).toLT (emb m) c := by
  let _ := commSemiringOfPaMinus M₀; let _ := linearOrderOfPaMinus M₀
  let _ := compatibleArithmeticOfPaMinus M₀
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M₀ ⊨ paMinusTheory)
  let L₁ := Language.arithmetic[[M₀]]; let L₂ := L₁[[Unit]]
  let incl : L₁ →ᴸ L₂ := L₁.lhomWithConstants Unit
  let gtSent (m : M₀) : L₂.Sentence :=
    ∼(BoundedFormula.rel (L := L₂) (Sum.inl (Sum.inl leSymb) : L₂.Relations 2)
      ![Constants.term (Sum.inr () : L₂.Constants),
        Constants.term (Sum.inl (Sum.inr m) : L₂.Constants)])
  let T_ext : L₂.Theory :=
    incl.onTheory (Language.arithmetic.elementaryDiagram M₀) ∪ Set.range gtSent
  have hfs : T_ext.IsFinitelySatisfiable := by
    intro Δ hΔ; classical
    let S_m : Finset M₀ := Δ.biUnion fun σ ↦ if h : ∃ m : M₀, σ = gtSent m then {h.choose} else ∅
    let B : M₀ := (S_m.sum id) + 1
    let _ : (Language.constantsOn M₀).Structure M₀ := Language.constantsOn.structure id
    let _ : (Language.constantsOn Unit).Structure M₀ := Language.constantsOn.structure fun _ ↦ B
    have hM₀_diag : M₀ ⊨ Language.arithmetic.elementaryDiagram M₀ :=
      Theory.model_iff_subset_completeTheory.mpr subset_rfl
    have hM₀_Δ : M₀ ⊨ (Δ : L₂.Theory) := ⟨fun σ hσ ↦ by
      rcases hΔ hσ with ⟨τ, hτ, rfl⟩ | ⟨m, rfl⟩
      · exact (incl.realize_onSentence (M := M₀) τ).mpr (Theory.realize_sentence_of_mem _ hτ)
      · have hm : m ∈ S_m := Finset.mem_biUnion.mpr ⟨gtSent m, hσ, by
          have hex : ∃ m' : M₀, gtSent m = gtSent m' := ⟨m, rfl⟩
          simp only [hex, ↓reduceDIte, Finset.mem_singleton]
          have hinj : Function.Injective gtSent := fun a b hab ↦ by
            injection hab with _ h1 _; injection h1 with _ _ _ hts
            have h2 := congrFun hts 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
              Constants.term] at h2
            injection h2 with _ h3 _; cases h3; rfl
          exact hinj hex.choose_spec⟩
        have hlt : m < B := lt_of_le_of_lt
          (Finset.single_le_sum (fun x _ ↦ zero_le (a := x)) hm) (lt_add_one _)
        intro hrel; dsimp only [BoundedFormula.Realize] at hrel
        have hts : (fun i : Fin 2 ↦ Term.realize (Sum.elim default default)
            ((![Constants.term (Sum.inr () : L₂.Constants),
              Constants.term (Sum.inl (Sum.inr m) : L₂.Constants)] :
                Fin 2 → L₂.Term (Empty ⊕ Fin 0)) i)) = ![B, m] := by ext i; fin_cases i <;> rfl
        rw [hts] at hrel; exact hlt.not_ge ((by
          simp : Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![B, m] ↔
            B ≤ m).mp hrel)⟩
    exact Theory.Model.isSatisfiable M₀
  obtain ⟨⟨M, hM_mod⟩⟩ := (Theory.isSatisfiable_iff_isFinitelySatisfiable).mpr hfs
  let _ : L₁.Structure M := incl.reduct M
  let _ : Language.arithmetic.Structure M := (Language.arithmetic.lhomWithConstants M₀).reduct M
  have _ : incl.IsExpansionOn M := inferInstance
  have _ : (Language.arithmetic.lhomWithConstants M₀).IsExpansionOn M := inferInstance
  have hM_diag : M ⊨ Language.arithmetic.elementaryDiagram M₀ := ⟨fun τ hτ ↦
    (incl.realize_onSentence (M := M) τ).mp
      (Theory.realize_sentence_of_mem (T := T_ext) (Or.inl ⟨τ, hτ, rfl⟩))⟩
  let emb : M₀ ↪ₑ[Language.arithmetic] M :=
    ElementaryEmbedding.ofModelsElementaryDiagram (L := Language.arithmetic) (M := M₀) M
  let c : M := Structure.funMap (L := L₂) (Sum.inr () : L₂.Constants) ![]
  have hM_pa : M ⊨ paMinusTheory := (emb.theory_model_iff paMinusTheory).mp inferInstance
  refine ⟨M, inferInstance, hM_pa, emb, c, fun m ↦ ?_⟩
  let _ := linearOrderOfPaMinus M; let _ := compatibleArithmeticOfPaMinus M
  have hgt : M ⊨ gtSent m := Theory.realize_sentence_of_mem (T := T_ext) (Or.inr ⟨m, rfl⟩)
  refine lt_of_not_ge (α := M) fun hle ↦ hgt ?_
  dsimp only [BoundedFormula.Realize]
  have hts : (fun i : Fin 2 ↦ Term.realize (Sum.elim default default)
      ((![Constants.term (Sum.inr () : L₂.Constants),
        Constants.term (Sum.inl (Sum.inr m) : L₂.Constants)] :
          Fin 2 → L₂.Term (Empty ⊕ Fin 0)) i)) = ![c, emb m] := by
    ext i; fin_cases i
    · exact congrArg (Structure.funMap (L := L₂) (Sum.inr () : L₂.Constants))
        (Subsingleton.elim _ _)
    · exact congrArg (Structure.funMap (L := L₂) (Sum.inl (Sum.inr m) : L₂.Constants))
        (Subsingleton.elim _ _)
  rw [hts]; exact (by
    simp : Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![c, emb m] ↔
      c ≤ emb m).mpr hle

/-- **Friedman's $\Pi_2$-conservativity theorem**: $\mathrm{B}\Sigma_2$ and $\mathrm{I}\Sigma_1$
prove the exact same $\Pi_2$ sentences `∀' ∃' φ` (`φ.IsOrderDelta0`). -/
theorem friedman_bSigma2_equiv_iSigma1_pi2Conserv
    (φ : Language.arithmetic.BoundedFormula Empty 2) (hφ : φ.IsOrderDelta0) :
    (bSigmaTheory 2).Provable (∀' ∃' φ) ↔ iSigma1Theory.Provable (∀' ∃' φ) := by
  constructor
  · intro hprov; rw [Theory.provable_iff_models] at hprov ⊢
    intro M₀ v xs; rw [Subsingleton.elim v default, Subsingleton.elim xs (![] : Fin 0 → M₀)]
    by_contra hnot
    have hM₀_pa : (M₀ : Type) ⊨ paMinusTheory := inferInstance
    let _ := commSemiringOfPaMinus M₀; let _ := linearOrderOfPaMinus M₀
    let _ := compatibleArithmeticOfPaMinus M₀
    have hnot' : ∃ a : M₀, ∀ y : M₀, ¬ φ.Realize Empty.elim ![a, y] := by
      simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex] at hnot; push Not at hnot
      obtain ⟨a, ha⟩ := hnot; refine ⟨a, fun y h ↦ ha y ?_⟩
      rwa [Subsingleton.elim (default : Empty → M₀) Empty.elim,
        show Fin.snoc (Fin.snoc (![] : Fin 0 →
          M₀) a) y = ![a, y] from by ext i; fin_cases i <;> rfl]
    obtain ⟨a, ha⟩ := hnot'; obtain ⟨M, _, hM_pa, emb, c_top, hc_top⟩ := exists_proper_elem_ext M₀
    have hM_I1 : M ⊨ iSigma1Theory := (emb.theory_model_iff iSigma1Theory).mp M₀.is_model
    have hM_ID0 : M ⊨ iDelta0Theory := instModelsIDelta0OfISigma1 M
    let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
    let _ := compatibleArithmeticOfPaMinus M
    obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp hM_pa
    have hveE : (emb ∘ Empty.elim : Empty → M) = Empty.elim := Subsingleton.elim _ _
    have hemb_zero : emb 0 = 0 := by
      simpa [hveE, realize_zero, rvar] using
        (emb.map_boundedFormula ((&0 : ATerm 1) =' 0) Empty.elim ![0]).mpr (by simp)
    have hemb_one : emb 1 = 1 := by
      simpa [hveE, realize_one, rvar] using
        (emb.map_boundedFormula ((&0 : ATerm 1) =' 1) Empty.elim ![1]).mpr (by simp)
    have hemb_add : ∀ x y : M₀, emb (x + y) = emb x + emb y := fun x y ↦ by
      have h := (emb.map_boundedFormula ((&2 : ATerm 3) =' (&0 + &1)) Empty.elim
        ![x, y, x + y]).mpr (by simp)
      simpa [hveE] using h
    have hemb_mul : ∀ x y : M₀, emb (x * y) = emb x * emb y := fun x y ↦ by
      have h := (emb.map_boundedFormula ((&2 : ATerm 3) =' (&0 * &1)) Empty.elim
        ![x, y, x * y]).mpr (by simp)
      simpa [hveE] using h
    let S : Subsemiring M :=
      { carrier := {x : M | ∃ m : M₀, x ≤ emb m}, zero_mem' := ⟨0, le_of_eq hemb_zero.symm⟩,
        one_mem' := ⟨1, le_of_eq hemb_one.symm⟩,
        add_mem' := fun ⟨m₁, h1⟩ ⟨m₂, h2⟩ ↦ ⟨m₁ + m₂, (add_le_add h1 h2).trans (hemb_add m₁ m₂).ge⟩,
        mul_mem' := fun ⟨m₁, h1⟩ ⟨m₂, h2⟩ ↦ ⟨m₁ * m₂,
          (mul_le_mul h1 h2 zero_le zero_le).trans (hemb_mul m₁ m₂).ge⟩ }
    let _ : LinearOrder S := Subtype.instLinearOrder _
    let _ := compatibleArithmeticOf S
    obtain ⟨embI, hembI, hI_end_raw, hI_d0⟩ :=
      models_iDelta0_of_cut S (fun _ ⟨m, hm⟩ _ hy ↦ ⟨m, hy.trans hm⟩)
    have hI_end : embI.IsEndExtension := hI_end_raw
    have hveI : (embI ∘ Empty.elim : Empty → M) = Empty.elim := Subsingleton.elim _ _
    have hI_sig1 : ∀ {k : ℕ} {θ : AForm (k + 1)}, θ.IsOrderDelta0 → ∀ (u : Fin k → S),
        (∃ y : M, θ.Realize Empty.elim (Fin.snoc (fun i ↦ (u i).1) y)) →
          ∃ y : S, θ.Realize Empty.elim (Fin.snoc u y) := by
      intro k θ hθ u ⟨y, hy⟩; obtain ⟨ψ, hψd, hψr⟩ := exists_unpackDelta0 hθ
      have hpS : packVal (fun i ↦ (u i).1) ∈ S := by
        clear hθ θ hy ψ hψd hψr; induction k with
        | zero => exact S.zero_mem
        | succ k ih =>
          have h1 := ih (Fin.init u); have h2 := (u (Fin.last k)).2
          exact S.add_mem (S.mul_mem (S.add_mem h1 h2) (S.add_mem h1 h2)) h1
      obtain ⟨m, hm⟩ := hpS
      obtain ⟨b, hb⟩ := strongSigma1Collection_of_models_iSigma1 (M := M₀) hψd ![] m
      let colF : AForm 2 :=
        bdAllLe (&0) ((∃' (ψ.substBound ![&2, &3])) ⟹ bdExLe (&1) (ψ.substBound ![&2, &3]))
      have hcolM₀ : colF.Realize Empty.elim ![m, b] := by
        simp only [colF, realize_bdAllLe, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
          realize_bdExLe, rsub2, rvar]
        intro x hxm ⟨y₀, hy₀⟩
        have hsn0 : ∀ y' : M₀, Fin.snoc (Fin.snoc (![] : Fin 0 → M₀) x) y' = ![x, y'] :=
          fun y' ↦ by ext i; fin_cases i <;> rfl
        obtain ⟨y', hy'b, hψ'⟩ :=
          hb x hxm ⟨y₀, by rw [hsn0]; simpa [Fin.snoc_last, Fin.snoc_castSucc] using hy₀⟩
        exact ⟨y', hy'b, by simpa [Fin.snoc_last, Fin.snoc_castSucc, hsn0] using hψ'⟩
      have hcolM : colF.Realize Empty.elim ![emb m, emb b] := by
        simpa [hveE, show emb ∘ ![m, b] = ![emb m, emb b] from by ext i; fin_cases i <;> rfl] using
          (emb.map_boundedFormula colF Empty.elim ![m, b]).mpr hcolM₀
      simp only [colF, realize_bdAllLe, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
        realize_bdExLe, rsub2, rvar] at hcolM
      obtain ⟨y', hy'b, hψy'⟩ :=
        hcolM (packVal (fun i ↦ (u i).1)) hm ⟨y, (hψr M (fun i ↦ (u i).1) y).mpr hy⟩
      refine ⟨⟨y', b, hy'b⟩, ?_⟩
      have hsn : embI ∘ Fin.snoc u ⟨y', b, hy'b⟩ = Fin.snoc (fun i ↦ (u i).1) y' := by
        ext i; refine Fin.lastCases (by simp [hembI]) (fun j ↦ by simp [hembI]) i
      exact (hI_end.realize_isOrderDelta0_iff hθ (v := Empty.elim) (xs :=
        Fin.snoc u ⟨y', b, hy'b⟩)).mp
        (by simpa [hveI, hsn] using (hψr M (fun i ↦ (u i).1) y').mp hψy')
    have hI_pi1 : S ⊨ pi1CollectionSchema := ⟨fun σ hmem ↦ by
      rw [pi1CollectionSchema_def] at hmem; obtain ⟨k, θ, hθ, hσ⟩ := hmem
      subst hσ; rw [realize_collectionSentence]; intro u a hall; let uM : Fin k → M :=
        fun i ↦ (u i).1
      have hM_all : ∀ x : S, x ≤ a → ∃ y : S,
          ∀ z : M, θ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc uM x.1) y.1) z) :=
          fun x hxa ↦ by
        obtain ⟨y, hy⟩ := hall x hxa; refine ⟨y, fun z ↦ ?_⟩; by_contra hnz
        let uxy : Fin (k + 2) → S := Fin.snoc (Fin.snoc u x) y
        have hsn : Fin.snoc (fun i : Fin (k + 2) ↦ (uxy i).1) z =
            @Fin.snoc (k + 2) (fun _ ↦ M) (Fin.snoc (Fin.snoc uM x.1) y.1) z := by
          ext i; refine Fin.lastCases (by simp)
            (Fin.lastCases (by simp [uxy]) (Fin.lastCases (by simp [uxy]) fun j ↦ by
              simp [uxy, uM])) i
        obtain ⟨z', hz'⟩ :=
          hI_sig1 hθ.not uxy ⟨z, by simpa [BoundedFormula.realize_not, hsn] using hnz⟩
        exact hz' ((BoundedFormula.realize_all.mp hy) z')
      let δ : AForm (k + 3) := bdAllLe (&(Fin.castSucc (Fin.castSucc (Fin.last k))))
        (bdExLe (&(Fin.castSucc (Fin.last (k + 2)))) (bdAllLe (&((Fin.last (k +
          1)).castSucc.castSucc.castSucc))
          (θ.substBound (Fin.snoc (Fin.snoc (Fin.snoc (fun i : Fin k ↦
              &(i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc))
            (&((Fin.last (k + 3)).castSucc.castSucc))) (&(Fin.castSucc (Fin.last (k +
              4))))) (&(Fin.last (k + 5)))))))
      have hδr : ∀ b : M, δ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc uM a.1) c_top) b) ↔
          ∀ x ≤ a.1, ∃ y ≤ b, ∀ z ≤
            c_top, θ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc uM x) y) z) := fun b ↦ by
        simp only [δ, realize_bdAllLe, realize_bdExLe, rvar, Fin.snoc_last, Fin.snoc_castSucc]
        refine forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr Iff.rfl (forall₂_congr
          fun _ _ ↦ rsub θ _ (Fin.lastCases (by simp [Fin.snoc_last]) (Fin.lastCases
            (by simp [Fin.snoc_castSucc]) (Fin.lastCases (by simp [Fin.snoc_castSucc])
              fun i ↦ by simp [Fin.snoc_castSucc]))))
      have hδ_top : δ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc uM a.1) c_top) c_top) :=
        (hδr c_top).mpr fun x hxa ↦ by
          obtain ⟨y, hy⟩ := hM_all ⟨x, let ⟨m, hm⟩ := a.2; ⟨m, hxa.trans hm⟩⟩ hxa
          obtain ⟨my, hmy⟩ := y.2; exact ⟨y.1, (hmy.trans_lt (hc_top my)).le, fun z _ ↦ hy z⟩
      obtain ⟨b₀, _, hδb₀, hmin⟩ :=
        delta0_least_elem (.bdAllLe _ (.bdExLe _ (.bdAllLe _ (hθ.substBound _))))
        (Fin.snoc (Fin.snoc uM a.1) c_top) hδ_top
      have hb₀S : b₀ ∈ S := by
        by_contra hnb
        have hb0_pos : 0 < b₀ := pos_nz fun h0 ↦ hnb (h0 ▸ S.zero_mem)
        obtain ⟨b₁, hb₁⟩ := exists_add_of_le (one_le_pos hb0_pos)
        have hnb₁ : b₁ ∉ S := fun h ↦ hnb (by rw [hb₁]; exact S.add_mem S.one_mem h)
        refine hmin b₁ (by rw [hb₁, add_comm]; exact lt_add_one b₁) ((hδr b₁).mpr fun x hxa ↦ ?_)
        obtain ⟨y, hy⟩ := hM_all ⟨x, let ⟨m, hm⟩ := a.2; ⟨m, hxa.trans hm⟩⟩ hxa
        exact ⟨y.1, le_of_lt (lt_of_not_ge fun h ↦ hnb₁ (let ⟨m, hm⟩ :=
          y.2; ⟨m, h.trans hm⟩)), fun z _ ↦ hy z⟩
      refine ⟨⟨b₀, hb₀S⟩, fun x hxa ↦ ?_⟩
      obtain ⟨y, hyb₀, hyz⟩ := (hδr b₀).mp hδb₀ x.1 hxa
      let yS : S := ⟨y, let ⟨m, hm⟩ := hb₀S; ⟨m, hyb₀.trans hm⟩⟩
      refine ⟨yS, hyb₀, BoundedFormula.realize_all.mpr fun z ↦ ?_⟩; obtain ⟨mz, hmz⟩ := z.2
      have hsn : embI ∘ Fin.snoc (Fin.snoc (Fin.snoc u x) yS) z =
          Fin.snoc (Fin.snoc (Fin.snoc uM x.1) y) z.1 := by
        ext i; refine Fin.lastCases (by simp [hembI]) (Fin.lastCases (by simp [hembI]; rfl)
          (Fin.lastCases (by simp [hembI]) fun j ↦ by simp [hembI, uM])) i
      exact (hI_end.realize_isOrderDelta0_iff hθ (v := Empty.elim) (xs :=
        Fin.snoc (Fin.snoc (Fin.snoc u x) yS) z)).mp
        (by simpa [hveI, hsn] using hyz z.1 (hmz.trans_lt (hc_top mz)).le)⟩
    have hI_B2 : S ⊨ bSigmaTheory 2 :=
      (models_bSigmaTheory_two_iff_models_iDelta0_pi1Col S).mpr
        (Language.Theory.model_union_iff.mpr ⟨hI_d0, hI_pi1⟩)
    have hI_φ := hprov ⟨S⟩ default ![]
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex] at hI_φ
    obtain ⟨y, hy⟩ := hI_φ ⟨emb a, a, le_rfl⟩
    have hM_φ : φ.Realize Empty.elim ![emb a, y.1] := by
      have hsn : embI ∘ ![⟨emb a, a, le_rfl⟩, y] = ![emb a, y.1] := by
        ext i; fin_cases i <;> exact hembI _
      simpa [hveI, hsn, Subsingleton.elim (default : Empty → S) Empty.elim] using
        (hI_end.realize_isOrderDelta0_iff hφ (v := Empty.elim) (xs := ![⟨emb a, a, le_rfl⟩, y])).mpr
          (by simpa [Subsingleton.elim (default : Empty → S) Empty.elim] using hy)
    have hM₀_ex : (∃' φ).Realize Empty.elim ![a] :=
      (emb.map_boundedFormula (∃' φ) Empty.elim ![a]).mp
      (by
        have hM_ex : (∃' φ).Realize Empty.elim ![emb a] := BoundedFormula.realize_ex.mpr ⟨y.1, by
          rwa [show Fin.snoc ![emb a] y.1 = ![emb a, y.1] from by ext i; fin_cases i <;> rfl]⟩
        simpa [hveE, show emb ∘ ![a] = ![emb a] from by ext i; fin_cases i; rfl] using hM_ex)
    obtain ⟨y₀, hy₀⟩ := BoundedFormula.realize_ex.mp hM₀_ex
    exact ha y₀ (by rwa [show Fin.snoc ![a] y₀ =
      ![a, y₀] from by ext i; fin_cases i <;> rfl] at hy₀)
  · intro hprov; rw [Theory.provable_iff_models] at hprov ⊢
    intro M v xs; have _ : (M : Type) ⊨ iSigma1Theory :=
      models_iSigma1Theory_of_models_bSigmaTheory_two M
    exact hprov ⟨M⟩ v xs

end FriedmanConservativity

end Logic.ParsonsGLDialectica
