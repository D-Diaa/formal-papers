module

public import PaperLib.Logic.Arithmetic.ParsonsISigma1Ackermann.SystemT0Conservativity

import PaperLib.ModelTheory.Arithmetic.SemiringLanguage
import PaperLib.ModelTheory.Decidability.ProofSystem
import PaperLib.ModelTheory.SequentialTheory.ISigma1
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# System $\mathsf{T}_0$ Dialectica Interpretation for First-Order Arithmetic

Develops Gödel's Dialectica functional interpretation of `FirstOrder.Language.arithmetic` into
System $\mathsf{T}_0$ (`DType`, `IsT0Def`, `arithDialMat`, `ArithDValid`) and proves soundness
for full Hilbert-style first-order derivations (`arithDValid_of_provable`), modus ponens, universal
generalization, and bounded minimization under standard Lean axioms.
-/

public section

namespace Logic.ParsonsGLDialectica

open FirstOrder Language Structure BoundedFormula FirstOrder.Arithmetic

private abbrev ATerm (k : ℕ) := Language.arithmetic.Term (Empty ⊕ Fin k)

private abbrev AForm (k : ℕ) := Language.arithmetic.BoundedFormula Empty k

section DialecticaParsons

/-- Finite-product type grammar for the System $T_0$ Dialectica interpretation. -/
inductive DType
  | unit : DType
  | base : T0Type → DType
  | prod : DType → DType → DType

/-- Standard set-theoretic interpretation of `DType`. -/
abbrev DType.eval : DType → Type
  | .unit => PUnit
  | .base τ => τ.eval
  | .prod A B => A.eval × B.eval

/-- Curried System $T_0$ arrow type from a `DType` into a `T0Type`. -/
@[expose] def dArrowBase : DType → T0Type → T0Type
  | .unit, τ => τ
  | .base σ, τ => .arrow σ τ
  | .prod A B, τ => dArrowBase A (dArrowBase B τ)

/-- Internal function type between `DType` objects. -/
@[expose] def dArrow (A : DType) : DType → DType
  | .unit => .unit
  | .base τ => .base (dArrowBase A τ)
  | .prod B C => .prod (dArrow A B) (dArrow A C)

/-- Semantic uncurried application for `dArrowBase`. -/
@[expose] def dApplyBase : (A : DType) → (τ : T0Type) → (dArrowBase A τ).eval → A.eval → τ.eval
  | .unit, _, f, _ => f
  | .base _, _, f, a => f a
  | .prod A B, τ, f, (a, b) => dApplyBase B τ (dApplyBase A (dArrowBase B τ) f a) b

/-- Semantic currying for `dArrowBase`. -/
@[expose] def dCurryBase : (A : DType) → (τ : T0Type) → (A.eval → τ.eval) → (dArrowBase A τ).eval
  | .unit, _, f => f ()
  | .base _, _, f => f
  | .prod A B, τ, f => dCurryBase A (dArrowBase B τ) fun a ↦ dCurryBase B τ fun b ↦ f (a, b)

private lemma dApplyBase_dCurryBase (A : DType) (τ : T0Type) (f : A.eval → τ.eval) (a : A.eval) :
    dApplyBase A τ (dCurryBase A τ f) a = f a := by
  induction A generalizing τ with
  | unit => rfl
  | base _ => rfl
  | prod A B ihA ihB => rcases a with ⟨a, b⟩; simp [dApplyBase, dCurryBase, ihA, ihB]

/-- Semantic application for `dArrow`. -/
@[expose] def dApply (A : DType) : (B : DType) → (dArrow A B).eval → A.eval → B.eval
  | .unit, _, _ => ()
  | .base τ, f, a => dApplyBase A τ f a
  | .prod B C, (f, g), a => (dApply A B f a, dApply A C g a)

/-- Semantic currying for `dArrow`. -/
@[expose] def dCurry (A : DType) : (B : DType) → (A.eval → B.eval) → (dArrow A B).eval
  | .unit, _ => ()
  | .base τ, f => dCurryBase A τ f
  | .prod B C, f => (dCurry A B fun a ↦ (f a).1, dCurry A C fun a ↦ (f a).2)

/-- Beta-law for `dApply` and `dCurry`. -/
@[simp, grind =] theorem dApply_dCurry (A B : DType) (f : A.eval → B.eval) (a : A.eval) :
    dApply A B (dCurry A B f) a = f a := by
  induction B with
  | unit => rfl
  | base τ => exact dApplyBase_dCurryBase A τ f a
  | prod B C ihB ihC => simp [dApply, dCurry, ihB, ihC]

private def t0Default : (τ : T0Type) → τ.eval
  | .nat => 0
  | .arrow _ β => fun _ ↦ t0Default β

private def dDefault : (A : DType) → A.eval
  | .unit => ()
  | .base τ => t0Default τ
  | .prod A B => (dDefault A, dDefault B)

private def t0Cond : (τ : T0Type) → ℕ → τ.eval → τ.eval → τ.eval
  | .nat, n, a, b => Nat.rec a (fun _ _ ↦ b) n
  | .arrow _ β, n, f, g => fun x ↦ t0Cond β n (f x) (g x)

private lemma t0Cond_zero (τ : T0Type) (a b : τ.eval) : t0Cond τ 0 a b = a := by
  induction τ with
  | nat => rfl
  | arrow _ _ _ ih => funext x; exact ih _ _

private lemma t0Cond_succ (τ : T0Type) (n : ℕ) (a b : τ.eval) : t0Cond τ (n + 1) a b = b := by
  induction τ with
  | nat => rfl
  | arrow _ _ _ ih => funext x; exact ih _ _

private def dCond : (A : DType) → ℕ → A.eval → A.eval → A.eval
  | .unit, _, _, _ => ()
  | .base τ, n, a, b => t0Cond τ n a b
  | .prod A B, n, a, b => (dCond A n a.1 b.1, dCond B n a.2 b.2)

private lemma dCond_zero (A : DType) (a b : A.eval) : dCond A 0 a b = a := by
  induction A with
  | unit => rfl
  | base τ => exact t0Cond_zero τ a b
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 _ _) (ih2 _ _)

private lemma dCond_succ (A : DType) (n : ℕ) (a b : A.eval) : dCond A (n + 1) a b = b := by
  induction A with
  | unit => rfl
  | base τ => exact t0Cond_succ τ n a b
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 _ _) (ih2 _ _)

/-- Head projection of a nonempty System $T_0$ environment. -/
@[expose] def envHd {α Γ} : T0Env (α :: Γ) → α.eval
  | .cons x _ => x

/-- Tail projection of a nonempty System $T_0$ environment. -/
@[expose] def envTl {α Γ} : T0Env (α :: Γ) → T0Env Γ
  | .cons _ ρ => ρ

/-- Prepend the flattened `T0Type` components of a `DType` to a typing context. -/
@[expose] def dCtxApp : DType → List T0Type → List T0Type
  | .unit, Γ => Γ
  | .base τ, Γ => τ :: Γ
  | .prod A B, Γ => dCtxApp B (dCtxApp A Γ)

/-- Drop the leading `A`-components from a `dCtxApp A Γ` environment. -/
@[expose] def dSplitRest : (A : DType) → ∀ {Γ}, T0Env (dCtxApp A Γ) → T0Env Γ
  | .unit, _, ρ => ρ
  | .base _, _, ρ => envTl ρ
  | .prod A B, _, ρ => dSplitRest A (dSplitRest B ρ)

/-- Extract the leading `A`-value from a `dCtxApp A Γ` environment. -/
@[expose] def dSplitVal : (A : DType) → ∀ {Γ}, T0Env (dCtxApp A Γ) → A.eval
  | .unit, _, _ => ()
  | .base _, _, ρ => envHd ρ
  | .prod A B, _, ρ => (dSplitVal A (dSplitRest B ρ), dSplitVal B ρ)

/-- Definability of a semantic functional by a tuple of System $T_0$ terms. -/
@[expose] def IsT0Def (Γ : List T0Type) : (A : DType) → (T0Env Γ → A.eval) → Prop
  | .unit, _ => True
  | .base τ, f => ∃ t : T0Term Γ τ, ∀ ρ, t.eval ρ = f ρ
  | .prod A B, f => IsT0Def Γ A (fun ρ ↦ (f ρ).1) ∧ IsT0Def Γ B (fun ρ ↦ (f ρ).2)

/-- Extensionality of System $T_0$-definability. -/
theorem isT0Def_of_eq {Γ A} {f g : T0Env Γ → A.eval} (h : IsT0Def Γ A f)
    (heq : ∀ ρ, f ρ = g ρ) : IsT0Def Γ A g := (funext heq) ▸ h

private lemma isT0Def_ren {Γ Δ A} {f : T0Env Γ → A.eval} (r : ∀ {σ}, T0Var Γ σ → T0Var Δ σ)
    (h : IsT0Def Γ A f) : IsT0Def Δ A (fun ρ ↦ f (t0RenEnv r ρ)) := by
  induction A with
  | unit => trivial
  | base τ => obtain ⟨t, ht⟩ := h; exact ⟨t.ren r, fun ρ ↦ (eval_renTerm r t ρ).trans (ht _)⟩
  | prod _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩

/-- Weakening of System $T_0$-definability. -/
theorem isT0Def_weaken {Γ σ A} {f : T0Env Γ → A.eval} (h : IsT0Def Γ A f) :
    IsT0Def (σ :: Γ) A (fun ρ ↦ f (envTl ρ)) :=
  isT0Def_of_eq (isT0Def_ren (t0RenWk (α := σ)) h) fun | .cons _ _ => by rw [t0RenEnv_wk]; rfl

/-- Lifting System $T_0$-definability across a `DType` prefix. -/
theorem isT0Def_lift {Γ B} {f : T0Env Γ → B.eval} (A : DType) (h : IsT0Def Γ B f) :
    IsT0Def (dCtxApp A Γ) B (fun ρ ↦ f (dSplitRest A ρ)) := by
  induction A generalizing Γ with
  | unit => exact h
  | base _ => exact isT0Def_weaken h
  | prod _ _ ih1 ih2 => exact ih2 (ih1 h)

/-- Definability of the leading `dSplitVal` projection. -/
theorem isT0Def_dVal (A : DType) (Γ : List T0Type) :
    IsT0Def (dCtxApp A Γ) A (dSplitVal A) := by
  induction A generalizing Γ with
  | unit => trivial
  | base _ => exact ⟨.var .vz, fun | .cons _ _ => rfl⟩
  | prod _ A₂ ih1 ih2 => exact ⟨isT0Def_lift A₂ (ih1 Γ), ih2 (dCtxApp _ Γ)⟩

private lemma isT0Def_t0Default (Γ : List T0Type) (τ : T0Type) :
    IsT0Def Γ (.base τ) (fun _ ↦ t0Default τ) := by
  induction τ generalizing Γ with
  | nat => exact ⟨.zero, fun _ ↦ rfl⟩
  | arrow σ _ _ ih =>
    obtain ⟨t, ht⟩ := ih (σ :: Γ)
    exact ⟨.lam t, fun ρ ↦ funext fun x ↦ ht (.cons x ρ)⟩

private lemma isT0Def_default (Γ : List T0Type) (A : DType) :
    IsT0Def Γ A (fun _ ↦ dDefault A) := by
  induction A with
  | unit => trivial
  | base τ => exact isT0Def_t0Default Γ τ
  | prod _ _ ihA ihB => exact ⟨ihA, ihB⟩

/-- Definability of `dApplyBase`. -/
theorem isT0Def_dApplyBase {Γ A τ} {f : T0Env Γ → (dArrowBase A τ).eval}
    {a : T0Env Γ → A.eval} (hf : IsT0Def Γ (.base (dArrowBase A τ)) f) (ha : IsT0Def Γ A a) :
    IsT0Def Γ (.base τ) (fun ρ ↦ dApplyBase A τ (f ρ) (a ρ)) := by
  induction A generalizing τ with
  | unit => exact hf
  | base _ =>
    obtain ⟨tf, htf⟩ := hf; obtain ⟨ta, hta⟩ := ha
    exact ⟨.app tf ta, fun ρ ↦ by change (tf.eval ρ) (ta.eval ρ) = f ρ (a ρ); rw [htf, hta]⟩
  | prod _ _ ihA ihB => exact ihB (ihA hf ha.1) ha.2

/-- Definability of `dApply`. -/
theorem isT0Def_dApply {Γ A B} {f : T0Env Γ → (dArrow A B).eval} {a : T0Env Γ → A.eval}
    (hf : IsT0Def Γ (dArrow A B) f) (ha : IsT0Def Γ A a) :
    IsT0Def Γ B (fun ρ ↦ dApply A B (f ρ) (a ρ)) := by
  induction B with
  | unit => trivial
  | base _ => exact isT0Def_dApplyBase hf ha
  | prod _ _ ihB ihC => exact ⟨ihB hf.1, ihC hf.2⟩

/-- Definability of `dCurry`. -/
theorem isT0Def_dCurryBase {Γ A τ} {g : T0Env Γ → A.eval → τ.eval}
    (h : IsT0Def (dCtxApp A Γ) (.base τ) (fun ρ ↦ g (dSplitRest A ρ) (dSplitVal A ρ))) :
    IsT0Def Γ (.base (dArrowBase A τ)) (fun ρ ↦ dCurryBase A τ (g ρ)) := by
  induction A generalizing Γ τ with
  | unit => exact h
  | base _ =>
    obtain ⟨t, ht⟩ := h; exact ⟨.lam t, fun ρ ↦ funext fun x ↦ ht (.cons x ρ)⟩
  | prod _ _ ihA ihB => exact ihA (ihB h)

/-- Definability of `dCurry` in System $T_0$. -/
theorem isT0Def_dCurry {Γ A B} {g : T0Env Γ → A.eval → B.eval}
    (h : IsT0Def (dCtxApp A Γ) B (fun ρ ↦ g (dSplitRest A ρ) (dSplitVal A ρ))) :
    IsT0Def Γ (dArrow A B) (fun ρ ↦ dCurry A B (g ρ)) := by
  induction B with
  | unit => trivial
  | base _ => exact isT0Def_dCurryBase h
  | prod _ _ ihB ihC => exact ⟨ihB h.1, ihC h.2⟩

private lemma isT0Def_t0Cond {Γ τ} {n : T0Env Γ → ℕ} {a b : T0Env Γ → τ.eval}
    (hn : IsT0Def Γ (.base .nat) n) (ha : IsT0Def Γ (.base τ) a) (hb : IsT0Def Γ (.base τ) b) :
    IsT0Def Γ (.base τ) (fun ρ ↦ t0Cond τ (n ρ) (a ρ) (b ρ)) := by
  induction τ generalizing Γ with
  | nat =>
    obtain ⟨tn, htn⟩ := hn; obtain ⟨ta, hta⟩ := ha
    obtain ⟨tb2, htb2⟩ := isT0Def_weaken (σ := .nat) (isT0Def_weaken (σ := .nat) hb)
    exact ⟨.rec0 ta (.lam (.lam tb2)) tn, fun ρ ↦ by
      simp only [T0Term.eval_rec0, T0Term.eval_lam, t0Cond, htn, hta]; congr 1; funext k ih
      exact htb2 (.cons ih (.cons k ρ))⟩
  | arrow σ β _ ih =>
    have ha' : IsT0Def (σ :: Γ) (.base β) (fun ρ ↦ a (envTl ρ) (envHd ρ)) :=
      isT0Def_dApplyBase (A := .base σ) (isT0Def_weaken ha) ⟨.var .vz, fun | .cons _ _ => rfl⟩
    have hb' : IsT0Def (σ :: Γ) (.base β) (fun ρ ↦ b (envTl ρ) (envHd ρ)) :=
      isT0Def_dApplyBase (A := .base σ) (isT0Def_weaken hb) ⟨.var .vz, fun | .cons _ _ => rfl⟩
    obtain ⟨t, ht⟩ := ih (isT0Def_weaken hn) ha' hb'
    exact ⟨.lam t, fun ρ ↦ funext fun x ↦ ht (.cons x ρ)⟩

private lemma isT0Def_dCond {Γ A} {n : T0Env Γ → ℕ} {a b : T0Env Γ → A.eval}
    (hn : IsT0Def Γ (.base .nat) n) (ha : IsT0Def Γ A a) (hb : IsT0Def Γ A b) :
    IsT0Def Γ A (fun ρ ↦ dCond A (n ρ) (a ρ) (b ρ)) := by
  induction A with
  | unit => trivial
  | base _ => exact isT0Def_t0Cond hn ha hb
  | prod _ _ ihA ihB => exact ⟨ihA ha.1 hb.1, ihB ha.2 hb.2⟩

/-- Definability of base-type primitive recursion in System $T_0$. -/
theorem isT0Def_rec0Nat {Γ} {z n : T0Env Γ → ℕ} {s : T0Env Γ → ℕ → ℕ → ℕ}
    (hz : IsT0Def Γ (.base .nat) z)
    (hs : IsT0Def (.nat :: .nat :: Γ) (.base .nat)
      (fun ρ ↦ s (envTl (envTl ρ)) (envHd (envTl ρ)) (envHd ρ)))
    (hn : IsT0Def Γ (.base .nat) n) :
    IsT0Def Γ (.base .nat) (fun ρ ↦ Nat.rec (z ρ) (s ρ) (n ρ)) := by
  obtain ⟨tz, htz⟩ := hz; obtain ⟨ts, hts⟩ := hs; obtain ⟨tn, htn⟩ := hn
  exact ⟨.rec0 tz (.lam (.lam ts)) tn, fun ρ ↦ by
    simp only [T0Term.eval_rec0, T0Term.eval_lam, htz, htn]; congr 1; funext k ih
    exact hts (.cons ih (.cons k ρ))⟩

/-- Definability of natural-number successor in System $T_0$. -/
theorem isT0Def_succ {Γ} {f : T0Env Γ → ℕ} (hf : IsT0Def Γ (.base .nat) f) :
    IsT0Def Γ (.base .nat) (fun ρ ↦ f ρ + 1) := by
  obtain ⟨t, ht⟩ := hf; exact ⟨.succ t, fun ρ ↦ by simp only [T0Term.eval_succ, ht]⟩

/-- Transport of System $T_0$-definability along `DType` equality. -/
theorem isT0Def_cast {Γ} {A B : DType} (h : A = B) {f : T0Env Γ → A.eval}
    (hf : IsT0Def Γ A f) : IsT0Def Γ B (fun ρ ↦ cast (congrArg DType.eval h) (f ρ)) := by
  subst h; exact hf

/-- System $T_0$ context of `k` natural-number variables. -/
@[expose] def dFinCtx : ℕ → List T0Type
  | 0 => []
  | k + 1 => .nat :: dFinCtx k

private def dFinEnv : ∀ {k : ℕ}, (Fin k → ℕ) → T0Env (dFinCtx k)
  | 0, _ => .nil
  | _ + 1, xs => .cons (xs (Fin.last _)) (dFinEnv (Fin.init xs))

/-- Convert a `dFinCtx k` environment into a `Fin k → ℕ` tuple. -/
@[expose] def dEnvToFin : ∀ {k : ℕ}, T0Env (dFinCtx k) → (Fin k → ℕ)
  | 0, _ => Fin.elim0
  | _ + 1, .cons x ρ => Fin.snoc (dEnvToFin ρ) x

private lemma dEnvToFin_dFinEnv : ∀ {k : ℕ} (xs : Fin k → ℕ), dEnvToFin (dFinEnv xs) = xs
  | 0, _ => Subsingleton.elim _ _
  | _ + 1, xs => by simp [dEnvToFin, dFinEnv, dEnvToFin_dFinEnv]

/-- Definability of pairing in System $T_0$. -/
theorem isT0Def_pair {Γ A B} {f : T0Env Γ → A.eval} {g : T0Env Γ → B.eval}
    (hf : IsT0Def Γ A f) (hg : IsT0Def Γ B g) :
    IsT0Def Γ (.prod A B) (fun ρ ↦ (f ρ, g ρ)) := ⟨hf, hg⟩

/-- Definability of first projection in System $T_0$. -/
theorem isT0Def_fst {Γ A B} {f : T0Env Γ → (DType.prod A B).eval}
    (hf : IsT0Def Γ (.prod A B) f) : IsT0Def Γ A (fun ρ ↦ (f ρ).1) := hf.1

/-- Definability of second projection in System $T_0$. -/
theorem isT0Def_snd {Γ A B} {f : T0Env Γ → (DType.prod A B).eval}
    (hf : IsT0Def Γ (.prod A B) f) : IsT0Def Γ B (fun ρ ↦ (f ρ).2) := hf.2

private lemma dFinEnv_dEnvToFin : ∀ {k : ℕ} (ρ : T0Env (dFinCtx k)), dFinEnv (dEnvToFin ρ) = ρ
  | 0, .nil => rfl
  | _ + 1, .cons x ρ => by
    change T0Env.cons (Fin.snoc (α := fun _ ↦ ℕ) (dEnvToFin ρ) x (Fin.last _))
      (dFinEnv (Fin.init (Fin.snoc (α := fun _ ↦ ℕ) (dEnvToFin ρ) x))) = .cons x ρ
    rw [Fin.snoc_last (α := fun _ ↦ ℕ), Fin.init_snoc (α := fun _ ↦ ℕ), dFinEnv_dEnvToFin ρ]

private def dFinVar : ∀ {k : ℕ}, Fin k → T0Var (dFinCtx k) .nat
  | k + 1, i => match Nat.decEq i.1 k with
    | isTrue _ => .vz
    | isFalse h => .vs (dFinVar ⟨i.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) h⟩)

private lemma dFinVar_eval : ∀ {k : ℕ} (i : Fin k) (ρ : T0Env (dFinCtx k)),
    (dFinVar i).eval ρ = dEnvToFin ρ i
  | k + 1, i, .cons x ρ => by
    unfold dFinVar
    cases h : Nat.decEq i.1 k with
    | isTrue heq =>
      dsimp only
      have hi : i = Fin.last k := Fin.ext heq
      subst hi
      exact (Fin.snoc_last (α := fun _ ↦ ℕ) x (dEnvToFin ρ)).symm
    | isFalse hne =>
      dsimp only
      have hlt : i.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hne
      have hi : (⟨i.1, hlt⟩ : Fin k).castSucc = i := Fin.ext rfl
      exact (dFinVar_eval ⟨i.1, hlt⟩ ρ).trans
        ((Fin.snoc_castSucc (α := fun _ ↦ ℕ) x (dEnvToFin ρ) ⟨i.1, hlt⟩).symm.trans
          (congrArg (Fin.snoc (α := fun _ ↦ ℕ) (dEnvToFin ρ) x) hi))

/-- Definability of coordinate lookup in `dFinCtx`. -/
theorem isT0Def_finVar {k : ℕ} (i : Fin k) :
    IsT0Def (dFinCtx k) (.base .nat) (fun ρ ↦ dEnvToFin ρ i) :=
  ⟨.var (dFinVar i), fun ρ ↦ dFinVar_eval i ρ⟩

/-- Definability of natural-number constants in System $T_0$. -/
theorem isT0Def_const {Γ} (n : ℕ) : IsT0Def Γ (.base .nat) (fun _ ↦ n) := by
  induction n with
  | zero => exact ⟨.zero, fun _ ↦ rfl⟩
  | succ n ih => exact isT0Def_succ ih

private lemma isT0Def_add {Γ} {a b : T0Env Γ → ℕ}
    (ha : IsT0Def Γ (.base .nat) a) (hb : IsT0Def Γ (.base .nat) b) :
    IsT0Def Γ (.base .nat) (fun ρ ↦ a ρ + b ρ) := by
  refine isT0Def_of_eq (isT0Def_rec0Nat (s := fun _ _ ih ↦ ih + 1) ha
    (isT0Def_succ ⟨.var .vz, fun | .cons _ _ => rfl⟩) hb) fun ρ ↦ ?_
  generalize b ρ = m; induction m with
  | zero => rfl
  | succ m ih => exact congrArg (· + 1) ih

private lemma isT0Def_sub {Γ} {a b : T0Env Γ → ℕ}
    (ha : IsT0Def Γ (.base .nat) a) (hb : IsT0Def Γ (.base .nat) b) :
    IsT0Def Γ (.base .nat) (fun ρ ↦ a ρ - b ρ) := by
  have hp : ∀ x : ℕ, Nat.rec 0 (fun k _ ↦ k) x = x - 1 := fun | 0 => rfl | _ + 1 => rfl
  have hpred : IsT0Def (.nat :: .nat :: Γ) (.base .nat) (fun ρ ↦ envHd ρ - 1) :=
    isT0Def_of_eq (isT0Def_rec0Nat (s := fun _ k _ ↦ k) (isT0Def_const 0)
      ⟨.var (.vs .vz), fun | .cons _ (.cons _ _) => rfl⟩
      ⟨.var .vz, fun | .cons _ _ => rfl⟩)
      fun | .cons x _ => by simp only [T0Term.eval_var, T0Var.eval_vz, envHd]; exact hp x
  refine isT0Def_of_eq (isT0Def_rec0Nat (s := fun _ _ ih ↦ ih - 1) ha hpred hb) fun ρ ↦ ?_
  generalize b ρ = m; induction m with
  | zero => rfl
  | succ m ih => simp only [Nat.sub_succ]; exact congrArg (· - 1) ih

private lemma isT0Def_mul {Γ} {a b : T0Env Γ → ℕ}
    (ha : IsT0Def Γ (.base .nat) a) (hb : IsT0Def Γ (.base .nat) b) :
    IsT0Def Γ (.base .nat) (fun ρ ↦ a ρ * b ρ) := by
  refine isT0Def_of_eq (isT0Def_rec0Nat (s := fun ρ _ ih ↦ ih + a ρ) (isT0Def_const 0)
    (isT0Def_add ⟨.var .vz, fun | .cons _ _ => rfl⟩
      (isT0Def_weaken (isT0Def_weaken ha))) hb) fun ρ ↦ ?_
  generalize b ρ = m; induction m with
  | zero => rfl
  | succ m ih => exact (congrArg (· + a ρ) ih).trans (Nat.mul_succ (a ρ) m).symm

/-- Canonical embedding of `Bool` into `ℕ` (`true ↦ 1`, `false ↦ 0`). -/
@[expose] def b2n (b : Bool) : ℕ := if b then 1 else 0

/-- Definability of Boolean negation under `b2n`. -/
theorem isT0Def_bNot {Γ} {p : T0Env Γ → Bool}
    (hp : IsT0Def Γ (.base .nat) (fun ρ ↦ b2n (p ρ))) :
    IsT0Def Γ (.base .nat) (fun ρ ↦ b2n (!(p ρ))) :=
  isT0Def_of_eq (isT0Def_sub (isT0Def_const 1) hp) fun ρ ↦ by cases p ρ <;> rfl

/-- Definability of Boolean disjunction under `b2n`. -/
theorem isT0Def_bOr {Γ} {p q : T0Env Γ → Bool}
    (hp : IsT0Def Γ (.base .nat) (fun ρ ↦ b2n (p ρ)))
    (hq : IsT0Def Γ (.base .nat) (fun ρ ↦ b2n (q ρ))) :
    IsT0Def Γ (.base .nat) (fun ρ ↦ b2n (p ρ || q ρ)) :=
  isT0Def_of_eq (isT0Def_dCond (A := .base .nat) hp hq (isT0Def_const 1)) fun ρ ↦ by
    cases p ρ <;> cases q ρ <;> rfl

/-- Definability of natural-number `≤` under `b2n`. -/
theorem isT0Def_le {Γ} {a b : T0Env Γ → ℕ}
    (ha : IsT0Def Γ (.base .nat) a) (hb : IsT0Def Γ (.base .nat) b) :
    IsT0Def Γ (.base .nat) (fun ρ ↦ b2n (decide (a ρ ≤ b ρ))) :=
  isT0Def_of_eq (isT0Def_dCond (A := .base .nat) (isT0Def_sub ha hb)
    (isT0Def_const 1) (isT0Def_const 0)) fun ρ ↦ by
    by_cases h : a ρ ≤ b ρ
    · simp [Nat.sub_eq_zero_of_le h, dCond_zero, b2n, h]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt (lt_of_not_ge h)).ne'
      simp [hk, dCond_succ, b2n, h]

/-- Definability of natural-number `=` under `b2n`. -/
theorem isT0Def_eq {Γ} {a b : T0Env Γ → ℕ}
    (ha : IsT0Def Γ (.base .nat) a) (hb : IsT0Def Γ (.base .nat) b) :
    IsT0Def Γ (.base .nat) (fun ρ ↦ b2n (decide (a ρ = b ρ))) :=
  isT0Def_of_eq (isT0Def_mul (isT0Def_le ha hb) (isT0Def_le hb ha)) fun ρ ↦ by
    by_cases h : a ρ = b ρ
    · simp [h, b2n]
    · rcases lt_or_gt_of_ne h with h1 | h2
      · simp [h, b2n, Nat.le_of_lt h1, Nat.not_le_of_gt h1]
      · simp [h, b2n, Nat.le_of_lt h2, Nat.not_le_of_gt h2]

/-- Bounded minimization returning the least `m ≤ b` satisfying `p m = true` (or `b`). -/
@[expose] def boundedMin (p : ℕ → Bool) : ℕ → ℕ :=
  Nat.rec 0 fun m ih ↦ if p ih then ih else m + 1

/-- `boundedMin p b` is always at most `b`. -/
theorem boundedMin_le (p : ℕ → Bool) (b : ℕ) : boundedMin p b ≤ b := by
  induction b with
  | zero => exact le_rfl
  | succ m ih =>
    change (if p (boundedMin p m) then boundedMin p m else m + 1) ≤ m + 1; split_ifs <;> omega

/-- Leastness and satisfaction specification for `boundedMin`. -/
theorem boundedMin_spec (p : ℕ → Bool) (b : ℕ) (h : ∃ m ≤ b, p m = true) :
    p (boundedMin p b) = true ∧ ∀ k < boundedMin p b, p k = false := by
  induction b with
  | zero =>
    obtain ⟨m, hm, hp⟩ := h; obtain rfl : m = 0 := Nat.le_zero.mp hm
    exact ⟨hp, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | succ m ih =>
    change p (if p (boundedMin p m) then boundedMin p m else m + 1) = true ∧
      ∀ k < (if p (boundedMin p m) then boundedMin p m else m + 1), p k = false
    by_cases hp : p (boundedMin p m) = true
    · simp only [hp, ↓reduceIte]; exact ⟨trivial, (ih ⟨boundedMin p m, boundedMin_le p m, hp⟩).2⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have hall : ∀ k ≤ m, p k = false := fun k hk ↦ by
        by_contra hne; exact hp (ih ⟨k, hk, Bool.eq_true_of_not_eq_false hne⟩).1
      obtain ⟨j, hj, hpj⟩ := h
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact absurd (hall j (Nat.lt_succ_iff.mp hlt)) (by simp [hpj])
      · exact ⟨hpj, fun k hk ↦ hall k (Nat.lt_succ_iff.mp hk)⟩

private def skip1Ren {Γ} {α β : T0Type} : T0Ren (α :: Γ) (α :: β :: Γ)
  | _, .vz => .vz
  | _, .vs v => .vs (.vs v)

private lemma renEnv_skip1 {Γ} {α β : T0Type} (x : α.eval) (y : β.eval) (ρ : T0Env Γ) :
    t0RenEnv (skip1Ren (Γ := Γ) (α := α) (β := β)) (.cons x (.cons y ρ)) = .cons x ρ := by
  change T0Env.cons x (t0RenEnv (fun v ↦ T0Var.vs (T0Var.vs v)) (.cons x (.cons y ρ))) = .cons x ρ
  rw [t0RenEnv_cons_vs (fun v ↦ T0Var.vs v) x (.cons y ρ)]
  exact congrArg (T0Env.cons x) (t0RenEnv_wk y ρ)

/-- Definability of `boundedMin` in System $T_0$. -/
theorem isT0Def_boundedMin {Γ} {p : T0Env Γ → ℕ → Bool} {b : T0Env Γ → ℕ}
    (hp : IsT0Def (.nat :: Γ) (.base .nat) (fun ρ ↦ b2n (p (envTl ρ) (envHd ρ))))
    (hb : IsT0Def Γ (.base .nat) b) :
    IsT0Def Γ (.base .nat) (fun ρ ↦ boundedMin (p ρ) (b ρ)) := by
  have hp' : IsT0Def (.nat :: .nat :: Γ) (.base .nat)
      (fun ρ ↦ b2n (p (envTl (envTl ρ)) (envHd ρ))) :=
    isT0Def_of_eq (isT0Def_ren (skip1Ren (Γ := Γ) (α := .nat) (β := .nat)) hp)
      fun | .cons x (.cons y ρ) => by rw [renEnv_skip1]; rfl
  have hstep : IsT0Def (.nat :: .nat :: Γ) (.base .nat) (fun ρ ↦
      dCond (.base .nat) (b2n (p (envTl (envTl ρ)) (envHd ρ)))
        (envHd (envTl ρ) + 1) (envHd ρ)) :=
    isT0Def_dCond (A := .base .nat) hp'
      (isT0Def_succ ⟨.var (.vs .vz), fun | .cons _ (.cons _ _) => rfl⟩)
      ⟨.var .vz, fun | .cons _ (.cons _ _) => rfl⟩
  refine isT0Def_of_eq (isT0Def_rec0Nat (s := fun ρ k ih ↦
      dCond (.base .nat) (b2n (p ρ ih)) (k + 1) ih) (isT0Def_const 0) hstep hb) fun ρ ↦ ?_
  generalize b ρ = n; induction n with
  | zero => rfl
  | succ m ih =>
    change dCond (.base .nat) (b2n (p ρ _)) (m + 1) _ =
      if p ρ (boundedMin (p ρ) m) then boundedMin (p ρ) m else m + 1
    rw [ih]; cases p ρ (boundedMin (p ρ) m) <;> simp [b2n, dCond_zero, dCond_succ]

/-- Definability of arithmetic term evaluation in System $T_0$. -/
theorem isT0Def_term {Γ} {k : ℕ} {xs : Fin k → T0Env Γ → ℕ}
    (hxs : ∀ i, IsT0Def Γ (.base .nat) (xs i)) (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    IsT0Def Γ (.base .nat) (fun ρ ↦ t.realize (Sum.elim Empty.elim fun i ↦ xs i ρ)) := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact Empty.elim e
    · exact hxs i
  | func f ts ih =>
    rcases f with f | f
    · cases f with
      | zero =>
        exact isT0Def_of_eq (isT0Def_const 0) fun ρ ↦
          (realize_zero (Sum.elim Empty.elim fun i ↦ xs i ρ)).symm
      | one =>
        exact isT0Def_of_eq (isT0Def_const 1) fun ρ ↦
          (realize_one (Sum.elim Empty.elim fun i ↦ xs i ρ)).symm
      | add =>
        exact isT0Def_of_eq (isT0Def_add (ih 0) (ih 1)) fun ρ ↦ by
          have h : ts = ![ts 0, ts 1] := by ext i; fin_cases i <;> rfl
          conv_rhs => rw [h]
          exact (realize_add (ts 0) (ts 1) (Sum.elim Empty.elim fun i ↦ xs i ρ)).symm
      | mul =>
        exact isT0Def_of_eq (isT0Def_mul (ih 0) (ih 1)) fun ρ ↦ by
          have h : ts = ![ts 0, ts 1] := by ext i; fin_cases i <;> rfl
          conv_rhs => rw [h]
          exact (realize_mul (ts 0) (ts 1) (Sum.elim Empty.elim fun i ↦ xs i ρ)).symm
    · nomatch f

/-- Definability of `Fin.snoc` on tuples of natural numbers. -/
theorem isT0Def_snoc {k : ℕ} {Γ : List T0Type} {xs : Fin k → T0Env Γ → ℕ}
    {x : T0Env Γ → ℕ} (hxs : ∀ i, IsT0Def Γ (.base .nat) (xs i))
    (hx : IsT0Def Γ (.base .nat) x) :
    ∀ i : Fin (k + 1), IsT0Def Γ (.base .nat) (fun ρ ↦ Fin.snoc (α := fun _ ↦ ℕ)
      (fun j ↦ xs j ρ) (x ρ) i) :=
  Fin.lastCases (isT0Def_of_eq hx fun _ ↦ by simp)
    fun j ↦ isT0Def_of_eq (hxs j) fun _ ↦ by simp

/-- Positive and negative Dialectica `DType` pair assigned to an arithmetic formula. -/
@[reducible, expose] def arithDialPN : ∀ {k : ℕ}, Language.arithmetic.BoundedFormula Empty k →
  DType × DType
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => (.unit, .unit)
  | _, .imp φ ψ =>
      (.prod (dArrow (arithDialPN φ).1 (arithDialPN ψ).1)
        (dArrow (.prod (arithDialPN φ).1 (arithDialPN ψ).2) (arithDialPN φ).2),
       .prod (arithDialPN φ).1 (arithDialPN ψ).2)
  | _, .all φ => (dArrow (.base .nat) (arithDialPN φ).1, .prod (.base .nat) (arithDialPN φ).2)

/-- Positive Dialectica type of an arithmetic formula. -/
abbrev arithDialPos {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k) : DType :=
    (arithDialPN φ).1

/-- Negative Dialectica type of an arithmetic formula. -/
abbrev arithDialNeg {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k) : DType :=
    (arithDialPN φ).2

/-- Boolean Dialectica matrix `arithDialMat φ xs x y` for an arithmetic formula `φ`. -/
@[expose] def arithDialMat : ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k),
    (Fin k → ℕ) → (arithDialPos φ).eval → (arithDialNeg φ).eval → Bool
  | _, .falsum, _, _, _ => false
  | _, .equal t₁ t₂, xs, _, _ =>
      decide (t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs))
  | _, .rel r ts, xs, _, _ =>
      match r with
      | .inl r => nomatch r
      | .inr r => by cases r; exact decide ((ts 0).realize (Sum.elim Empty.elim xs) ≤
          (ts 1).realize (Sum.elim Empty.elim xs))
  | _, .imp φ ψ, xs, p, n =>
      !(arithDialMat φ xs n.1 (dApply _ _ p.2 n)) || arithDialMat ψ xs (dApply _ _ p.1 n.1) n.2
  | _, .all φ, xs, p, n => arithDialMat φ (Fin.snoc xs n.1) (dApply _ _ p n.1) n.2

@[simp, grind =] theorem arithDialMat_falsum {k : ℕ} (xs : Fin k → ℕ) (p : PUnit) (n : PUnit) :
    arithDialMat (⊥ : Language.arithmetic.BoundedFormula Empty k) xs p n = false := rfl

@[simp, grind =] theorem arithDialMat_imp {k : ℕ} (φ ψ : Language.arithmetic.BoundedFormula Empty k)
    (xs : Fin k → ℕ) (p : (arithDialPos (φ ⟹ ψ)).eval) (n : (arithDialNeg (φ ⟹ ψ)).eval) :
    arithDialMat (φ ⟹ ψ) xs p n =
      (!(arithDialMat φ xs n.1 (dApply _ _ p.2 n)) ||
        arithDialMat ψ xs (dApply _ _ p.1 n.1) n.2) := rfl

@[simp, grind =] theorem arithDialMat_all {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) (xs : Fin k → ℕ)
    (p : (arithDialPos (∀' φ)).eval) (n : (arithDialNeg (∀' φ)).eval) :
    arithDialMat (∀' φ) xs p n = arithDialMat φ (Fin.snoc xs n.1) (dApply _ _ p n.1) n.2 := rfl

@[simp, grind =] theorem arithDialMat_not {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty k) (xs : Fin k → ℕ)
    (p : (arithDialPos (∼φ)).eval) (n : (arithDialNeg (∼φ)).eval) :
    arithDialMat (∼φ) xs p n = !(arithDialMat φ xs n.1 (dApply _ _ p.2 n)) := by
  simp only [BoundedFormula.not, arithDialMat_imp, arithDialMat_falsum, Bool.or_false]

@[simp, grind =] theorem arithDialMat_ex {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) (xs : Fin k → ℕ)
    (p : (arithDialPos (∃' φ)).eval) (n : (arithDialNeg (∃' φ)).eval) :
    arithDialMat (∃' φ) xs p n =
      arithDialMat φ (Fin.snoc xs (dApply _ _ p.2 n).1) (dApply _ _ p.2 n).2.1
        (dApply _ _ (dApply _ _ n.1 (dApply _ _ p.2 n).1).2 (dApply _ _ p.2 n).2) := by
  simp only [BoundedFormula.ex, arithDialMat_not, arithDialMat_all, Bool.not_not]

private lemma isT0Def_mat : ∀ {k : ℕ} {Γ} (φ : Language.arithmetic.BoundedFormula Empty k)
    {xs : Fin k → T0Env Γ → ℕ} {p : T0Env Γ → (arithDialPos φ).eval} {n : T0Env Γ →
      (arithDialNeg φ).eval},
    (∀ i, IsT0Def Γ (.base .nat) (xs i)) → IsT0Def Γ (arithDialPos φ) p →
      IsT0Def Γ (arithDialNeg φ) n →
    IsT0Def Γ (.base .nat) (fun ρ ↦ b2n (arithDialMat φ (fun i ↦ xs i ρ) (p ρ) (n ρ)))
  | _, _, .falsum, _, _, _, _, _, _ => isT0Def_const 0
  | _, _, .equal t₁ t₂, _, _, _, hxs, _, _ => isT0Def_eq (isT0Def_term hxs t₁) (isT0Def_term hxs t₂)
  | _, _, .rel (.inr .le) ts, _, _, _, hxs, _, _ =>
      isT0Def_le (isT0Def_term hxs (ts 0)) (isT0Def_term hxs (ts 1))
  | _, _, .imp φ ψ, _, _, _, hxs, hp, hn =>
      isT0Def_bOr (isT0Def_bNot (isT0Def_mat φ hxs hn.1 (isT0Def_dApply hp.2 hn)))
        (isT0Def_mat ψ hxs (isT0Def_dApply hp.1 hn.1) hn.2)
  | _, _, .all φ, _, _, _, hxs, hp, hn =>
      isT0Def_mat φ (isT0Def_snoc hxs hn.1) (isT0Def_dApply hp hn.1) hn.2

private lemma pn_substBound {k m : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k) (σ : Fin k →
    Language.arithmetic.Term (Empty ⊕ Fin m)) :
    arithDialPN (φ.substBound σ) = arithDialPN φ := by
  induction φ generalizing m with
  | falsum | equal _ _ | rel _ _ => rfl
  | imp φ ψ ih1 ih2 => simp [BoundedFormula.substBound, arithDialPN, ih1 σ, ih2 σ]
  | all φ ih => simp [BoundedFormula.substBound, arithDialPN, ih]

/-- Term substitution preserves positive and negative Dialectica types. -/
theorem arithDialPos_substBound {k m : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k)
    (σ : Fin k → Language.arithmetic.Term (Empty ⊕ Fin m)) :
    arithDialPos (φ.substBound σ) = arithDialPos φ ∧
      arithDialNeg (φ.substBound σ) = arithDialNeg φ := by
  have h := pn_substBound φ σ; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

private lemma cast_prod_eq {α α' β β' : Type} (hα : α = α') (hβ : β = β')
    (h : (α × β) = (α' × β')) (a : α) (b : β) :
    cast h (a, b) = (cast hα a, cast hβ b) := by subst hα hβ; rfl

private lemma dApply_cast_eq {A A' B B' : DType} (hA : A' = A) (hB : B' = B)
    (hf : (dArrow A B).eval = (dArrow A' B').eval) (ha : A.eval = A'.eval)
    (hb : B.eval = B'.eval) (f : (dArrow A B).eval) (a : A.eval) :
    dApply A' B' (cast hf f) (cast ha a) = cast hb (dApply A B f a) := by subst hA hB; rfl

/-- Compatibility of `arithDialMat` with bound-variable term substitution. -/
theorem arithDialMat_substBound {k m : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k)
    (σ : Fin k → Language.arithmetic.Term (Empty ⊕ Fin m)) (xs : Fin m → ℕ)
    (p : (arithDialPos φ).eval) (n : (arithDialNeg φ).eval) :
    arithDialMat (φ.substBound σ) xs
      (cast (congrArg DType.eval (arithDialPos_substBound φ σ).1.symm) p)
      (cast (congrArg DType.eval (arithDialPos_substBound φ σ).2.symm) n) =
      arithDialMat φ (fun i ↦ (σ i).realize (Sum.elim Empty.elim xs)) p n := by
  induction φ generalizing m with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.substBound, arithDialMat, Term.realize_subst]
    have hfun : (fun a ↦ Term.realize (Sum.elim Empty.elim xs)
        (Sum.elim (Term.var ∘ Sum.inl) σ a)) =
        Sum.elim Empty.elim (fun i ↦ (σ i).realize (Sum.elim Empty.elim xs)) := by
      funext v; cases v with | inl e => exact Empty.elim e | inr i => rfl
    rw [hfun]
  | rel r ts =>
    rcases r with r | r
    · nomatch r
    · cases r; simp only [BoundedFormula.substBound, arithDialMat, Term.realize_subst]
      have hfun : (fun a ↦ Term.realize (Sum.elim Empty.elim xs)
          (Sum.elim (Term.var ∘ Sum.inl) σ a)) =
          Sum.elim Empty.elim (fun i ↦ (σ i).realize (Sum.elim Empty.elim xs)) := by
        funext v; cases v with | inl e => exact Empty.elim e | inr i => rfl
      rw [hfun]
  | imp φ ψ ih1 ih2 =>
    obtain ⟨h1p, h1n⟩ := arithDialPos_substBound φ σ; obtain ⟨h2p, h2n⟩ :=
      arithDialPos_substBound ψ σ
    rcases p with ⟨f, g⟩; rcases n with ⟨x, w⟩
    have h1 := ih1 σ xs x (dApply _ _ g (x, w))
    have h2 := ih2 σ xs (dApply _ _ f x) w
    have h12 : DType.prod (arithDialPos (φ.substBound σ)) (arithDialNeg (ψ.substBound σ)) =
        DType.prod (arithDialPos φ) (arithDialNeg ψ) := by
          dsimp only [arithDialPos, arithDialNeg] at h1p h2n ⊢; rw [h1p, h2n]
    have hp_eq : dArrow (arithDialPos φ) (arithDialPos ψ) =
      dArrow (arithDialPos (φ.substBound σ)) (arithDialPos (ψ.substBound σ)) := by
      dsimp only [arithDialPos] at h1p h2p ⊢; rw [h1p, h2p]
    have hq_eq : dArrow (.prod (arithDialPos φ) (arithDialNeg ψ)) (arithDialNeg φ) =
        dArrow (.prod (arithDialPos (φ.substBound σ)) (arithDialNeg (ψ.substBound σ)))
          (arithDialNeg (φ.substBound σ)) := by
      dsimp only [arithDialPos, arithDialNeg] at h1p h2n h1n ⊢; rw [h1p, h2n, h1n]
    have hfa := dApply_cast_eq h1p h2p (congrArg DType.eval hp_eq)
      (congrArg DType.eval h1p.symm) (congrArg DType.eval h2p.symm) f x
    have hga := dApply_cast_eq h12 h1n (congrArg DType.eval hq_eq)
      (congrArg DType.eval h12.symm) (congrArg DType.eval h1n.symm) g (x, w)
    have hcp := cast_prod_eq (congrArg DType.eval hp_eq) (congrArg DType.eval hq_eq)
      (congrArg DType.eval (arithDialPos_substBound (φ ⟹ ψ) σ).1.symm) f g
    have hcn := cast_prod_eq (congrArg DType.eval h1p.symm) (congrArg DType.eval h2n.symm)
      (congrArg DType.eval (arithDialPos_substBound (φ ⟹ ψ) σ).2.symm) x w
    have hcn12 := cast_prod_eq (congrArg DType.eval h1p.symm) (congrArg DType.eval h2n.symm)
      (congrArg DType.eval h12.symm) x w
    dsimp only [BoundedFormula.substBound, arithDialMat, arithDialPos, arithDialNeg] at hfa hga ⊢
    rw [hcp, hcn]; dsimp only
    rw [← hcn12, hga, hfa, h1, h2]
  | all φ ih =>
    let σ' : Fin (_ + 1) → ATerm (m + 1) :=
      Fin.snoc (fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc)) (&(Fin.last m))
    obtain ⟨h1p, h1n⟩ := arithDialPos_substBound φ σ'
    rcases n with ⟨a, y⟩
    have h1 := ih σ' (Fin.snoc xs a) (dApply _ _ p a) y
    have hfn : (fun i ↦ (σ' i).realize (Sum.elim Empty.elim (Fin.snoc xs a))) =
        Fin.snoc (fun i ↦ (σ i).realize (Sum.elim Empty.elim xs)) a := by
      ext i; refine Fin.lastCases (by simp [σ']) (fun j ↦ ?_) i
      simp only [σ', Fin.snoc_castSucc, Term.realize_relabel]
      exact congrArg (fun f ↦ Term.realize f (σ j)) (funext fun v ↦ by
        cases v with | inl e => exact Empty.elim e | inr l => simp)
    have hpa := dApply_cast_eq (rfl : .base .nat = .base .nat) h1p
      (congrArg DType.eval (arithDialPos_substBound (∀' φ) σ).1.symm) rfl
      (congrArg DType.eval h1p.symm) p a
    have hcn := cast_prod_eq (rfl : ℕ = ℕ) (congrArg DType.eval h1n.symm)
      (congrArg DType.eval (arithDialPos_substBound (∀' φ) σ).2.symm) a y
    dsimp only [BoundedFormula.substBound, arithDialMat]
    erw [hcn, hpa, h1, hfn]

/-- System $T_0$-realized Dialectica validity for a formula of first-order arithmetic. -/
@[expose] def ArithDValid {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k) : Prop :=
  ∃ w : (Fin k → ℕ) → (arithDialPos φ).eval,
    IsT0Def (dFinCtx k) (arithDialPos φ) (fun ρ ↦ w (dEnvToFin ρ)) ∧
    ∀ xs : Fin k → ℕ, ∀ y : (arithDialNeg φ).eval, arithDialMat φ xs (w xs) y = true

/-- Modus ponens preserves `ArithDValid`. -/
theorem arithDValid_mp {k : ℕ} {φ ψ : Language.arithmetic.BoundedFormula Empty k}
    (h1 : ArithDValid (φ ⟹ ψ)) (h2 : ArithDValid φ) :
    ArithDValid ψ := by
  obtain ⟨w1, hw1, hm1⟩ := h1; obtain ⟨w2, hw2, hm2⟩ := h2
  refine ⟨fun xs ↦ dApply _ _ (w1 xs).1 (w2 xs), isT0Def_dApply hw1.1 hw2, fun xs y ↦ ?_⟩
  have h := hm1 xs (w2 xs, y)
  simp only [arithDialMat, hm2 xs _, Bool.not_true, Bool.false_or] at h; exact h

/-- Universal generalization preserves `ArithDValid`. -/
theorem arithDValid_gen {k : ℕ} {φ : Language.arithmetic.BoundedFormula Empty (k +
    1)} (h : ArithDValid φ) : ArithDValid (∀' φ) :=
  let ⟨w, hw, hm⟩ := h
  ⟨fun xs ↦ dCurry (.base .nat) (arithDialPos φ) fun n ↦ w (Fin.snoc xs n),
    isT0Def_dCurry (isT0Def_of_eq hw fun | .cons _ _ => rfl),
    fun xs ⟨n, y⟩ ↦ by simpa [arithDialMat, dApply_dCurry] using hm (Fin.snoc xs n) y⟩

private lemma term_subst_id_aux {α : Type*} (t : Language.arithmetic.Term α) :
    t.subst Term.var = t := by
  induction t with
  | var _ => rfl
  | func f ts ih => simp only [Term.subst]; congr 1; funext i; exact ih i

private lemma term_subst_comp_aux {α β γ : Type*} (t : Language.arithmetic.Term α)
    (f : α → Language.arithmetic.Term β) (g : β → Language.arithmetic.Term γ) :
    (t.subst f).subst g = t.subst (fun a ↦ (f a).subst g) := by
  induction t with
  | var _ => rfl
  | func fn ts ih => simp only [Term.subst]; congr 1; funext i; exact ih i

private lemma term_relabel_eq_subst_aux {α β : Type*} (g : α → β)
    (t : Language.arithmetic.Term α) : t.relabel g = t.subst (Term.var ∘ g) := by
  induction t with
  | var _ => rfl
  | func fn ts ih => simp only [Term.relabel, Term.subst]; congr 1; funext i; exact ih i

private lemma substBound_id_aux {n : ℕ} (φ : AForm n) :
    φ.substBound (fun i : Fin n ↦ Term.var (Sum.inr i)) = φ := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    rename_i n'
    have hf : Sum.elim (Term.var ∘ Sum.inl) (fun i : Fin n' ↦ Term.var (Sum.inr i)) =
        (Term.var : Empty ⊕ Fin n' → ATerm n') := funext fun | .inl e => e.elim | .inr _ => rfl
    simp only [BoundedFormula.substBound, hf, term_subst_id_aux]
  | rel R ts =>
    rename_i n' _
    have hf : Sum.elim (Term.var ∘ Sum.inl) (fun i : Fin n' ↦ Term.var (Sum.inr i)) =
        (Term.var : Empty ⊕ Fin n' → ATerm n') := funext fun | .inl e => e.elim | .inr _ => rfl
    simp only [BoundedFormula.substBound, hf, term_subst_id_aux]
  | imp φ₁ φ₂ ih₁ ih₂ => simp only [BoundedFormula.substBound, ih₁, ih₂]
  | all φ ih =>
    rename_i n'
    simp only [BoundedFormula.substBound]
    congr 1
    have hfn : Fin.snoc (fun i : Fin n' ↦
        (Term.var (Sum.inr i) : ATerm n').relabel (Sum.map id Fin.castSucc))
        (Term.var (Sum.inr (Fin.last n'))) = fun i ↦ Term.var (Sum.inr i) := by
      ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
    rw [hfn, ih]

private lemma substBound_comp_aux {n m l : ℕ} (φ : AForm n)
    (σ : Fin n → ATerm m) (τ : Fin m → ATerm l) :
    (φ.substBound σ).substBound τ =
      φ.substBound (fun i ↦ (σ i).subst (Sum.elim (Term.var ∘ Sum.inl) τ)) := by
  induction φ generalizing m l with
  | falsum => rfl
  | equal t₁ t₂ =>
    rename_i n'
    have hf : (fun a : Empty ⊕ Fin n' ↦
        (Sum.elim (Term.var ∘ Sum.inl) σ a).subst (Sum.elim (Term.var ∘ Sum.inl) τ)) =
        Sum.elim (Term.var ∘ Sum.inl) (fun i ↦ (σ i).subst (Sum.elim (Term.var ∘ Sum.inl) τ)) :=
      funext fun | .inl e => e.elim | .inr _ => rfl
    simp only [BoundedFormula.substBound, term_subst_comp_aux, hf]
  | rel R ts =>
    rename_i n' _
    have hf : (fun a : Empty ⊕ Fin n' ↦
        (Sum.elim (Term.var ∘ Sum.inl) σ a).subst (Sum.elim (Term.var ∘ Sum.inl) τ)) =
        Sum.elim (Term.var ∘ Sum.inl) (fun i ↦ (σ i).subst (Sum.elim (Term.var ∘ Sum.inl) τ)) :=
      funext fun | .inl e => e.elim | .inr _ => rfl
    simp only [BoundedFormula.substBound, term_subst_comp_aux, hf]
  | imp φ₁ φ₂ ih₁ ih₂ => simp only [BoundedFormula.substBound, ih₁, ih₂]
  | all φ ih =>
    simp only [BoundedFormula.substBound, ih]
    congr 2; funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp only [Fin.snoc_castSucc, term_relabel_eq_subst_aux, term_subst_comp_aux]
      refine congrArg (fun f ↦ Term.subst (σ j) f) (funext ?_)
      rintro (e | j')
      · exact Empty.elim e
      · simp

private lemma liftAt_one_eq_substBound {k : ℕ} :
    ∀ {m : ℕ} (_ : m ≤ k) (φ : AForm k),
      φ.liftAt 1 m = φ.substBound (fun i : Fin k ↦
        if _ : i.1 < m then &(Fin.castSucc i) else &(Fin.succ i)) := by
  intro m hm φ; induction φ generalizing m with
  | falsum => rfl
  | equal t₁ t₂ =>
    rename_i n'
    have heq : ∀ (t : ATerm n'), t.liftAt 1 m =
        t.subst (Sum.elim (Term.var ∘ Sum.inl) fun i : Fin n' ↦
          if _ : i.1 < m then &(Fin.castSucc i) else &(Fin.succ i)) := fun t ↦ by
      simp only [Term.liftAt, term_relabel_eq_subst_aux]
      refine congrArg (fun f ↦ Term.subst t f) (funext fun a ↦ ?_)
      cases a with
      | inl e => exact Empty.elim e
      | inr i =>
        simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr]
        split_ifs with h <;> rfl
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, BoundedFormula.substBound, heq]
  | rel R ts =>
    rename_i n' _
    have heq : ∀ (t : ATerm n'), t.liftAt 1 m =
        t.subst (Sum.elim (Term.var ∘ Sum.inl) fun i : Fin n' ↦
          if _ : i.1 < m then &(Fin.castSucc i) else &(Fin.succ i)) := fun t ↦ by
      simp only [Term.liftAt, term_relabel_eq_subst_aux]
      refine congrArg (fun f ↦ Term.subst t f) (funext fun a ↦ ?_)
      cases a with
      | inl e => exact Empty.elim e
      | inr i =>
        simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr]
        split_ifs with h <;> rfl
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, BoundedFormula.substBound, heq,
      id_eq]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    change (φ₁.liftAt 1 m) ⟹ (φ₂.liftAt 1 m) = _
    simp only [BoundedFormula.substBound, ih₁ hm, ih₂ hm]
  | all φ ih =>
    rename_i n'
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, BoundedFormula.castLE_rfl,
      BoundedFormula.substBound]
    change ∀' (φ.liftAt 1 m) = _
    rw [ih (hm.trans (Nat.le_succ _))]
    congr 2; funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last, Fin.val_last]
      split_ifs with h
      · omega
      · rfl
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      split_ifs with h <;> simp

private lemma liftAt_one_top_eq {k : ℕ} (φ : AForm k) :
    φ.liftAt 1 k = φ.substBound (fun i : Fin k ↦ &(Fin.castSucc i)) := by
  rw [liftAt_one_eq_substBound le_rfl]
  congr 1; funext i; simp [i.isLt]

private lemma substIdx_eq_substBound {k : ℕ} :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : AForm (n + 1)) (u : ATerm k),
      φ.substIdx hk u = φ.substBound (fun i : Fin (n + 1) ↦
        (Term.var (Sum.inr i) : ATerm (n + 1)).substIdx hk u) := by
  intro n hk φ u
  have hgen : ∀ {m : ℕ} (ψ : AForm m) (n : ℕ) (hm : m = n + 1) (hk : k ≤ n),
      (hm ▸ ψ).substIdx hk u = (hm ▸ ψ).substBound (fun i : Fin (n + 1) ↦
        (Term.var (Sum.inr i) : ATerm (n + 1)).substIdx hk u) := by
    intro m ψ; induction ψ with
    | falsum => intro n hm hk; subst hm; rw [BoundedFormula.substIdx_falsum]; rfl
    | equal t₁ t₂ =>
      intro n hm hk; subst hm
      have heq : ∀ t : ATerm (n + 1), t.substIdx hk u =
          t.subst (Sum.elim (Term.var ∘ Sum.inl) fun i : Fin (n + 1) ↦
            (Term.var (Sum.inr i) : ATerm (n + 1)).substIdx hk u) := fun t ↦ by
        simp only [Term.substIdx]
        refine congrArg (fun f ↦ Term.subst t f) (funext fun a ↦ ?_)
        cases a with | inl e => exact Empty.elim e | inr _ => rfl
      rw [BoundedFormula.substIdx_equal, BoundedFormula.substBound, heq t₁, heq t₂]
    | rel R ts =>
      intro n hm hk; subst hm
      have heq : ∀ t : ATerm (n + 1), t.substIdx hk u =
          t.subst (Sum.elim (Term.var ∘ Sum.inl) fun i : Fin (n + 1) ↦
            (Term.var (Sum.inr i) : ATerm (n + 1)).substIdx hk u) := fun t ↦ by
        simp only [Term.substIdx]
        refine congrArg (fun f ↦ Term.subst t f) (funext fun a ↦ ?_)
        cases a with | inl e => exact Empty.elim e | inr _ => rfl
      rw [BoundedFormula.substIdx_rel, BoundedFormula.substBound]
      congr 1; funext j; exact heq (ts j)
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro n hm hk; subst hm
      simp only [BoundedFormula.substIdx_imp, BoundedFormula.substBound,
        ih₁ n rfl hk, ih₂ n rfl hk]
    | all ψ ih =>
      intro n hm hk; subst hm
      simp only [BoundedFormula.substIdx_all, BoundedFormula.substBound,
        ih (n + 1) rfl (hk.trans (Nat.le_succ _))]
      congr 2; funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last, Term.substIdx_var_inr, Fin.val_last]
        have h1 : ¬ (n + 1 < k) := by omega
        have h2 : ¬ (n + 1 = k) := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact congrArg (Term.var ∘ Sum.inr) (Fin.ext rfl)
      · simp only [Fin.snoc_castSucc, Term.substIdx_var_inr, Fin.val_castSucc]
        split_ifs with h1 h2
        · simp
        · simp only [term_relabel_eq_subst_aux, term_subst_comp_aux]
          refine congrArg (fun f ↦ Term.subst u f) (funext fun a ↦ ?_)
          cases a with | inl e => exact Empty.elim e | inr _ => rfl
        · simp
  exact hgen φ n rfl hk

private lemma substIdxLast_eq_substBound {k : ℕ} (φ : AForm (k + 1)) (u : ATerm k) :
    φ.substIdxLast u = φ.substBound (Fin.snoc (fun i : Fin k ↦ &i) u) := by
  rw [BoundedFormula.substIdxLast_def, substIdx_eq_substBound]
  congr 1; funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last, Term.substIdx_var_inr, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    rw [term_relabel_eq_subst_aux]
    have hmap : (Term.var ∘ Sum.map id (Fin.castLE le_rfl) : Empty ⊕ Fin k → ATerm k) = Term.var :=
      funext fun | .inl e => e.elim | .inr _ => rfl
    rw [hmap, term_subst_id_aux]
  · simp [Fin.snoc_castSucc, Term.substIdx_var_inr, j.isLt]

/-- Weakening (`liftAt 1 k`) preserves `ArithDValid`. -/
theorem arithDValid_weaken {k : ℕ} {φ : Language.arithmetic.BoundedFormula Empty k}
    (h : ArithDValid φ) : ArithDValid (φ.liftAt 1 k) := by
  obtain ⟨w, hw, hm⟩ := h; rw [liftAt_one_top_eq]
  have hps := arithDialPos_substBound φ (fun i : Fin k ↦ &(Fin.castSucc i))
  refine ⟨fun xs ↦ cast (congrArg DType.eval hps.1.symm) (w (Fin.init xs)),
    isT0Def_cast hps.1.symm (isT0Def_of_eq (isT0Def_weaken (σ := .nat) hw)
      fun | .cons x ρ => by simp only [envTl, dEnvToFin, Fin.init_snoc]),
    fun xs y ↦ ?_⟩
  let y0 : (arithDialNeg φ).eval := cast (congrArg DType.eval hps.2) y
  have hy' : y = cast (congrArg DType.eval hps.2.symm) y0 := by simp [y0]
  have hxs : (fun i : Fin k ↦
      (&(Fin.castSucc i) : ATerm (k + 1)).realize (Sum.elim Empty.elim xs)) = Fin.init xs := by
    ext i; rfl
  rw [hy', arithDialMat_substBound, hxs]; exact hm (Fin.init xs) y0

private lemma dValid_propK {k : ℕ} (φ ψ : Language.arithmetic.BoundedFormula Empty k)
    : ArithDValid (φ ⟹ ψ ⟹ φ) :=
  ⟨fun _ ↦ (dCurry _ _ fun a ↦ (dCurry _ _ fun _ ↦ a, dCurry _ _ fun _ ↦ dDefault _),
      dCurry _ _ fun r ↦ r.2.2),
    ⟨isT0Def_dCurry (A := arithDialPos φ) (isT0Def_pair
      (isT0Def_dCurry (isT0Def_lift _ (isT0Def_dVal _ _)))
      (isT0Def_dCurry (isT0Def_default _ _))),
      isT0Def_dCurry (isT0Def_snd (isT0Def_snd
        (isT0Def_dVal (.prod (arithDialPos φ) (.prod (arithDialPos ψ) (arithDialNeg φ))) _)))⟩,
    fun xs ⟨a, _, a'⟩ ↦ by
      simp only [arithDialMat, dApply_dCurry]; cases arithDialMat φ xs a a' <;> simp⟩

private lemma dValid_propS {k : ℕ} (φ ψ χ : AForm k) :
    ArithDValid ((φ ⟹ ψ ⟹ χ) ⟹ (φ ⟹ ψ) ⟹ (φ ⟹ χ)) := by
  let P₁ := arithDialPos (φ ⟹ ψ ⟹ χ); let P₂ := arithDialPos (φ ⟹ ψ); let N₃ := arithDialNeg (φ ⟹ χ)
  let step (xs : Fin k → ℕ) (p₁ : P₁.eval) (p₂ : P₂.eval) : (arithDialPos (φ ⟹ χ)).eval :=
    (dCurry (arithDialPos φ) (arithDialPos χ) fun a ↦
        dApply (arithDialPos ψ) (arithDialPos χ)
          (dApply (arithDialPos φ)
            (arithDialPos (ψ ⟹ χ)) p₁.1 a).1 (dApply (arithDialPos φ) (arithDialPos ψ) p₂.1 a),
      dCurry N₃ (arithDialNeg φ) fun ac ↦
        let b := dApply (arithDialPos φ) (arithDialPos ψ) p₂.1 ac.1
        let a1 := dApply (.prod (arithDialPos φ) (arithDialNeg (ψ ⟹ χ)))
          (arithDialNeg φ) p₁.2 (ac.1, (b, ac.2))
        let b' := dApply (.prod (arithDialPos ψ) (arithDialNeg χ)) (arithDialNeg ψ)
          (dApply (arithDialPos φ) (arithDialPos (ψ ⟹ χ)) p₁.1 ac.1).2 (b, ac.2)
        let a2 := dApply (.prod (arithDialPos φ) (arithDialNeg ψ)) (arithDialNeg φ) p₂.2 (ac.1, b')
        dCond (arithDialNeg φ) (b2n (arithDialMat φ xs ac.1 a1)) a1 a2)
  let back (p₁ : P₁.eval) (p₂ : P₂.eval) (ac : N₃.eval) : (arithDialNeg (φ ⟹ ψ)).eval :=
    (ac.1, dApply (.prod (arithDialPos ψ) (arithDialNeg χ)) (arithDialNeg ψ)
      (dApply (arithDialPos φ)
        (arithDialPos (ψ ⟹ χ)) p₁.1 ac.1).2 (dApply (arithDialPos φ) (arithDialPos ψ) p₂.1 ac.1,
          ac.2))
  let w (xs : Fin k → ℕ) : (arithDialPos ((φ ⟹ ψ ⟹ χ) ⟹ (φ ⟹ ψ) ⟹ (φ ⟹ χ))).eval :=
    (dCurry P₁ _ fun p₁ ↦ (dCurry P₂ _ fun p₂ ↦ step xs p₁ p₂,
        dCurry (.prod P₂ N₃) (arithDialNeg (φ ⟹ ψ)) fun p2ac ↦ back p₁ p2ac.1 p2ac.2),
      dCurry _ _ fun p ↦ (p.2.2.1, (dApply (arithDialPos φ) (arithDialPos ψ) p.2.1.1 p.2.2.1,
        p.2.2.2)))
  refine ⟨w, isT0Def_pair (isT0Def_dCurry (A := P₁) (isT0Def_pair (isT0Def_dCurry (A :=
    P₂) ?_) ?_)) ?_,
    fun xs ⟨p₁, p₂, a, c'⟩ ↦ ?_⟩
  · refine isT0Def_pair (isT0Def_dCurry (A := arithDialPos φ) ?_) (isT0Def_dCurry (A := N₃) ?_)
    · let Γ₁ := dCtxApp (arithDialPos φ) (dCtxApp P₂ (dCtxApp P₁ (dFinCtx k)))
      have hp1 : IsT0Def Γ₁ P₁
          (fun ρ ↦ dSplitVal P₁ (dSplitRest P₂ (dSplitRest (arithDialPos φ) ρ))) :=
        isT0Def_lift (arithDialPos φ) (isT0Def_lift P₂ (isT0Def_dVal P₁ _))
      have hp2 : IsT0Def Γ₁ P₂ (fun ρ ↦ dSplitVal P₂ (dSplitRest (arithDialPos φ) ρ)) :=
        isT0Def_lift (arithDialPos φ) (isT0Def_dVal P₂ _)
      have ha : IsT0Def Γ₁ (arithDialPos φ) (dSplitVal (arithDialPos φ)) :=
        isT0Def_dVal (arithDialPos φ) _
      exact isT0Def_dApply (isT0Def_fst (isT0Def_dApply (isT0Def_fst hp1) ha))
        (isT0Def_dApply (isT0Def_fst hp2) ha)
    · let Γ₁ := dCtxApp N₃ (dCtxApp P₂ (dCtxApp P₁ (dFinCtx k)))
      have hxs : ∀ i, IsT0Def Γ₁ (.base .nat)
          (fun ρ ↦ dEnvToFin (dSplitRest P₁ (dSplitRest P₂ (dSplitRest N₃ ρ))) i) :=
        fun i ↦ isT0Def_lift N₃ (isT0Def_lift P₂ (isT0Def_lift P₁ (isT0Def_finVar i)))
      have hp1 : IsT0Def Γ₁ P₁ (fun ρ ↦ dSplitVal P₁ (dSplitRest P₂ (dSplitRest N₃ ρ))) :=
        isT0Def_lift N₃ (isT0Def_lift P₂ (isT0Def_dVal P₁ _))
      have hp2 : IsT0Def Γ₁ P₂ (fun ρ ↦ dSplitVal P₂ (dSplitRest N₃ ρ)) :=
        isT0Def_lift N₃ (isT0Def_dVal P₂ _)
      have hn3 : IsT0Def Γ₁ N₃ (dSplitVal N₃) := isT0Def_dVal N₃ _
      have hb := isT0Def_dApply (isT0Def_fst hp2) (isT0Def_fst hn3)
      have ha1 := isT0Def_dApply (isT0Def_snd hp1)
        (isT0Def_pair (isT0Def_fst hn3) (isT0Def_pair hb (isT0Def_snd hn3)))
      have hb' := isT0Def_dApply (isT0Def_snd (isT0Def_dApply (isT0Def_fst hp1) (isT0Def_fst hn3)))
        (isT0Def_pair hb (isT0Def_snd hn3))
      have ha2 := isT0Def_dApply (isT0Def_snd hp2) (isT0Def_pair (isT0Def_fst hn3) hb')
      exact isT0Def_dCond (isT0Def_mat φ hxs (isT0Def_fst hn3) ha1) ha1 ha2
  · refine isT0Def_dCurry (A := .prod P₂ N₃) ?_
    let Γ₁ := dCtxApp (.prod P₂ N₃) (dCtxApp P₁ (dFinCtx k))
    have hp1 : IsT0Def Γ₁ P₁ (fun ρ ↦ dSplitVal P₁ (dSplitRest (.prod P₂ N₃) ρ)) :=
      isT0Def_lift (.prod P₂ N₃) (isT0Def_dVal P₁ _)
    have hvn : IsT0Def Γ₁ (.prod P₂ N₃) (dSplitVal (.prod P₂ N₃)) := isT0Def_dVal (.prod P₂ N₃) _
    exact isT0Def_pair (isT0Def_fst (isT0Def_snd hvn))
      (isT0Def_dApply
        (isT0Def_snd (isT0Def_dApply (isT0Def_fst hp1) (isT0Def_fst (isT0Def_snd hvn))))
        (isT0Def_pair
          (isT0Def_dApply (isT0Def_fst (isT0Def_fst hvn)) (isT0Def_fst (isT0Def_snd hvn)))
          (isT0Def_snd (isT0Def_snd hvn))))
  · refine isT0Def_dCurry (A := .prod P₁ (.prod P₂ N₃)) ?_
    have hv := isT0Def_dVal (.prod P₁ (.prod P₂ N₃)) (dFinCtx k)
    exact isT0Def_pair (isT0Def_fst (isT0Def_snd (isT0Def_snd hv)))
      (isT0Def_pair (isT0Def_dApply (isT0Def_fst (isT0Def_fst (isT0Def_snd hv)))
        (isT0Def_fst (isT0Def_snd (isT0Def_snd hv))))
        (isT0Def_snd (isT0Def_snd (isT0Def_snd hv))))
  · simp only [arithDialMat, w, step, back, P₁, P₂, N₃, dApply_dCurry]
    set b := dApply (arithDialPos φ) (arithDialPos ψ) p₂.1 a
    set a1 := dApply (.prod (arithDialPos φ) (.prod (arithDialPos ψ) (arithDialNeg χ)))
      (arithDialNeg φ) p₁.2 (a, (b, c'))
    set b' := dApply (.prod (arithDialPos ψ) (arithDialNeg χ)) (arithDialNeg ψ)
      (dApply (arithDialPos φ) (arithDialPos (ψ ⟹ χ)) p₁.1 a).2
      (b, c')
    set a2 := dApply (.prod (arithDialPos φ) (arithDialNeg ψ)) (arithDialNeg φ) p₂.2 (a, b')
    cases h1 : arithDialMat φ xs a a1
    · simp [b2n, dCond_zero, h1]
    · rw [show dCond (arithDialNeg φ) (b2n true) a1 a2 = a2 from dCond_succ _ 0 _ _]
      cases h2 : arithDialMat φ xs a a2
      · simp
      · cases arithDialMat ψ xs b b' <;>
          cases arithDialMat χ xs (dApply _ _ (dApply _ _ p₁.1 a).1 b) c' <;> simp

private lemma dValid_allDist {k : ℕ} (φ ψ : AForm (k + 1)) :
    ArithDValid ((∀' (φ ⟹ ψ)) ⟹ (∀' φ) ⟹ (∀' ψ)) := by
  let P₁ := arithDialPos (∀' (φ ⟹ ψ)); let P₂ := arithDialPos (∀' φ); let N₃ := arithDialNeg (∀' ψ)
  refine ⟨fun _ ↦ (dCurry P₁ _ fun F ↦
      (dCurry P₂ _ fun G ↦ dCurry (.base .nat) (arithDialPos ψ) fun n ↦
          dApply _ _ (dApply _ _ F n).1 (dApply _ _ G n),
        dCurry (.prod P₂ N₃) (arithDialNeg (∀' φ)) fun x ↦
          (x.2.1, dApply _ _ (dApply _ _ F x.2.1).2 (dApply _ _ x.1 x.2.1, x.2.2))),
      dCurry _ _ fun x ↦ (x.2.2.1, (dApply _ _ x.2.1 x.2.2.1, x.2.2.2))),
    isT0Def_pair (isT0Def_dCurry (A := P₁) (isT0Def_pair
      (isT0Def_dCurry (A := P₂) (isT0Def_dCurry (A := .base .nat) ?_))
      (isT0Def_dCurry (A := .prod P₂ N₃) ?_)))
      (isT0Def_dCurry (A := .prod P₁ (.prod P₂ N₃)) ?_),
    fun xs ⟨F, G, n, w⟩ ↦ ?_⟩
  · let Γ₁ := dCtxApp (.base .nat) (dCtxApp P₂ (dCtxApp P₁ (dFinCtx k)))
    have hF : IsT0Def Γ₁ P₁ (fun ρ ↦ dSplitVal P₁ (dSplitRest P₂ (dSplitRest (.base .nat) ρ))) :=
      isT0Def_lift (.base .nat) (isT0Def_lift P₂ (isT0Def_dVal P₁ _))
    have hG : IsT0Def Γ₁ P₂ (fun ρ ↦ dSplitVal P₂ (dSplitRest (.base .nat) ρ)) :=
      isT0Def_lift (.base .nat) (isT0Def_dVal P₂ _)
    have hn : IsT0Def Γ₁ (.base .nat) (dSplitVal (.base .nat)) := isT0Def_dVal (.base .nat) _
    exact isT0Def_dApply (isT0Def_fst (isT0Def_dApply hF hn)) (isT0Def_dApply hG hn)
  · let Γ₁ := dCtxApp (.prod P₂ N₃) (dCtxApp P₁ (dFinCtx k))
    have hF : IsT0Def Γ₁ P₁ (fun ρ ↦ dSplitVal P₁ (dSplitRest (.prod P₂ N₃) ρ)) :=
      isT0Def_lift (.prod P₂ N₃) (isT0Def_dVal P₁ _)
    have hv : IsT0Def Γ₁ (.prod P₂ N₃) (dSplitVal (.prod P₂ N₃)) := isT0Def_dVal (.prod P₂ N₃) _
    exact isT0Def_pair (isT0Def_fst (isT0Def_snd hv))
      (isT0Def_dApply (isT0Def_snd (isT0Def_dApply hF (isT0Def_fst (isT0Def_snd hv))))
        (isT0Def_pair (isT0Def_dApply (isT0Def_fst hv) (isT0Def_fst (isT0Def_snd hv)))
          (isT0Def_snd (isT0Def_snd hv))))
  · have hv := isT0Def_dVal (.prod P₁ (.prod P₂ N₃)) (dFinCtx k)
    exact isT0Def_pair (isT0Def_fst (isT0Def_snd (isT0Def_snd hv)))
      (isT0Def_pair (isT0Def_dApply (isT0Def_fst (isT0Def_snd hv))
        (isT0Def_fst (isT0Def_snd (isT0Def_snd hv))))
        (isT0Def_snd (isT0Def_snd (isT0Def_snd hv))))
  · simp only [arithDialMat, P₁, P₂, N₃, dApply_dCurry]
    cases arithDialMat φ (Fin.snoc xs n) (dApply _ _ G n)
        (dApply _ _ (dApply _ _ F n).2 (dApply _ _ G n, w)) <;>
      cases arithDialMat ψ (Fin.snoc xs n)
        (dApply _ _ (dApply _ _ F n).1 (dApply _ _ G n)) w <;> simp

private lemma dValid_allVac {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k)
    : ArithDValid (φ ⟹ ∀' (φ.liftAt 1 k)) := by
  have hps := arithDialPos_substBound φ (fun i : Fin k ↦ &(Fin.castSucc i))
  rw [liftAt_one_top_eq]
  refine ⟨fun _ ↦ (dCurry (arithDialPos φ) _ fun a ↦ dCurry (.base .nat) _ fun _ ↦
      cast (congrArg DType.eval hps.1.symm) a,
      dCurry _ _ fun x ↦ cast (congrArg DType.eval hps.2) x.2.2),
    isT0Def_pair (isT0Def_dCurry (A := arithDialPos φ) (isT0Def_dCurry (A := .base .nat)
      (isT0Def_cast hps.1.symm (isT0Def_lift _ (isT0Def_dVal (arithDialPos φ) _)))))
     (isT0Def_dCurry (A := .prod (arithDialPos φ) (.prod (.base .nat) _))
      (isT0Def_cast hps.2 (isT0Def_snd (isT0Def_snd
        (isT0Def_dVal (.prod (arithDialPos φ) (.prod (.base .nat) _)) _))))),
    fun xs ⟨a, n, y'⟩ ↦ ?_⟩
  let y0 : (arithDialNeg φ).eval := cast (congrArg DType.eval hps.2) y'
  have hy' : y' = cast (congrArg DType.eval hps.2.symm) y0 := by simp [y0]
  have hfun : (fun i : Fin k ↦
      (&(Fin.castSucc i) : ATerm (k + 1)).realize (Sum.elim Empty.elim (Fin.snoc xs n))) = xs := by
    ext i; simp [Fin.snoc_castSucc]
  simp only [arithDialMat, dApply_dCurry]; rw [hy', arithDialMat_substBound, hfun]
  have hcc : cast (congrArg DType.eval hps.2) (cast (congrArg DType.eval hps.2.symm) y0) = y0 := by
    simp
  rw [hcc]; cases arithDialMat φ xs a y0 <;> rfl

private lemma dValid_allNonempty {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k)
    : ArithDValid ((∀' (φ.liftAt 1 k)) ⟹ φ) := by
  have hps := arithDialPos_substBound φ (fun i : Fin k ↦ &(Fin.castSucc i))
  rw [liftAt_one_top_eq]
  refine ⟨fun _ ↦ (dCurry _ _ fun f ↦ cast (congrArg DType.eval hps.1) (dApply (.base .nat) _ f 0),
      dCurry _ _ fun x ↦ (0, cast (congrArg DType.eval hps.2.symm) x.2)),
    isT0Def_pair (isT0Def_dCurry (A := arithDialPos (∀' _))
      (isT0Def_cast hps.1 (isT0Def_dApply (isT0Def_dVal _ _) (isT0Def_const 0))))
     (isT0Def_dCurry (A := .prod (arithDialPos (∀' _)) (arithDialNeg φ))
      (isT0Def_pair (isT0Def_const 0) (isT0Def_cast hps.2.symm
        (isT0Def_snd (isT0Def_dVal (.prod (arithDialPos (∀' _)) (arithDialNeg φ)) _))))),
    fun xs ⟨f, y⟩ ↦ ?_⟩
  let p0 : (arithDialPos φ).eval := cast (congrArg DType.eval hps.1) (dApply (.base .nat) _ f 0)
  have hp0 : dApply (.base .nat) _ f 0 = cast (congrArg DType.eval hps.1.symm) p0 := by simp [p0]
  have hfun : (fun i : Fin k ↦
      (&(Fin.castSucc i) : ATerm (k + 1)).realize (Sum.elim Empty.elim (Fin.snoc xs 0))) = xs := by
    ext i; simp [Fin.snoc_castSucc]
  simp only [arithDialMat, dApply_dCurry]
  have hm : arithDialMat (φ.substBound (fun i : Fin k ↦ &(Fin.castSucc i))) (Fin.snoc xs 0)
      (dApply (.base .nat) _ f 0) (cast (congrArg DType.eval hps.2.symm) y) =
        arithDialMat φ xs p0 y := by
    rw [hp0, arithDialMat_substBound, hfun]
  rw [hm]; cases arithDialMat φ xs p0 y <;> rfl

private lemma dValid_allInst {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k +
    1)) (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    ArithDValid ((∀' φ) ⟹ φ.substIdxLast t) := by
  let σ : Fin (k + 1) → ATerm k := Fin.snoc (fun i : Fin k ↦ &i) t
  have hps := arithDialPos_substBound φ σ; rw [substIdxLast_eq_substBound]
  let tv (xs : Fin k → ℕ) := t.realize (Sum.elim Empty.elim xs)
  refine ⟨fun xs ↦ (dCurry _ _ fun f ↦ cast (congrArg DType.eval hps.1.symm)
        (dApply (.base .nat) _ f (tv xs)),
      dCurry _ _ fun x ↦ (tv xs, cast (congrArg DType.eval hps.2) x.2)),
    isT0Def_pair (isT0Def_dCurry (A := arithDialPos (∀' φ)) (isT0Def_cast hps.1.symm
      (isT0Def_dApply (isT0Def_dVal _ _)
        (isT0Def_term (fun i ↦ isT0Def_lift _ (isT0Def_finVar i)) t))))
     (isT0Def_dCurry (A := .prod (arithDialPos (∀' φ)) (arithDialNeg (φ.substBound σ)))
      (isT0Def_pair (isT0Def_term (fun i ↦ isT0Def_lift _ (isT0Def_finVar i)) t)
        (isT0Def_cast hps.2
          (isT0Def_snd (isT0Def_dVal
            (.prod (arithDialPos (∀' φ)) (arithDialNeg (φ.substBound σ))) _))))),
    fun xs ⟨f, y'⟩ ↦ ?_⟩
  let y0 : (arithDialNeg φ).eval := cast (congrArg DType.eval hps.2) y'
  have hy' : y' = cast (congrArg DType.eval hps.2.symm) y0 := by simp [y0]
  have hfun : (fun i : Fin (k + 1) ↦ (σ i).realize (Sum.elim Empty.elim xs)) =
      Fin.snoc xs (tv xs) := by
    ext i; refine Fin.lastCases (by simp [σ, tv]) (fun j ↦ by simp [σ]) i
  simp only [arithDialMat, dApply_dCurry]
  have hm : arithDialMat (φ.substBound σ) xs (cast (congrArg DType.eval hps.1.symm)
      (dApply (.base .nat) (arithDialPos φ) f (tv xs))) y' =
      arithDialMat φ (Fin.snoc xs (tv xs)) (dApply (.base .nat) (arithDialPos φ) f (tv xs)) y0 := by
    rw [hy', arithDialMat_substBound, hfun]
  rw [hm]; cases arithDialMat φ (Fin.snoc xs _)
    (dApply (.base .nat) (arithDialPos φ) f _) y0 <;> rfl

private lemma dValid_id {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k)
    : ArithDValid (φ ⟹ φ) :=
  arithDValid_mp (arithDValid_mp (dValid_propS φ (φ ⟹ φ) φ) (dValid_propK φ (φ ⟹ φ)))
    (dValid_propK φ φ)

private lemma dValid_imp_trans {k : ℕ} {φ ψ χ : AForm k} (h1 : ArithDValid (φ ⟹ ψ))
    (h2 : ArithDValid (ψ ⟹ χ)) : ArithDValid (φ ⟹ χ) :=
  arithDValid_mp (arithDValid_mp (dValid_propS φ ψ χ) (arithDValid_mp (dValid_propK _ φ) h2)) h1

private lemma dValid_swap {k : ℕ} {φ ψ χ : AForm k} (h : ArithDValid (φ ⟹ ψ ⟹ χ)) :
    ArithDValid (ψ ⟹ φ ⟹ χ) :=
  arithDValid_mp (arithDValid_mp (dValid_propS ψ (φ ⟹ ψ) (φ ⟹ χ))
    (dValid_imp_trans (arithDValid_mp (dValid_propK _ ψ) h) (dValid_propS φ ψ χ)))
      (dValid_propK ψ φ)

private lemma dValid_comp {k : ℕ} (φ ψ χ : AForm k) :
    ArithDValid ((ψ ⟹ χ) ⟹ (φ ⟹ ψ) ⟹ (φ ⟹ χ)) :=
  dValid_imp_trans (dValid_propK (ψ ⟹ χ) φ) (dValid_propS φ ψ χ)

private lemma dValid_contra {k : ℕ} (φ ψ : Language.arithmetic.BoundedFormula Empty k)
    : ArithDValid ((φ ⟹ ψ) ⟹ ∼ψ ⟹ ∼φ) :=
  dValid_swap (dValid_comp φ ψ ⊥)

private lemma mat_eq_realize_of_isQF {k : ℕ} {φ : Language.arithmetic.BoundedFormula Empty k}
    (hφ : φ.IsQF) (xs : Fin k → ℕ)
    (p : (arithDialPos φ).eval) (n : (arithDialNeg φ).eval) : arithDialMat φ xs p n = true ↔
      φ.Realize Empty.elim xs := by
  induction hφ with
  | falsum => exact ⟨Bool.noConfusion, False.elim⟩
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      change decide (t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs)) =
        true ↔ _
      rw [decide_eq_true_eq, BoundedFormula.realize_bdEqual]
    | rel r ts =>
      rcases r with r | r
      · nomatch r
      · cases r
        change decide ((ts 0).realize (Sum.elim Empty.elim xs) ≤
          (ts 1).realize (Sum.elim Empty.elim xs)) = true ↔ _
        rw [decide_eq_true_eq]; rfl
  | imp _ _ ih1 ih2 =>
    rcases p with ⟨f, g⟩; rcases n with ⟨x, w⟩
    simp only [arithDialMat, BoundedFormula.realize_imp, Bool.or_eq_true, Bool.not_eq_true']
    rw [← ih1 x (dApply _ _ g (x, w)), ← ih2 (dApply _ _ f x) w]
    cases arithDialMat _ xs x (dApply _ _ g (x,
      w)) <;> cases arithDialMat _ xs (dApply _ _ f x) w <;> simp

private lemma dValid_of_isQF {k : ℕ} {φ : Language.arithmetic.BoundedFormula Empty k} (hφ : φ.IsQF)
    (hreal : ∀ xs : Fin k → ℕ, φ.Realize Empty.elim xs) : ArithDValid φ :=
  ⟨fun _ ↦ dDefault (arithDialPos φ), isT0Def_default _ _,
    fun xs y ↦ (mat_eq_realize_of_isQF hφ xs _ y).mpr (hreal xs)⟩

private lemma dValid_propDN {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k)
    : ArithDValid (∼∼φ ⟹ φ) := by
  induction φ with
  | falsum =>
    exact dValid_of_isQF (BoundedFormula.IsQF.falsum.not.not.imp .falsum) (fun _ ↦ not_not.mp)
  | equal t₁ t₂ =>
    have hq : (t₁ =' t₂ : AForm _).IsQF := BoundedFormula.IsQF.of_isAtomic (.equal t₁ t₂)
    exact dValid_of_isQF (hq.not.not.imp hq) (fun _ ↦ not_not.mp)
  | rel r ts =>
    have hq : (BoundedFormula.rel r ts : AForm _).IsQF :=
      BoundedFormula.IsQF.of_isAtomic (.rel r ts)
    exact dValid_of_isQF (hq.not.not.imp hq) (fun _ ↦ not_not.mp)
  | imp φ ψ _ ihψ =>
    have h1 := dValid_imp_trans (dValid_swap (dValid_id (φ ⟹ ψ))) (dValid_contra (φ ⟹ ψ) ψ)
    have h2 := dValid_imp_trans h1 (dValid_contra (∼ψ) (∼(φ ⟹ ψ)))
    exact dValid_swap (dValid_imp_trans h2 (arithDValid_mp (dValid_comp (∼∼(φ ⟹ ψ)) (∼∼ψ) ψ) ihψ))
  | all φ ih =>
    rename_i n
    let σ' : Fin (n + 1) → ATerm (n + 2) :=
      Fin.snoc (fun i : Fin n ↦ &(Fin.castSucc (Fin.castSucc i))) (&(Fin.last (n + 1)))
    have hwk : (∀' φ).liftAt 1 n = ∀' (φ.substBound σ') := by
      rw [liftAt_one_top_eq]; rfl
    have hsub : (φ.substBound σ').substIdxLast (&(Fin.last n)) = φ := by
      rw [substIdxLast_eq_substBound, substBound_comp_aux]
      have heq : (fun i : Fin (n + 1) ↦ (σ' i).subst (Sum.elim (Term.var ∘ Sum.inl)
          (Fin.snoc (fun j : Fin (n + 1) ↦ &j) (&(Fin.last n))))) =
            fun i ↦ Term.var (Sum.inr i) := by
        ext i; refine Fin.lastCases (by simp [σ']) (fun j ↦ by simp [σ']) i
      rw [heq, substBound_id_aux]
    have hinst : ArithDValid ((∀' φ).liftAt 1 n ⟹ φ) := by
      rw [hwk]
      have hi := dValid_allInst (φ.substBound σ') (&(Fin.last n))
      rwa [hsub] at hi
    have hnn : ArithDValid ((∼∼(∀' φ)).liftAt 1 n ⟹ φ) := by
      change ArithDValid (∼∼((∀' φ).liftAt 1 n) ⟹ φ)
      exact dValid_imp_trans (arithDValid_mp (dValid_contra _ _)
        (arithDValid_mp (dValid_contra _ _) hinst)) ih
    exact dValid_imp_trans (dValid_allVac (∼∼(∀' φ)))
      (arithDValid_mp (dValid_allDist ((∼∼(∀' φ)).liftAt 1 n) φ) (arithDValid_gen hnn))

private lemma isQF_foldr_imp {k : ℕ} (l : List (AForm k)) {ψ : AForm k}
    (hl : ∀ φ ∈ l, φ.IsQF) (hψ : ψ.IsQF) : (l.foldr BoundedFormula.imp ψ).IsQF := by
  induction l with
  | nil => exact hψ
  | cons a t ih =>
    exact (hl a List.mem_cons_self).imp (ih fun φ hφ ↦ hl φ (List.mem_cons_of_mem a hφ))

/-- Soundness of Hilbert-style first-order provability (`Theory.Provable`) with respect to
System $T_0$ Dialectica validity `ArithDValid`. -/
theorem arithDValid_of_provable {T : Language.arithmetic.Theory}
    (hT : ∀ σ ∈ T, ArithDValid σ) {k : ℕ} {φ : Language.arithmetic.BoundedFormula Empty k}
    (h : T.Provable φ) : ArithDValid φ := by
  have hreal : ∀ {m : ℕ} {ψ : AForm m}, (∅ : Language.arithmetic.Theory).Provable ψ →
      ∀ xs : Fin m → ℕ, ψ.Realize Empty.elim xs := fun hp xs ↦ by
    have hmod := hp.models ⟨ℕ⟩ Empty.elim xs
    simpa [Subsingleton.elim (default : Empty → ℕ) Empty.elim] using hmod
  induction h with
  | ax hmem => exact hT _ hmem
  | propK φ ψ => exact dValid_propK φ ψ
  | propS φ ψ χ => exact dValid_propS φ ψ χ
  | propDNE φ => exact dValid_propDN φ
  | allInst φ t => exact dValid_allInst φ t
  | allDist φ ψ => exact dValid_allDist φ ψ
  | allVac φ => exact dValid_allVac φ
  | allNonempty φ => exact dValid_allNonempty φ
  | eqRefl t =>
    exact dValid_of_isQF (BoundedFormula.IsQF.of_isAtomic (.equal _ _)) (hreal (.eqRefl t))
  | eqSymm t₁ t₂ =>
    exact dValid_of_isQF ((BoundedFormula.IsQF.of_isAtomic (.equal _ _)).imp
      (BoundedFormula.IsQF.of_isAtomic (.equal _ _))) (hreal (.eqSymm t₁ t₂))
  | eqTrans t₁ t₂ t₃ =>
    exact dValid_of_isQF ((BoundedFormula.IsQF.of_isAtomic (.equal _ _)).imp
      ((BoundedFormula.IsQF.of_isAtomic (.equal _ _)).imp
        (BoundedFormula.IsQF.of_isAtomic (.equal _ _)))) (hreal (.eqTrans t₁ t₂ t₃))
  | funcCong f ts₁ ts₂ =>
    refine dValid_of_isQF (isQF_foldr_imp _ (fun χ hχ ↦ ?_)
      (BoundedFormula.IsQF.of_isAtomic (.equal _ _))) (hreal (.funcCong f ts₁ ts₂))
    rw [List.mem_ofFn] at hχ; obtain ⟨_, rfl⟩ := hχ
    exact BoundedFormula.IsQF.of_isAtomic (.equal _ _)
  | relCong r ts₁ ts₂ =>
    refine dValid_of_isQF (isQF_foldr_imp _ (fun χ hχ ↦ ?_)
      ((BoundedFormula.IsQF.of_isAtomic (.rel _ _)).imp
        (BoundedFormula.IsQF.of_isAtomic (.rel _ _)))) (hreal (.relCong r ts₁ ts₂))
    rw [List.mem_ofFn] at hχ; obtain ⟨_, rfl⟩ := hχ
    exact BoundedFormula.IsQF.of_isAtomic (.equal _ _)
  | mp _ _ ih₁ ih₂ => exact arithDValid_mp ih₁ ih₂
  | gen _ ih => exact arithDValid_gen ih
  | weaken _ ih => exact arithDValid_weaken ih

private lemma isT0Def_lift_nil {Γ : List T0Type} {A : DType} {f : T0Env [] → A.eval}
    (hf : IsT0Def [] A f) : IsT0Def Γ A (fun _ ↦ f .nil) := by
  induction Γ with
  | nil => exact isT0Def_of_eq hf fun | .nil => rfl
  | cons σ Γ ih => exact isT0Def_of_eq (isT0Def_weaken ih) fun | .cons _ _ => rfl

/-- Composition of System $T_0$-definable functions on `dFinCtx`. -/
theorem isT0Def_dFinApp {k : ℕ} : ∀ {A : DType} {f : (Fin k → ℕ) → A.eval},
    IsT0Def (dFinCtx k) A (fun ρ ↦ f (dEnvToFin ρ)) →
    ∀ {Γ} {xs : Fin k → T0Env Γ → ℕ}, (∀ i, IsT0Def Γ (.base .nat) (xs i)) →
      IsT0Def Γ A (fun ρ ↦ f (fun i ↦ xs i ρ)) := by
  induction k with
  | zero =>
    intro A f hf Γ xs _
    refine isT0Def_of_eq (isT0Def_lift_nil hf) fun ρ ↦ ?_
    exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    intro A f hf Γ xs hxs
    let g (u : Fin k → ℕ) : (dArrow (.base .nat) A).eval :=
      dCurry (.base .nat) A fun x ↦ f (Fin.snoc u x)
    have hg : IsT0Def (dFinCtx k) (dArrow (.base .nat) A) (fun ρ ↦ g (dEnvToFin ρ)) :=
      isT0Def_dCurry (A := .base .nat) (isT0Def_of_eq hf fun | .cons _ _ => rfl)
    have hgΓ := ih hg (fun j ↦ hxs j.castSucc)
    refine isT0Def_of_eq (isT0Def_dApply hgΓ (hxs (Fin.last k))) fun ρ ↦ ?_
    simp only [g, dApply_dCurry]; congr 1; ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Binary specialization of `isT0Def_dFinApp`. -/
theorem isT0Def_dFinApp2 {A : DType} {f : (Fin 2 → ℕ) → A.eval}
    (hf : IsT0Def (dFinCtx 2) A (fun ρ ↦ f (dEnvToFin ρ)))
    {Γ} {x y : T0Env Γ → ℕ} (hx : IsT0Def Γ (.base .nat) x) (hy : IsT0Def Γ (.base .nat) y) :
    IsT0Def Γ A (fun ρ ↦ f ![x ρ, y ρ]) := by
  refine isT0Def_of_eq (isT0Def_dFinApp hf (xs := fun i ρ ↦ ![x ρ, y ρ] i)
    (fun i ↦ by fin_cases i <;> assumption)) fun _ ↦ rfl

end DialecticaParsons

end Logic.ParsonsGLDialectica
