module

public import PaperLib.Computability.Complexity.SpaceComplexity
public import PaperLib.Computability.Complexity.MiddleStep
public import Mathlib.Order.RelIso.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Multi-Tape Turing Machines, Configuration Digraphs, and Structured Programs

Formalization under standard Lean axioms of offline `k`-work-tape Turing machines `MultiTapeTM`,
exact space-bounded configuration counts, space/time configuration digraphs, the `SpaceTM`
`RelIso` bridge, deterministic halting-time bounds, and the compositional `MultiTapeProg` DSL.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.MultiTapeTM`: offline `k`-work-tape Turing machines.
- `PaperLib.Computability.SchaeferHolantKernel.MultiTapeTM.SpaceCfg`,
  `PaperLib.Computability.SchaeferHolantKernel.MultiTapeTM.configDigraph`: space-bounded
  configuration digraphs.
- `PaperLib.Computability.SchaeferHolantKernel.MultiTapeProg`: compositional structured program
  calculus compiling into deterministic multi-tape machines.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.MultiTapeTM.card_spaceCfg`: exact cardinality of
  space-`S` configurations.
- `PaperLib.Computability.SchaeferHolantKernel.spaceTMConfigRelIso`: `RelIso` bridge
  to `SpaceTM`.
- `PaperLib.Computability.SchaeferHolantKernel.MultiTapeTM`:
  `deterministic_halting_time_le_card_spaceCfg` gives the pigeonhole halting-time bound.
- `PaperLib.Computability.SchaeferHolantKernel.MultiTapeProg.Exec.toMultiTapeTM`: soundness of
  compiled `MultiTapeProg` execution.

## References

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 1 & Ch. 4, ISBN 978-0-521-42426-4.
- C. H. Papadimitriou, *Computational Complexity*, Addison-Wesley (1994), Ch. 2,
  ISBN 978-0-201-53082-7.
-/

public section

open Computability Digraph

namespace PaperLib.Computability.SchaeferHolantKernel

universe u v

/-! ### Section 1: Multi-Tape Turing Machines and Configuration Digraphs -/

/-- Offline multi-tape Turing machine with read-only input over `αΓ` and `k` two-way work tapes
over `Option Γ` (`none` denotes blank). -/
structure MultiTapeTM (k : ℕ) (αΓ : Type u) (Γ : Type v) : Type (max 1 u v) where
  /-- Finite control state type of a multi-tape Turing machine. -/
  Q : Type
  /-- Finiteness witness for the control state type `Q`. -/
  qFin : Fintype Q
  /-- Decidable equality witness for the control state type `Q`. -/
  qDec : DecidableEq Q
  /-- Initial control state. -/
  q₀ : Q
  /-- Accepting halting states. -/
  accept : Set Q
  /-- Rejecting halting states. -/
  reject : Set Q
  /-- Accepting and rejecting state sets are disjoint. -/
  disjoint_accept_reject : Disjoint accept reject
  /-- Set of allowed local transitions `(q', w', dIn, dW)` from `(q, a, w)`. -/
  transSet : Q → Option αΓ → (Fin k → Option Γ) →
    Set (Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))

/-- Local transition relation relating `(q, a, w)` to `(q', w', dIn, dW)`. -/
@[expose] def MultiTapeTM.trans {k : ℕ} {αΓ : Type u} {Γ : Type v}
    (M : MultiTapeTM k αΓ Γ) (q : M.Q) (a : Option αΓ) (w : Fin k → Option Γ)
    (q' : M.Q) (w' : Fin k → Option Γ) (dIn : HeadMove) (dW : Fin k → HeadMove) : Prop :=
  (q', w', dIn, dW) ∈ M.transSet q a w

/-- `Fintype` instance on `M.Q`. -/
instance MultiTapeTM.instFintypeQ {k : ℕ} {αΓ : Type u} {Γ : Type v}
    (M : MultiTapeTM k αΓ Γ) : Fintype M.Q := M.qFin

/-- `DecidableEq` instance on `M.Q`. -/
instance MultiTapeTM.instDecidableEqQ {k : ℕ} {αΓ : Type u} {Γ : Type v}
    (M : MultiTapeTM k αΓ Γ) : DecidableEq M.Q := M.qDec

private lemma rtg_map {α : Type u} {β : Type v} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : ∀ x y, R x y → S (f x) (f y)) {x y : α}
    (h : Relation.ReflTransGen R x y) : Relation.ReflTransGen S (f x) (f y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ ha ih => exact Relation.ReflTransGen.tail ih (hf _ _ ha)

namespace MultiTapeTM

variable {k : ℕ} {αΓ : Type u} {Γ : Type v}

/-- Determinism predicate: every `(q, a, w)` determines at most one outgoing transition. -/
@[expose] def IsDeterministic (M : MultiTapeTM k αΓ Γ) : Prop :=
  ∀ q a w q₁ w₁ dIn₁ dW₁ q₂ w₂ dIn₂ dW₂,
    M.trans q a w q₁ w₁ dIn₁ dW₁ → M.trans q a w q₂ w₂ dIn₂ dW₂ →
    q₁ = q₂ ∧ w₁ = w₂ ∧ dIn₁ = dIn₂ ∧ dW₁ = dW₂

theorem isDeterministic_def (M : MultiTapeTM k αΓ Γ) :
    M.IsDeterministic = (∀ q a w q₁ w₁ dIn₁ dW₁ q₂ w₂ dIn₂ dW₂,
      M.trans q a w q₁ w₁ dIn₁ dW₁ → M.trans q a w q₂ w₂ dIn₂ dW₂ →
      q₁ = q₂ ∧ w₁ = w₂ ∧ dIn₁ = dIn₂ ∧ dW₁ = dW₂) := rfl

theorem isDeterministic_iff {M : MultiTapeTM k αΓ Γ} :
    M.IsDeterministic ↔ ∀ q a w q₁ w₁ dIn₁ dW₁ q₂ w₂ dIn₂ dW₂,
      M.trans q a w q₁ w₁ dIn₁ dW₁ → M.trans q a w q₂ w₂ dIn₂ dW₂ →
      q₁ = q₂ ∧ w₁ = w₂ ∧ dIn₁ = dIn₂ ∧ dW₁ = dW₂ := Iff.rfl

/-- Construct a deterministic `MultiTapeTM` from a total transition function `δ`. -/
@[expose] def ofDet (Q : Type) [Fintype Q] [DecidableEq Q] (q₀ : Q) (accept reject : Set Q)
    (hdisj : Disjoint accept reject)
    (δ : Q → Option αΓ → (Fin k → Option Γ) →
      Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove)) : MultiTapeTM k αΓ Γ :=
  MultiTapeTM.mk Q inferInstance inferInstance q₀ accept reject hdisj
    fun q a w ↦ {t | δ q a w = t}

theorem ofDet_def (Q : Type) [Fintype Q] [DecidableEq Q] (q₀ : Q) (accept reject : Set Q)
    (hdisj : Disjoint accept reject)
    (δ : Q → Option αΓ → (Fin k → Option Γ) →
      Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove)) :
    ofDet Q q₀ accept reject hdisj δ =
      MultiTapeTM.mk Q inferInstance inferInstance q₀ accept reject hdisj
        fun q a w ↦ {t | δ q a w = t} := rfl

@[simp] theorem ofDet_q₀ (Q : Type) [Fintype Q] [DecidableEq Q] (q₀ : Q)
    (accept reject : Set Q) (hdisj : Disjoint accept reject)
    (δ : Q → Option αΓ → (Fin k → Option Γ) →
      Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove)) :
    (ofDet Q q₀ accept reject hdisj δ).q₀ = q₀ := rfl

@[simp] theorem ofDet_accept (Q : Type) [Fintype Q] [DecidableEq Q] (q₀ : Q)
    (accept reject : Set Q) (hdisj : Disjoint accept reject)
    (δ : Q → Option αΓ → (Fin k → Option Γ) →
      Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove)) :
    (ofDet Q q₀ accept reject hdisj δ).accept = accept := rfl

@[simp] theorem ofDet_reject (Q : Type) [Fintype Q] [DecidableEq Q] (q₀ : Q)
    (accept reject : Set Q) (hdisj : Disjoint accept reject)
    (δ : Q → Option αΓ → (Fin k → Option Γ) →
      Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove)) :
    (ofDet Q q₀ accept reject hdisj δ).reject = reject := rfl

@[simp] theorem ofDet_trans (Q : Type) [Fintype Q] [DecidableEq Q] (q₀ : Q)
    (accept reject : Set Q) (hdisj : Disjoint accept reject)
    (δ : Q → Option αΓ → (Fin k → Option Γ) →
      Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))
    (q : Q) (a : Option αΓ) (w : Fin k → Option Γ) (q' : Q) (w' : Fin k → Option Γ)
    (dIn : HeadMove) (dW : Fin k → HeadMove) :
    (ofDet Q q₀ accept reject hdisj δ).trans q a w q' w' dIn dW ↔
      δ q a w = (q', w', dIn, dW) := Iff.rfl

theorem isDeterministic_ofDet (Q : Type) [Fintype Q] [DecidableEq Q] (q₀ : Q)
    (accept reject : Set Q) (hdisj : Disjoint accept reject)
    (δ : Q → Option αΓ → (Fin k → Option Γ) →
      Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove)) :
    (ofDet Q q₀ accept reject hdisj δ).IsDeterministic := by
  intro q a w q₁ w₁ dIn₁ dW₁ q₂ w₂ dIn₂ dW₂ h₁ h₂
  have heq : (q₁, w₁, dIn₁, dW₁) = (q₂, w₂, dIn₂, dW₂) := h₁.symm.trans h₂
  exact ⟨congrArg Prod.fst heq, congrArg (fun p ↦ p.2.1) heq,
    congrArg (fun p ↦ p.2.2.1) heq, congrArg (fun p ↦ p.2.2.2) heq⟩

/-- Instantaneous configuration of `M : MultiTapeTM k αΓ Γ` on `input`. -/
@[ext] structure Cfg (M : MultiTapeTM k αΓ Γ) (input : List αΓ) : Type v where
  /-- Current control state. -/
  q : M.Q
  /-- Current read-only input head position. -/
  inPos : ℕ
  /-- Upper bound ensuring `inPos` stays within `[0, input.length]`. -/
  inPos_le : inPos ≤ input.length
  /-- Work-tape contents indexed by tape and integer cell coordinate (`none` denotes blank). -/
  work : Fin k → ℤ → Option Γ
  /-- Current work-head positions indexed by tape. -/
  workPos : Fin k → ℤ

/-- Initial configuration of `M` on `input`: start state `M.q₀`, heads at `0`, blank work tapes. -/
@[expose] def initCfg (M : MultiTapeTM k αΓ Γ) (input : List αΓ) : M.Cfg input :=
  ⟨M.q₀, 0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩

theorem initCfg_def (M : MultiTapeTM k αΓ Γ) (input : List αΓ) :
    M.initCfg input = ⟨M.q₀, 0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩ := rfl

@[simp] theorem initCfg_q (M : MultiTapeTM k αΓ Γ) (input : List αΓ) :
    (M.initCfg input).q = M.q₀ := rfl

@[simp] theorem initCfg_inPos (M : MultiTapeTM k αΓ Γ) (input : List αΓ) :
    (M.initCfg input).inPos = 0 := rfl

@[simp] theorem initCfg_work (M : MultiTapeTM k αΓ Γ) (input : List αΓ) :
    (M.initCfg input).work = fun _ _ ↦ none := rfl

@[simp] theorem initCfg_workPos (M : MultiTapeTM k αΓ Γ) (input : List αΓ) :
    (M.initCfg input).workPos = fun _ ↦ 0 := rfl

/-- Predicate asserting that configuration `c` stays within `[-S, S]` on every work tape. -/
@[expose] def UsesSpaceAtMost (M : MultiTapeTM k αΓ Γ) (S : ℕ) {input : List αΓ}
    (c : M.Cfg input) : Prop :=
  ∀ i : Fin k, |c.workPos i| ≤ (S : ℤ) ∧ ∀ j : ℤ, (S : ℤ) < |j| → c.work i j = none

theorem usesSpaceAtMost_def (M : MultiTapeTM k αΓ Γ) (S : ℕ) {input : List αΓ}
    (c : M.Cfg input) :
    M.UsesSpaceAtMost S c =
      (∀ i : Fin k, |c.workPos i| ≤ (S : ℤ) ∧ ∀ j : ℤ, (S : ℤ) < |j| → c.work i j = none) := rfl

theorem usesSpaceAtMost_iff {M : MultiTapeTM k αΓ Γ} {S : ℕ} {input : List αΓ}
    {c : M.Cfg input} :
    M.UsesSpaceAtMost S c ↔
      ∀ i : Fin k, |c.workPos i| ≤ (S : ℤ) ∧ ∀ j : ℤ, (S : ℤ) < |j| → c.work i j = none := Iff.rfl

/-- Single transition step of `M` on `input` from non-halting `c₁` to `c₂`. -/
@[expose] def Step (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (c₁ c₂ : M.Cfg input) : Prop :=
  c₁.q ∉ M.accept ∧ c₁.q ∉ M.reject ∧
    ∃ (w' : Fin k → Option Γ) (dIn : HeadMove) (dW : Fin k → HeadMove),
      M.trans c₁.q (input[c₁.inPos]?) (fun i ↦ c₁.work i (c₁.workPos i)) c₂.q w' dIn dW ∧
      c₂.inPos = dIn.moveNat c₁.inPos input.length ∧
      (∀ i : Fin k, c₂.workPos i = c₁.workPos i + (dW i).toInt) ∧
      (∀ i : Fin k, c₂.work i = Function.update (c₁.work i) (c₁.workPos i) (w' i))

theorem step_def (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (c₁ c₂ : M.Cfg input) :
    M.Step input c₁ c₂ =
      (c₁.q ∉ M.accept ∧ c₁.q ∉ M.reject ∧
        ∃ (w' : Fin k → Option Γ) (dIn : HeadMove) (dW : Fin k → HeadMove),
          M.trans c₁.q (input[c₁.inPos]?) (fun i ↦ c₁.work i (c₁.workPos i)) c₂.q w' dIn dW ∧
          c₂.inPos = dIn.moveNat c₁.inPos input.length ∧
          (∀ i : Fin k, c₂.workPos i = c₁.workPos i + (dW i).toInt) ∧
          (∀ i : Fin k, c₂.work i = Function.update (c₁.work i) (c₁.workPos i) (w' i))) := rfl

theorem step_iff {M : MultiTapeTM k αΓ Γ} {input : List αΓ} {c₁ c₂ : M.Cfg input} :
    M.Step input c₁ c₂ ↔
      c₁.q ∉ M.accept ∧ c₁.q ∉ M.reject ∧
        ∃ (w' : Fin k → Option Γ) (dIn : HeadMove) (dW : Fin k → HeadMove),
          M.trans c₁.q (input[c₁.inPos]?) (fun i ↦ c₁.work i (c₁.workPos i)) c₂.q w' dIn dW ∧
          c₂.inPos = dIn.moveNat c₁.inPos input.length ∧
          (∀ i : Fin k, c₂.workPos i = c₁.workPos i + (dW i).toInt) ∧
          (∀ i : Fin k, c₂.work i = Function.update (c₁.work i) (c₁.workPos i) (w' i)) := Iff.rfl

/-- Single transition step of `M` on `input` remaining within space bound `S`. -/
@[expose] def StepWithinSpace (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (S : ℕ)
    (c₁ c₂ : M.Cfg input) : Prop :=
  M.UsesSpaceAtMost S c₁ ∧ M.UsesSpaceAtMost S c₂ ∧ M.Step input c₁ c₂

theorem stepWithinSpace_def (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (S : ℕ)
    (c₁ c₂ : M.Cfg input) :
    M.StepWithinSpace input S c₁ c₂ =
      (M.UsesSpaceAtMost S c₁ ∧ M.UsesSpaceAtMost S c₂ ∧ M.Step input c₁ c₂) := rfl

theorem stepWithinSpace_iff {M : MultiTapeTM k αΓ Γ} {input : List αΓ} {S : ℕ}
    {c₁ c₂ : M.Cfg input} :
    M.StepWithinSpace input S c₁ c₂ ↔
      M.UsesSpaceAtMost S c₁ ∧ M.UsesSpaceAtMost S c₂ ∧ M.Step input c₁ c₂ := Iff.rfl

@[simp] theorem usesSpaceAtMost_initCfg (M : MultiTapeTM k αΓ Γ) (S : ℕ) (input : List αΓ) :
    M.UsesSpaceAtMost S (M.initCfg input) := fun _ ↦ ⟨by simp, fun _ _ ↦ rfl⟩

theorem UsesSpaceAtMost.mono {M : MultiTapeTM k αΓ Γ} {S₁ S₂ : ℕ} {input : List αΓ}
    {c : M.Cfg input} (h : M.UsesSpaceAtMost S₁ c) (hS : S₁ ≤ S₂) : M.UsesSpaceAtMost S₂ c :=
  fun i ↦ ⟨(h i).1.trans (Int.ofNat_le.mpr hS), fun j hj ↦ (h i).2 j (lt_of_le_of_lt (by omega) hj)⟩

theorem Step.usesSpaceAtMost_succ {M : MultiTapeTM k αΓ Γ} {input : List αΓ} {S : ℕ}
    {c₁ c₂ : M.Cfg input} (hstep : M.Step input c₁ c₂) (hS : M.UsesSpaceAtMost S c₁) :
    M.UsesSpaceAtMost (S + 1) c₂ := by
  rcases hstep with ⟨_, _, w', dIn, dW, _, _, hpos, hwork⟩
  intro i; have h1 := (hS i).1; have h2 := (hS i).2
  have hd : |(dW i).toInt| ≤ 1 := by cases dW i <;> simp
  refine ⟨by rw [hpos i]; have := abs_add_le (c₁.workPos i) (dW i).toInt; omega, fun j hj ↦ ?_⟩
  rw [hwork i, Function.update_of_ne (by intro h; rw [h] at hj; omega)]; exact h2 j (by omega)

theorem IsDeterministic.step_unique {M : MultiTapeTM k αΓ Γ} (hdet : M.IsDeterministic)
    {input : List αΓ} {c₁ c₂ c₃ : M.Cfg input}
    (h₂ : M.Step input c₁ c₂) (h₃ : M.Step input c₁ c₃) : c₂ = c₃ := by
  rcases h₂ with ⟨_, _, w₂, dIn₂, dW₂, ht₂, hin₂, hpos₂, hwork₂⟩
  rcases h₃ with ⟨_, _, w₃, dIn₃, dW₃, ht₃, hin₃, hpos₃, hwork₃⟩
  rcases hdet _ _ _ _ _ _ _ _ _ _ _ ht₂ ht₃ with ⟨hq, hw, hdin, hdw⟩
  apply Cfg.ext hq (by rw [hin₂, hin₃, hdin])
  · funext i j; rw [hwork₂ i, hwork₃ i, hw]
  · funext i; rw [hpos₂ i, hpos₃ i, hdw]

/-- Predicate asserting that `M` accepts `input` (with unrestricted space and time). -/
@[expose] def Accepts (M : MultiTapeTM k αΓ Γ) (input : List αΓ) : Prop :=
  ∃ c, Relation.ReflTransGen (M.Step input) (M.initCfg input) c ∧ c.q ∈ M.accept

theorem accepts_def (M : MultiTapeTM k αΓ Γ) (input : List αΓ) :
    M.Accepts input =
      (∃ c, Relation.ReflTransGen (M.Step input) (M.initCfg input) c ∧ c.q ∈ M.accept) := rfl

theorem accepts_iff {M : MultiTapeTM k αΓ Γ} {input : List αΓ} :
    M.Accepts input ↔
      ∃ c, Relation.ReflTransGen (M.Step input) (M.initCfg input) c ∧ c.q ∈ M.accept := Iff.rfl

/-- Predicate asserting that `M` rejects `input` (with unrestricted space and time). -/
@[expose] def Rejects (M : MultiTapeTM k αΓ Γ) (input : List αΓ) : Prop :=
  ∃ c, Relation.ReflTransGen (M.Step input) (M.initCfg input) c ∧ c.q ∈ M.reject

theorem rejects_def (M : MultiTapeTM k αΓ Γ) (input : List αΓ) :
    M.Rejects input =
      (∃ c, Relation.ReflTransGen (M.Step input) (M.initCfg input) c ∧ c.q ∈ M.reject) := rfl

theorem rejects_iff {M : MultiTapeTM k αΓ Γ} {input : List αΓ} :
    M.Rejects input ↔
      ∃ c, Relation.ReflTransGen (M.Step input) (M.initCfg input) c ∧ c.q ∈ M.reject := Iff.rfl

/-- Predicate asserting that `M` accepts `input` within space bound `S`. -/
@[expose] def AcceptsInSpace (M : MultiTapeTM k αΓ Γ) (S : ℕ) (input : List αΓ) : Prop :=
  ∃ c, Relation.ReflTransGen (M.StepWithinSpace input S) (M.initCfg input) c ∧ c.q ∈ M.accept

theorem acceptsInSpace_def (M : MultiTapeTM k αΓ Γ) (S : ℕ) (input : List αΓ) :
    M.AcceptsInSpace S input =
      (∃ c, Relation.ReflTransGen (M.StepWithinSpace input S) (M.initCfg input) c ∧
        c.q ∈ M.accept) := rfl

theorem acceptsInSpace_iff {M : MultiTapeTM k αΓ Γ} {S : ℕ} {input : List αΓ} :
    M.AcceptsInSpace S input ↔
      ∃ c, Relation.ReflTransGen (M.StepWithinSpace input S) (M.initCfg input) c ∧
        c.q ∈ M.accept := Iff.rfl

/-- Predicate asserting that `M` rejects `input` within space bound `S`. -/
@[expose] def RejectsInSpace (M : MultiTapeTM k αΓ Γ) (S : ℕ) (input : List αΓ) : Prop :=
  ∃ c, Relation.ReflTransGen (M.StepWithinSpace input S) (M.initCfg input) c ∧ c.q ∈ M.reject

theorem rejectsInSpace_def (M : MultiTapeTM k αΓ Γ) (S : ℕ) (input : List αΓ) :
    M.RejectsInSpace S input =
      (∃ c, Relation.ReflTransGen (M.StepWithinSpace input S) (M.initCfg input) c ∧
        c.q ∈ M.reject) := rfl

theorem rejectsInSpace_iff {M : MultiTapeTM k αΓ Γ} {S : ℕ} {input : List αΓ} :
    M.RejectsInSpace S input ↔
      ∃ c, Relation.ReflTransGen (M.StepWithinSpace input S) (M.initCfg input) c ∧
        c.q ∈ M.reject := Iff.rfl

/-- Predicate asserting that `M` halts in `M.accept ∪ M.reject` on `input` within space `S`. -/
@[expose] def DecidesInSpace (M : MultiTapeTM k αΓ Γ) (S : ℕ) (input : List αΓ) : Prop :=
  M.AcceptsInSpace S input ∨ M.RejectsInSpace S input

theorem decidesInSpace_def (M : MultiTapeTM k αΓ Γ) (S : ℕ) (input : List αΓ) :
    M.DecidesInSpace S input = (M.AcceptsInSpace S input ∨ M.RejectsInSpace S input) := rfl

theorem decidesInSpace_iff {M : MultiTapeTM k αΓ Γ} {S : ℕ} {input : List αΓ} :
    M.DecidesInSpace S input ↔ M.AcceptsInSpace S input ∨ M.RejectsInSpace S input := Iff.rfl

/-- Predicate asserting that `M` accepts `input` within `T` steps. -/
@[expose] def AcceptsInTime (M : MultiTapeTM k αΓ Γ) (T : ℕ) (input : List αΓ) : Prop :=
  ∃ c, Relation.ReachesWithin (M.Step input) T (M.initCfg input) c ∧ c.q ∈ M.accept

theorem acceptsInTime_def (M : MultiTapeTM k αΓ Γ) (T : ℕ) (input : List αΓ) :
    M.AcceptsInTime T input =
      (∃ c, Relation.ReachesWithin (M.Step input) T (M.initCfg input) c ∧
        c.q ∈ M.accept) := rfl

theorem acceptsInTime_iff {M : MultiTapeTM k αΓ Γ} {T : ℕ} {input : List αΓ} :
    M.AcceptsInTime T input ↔
      ∃ c, Relation.ReachesWithin (M.Step input) T (M.initCfg input) c ∧
        c.q ∈ M.accept := Iff.rfl

/-- Predicate asserting that `M` rejects `input` within `T` steps. -/
@[expose] def RejectsInTime (M : MultiTapeTM k αΓ Γ) (T : ℕ) (input : List αΓ) : Prop :=
  ∃ c, Relation.ReachesWithin (M.Step input) T (M.initCfg input) c ∧ c.q ∈ M.reject

theorem rejectsInTime_def (M : MultiTapeTM k αΓ Γ) (T : ℕ) (input : List αΓ) :
    M.RejectsInTime T input =
      (∃ c, Relation.ReachesWithin (M.Step input) T (M.initCfg input) c ∧
        c.q ∈ M.reject) := rfl

theorem rejectsInTime_iff {M : MultiTapeTM k αΓ Γ} {T : ℕ} {input : List αΓ} :
    M.RejectsInTime T input ↔
      ∃ c, Relation.ReachesWithin (M.Step input) T (M.initCfg input) c ∧
        c.q ∈ M.reject := Iff.rfl

/-- Predicate asserting that `M` halts in `M.accept ∪ M.reject` on `input` within `T` steps. -/
@[expose] def DecidesInTime (M : MultiTapeTM k αΓ Γ) (T : ℕ) (input : List αΓ) : Prop :=
  M.AcceptsInTime T input ∨ M.RejectsInTime T input

theorem decidesInTime_def (M : MultiTapeTM k αΓ Γ) (T : ℕ) (input : List αΓ) :
    M.DecidesInTime T input = (M.AcceptsInTime T input ∨ M.RejectsInTime T input) := rfl

theorem decidesInTime_iff {M : MultiTapeTM k αΓ Γ} {T : ℕ} {input : List αΓ} :
    M.DecidesInTime T input ↔ M.AcceptsInTime T input ∨ M.RejectsInTime T input := Iff.rfl

theorem IsDeterministic.not_accepts_and_rejects {M : MultiTapeTM k αΓ Γ}
    (hdet : M.IsDeterministic) {input : List αΓ} : ¬ (M.Accepts input ∧ M.Rejects input) := by
  have huniq : ∀ {c₀ c₁ c₂ : M.Cfg input},
      Relation.ReflTransGen (M.Step input) c₀ c₁ → Relation.ReflTransGen (M.Step input) c₀ c₂ →
      (c₁.q ∈ M.accept ∨ c₁.q ∈ M.reject) → (c₂.q ∈ M.accept ∨ c₂.q ∈ M.reject) → c₁ = c₂ := by
    intro c₀ c₁ c₂ h₁ h₂ hh₁ hh₂
    induction h₁ using Relation.ReflTransGen.head_induction_on with
    | refl => cases h₂ using Relation.ReflTransGen.head_induction_on with
      | refl => rfl | head hs _ => exact (hh₁.elim hs.1 hs.2.1).elim
    | head hs₁ _ ih => cases h₂ using Relation.ReflTransGen.head_induction_on with
      | refl => exact (hh₂.elim hs₁.1 hs₁.2.1).elim
      | head hs₂ hr₂ => rw [hdet.step_unique hs₁ hs₂] at ih; exact ih hr₂
  rintro ⟨⟨c₁, hr₁, ha⟩, ⟨c₂, hr₂, hrej⟩⟩
  rw [huniq hr₁ hr₂ (Or.inl ha) (Or.inr hrej)] at ha
  exact Set.disjoint_left.mp M.disjoint_accept_reject ha hrej

/-- Configuration of `M` on `input` packaged with a proof that it uses space at most `S`. -/
@[ext] structure SpaceCfg (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (S : ℕ) : Type v where
  /-- Underlying machine configuration. -/
  cfg : M.Cfg input
  usesSpace : M.UsesSpaceAtMost S cfg

/-- Initial space-bounded configuration of `M` on `input` within space `S`. -/
@[expose] def initSpaceCfg (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (S : ℕ) :
    M.SpaceCfg input S := ⟨M.initCfg input, M.usesSpaceAtMost_initCfg S input⟩

theorem initSpaceCfg_def (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (S : ℕ) :
    M.initSpaceCfg input S = ⟨M.initCfg input, M.usesSpaceAtMost_initCfg S input⟩ := rfl

@[simp] theorem initSpaceCfg_cfg (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (S : ℕ) :
    (M.initSpaceCfg input S).cfg = M.initCfg input := rfl

/-- Explicit bijection between `M.SpaceCfg input S` and its finite tuple representation. -/
def spaceCfgEquiv (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (S : ℕ) :
    M.SpaceCfg input S ≃ M.Q × Fin (input.length + 1) ×
      (Fin k → Fin (2 * S + 1) × (Fin (2 * S + 1) → Option Γ)) where
  toFun c := (c.cfg.q, ⟨c.cfg.inPos, Nat.lt_succ_of_le c.cfg.inPos_le⟩, fun i ↦
    (⟨(c.cfg.workPos i + (S : ℤ)).toNat, by
        have := neg_le_of_abs_le (c.usesSpace i).1; have := le_of_abs_le (c.usesSpace i).1; omega⟩,
     fun idx ↦ c.cfg.work i ((idx.val : ℤ) - (S : ℤ))))
  invFun t := ⟨⟨t.1, t.2.1.val, Nat.le_of_lt_succ t.2.1.isLt,
      fun i j ↦ if h : |j| ≤ (S : ℤ) then
        (t.2.2 i).2 ⟨(j + (S : ℤ)).toNat, by
          have := neg_le_of_abs_le h; have := le_of_abs_le h; omega⟩ else none,
      fun i ↦ ((t.2.2 i).1.val : ℤ) - (S : ℤ)⟩,
    fun i ↦ ⟨by dsimp only; have := (t.2.2 i).1.isLt; rw [abs_le]; omega,
      fun j hj ↦ by dsimp only; simp [not_le.mpr hj]⟩⟩
  left_inv c := by
    apply SpaceCfg.ext; apply Cfg.ext; · rfl
    · rfl
    · funext i j; dsimp only
      by_cases h : |j| ≤ (S : ℤ)
      · simp only [h, ↓reduceDIte]; have := neg_le_of_abs_le h; congr 1; omega
      · simp only [h, ↓reduceDIte]; exact ((c.usesSpace i).2 j (lt_of_not_ge h)).symm
    · funext i; dsimp only; have := neg_le_of_abs_le (c.usesSpace i).1; omega
  right_inv t := by
    rcases t with ⟨q, inP, tapes⟩
    refine Prod.ext rfl (Prod.ext (Fin.ext rfl) (funext fun i ↦ Prod.ext (Fin.ext ?_) ?_))
    · dsimp only; have := (tapes i).1.isLt; omega
    · funext idx; dsimp only; have hlt := idx.isLt
      have habs : |((idx.val : ℤ) - (S : ℤ))| ≤ (S : ℤ) := by rw [abs_le]; omega
      simp only [habs, ↓reduceDIte]; exact congrArg (tapes i).2 (Fin.ext (by dsimp only; omega))

noncomputable instance instFintypeSpaceCfg [Fintype Γ] (M : MultiTapeTM k αΓ Γ)
    (input : List αΓ) (S : ℕ) : Fintype (M.SpaceCfg input S) :=
  Fintype.ofEquiv _ (M.spaceCfgEquiv input S).symm

/-- Exact cardinality of the space-`S` configuration space of a `k`-tape Turing machine. -/
theorem card_spaceCfg [Fintype Γ] (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (S : ℕ) :
    Fintype.card (M.SpaceCfg input S) =
      Fintype.card M.Q * (input.length + 1) *
        ((2 * S + 1) * (Fintype.card Γ + 1) ^ (2 * S + 1)) ^ k := by
  rw [Fintype.card_congr (M.spaceCfgEquiv input S)]
  simp [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, mul_assoc]

/-- Space-`S` configuration digraph of `M` on `input`. -/
@[expose] def configDigraph (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (S : ℕ) :
    Digraph (M.SpaceCfg input S) := ⟨fun c₁ c₂ ↦ M.StepWithinSpace input S c₁.cfg c₂.cfg⟩

theorem configDigraph_def (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (S : ℕ) :
    M.configDigraph input S = ⟨fun c₁ c₂ ↦ M.StepWithinSpace input S c₁.cfg c₂.cfg⟩ := rfl

@[simp] theorem configDigraph_adj (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (S : ℕ)
    (c₁ c₂ : M.SpaceCfg input S) :
    (M.configDigraph input S).Adj c₁ c₂ ↔ M.StepWithinSpace input S c₁.cfg c₂.cfg := Iff.rfl

/-- Time-layered configuration digraph of `M` on `input` for step horizon `T`. -/
@[expose] def timeConfigDigraph (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (T : ℕ) :
    Digraph (Fin (T + 1) × M.SpaceCfg input T) :=
  ⟨fun v₁ v₂ ↦ v₂.1.val = v₁.1.val + 1 ∧ M.Step input v₁.2.cfg v₂.2.cfg⟩

theorem timeConfigDigraph_def (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (T : ℕ) :
    M.timeConfigDigraph input T =
      ⟨fun v₁ v₂ ↦ v₂.1.val = v₁.1.val + 1 ∧ M.Step input v₁.2.cfg v₂.2.cfg⟩ := rfl

@[simp] theorem timeConfigDigraph_adj (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (T : ℕ)
    (v₁ v₂ : Fin (T + 1) × M.SpaceCfg input T) :
    (M.timeConfigDigraph input T).Adj v₁ v₂ ↔
      v₂.1.val = v₁.1.val + 1 ∧ M.Step input v₁.2.cfg v₂.2.cfg := Iff.rfl

theorem lift_spaceCfg (M : MultiTapeTM k αΓ Γ) (input : List αΓ) (S : ℕ) {x y : M.Cfg input}
    (h : Relation.ReflTransGen (M.StepWithinSpace input S) x y) (hx : M.UsesSpaceAtMost S x) :
    ∃ hy, Relation.ReflTransGen (M.configDigraph input S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
  | tail _ hs ih => let ⟨hy, hry⟩ := ih; exact ⟨hs.2.1, Relation.ReflTransGen.tail hry hs⟩

/-- Space-bounded acceptance equals reachability in `MultiTapeTM.configDigraph`. -/
theorem acceptsInSpace_iff_configDigraph_reaches (M : MultiTapeTM k αΓ Γ) (S : ℕ)
    (input : List αΓ) :
    M.AcceptsInSpace S input ↔
      ∃ c : M.SpaceCfg input S,
        (M.configDigraph input S).Reaches (M.initSpaceCfg input S) c ∧ c.cfg.q ∈ M.accept :=
  ⟨fun ⟨c, hr, ha⟩ ↦ let ⟨hc, hrc⟩ := lift_spaceCfg M input S hr (M.usesSpaceAtMost_initCfg S input)
      ⟨⟨c, hc⟩, Digraph.reaches_iff.mpr hrc, ha⟩,
    fun ⟨c, hr, ha⟩ ↦ ⟨c.cfg, rtg_map (S := M.StepWithinSpace input S) SpaceCfg.cfg
      (fun _ _ h ↦ h) (Digraph.reaches_iff.mp hr), ha⟩⟩

/-- Time-bounded acceptance equals reachability in the layered `timeConfigDigraph`. -/
theorem acceptsInTime_iff_timeConfigDigraph_reaches (M : MultiTapeTM k αΓ Γ) (T : ℕ)
    (input : List αΓ) :
    M.AcceptsInTime T input ↔
      ∃ v : Fin (T + 1) × M.SpaceCfg input T,
        (M.timeConfigDigraph input T).Reaches (⟨0, Nat.zero_lt_succ T⟩, M.initSpaceCfg input T) v ∧
          v.2.cfg.q ∈ M.accept := by
  constructor
  · rintro ⟨c, hr, ha⟩; rcases Relation.reachesWithin_iff.mp hr with ⟨m, hm, hex⟩
    have hlift : ∀ {m} (hm : m ≤
      T) {y}, Relation.ReachesExact (M.Step input) m (M.initCfg input) y →
        ∃ hy : M.UsesSpaceAtMost m y, (M.timeConfigDigraph input T).Reaches
          (⟨0, Nat.zero_lt_succ T⟩, M.initSpaceCfg input T)
          (⟨m, Nat.lt_succ_of_le hm⟩, ⟨y, hy.mono hm⟩) := by
      intro m; induction m with
      | zero =>
        intro hm y hex; have hy := (Relation.reachesExact_zero _ _ _).mp hex; subst hy
        exact ⟨M.usesSpaceAtMost_initCfg 0 input, Digraph.Reaches.refl _⟩
      | succ m ih =>
        intro hm y hex; rcases (Relation.reachesExact_succ_right _ _ _ _).mp hex with ⟨z, hz, hs⟩
        rcases ih (Nat.le_of_succ_le hm) hz with ⟨hzs, hrz⟩
        exact ⟨hs.usesSpaceAtMost_succ hzs, hrz.trans (Digraph.Reaches.single ⟨rfl, hs⟩)⟩
    rcases hlift hm hex with ⟨hy, hry⟩
    exact ⟨(⟨m, Nat.lt_succ_of_le hm⟩, ⟨c, hy.mono hm⟩), hry, ha⟩
  · rintro ⟨v, hr, ha⟩
    have hproj : ∀ {v₁ v₂ : Fin (T + 1) × M.SpaceCfg input T},
        Relation.ReflTransGen (M.timeConfigDigraph input T).Adj v₁ v₂ →
        v₁.1.val ≤ v₂.1.val ∧
          Relation.ReachesExact (M.Step input) (v₂.1.val - v₁.1.val) v₁.2.cfg v₂.2.cfg := by
      intro v₁ v₂ h; induction h with
      | refl => exact ⟨le_rfl, by simp [Relation.reachesExact_zero]⟩
      | @tail w₁ w₂ _ hs ih =>
        have := ih.1; have := hs.1
        refine ⟨by omega, ?_⟩
        rw [show w₂.1.val - v₁.1.val = (w₁.1.val - v₁.1.val) + 1 by omega]
        exact (Relation.reachesExact_succ_right _ _ _ _).mpr ⟨w₁.2.cfg, ih.2, hs.2⟩
    rcases hproj (Digraph.reaches_iff.mp hr) with ⟨_, hex⟩; rw [Nat.sub_zero] at hex
    exact ⟨v.2.cfg, Relation.reachesWithin_iff.mpr ⟨v.1.val, Nat.le_of_lt_succ v.1.isLt, hex⟩, ha⟩

/-- Any space-`S` computation reaches any reachable configuration in at most
`|SpaceCfg| - 1` steps. -/
theorem deterministic_halting_time_le_card_spaceCfg [Fintype Γ] (M : MultiTapeTM k αΓ Γ)
    (input : List αΓ) (S : ℕ) {c : M.Cfg input}
    (hreach : Relation.ReflTransGen (M.StepWithinSpace input S) (M.initCfg input) c) :
    Relation.ReachesWithin (M.StepWithinSpace input S)
      (Fintype.card (M.SpaceCfg input S) - 1) (M.initCfg input) c := by
  rcases lift_spaceCfg M input S hreach (M.usesSpaceAtMost_initCfg S input) with ⟨hc, hrc⟩
  exact Relation.ReachesWithin.map (R := (M.configDigraph input S).Adj)
    (R' := M.StepWithinSpace input S) SpaceCfg.cfg (fun _ _ h ↦ h)
    ((Relation.reachesWithin_card_sub_one_iff_reflTransGen (M.initSpaceCfg input S) ⟨c,
      hc⟩).mpr hrc)

end MultiTapeTM

/-- Embed `Computability.SpaceTM` as a `1`-work-tape `MultiTapeTM` with configuration `RelIso`. -/
@[expose] def spaceTMToMultiTapeTM {αΓ : Type} (M : SpaceTM αΓ) : MultiTapeTM 1 αΓ M.W :=
  MultiTapeTM.mk M.Q M.qFin M.qDec M.q₀ M.accept M.reject M.disjoint_accept_reject
    fun q a w ↦ {t | M.trans q a (w 0) t.1 (t.2.1 0) t.2.2.1 (t.2.2.2 0)}

theorem spaceTMToMultiTapeTM_def {αΓ : Type} (M : SpaceTM αΓ) :
    spaceTMToMultiTapeTM M =
      MultiTapeTM.mk M.Q M.qFin M.qDec M.q₀ M.accept M.reject M.disjoint_accept_reject
        fun q a w ↦ {t | M.trans q a (w 0) t.1 (t.2.1 0) t.2.2.1 (t.2.2.2 0)} := rfl

@[simp] theorem spaceTMToMultiTapeTM_q₀ {αΓ : Type} (M : SpaceTM αΓ) :
    (spaceTMToMultiTapeTM M).q₀ = M.q₀ := rfl

@[simp] theorem spaceTMToMultiTapeTM_accept {αΓ : Type} (M : SpaceTM αΓ) :
    (spaceTMToMultiTapeTM M).accept = M.accept := rfl

@[simp] theorem spaceTMToMultiTapeTM_reject {αΓ : Type} (M : SpaceTM αΓ) :
    (spaceTMToMultiTapeTM M).reject = M.reject := rfl

@[simp] theorem spaceTMToMultiTapeTM_trans {αΓ : Type} (M : SpaceTM αΓ)
    (q : M.Q) (a : Option αΓ) (w : Fin 1 → Option M.W) (q' : M.Q) (w' : Fin 1 → Option M.W)
    (dIn : HeadMove) (dW : Fin 1 → HeadMove) :
    (spaceTMToMultiTapeTM M).trans q a w q' w' dIn dW ↔
      M.trans q a (w 0) q' (w' 0) dIn (dW 0) := Iff.rfl

/-- Explicit graph isomorphism between `M.configDigraph input S` and the embedded
`1`-work-tape `MultiTapeTM.configDigraph`. -/
def spaceTMConfigRelIso {αΓ : Type} (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ) :
    RelIso (M.configDigraph input S).Adj
      ((spaceTMToMultiTapeTM M).configDigraph input S).Adj where
  toFun c := ⟨⟨c.cfg.q, c.cfg.inPos, c.cfg.inPos_le, fun _ ↦ c.cfg.work, fun _ ↦ c.cfg.workPos⟩,
    fun _ ↦ SpaceTM.usesSpaceAtMost_iff.mp c.usesSpace⟩
  invFun c := ⟨⟨c.cfg.q, c.cfg.inPos, c.cfg.inPos_le, c.cfg.work 0, c.cfg.workPos 0⟩,
    SpaceTM.usesSpaceAtMost_iff.mpr (c.usesSpace 0)⟩
  left_inv _ := by apply SpaceTM.SpaceCfg.ext; apply SpaceTM.Cfg.ext <;> rfl
  right_inv _ := by
    apply MultiTapeTM.SpaceCfg.ext; apply MultiTapeTM.Cfg.ext; · rfl
    · rfl
    · funext i j; rw [Subsingleton.elim i 0]
    · funext i; rw [Subsingleton.elim i 0]
  map_rel_iff' := by
    intro c₁ c₂
    simp only [MultiTapeTM.configDigraph, SpaceTM.configDigraph_adj, MultiTapeTM.StepWithinSpace,
      SpaceTM.stepWithinSpace_iff, MultiTapeTM.Step, SpaceTM.step_iff,
      MultiTapeTM.UsesSpaceAtMost, SpaceTM.usesSpaceAtMost_iff, spaceTMToMultiTapeTM]
    exact ⟨fun ⟨h1, h2, hna, hnr, w', dIn, dW, htr, hin, hp, hw⟩ ↦
        ⟨h1 0, h2 0, hna, hnr, w' 0, dIn, dW 0, htr, hin, hp 0, hw 0⟩,
      fun ⟨h1, h2, hna, hnr, w', dIn, dW, htr, hin, hp, hw⟩ ↦
        ⟨fun _ ↦ h1, fun _ ↦ h2, hna, hnr, fun _ ↦ w', dIn, fun _ ↦ dW, htr, hin,
          fun _ ↦ hp, fun _ ↦ hw⟩⟩

@[simp] theorem spaceTMConfigRelIso_apply_cfg {αΓ : Type} (M : SpaceTM αΓ) (input : List αΓ)
    (S : ℕ) (c : M.SpaceCfg input S) :
    (spaceTMConfigRelIso M input S c).cfg =
      ⟨c.cfg.q, c.cfg.inPos, c.cfg.inPos_le, fun _ ↦ c.cfg.work, fun _ ↦ c.cfg.workPos⟩ := by
  rfl

@[simp] theorem spaceTMConfigRelIso_symm_apply_cfg {αΓ : Type} (M : SpaceTM αΓ)
    (input : List αΓ) (S : ℕ) (c : (spaceTMToMultiTapeTM M).SpaceCfg input S) :
    ((spaceTMConfigRelIso M input S).symm c).cfg =
      ⟨c.cfg.q, c.cfg.inPos, c.cfg.inPos_le, c.cfg.work 0, c.cfg.workPos 0⟩ := by rfl

theorem acceptsInSpace_spaceTMToMultiTapeTM_iff {αΓ : Type} (M : SpaceTM αΓ) (S : ℕ)
    (input : List αΓ) :
    (spaceTMToMultiTapeTM M).AcceptsInSpace S input ↔ M.AcceptsInSpace S input := by
  rw [MultiTapeTM.acceptsInSpace_iff_configDigraph_reaches,
    Digraph.acceptsInSpace_iff_configDigraph_reaches]
  let e := spaceTMConfigRelIso M input S
  have hinit : e (M.initSpaceCfg input S) = (spaceTMToMultiTapeTM M).initSpaceCfg input S := by
    apply MultiTapeTM.SpaceCfg.ext; apply MultiTapeTM.Cfg.ext
    · change (M.initSpaceCfg input S).cfg.q = M.q₀
      rw [SpaceTM.initSpaceCfg_cfg, SpaceTM.initCfg_q]
    · change (M.initSpaceCfg input S).cfg.inPos = 0
      rw [SpaceTM.initSpaceCfg_cfg, SpaceTM.initCfg_inPos]
    · funext i j; change (M.initSpaceCfg input S).cfg.work j = none
      rw [SpaceTM.initSpaceCfg_cfg, SpaceTM.initCfg_work]
    · funext i; change (M.initSpaceCfg input S).cfg.workPos = 0
      rw [SpaceTM.initSpaceCfg_cfg, SpaceTM.initCfg_workPos]
  exact ⟨fun ⟨c, hr, ha⟩ ↦ ⟨e.symm c, by
      have hr' := rtg_map e.symm (fun _ _ h ↦ (e.symm.map_rel_iff).mpr h)
        (Digraph.reaches_iff.mp hr)
      rw [← hinit, e.symm_apply_apply] at hr'; exact Digraph.reaches_iff.mpr hr', ha⟩,
    fun ⟨c, hr, ha⟩ ↦ ⟨e c, hinit ▸ Digraph.reaches_iff.mpr
      (rtg_map e (fun _ _ h ↦ (e.map_rel_iff).mpr h) (Digraph.reaches_iff.mp hr)), ha⟩⟩


/-! ### Section 2: Structured `MultiTapeProg` DSL and Determinism Compilation -/

/-- State of the input head and `k` two-way work tapes without control location. -/
@[ext] structure TapeState (k : ℕ) (αΓ : Type u) (Γ : Type v) (input : List αΓ) : Type v where
  /-- Current read-only input head position. -/
  inPos : ℕ
  /-- Upper bound ensuring `inPos ≤ input.length`. -/
  inPos_le : inPos ≤ input.length
  /-- Work-tape contents indexed by tape and integer coordinate. -/
  work : Fin k → ℤ → Option Γ
  /-- Work-head positions indexed by tape. -/
  workPos : Fin k → ℤ

/-- Deterministic local tape-transformation action reading scanned symbols. -/
abbrev TapeAction (k : ℕ) (αΓ : Type u) (Γ : Type v) :=
  Option αΓ → (Fin k → Option Γ) → (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove)

/-- Boolean guard condition reading scanned input and work-tape symbols. -/
abbrev TapeTest (k : ℕ) (αΓ : Type u) (Γ : Type v) := Option αΓ → (Fin k → Option Γ) → Bool

/-- Predicate asserting that `TapeState` `s` uses work space at most `S`. -/
@[expose] def TapeState.UsesSpace {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    (S : ℕ) (s : TapeState k αΓ Γ input) : Prop :=
  ∀ i : Fin k, |s.workPos i| ≤ (S : ℤ) ∧ ∀ j : ℤ, (S : ℤ) < |j| → s.work i j = none

theorem TapeState.usesSpace_def {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    (S : ℕ) (s : TapeState k αΓ Γ input) :
    s.UsesSpace S =
      (∀ i : Fin k, |s.workPos i| ≤ (S : ℤ) ∧ ∀ j : ℤ, (S : ℤ) < |j| → s.work i j = none) := rfl

theorem TapeState.usesSpace_iff {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    {S : ℕ} {s : TapeState k αΓ Γ input} :
    s.UsesSpace S ↔
      ∀ i : Fin k, |s.workPos i| ≤ (S : ℤ) ∧ ∀ j : ℤ, (S : ℤ) < |j| → s.work i j = none := Iff.rfl

/-- Apply a deterministic `TapeAction` to update a `TapeState` in place. -/
@[expose] def TapeState.apply {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    (f : TapeAction k αΓ Γ) (s : TapeState k αΓ Γ input) : TapeState k αΓ Γ input :=
  let r := f (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i))
  ⟨r.2.1.moveNat s.inPos input.length, HeadMove.moveNat_le s.inPos_le _,
    fun i ↦ Function.update (s.work i) (s.workPos i) (r.1 i),
    fun i ↦ s.workPos i + (r.2.2 i).toInt⟩

theorem TapeState.apply_def {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    (f : TapeAction k αΓ Γ) (s : TapeState k αΓ Γ input) :
    s.apply f =
      let r := f (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i))
      ⟨r.2.1.moveNat s.inPos input.length, HeadMove.moveNat_le s.inPos_le _,
        fun i ↦ Function.update (s.work i) (s.workPos i) (r.1 i),
        fun i ↦ s.workPos i + (r.2.2 i).toInt⟩ := rfl

@[simp] theorem TapeState.apply_inPos {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    (f : TapeAction k αΓ Γ) (s : TapeState k αΓ Γ input) :
    (s.apply f).inPos =
      (f (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i))).2.1.moveNat s.inPos input.length :=
  rfl

@[simp] theorem TapeState.apply_work {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    (f : TapeAction k αΓ Γ) (s : TapeState k αΓ Γ input) :
    (s.apply f).work = fun i ↦ Function.update (s.work i) (s.workPos i)
      ((f (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i))).1 i) := rfl

@[simp] theorem TapeState.apply_workPos {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    (f : TapeAction k αΓ Γ) (s : TapeState k αΓ Γ input) :
    (s.apply f).workPos = fun i ↦ s.workPos i +
      ((f (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i))).2.2 i).toInt := rfl

/-- Trivial tape action preserving all scanned symbols and leaving every head stationary. -/
@[expose] def TapeAction.noop {k : ℕ} {αΓ : Type u} {Γ : Type v} : TapeAction k αΓ Γ :=
  fun _ w ↦ (w, .stay, fun _ ↦ .stay)

theorem TapeAction.noop_def {k : ℕ} {αΓ : Type u} {Γ : Type v} :
    (TapeAction.noop : TapeAction k αΓ Γ) = fun _ w ↦ (w, .stay, fun _ ↦ .stay) := rfl

@[simp] theorem TapeAction.noop_apply {k : ℕ} {αΓ : Type u} {Γ : Type v}
    (a : Option αΓ) (w : Fin k → Option Γ) :
    (TapeAction.noop : TapeAction k αΓ Γ) a w = (w, .stay, fun _ ↦ .stay) := rfl

@[simp] theorem TapeState.apply_noop {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    (s : TapeState k αΓ Γ input) : s.apply TapeAction.noop = s := by
  apply TapeState.ext
  · simp
  · funext i j; simp
  · funext i; simp

/-- Structured control-flow DSL compiling directly into deterministic `MultiTapeTM`. -/
inductive MultiTapeProg (k : ℕ) (αΓ : Type u) (Γ : Type v) : Type (max u v) where
  | skip : MultiTapeProg k αΓ Γ
  | act (f : TapeAction k αΓ Γ) : MultiTapeProg k αΓ Γ
  | seq (p₁ p₂ : MultiTapeProg k αΓ Γ) : MultiTapeProg k αΓ Γ
  | ite (cond : TapeTest k αΓ Γ) (p₁ p₂ : MultiTapeProg k αΓ Γ) : MultiTapeProg k αΓ Γ
  | whileLoop (cond : TapeTest k αΓ Γ) (body : MultiTapeProg k αΓ Γ) : MultiTapeProg k αΓ Γ

namespace MultiTapeProg

variable {k : ℕ} {αΓ : Type u} {Γ : Type v}

/-- Finite control-location type induced recursively by program syntax `p`. -/
@[expose] def Loc : MultiTapeProg k αΓ Γ → Type
  | .skip => Empty
  | .act _ => Unit
  | .seq p₁ p₂ => p₁.Loc ⊕ p₂.Loc
  | .ite _ p₁ p₂ => Unit ⊕ (p₁.Loc ⊕ p₂.Loc)
  | .whileLoop _ b => Unit ⊕ b.Loc

instance instFintypeLoc : (p : MultiTapeProg k αΓ Γ) → Fintype p.Loc
  | .skip => inferInstanceAs (Fintype Empty)
  | .act _ => inferInstanceAs (Fintype Unit)
  | .seq p₁ p₂ => let _ := p₁.instFintypeLoc; let _ := p₂.instFintypeLoc
      inferInstanceAs (Fintype (p₁.Loc ⊕ p₂.Loc))
  | .ite _ p₁ p₂ => let _ := p₁.instFintypeLoc; let _ := p₂.instFintypeLoc
      inferInstanceAs (Fintype (Unit ⊕ (p₁.Loc ⊕ p₂.Loc)))
  | .whileLoop _ b => let _ := b.instFintypeLoc; inferInstanceAs (Fintype (Unit ⊕ b.Loc))

instance instDecidableEqLoc : (p : MultiTapeProg k αΓ Γ) → DecidableEq p.Loc
  | .skip => inferInstanceAs (DecidableEq Empty)
  | .act _ => inferInstanceAs (DecidableEq Unit)
  | .seq p₁ p₂ => let _ := p₁.instDecidableEqLoc; let _ := p₂.instDecidableEqLoc
      inferInstanceAs (DecidableEq (p₁.Loc ⊕ p₂.Loc))
  | .ite _ p₁ p₂ => let _ := p₁.instDecidableEqLoc; let _ := p₂.instDecidableEqLoc
      inferInstanceAs (DecidableEq (Unit ⊕ (p₁.Loc ⊕ p₂.Loc)))
  | .whileLoop _ b => let _ := b.instDecidableEqLoc; inferInstanceAs (DecidableEq (Unit ⊕ b.Loc))

/-- Optional entry control location of `p` (`none` iff `p` terminates immediately). -/
@[expose] def entry : (p : MultiTapeProg k αΓ Γ) → Option p.Loc
  | .skip => none
  | .act _ => some ()
  | .seq p₁ p₂ => match p₁.entry with | some q => some (Sum.inl q) | none => p₂.entry.map Sum.inr
  | .ite _ _ _ => some (Sum.inl ())
  | .whileLoop _ _ => some (Sum.inl ())

@[simp] theorem entry_skip : (skip (k := k) (αΓ := αΓ) (Γ := Γ)).entry = none := rfl

@[simp] theorem entry_act (f : TapeAction k αΓ Γ) : (act f).entry = some () := rfl

@[simp] theorem entry_seq (p₁ p₂ : MultiTapeProg k αΓ Γ) :
    (p₁.seq p₂).entry =
      match p₁.entry with | some q => some (Sum.inl q) | none => p₂.entry.map Sum.inr := rfl

@[simp] theorem entry_ite (cond : TapeTest k αΓ Γ) (p₁ p₂ : MultiTapeProg k αΓ Γ) :
    (ite cond p₁ p₂).entry = some (Sum.inl ()) := rfl

@[simp] theorem entry_whileLoop (cond : TapeTest k αΓ Γ) (body : MultiTapeProg k αΓ Γ) :
    (whileLoop cond body).entry = some (Sum.inl ()) := rfl

/-- Local deterministic transition at control location `loc` of `p` on scanned symbols. -/
@[expose] def stepLoc : (p : MultiTapeProg k αΓ Γ) → p.Loc → Option αΓ → (Fin k → Option Γ) →
    Option p.Loc × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove)
  | .skip, q, _, _ => Empty.elim q
  | .act f, (), a, w => (none, f a w)
  | .seq p₁ p₂, Sum.inl q₁, a, w =>
      let r := p₁.stepLoc q₁ a w
      (match r.1 with | some q₁' => some (Sum.inl q₁') | none => p₂.entry.map Sum.inr, r.2)
  | .seq _ p₂, Sum.inr q₂, a, w =>
      let r := p₂.stepLoc q₂ a w; (r.1.map Sum.inr, r.2)
  | .ite cond p₁ p₂, Sum.inl (), a, w =>
      (if cond a w then p₁.entry.map (Sum.inr ∘ Sum.inl) else p₂.entry.map (Sum.inr ∘ Sum.inr),
        TapeAction.noop a w)
  | .ite _ p₁ _, Sum.inr (Sum.inl q₁), a, w =>
      let r := p₁.stepLoc q₁ a w; (r.1.map (Sum.inr ∘ Sum.inl), r.2)
  | .ite _ _ p₂, Sum.inr (Sum.inr q₂), a, w =>
      let r := p₂.stepLoc q₂ a w; (r.1.map (Sum.inr ∘ Sum.inr), r.2)
  | .whileLoop cond b, Sum.inl (), a, w =>
      (if cond a w then match b.entry with | some q => some (Sum.inr q) | none => some (Sum.inl ())
        else none, TapeAction.noop a w)
  | .whileLoop _ b, Sum.inr q, a, w =>
      let r := b.stepLoc q a w
      (match r.1 with | some q' => some (Sum.inr q') | none => some (Sum.inl ()), r.2)

@[simp] theorem stepLoc_act (f : TapeAction k αΓ Γ) (a : Option αΓ) (w : Fin k → Option Γ) :
    (act f).stepLoc () a w = (none, f a w) := rfl

@[simp] theorem stepLoc_seq_inl (p₁ p₂ : MultiTapeProg k αΓ Γ) (q₁ : p₁.Loc)
    (a : Option αΓ) (w : Fin k → Option Γ) :
    (p₁.seq p₂).stepLoc (Sum.inl q₁) a w =
      let r := p₁.stepLoc q₁ a w
      (match r.1 with | some q₁' => some (Sum.inl q₁') | none => p₂.entry.map Sum.inr, r.2) := rfl

@[simp] theorem stepLoc_seq_inr (p₁ p₂ : MultiTapeProg k αΓ Γ) (q₂ : p₂.Loc)
    (a : Option αΓ) (w : Fin k → Option Γ) :
    (p₁.seq p₂).stepLoc (Sum.inr q₂) a w =
      let r := p₂.stepLoc q₂ a w; (r.1.map Sum.inr, r.2) := rfl

@[simp] theorem stepLoc_ite_inl (cond : TapeTest k αΓ Γ) (p₁ p₂ : MultiTapeProg k αΓ Γ)
    (a : Option αΓ) (w : Fin k → Option Γ) :
    (ite cond p₁ p₂).stepLoc (Sum.inl ()) a w =
      (if cond a w then p₁.entry.map (Sum.inr ∘ Sum.inl) else p₂.entry.map (Sum.inr ∘ Sum.inr),
        (w, .stay, fun _ ↦ .stay)) := rfl

@[simp] theorem stepLoc_ite_inr_inl (cond : TapeTest k αΓ Γ) (p₁ p₂ : MultiTapeProg k αΓ Γ)
    (q₁ : p₁.Loc) (a : Option αΓ) (w : Fin k → Option Γ) :
    (ite cond p₁ p₂).stepLoc (Sum.inr (Sum.inl q₁)) a w =
      let r := p₁.stepLoc q₁ a w; (r.1.map (Sum.inr ∘ Sum.inl), r.2) := rfl

@[simp] theorem stepLoc_ite_inr_inr (cond : TapeTest k αΓ Γ) (p₁ p₂ : MultiTapeProg k αΓ Γ)
    (q₂ : p₂.Loc) (a : Option αΓ) (w : Fin k → Option Γ) :
    (ite cond p₁ p₂).stepLoc (Sum.inr (Sum.inr q₂)) a w =
      let r := p₂.stepLoc q₂ a w; (r.1.map (Sum.inr ∘ Sum.inr), r.2) := rfl

@[simp] theorem stepLoc_whileLoop_inl (cond : TapeTest k αΓ Γ) (b : MultiTapeProg k αΓ Γ)
    (a : Option αΓ) (w : Fin k → Option Γ) :
    (whileLoop cond b).stepLoc (Sum.inl ()) a w =
      (if cond a w then
          (match b.entry with
            | some q => some (Sum.inr q)
            | none => some (Sum.inl ()) : Option (Unit ⊕ b.Loc))
        else none, (w, .stay, fun _ ↦ .stay)) := rfl

@[simp] theorem stepLoc_whileLoop_inr (cond : TapeTest k αΓ Γ) (b : MultiTapeProg k αΓ Γ)
    (q : b.Loc) (a : Option αΓ) (w : Fin k → Option Γ) :
    (whileLoop cond b).stepLoc (Sum.inr q) a w =
      let r := b.stepLoc q a w
      (match r.1 with | some q' => some (Sum.inr q') | none => some (Sum.inl ()), r.2) := rfl

/-- Compile a structured program `p` with halting predicate `acceptCond` into a `MultiTapeTM`. -/
@[expose] def toMultiTapeTM (p : MultiTapeProg k αΓ Γ) (acceptCond : TapeTest k αΓ Γ) :
    MultiTapeTM k αΓ Γ :=
  MultiTapeTM.ofDet (Option p.Loc ⊕ Bool) (Sum.inl p.entry) {Sum.inr true} {Sum.inr false}
    (by simp) fun q a w ↦ match q with
      | Sum.inl (some loc) => let r := p.stepLoc loc a w; (Sum.inl r.1, r.2)
      | Sum.inl none => (Sum.inr (acceptCond a w), TapeAction.noop a w)
      | Sum.inr b => (Sum.inr b, TapeAction.noop a w)

theorem toMultiTapeTM_def (p : MultiTapeProg k αΓ Γ) (acceptCond : TapeTest k αΓ Γ) :
    p.toMultiTapeTM acceptCond =
      MultiTapeTM.ofDet (Option p.Loc ⊕ Bool) (Sum.inl p.entry) {Sum.inr true} {Sum.inr false}
        (by simp) fun q a w ↦ match q with
          | Sum.inl (some loc) => let r := p.stepLoc loc a w; (Sum.inl r.1, r.2)
          | Sum.inl none => (Sum.inr (acceptCond a w), TapeAction.noop a w)
          | Sum.inr b => (Sum.inr b, TapeAction.noop a w) := rfl

@[simp] theorem toMultiTapeTM_q₀ (p : MultiTapeProg k αΓ Γ) (acceptCond : TapeTest k αΓ Γ) :
    (p.toMultiTapeTM acceptCond).q₀ = Sum.inl p.entry := rfl

@[simp] theorem toMultiTapeTM_accept (p : MultiTapeProg k αΓ Γ) (acceptCond : TapeTest k αΓ Γ) :
    (p.toMultiTapeTM acceptCond).accept = {Sum.inr true} := rfl

@[simp] theorem toMultiTapeTM_reject (p : MultiTapeProg k αΓ Γ) (acceptCond : TapeTest k αΓ Γ) :
    (p.toMultiTapeTM acceptCond).reject = {Sum.inr false} := rfl

@[simp] theorem toMultiTapeTM_trans_inl_some (p : MultiTapeProg k αΓ Γ)
    (acceptCond : TapeTest k αΓ Γ) (loc : p.Loc) (a : Option αΓ) (w : Fin k → Option Γ)
    (q' : Option p.Loc ⊕ Bool) (w' : Fin k → Option Γ) (dIn : HeadMove)
    (dW : Fin k → HeadMove) :
    (p.toMultiTapeTM acceptCond).trans (Sum.inl (some loc)) a w q' w' dIn dW ↔
      (Sum.inl (p.stepLoc loc a w).1, (p.stepLoc loc a w).2) = (q', w', dIn, dW) := Iff.rfl

@[simp] theorem toMultiTapeTM_trans_inl_none (p : MultiTapeProg k αΓ Γ)
    (acceptCond : TapeTest k αΓ Γ) (a : Option αΓ) (w : Fin k → Option Γ)
    (q' : Option p.Loc ⊕ Bool) (w' : Fin k → Option Γ) (dIn : HeadMove)
    (dW : Fin k → HeadMove) :
    (p.toMultiTapeTM acceptCond).trans (Sum.inl none) a w q' w' dIn dW ↔
      (Sum.inr (acceptCond a w), w, .stay, fun _ ↦ .stay) = (q', w', dIn, dW) := Iff.rfl

@[simp] theorem toMultiTapeTM_trans_inr (p : MultiTapeProg k αΓ Γ)
    (acceptCond : TapeTest k αΓ Γ) (b : Bool) (a : Option αΓ) (w : Fin k → Option Γ)
    (q' : Option p.Loc ⊕ Bool) (w' : Fin k → Option Γ) (dIn : HeadMove)
    (dW : Fin k → HeadMove) :
    (p.toMultiTapeTM acceptCond).trans (Sum.inr b) a w q' w' dIn dW ↔
      (Sum.inr b, w, .stay, fun _ ↦ .stay) = (q', w', dIn, dW) := Iff.rfl

/-- Single space-bounded operational step of a `MultiTapeProg`. -/
@[expose] def StepWithin (p : MultiTapeProg k αΓ Γ) (input : List αΓ) (bound : ℕ)
    (st₁ st₂ : Option p.Loc × TapeState k αΓ Γ input) : Prop :=
  st₁.2.UsesSpace bound ∧ st₂.2.UsesSpace bound ∧
    ∃ loc, st₁.1 = some loc ∧
      let r := p.stepLoc loc (input[st₁.2.inPos]?) (fun i ↦ st₁.2.work i (st₁.2.workPos i))
      st₂ = (r.1, ⟨r.2.2.1.moveNat st₁.2.inPos input.length, HeadMove.moveNat_le st₁.2.inPos_le _,
        fun i ↦ Function.update (st₁.2.work i) (st₁.2.workPos i) (r.2.1 i),
        fun i ↦ st₁.2.workPos i + (r.2.2.2 i).toInt⟩)

theorem stepWithin_def (p : MultiTapeProg k αΓ Γ) (input : List αΓ) (bound : ℕ)
    (st₁ st₂ : Option p.Loc × TapeState k αΓ Γ input) :
    p.StepWithin input bound st₁ st₂ =
      (st₁.2.UsesSpace bound ∧ st₂.2.UsesSpace bound ∧
        ∃ loc, st₁.1 = some loc ∧
          let r := p.stepLoc loc (input[st₁.2.inPos]?) (fun i ↦ st₁.2.work i (st₁.2.workPos i))
          st₂ = (r.1, ⟨r.2.2.1.moveNat st₁.2.inPos input.length,
            HeadMove.moveNat_le st₁.2.inPos_le _,
            fun i ↦ Function.update (st₁.2.work i) (st₁.2.workPos i) (r.2.1 i),
            fun i ↦ st₁.2.workPos i + (r.2.2.2 i).toInt⟩)) := rfl

theorem stepWithin_iff {p : MultiTapeProg k αΓ Γ} {input : List αΓ} {bound : ℕ}
    {st₁ st₂ : Option p.Loc × TapeState k αΓ Γ input} :
    p.StepWithin input bound st₁ st₂ ↔
      st₁.2.UsesSpace bound ∧ st₂.2.UsesSpace bound ∧
        ∃ loc, st₁.1 = some loc ∧
          let r := p.stepLoc loc (input[st₁.2.inPos]?) (fun i ↦ st₁.2.work i (st₁.2.workPos i))
          st₂ = (r.1, ⟨r.2.2.1.moveNat st₁.2.inPos input.length,
            HeadMove.moveNat_le st₁.2.inPos_le _,
            fun i ↦ Function.update (st₁.2.work i) (st₁.2.workPos i) (r.2.1 i),
            fun i ↦ st₁.2.workPos i + (r.2.2.2 i).toInt⟩) := Iff.rfl

/-- Verified execution relation for `MultiTapeProg` via `Relation.ReachesExact`. -/
@[expose] def Exec (p : MultiTapeProg k αΓ Γ) (input : List αΓ)
    (s₁ s₂ : TapeState k αΓ Γ input) (steps bound : ℕ) : Prop :=
  Relation.ReachesExact (p.StepWithin input bound) steps (p.entry, s₁) (none, s₂)

theorem exec_def (p : MultiTapeProg k αΓ Γ) (input : List αΓ)
    (s₁ s₂ : TapeState k αΓ Γ input) (steps bound : ℕ) :
    p.Exec input s₁ s₂ steps bound =
      Relation.ReachesExact (p.StepWithin input bound) steps (p.entry, s₁) (none, s₂) := rfl

theorem exec_iff {p : MultiTapeProg k αΓ Γ} {input : List αΓ}
    {s₁ s₂ : TapeState k αΓ Γ input} {steps bound : ℕ} :
    p.Exec input s₁ s₂ steps bound ↔
      Relation.ReachesExact (p.StepWithin input bound) steps (p.entry, s₁) (none, s₂) := Iff.rfl

private lemma exec_map {p q : MultiTapeProg k αΓ Γ} {input : List αΓ} {steps bound : ℕ}
    (emb : p.Loc → q.Loc) (exitLoc : Option q.Loc)
    (hstep : ∀ loc a w, q.stepLoc (emb loc) a w =
      let r := p.stepLoc loc a w
      (match r.1 with | some l' => some (emb l') | none => exitLoc, r.2))
    {s₁ s₂ : TapeState k αΓ Γ input} (he : p.Exec input s₁ s₂ steps bound) :
    Relation.ReachesExact (q.StepWithin input bound) steps
      (match p.entry with | some l => some (emb l) | none => exitLoc, s₁) (exitLoc, s₂) :=
  he.map (fun st ↦ (match st.1 with | some l => some (emb l) | none => exitLoc, st.2))
    (fun _ _ ⟨h1, h2, loc, hloc, hst⟩ ↦
      ⟨h1, h2, emb loc, by rw [hloc], by subst hst; simp only [hstep]⟩)

theorem Exec.skip {input : List αΓ} {s : TapeState k αΓ Γ input} {bound : ℕ} :
    (MultiTapeProg.skip (k := k)).Exec input s s 0 bound :=
  (Relation.reachesExact_zero _ _ _).mpr rfl

theorem Exec.act {f : TapeAction k αΓ Γ} {input : List αΓ} {s : TapeState k αΓ Γ input}
    {bound : ℕ} (hs : s.UsesSpace bound) (hs' : (s.apply f).UsesSpace bound) :
    (MultiTapeProg.act f).Exec input s (s.apply f) 1 bound :=
  (Relation.reachesExact_one _ _ _).mpr ⟨hs, hs', (), rfl, rfl⟩

theorem Exec.seq {p₁ p₂ : MultiTapeProg k αΓ Γ} {input : List αΓ}
    {s₁ s₂ s₃ : TapeState k αΓ Γ input} {t₁ t₂ bound : ℕ}
    (h₁ : p₁.Exec input s₁ s₂ t₁ bound) (h₂ : p₂.Exec input s₂ s₃ t₂ bound) :
    (p₁.seq p₂).Exec input s₁ s₃ (t₁ + t₂) bound := by
  have he₁ := exec_map (q := p₁.seq p₂) (fun l : p₁.Loc ↦ (Sum.inl l : (p₁.seq p₂).Loc))
    (match p₂.entry with | some l => some (Sum.inr l) | none => none)
    (fun loc a w ↦ by
      simp only [stepLoc]; cases (p₁.stepLoc loc a w).1 <;> cases p₂.entry <;> rfl) h₁
  have he₂ := exec_map (q := p₁.seq p₂) (fun l : p₂.Loc ↦ (Sum.inr l : (p₁.seq p₂).Loc)) none
    (fun loc a w ↦ by simp only [stepLoc]; cases (p₂.stepLoc loc a w).1 <;> rfl) h₂
  have hentry : (p₁.seq p₂).entry = match p₁.entry with
      | some l => some (Sum.inl l)
      | none => match p₂.entry with | some l => some (Sum.inr l) | none => none := by
    simp only [entry]; cases p₁.entry <;> cases p₂.entry <;> rfl
  rw [Exec, hentry]; exact he₁.trans he₂

theorem Exec.ite_true {cond : TapeTest k αΓ Γ} {p₁ p₂ : MultiTapeProg k αΓ Γ} {input : List αΓ}
    {s₁ s₂ : TapeState k αΓ Γ input} {steps bound : ℕ} (hs : s₁.UsesSpace bound)
    (hc : cond (input[s₁.inPos]?) (fun i ↦ s₁.work i (s₁.workPos i)) = true)
    (h₁ : p₁.Exec input s₁ s₂ steps bound) :
    (MultiTapeProg.ite cond p₁ p₂).Exec input s₁ s₂ (steps + 1) bound :=
  Relation.ReachesExact.head
    ⟨hs, hs, Sum.inl (), rfl, by
      simp only [stepLoc, hc, ↓reduceIte]
      exact Prod.ext (by dsimp only; cases p₁.entry <;> rfl) (TapeState.apply_noop s₁).symm⟩
    (exec_map (q := MultiTapeProg.ite cond p₁ p₂)
      (fun l : p₁.Loc ↦ (Sum.inr (Sum.inl l) : (MultiTapeProg.ite cond p₁ p₂).Loc)) none
      (fun loc a w ↦ by simp only [stepLoc]; cases (p₁.stepLoc loc a w).1 <;> rfl) h₁)

theorem Exec.ite_false {cond : TapeTest k αΓ Γ} {p₁ p₂ : MultiTapeProg k αΓ Γ} {input : List αΓ}
    {s₁ s₂ : TapeState k αΓ Γ input} {steps bound : ℕ} (hs : s₁.UsesSpace bound)
    (hc : cond (input[s₁.inPos]?) (fun i ↦ s₁.work i (s₁.workPos i)) = false)
    (h₂ : p₂.Exec input s₁ s₂ steps bound) :
    (MultiTapeProg.ite cond p₁ p₂).Exec input s₁ s₂ (steps + 1) bound :=
  Relation.ReachesExact.head
    ⟨hs, hs, Sum.inl (), rfl, by
      simp only [stepLoc, hc, Bool.false_eq_true, ↓reduceIte]
      exact Prod.ext (by dsimp only; cases p₂.entry <;> rfl) (TapeState.apply_noop s₁).symm⟩
    (exec_map (q := MultiTapeProg.ite cond p₁ p₂)
      (fun l : p₂.Loc ↦ (Sum.inr (Sum.inr l) : (MultiTapeProg.ite cond p₁ p₂).Loc)) none
      (fun loc a w ↦ by simp only [stepLoc]; cases (p₂.stepLoc loc a w).1 <;> rfl) h₂)

theorem Exec.while_false {cond : TapeTest k αΓ Γ} {body : MultiTapeProg k αΓ Γ} {input : List αΓ}
    {s : TapeState k αΓ Γ input} {bound : ℕ} (hs : s.UsesSpace bound)
    (hc : cond (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i)) = false) :
    (MultiTapeProg.whileLoop cond body).Exec input s s 1 bound :=
  (Relation.reachesExact_one _ _ _).mpr ⟨hs, hs, Sum.inl (), rfl, by
    simp only [stepLoc, hc, Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext rfl (TapeState.apply_noop s).symm⟩

theorem Exec.while_true {cond : TapeTest k αΓ Γ} {body : MultiTapeProg k αΓ Γ} {input : List αΓ}
    {s₁ s₂ s₃ : TapeState k αΓ Γ input} {t₁ t₂ bound : ℕ} (hs : s₁.UsesSpace bound)
    (hc : cond (input[s₁.inPos]?) (fun i ↦ s₁.work i (s₁.workPos i)) = true)
    (hb : body.Exec input s₁ s₂ t₁ bound)
    (hl : (MultiTapeProg.whileLoop cond body).Exec input s₂ s₃ t₂ bound) :
    (MultiTapeProg.whileLoop cond body).Exec input s₁ s₃ (t₁ + t₂ + 1) bound := by
  have h1 : (MultiTapeProg.whileLoop cond body).StepWithin input bound
      ((MultiTapeProg.whileLoop cond body).entry, s₁)
      (match body.entry with | some l => some (Sum.inr l) | none => some (Sum.inl ()), s₁) :=
    ⟨hs, hs, Sum.inl (), rfl, by
      simp only [stepLoc, hc, ↓reduceIte]; exact Prod.ext rfl (TapeState.apply_noop s₁).symm⟩
  have h2 := exec_map (q := MultiTapeProg.whileLoop cond body)
    (fun l : body.Loc ↦ (Sum.inr l : (MultiTapeProg.whileLoop cond body).Loc))
    (some (Sum.inl ())) (fun _ _ _ ↦ rfl) hb
  exact Relation.ReachesExact.head h1 (h2.trans hl)

/-- Soundness of `MultiTapeProg.toMultiTapeTM`. -/
theorem Exec.toMultiTapeTM {p : MultiTapeProg k αΓ Γ} {acceptCond : TapeTest k αΓ Γ}
    {input : List αΓ} {s : TapeState k αΓ Γ input} {steps bound : ℕ} (hs : s.UsesSpace bound)
    (he : p.Exec input ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩ s steps bound) :
    let M := p.toMultiTapeTM acceptCond
    let b := acceptCond (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i))
    ∃ c : M.Cfg input, c.q = Sum.inr b ∧
      Relation.ReachesExact (M.StepWithinSpace input bound) (steps + 1) (M.initCfg input) c := by
  let M := p.toMultiTapeTM acceptCond
  let toCfg : Option p.Loc × TapeState k αΓ Γ input → M.Cfg input :=
    fun st ↦ ⟨Sum.inl st.1, st.2.inPos, st.2.inPos_le, st.2.work, st.2.workPos⟩
  have hrun : Relation.ReachesExact (M.StepWithinSpace input bound) steps
      (M.initCfg input) (toCfg (none, s)) :=
    he.map toCfg (fun _ _ ⟨h1, h2, loc, hloc, hst⟩ ↦ by
      subst hst; refine ⟨h1, h2, by rintro ⟨⟩, by rintro ⟨⟩, _, _, _, ?_, rfl, fun _ ↦ rfl,
        fun _ ↦ rfl⟩
      simp only [toCfg, hloc]; rfl)
  let b := acceptCond (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i))
  refine ⟨⟨Sum.inr b, s.inPos, s.inPos_le, s.work, s.workPos⟩, rfl, hrun.tail ?_⟩
  exact ⟨hs, hs, by rintro ⟨⟩, by rintro ⟨⟩, fun i ↦ s.work i (s.workPos i), .stay,
    fun _ ↦ .stay, rfl, by simp [toCfg], fun _ ↦ by simp [toCfg], fun _ ↦ by simp [toCfg]⟩

end MultiTapeProg


end PaperLib.Computability.SchaeferHolantKernel
