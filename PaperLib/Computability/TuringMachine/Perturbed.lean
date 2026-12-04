module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Relation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Space- and Time-Perturbed Bi-Infinite Turing Machines

This module develops a paper-independent theory of bi-infinite tape Turing machines under spatial
and temporal perturbations, finite radius-`n` window abstractions, and trajectory-length languages
associated with polynomial-time metrics, all under standard Lean axioms:

1. **Three-way head directions** (`Turing.Dir3`, `Turing.Dir3.toInt`, `Turing.Dir3.equivFin3`).
2. **Bi-infinite tape Turing machines** (`Turing.BiInfiniteTM`,
   `Turing.BiInfiniteTM.IsDeterministic`, `Turing.BiInfiniteTM.Cfg`,
   `Turing.BiInfiniteTM.initTape`, `Turing.BiInfiniteTM.initCfg`,
   `Turing.BiInfiniteTM.applyMove`, `Turing.BiInfiniteTM.Step`, `Turing.BiInfiniteTM.Reaches`,
   `Turing.BiInfiniteTM.Accepts`, `Turing.BiInfiniteTM.Rejects`,
   `Turing.BiInfiniteTM.acceptedLang`, `Turing.BiInfiniteTM.rejectedLang`,
   `Turing.BiInfiniteTM.AlwaysHalts`).
3. **Space-perturbed Turing machines** (`Turing.BiInfiniteTM.PerturbOutside`,
   `Turing.BiInfiniteTM.SpacePerturbedStep`, `Turing.BiInfiniteTM.SpacePerturbedReaches`,
   `Turing.BiInfiniteTM.spacePerturbedLang`, `Turing.BiInfiniteTM.omegaSpacePerturbedLang`,
   `Turing.BiInfiniteTM.funSpacePerturbedLang`), monotonicity, and always-halting robustness
   (`Turing.BiInfiniteTM.IsDeterministic.omegaSpacePerturbedLang_eq_acceptedLang`).
4. **Finite radius-`n` window abstractions** (`Turing.BiInfiniteTM.WindowCfg`,
   `Turing.BiInfiniteTM.card_windowCfg`, `Turing.BiInfiniteTM.windowProj`,
   `Turing.BiInfiniteTM.windowLift`, `Turing.BiInfiniteTM.windowDigraph`,
   `Turing.BiInfiniteTM.windowDigraph_adj_iff`,
   `Turing.BiInfiniteTM.spacePerturbedAccepts_iff_windowDigraph_reaches`,
   `Turing.BiInfiniteTM.mem_spacePerturbedLang_congr_take`).
5. **Time-perturbed Turing machines and time-metric distances**
   (`Turing.BiInfiniteTM.TimePerturbedStep`, `Turing.BiInfiniteTM.TimePerturbedReaches`,
   `Turing.BiInfiniteTM.timePerturbedLang`, `Turing.BiInfiniteTM.omegaTimePerturbedLang`,
   `Turing.BiInfiniteTM.funTimePerturbedLang`,
   `Turing.BiInfiniteTM.IsDeterministic.omegaTimePerturbedLang_eq_acceptedLang`,
   `Turing.BiInfiniteTM.IsTimeMetric`, `Turing.BiInfiniteTM.trajLength`,
   `Turing.BiInfiniteTM.IsRun`, `Turing.BiInfiniteTM.lengthLang`,
   `Turing.BiInfiniteTM.funLengthLang`).
6. **Non-vacuity witnesses** (`Turing.headTrueTM`, `Turing.rightScanTrueTM`).
-/

public section

namespace Turing

universe u v

/-! ### Internal exact step-count relation -/

private inductive StepN {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | zero (a : α) : StepN R 0 a a
  | succ {k : ℕ} {a b c : α} : StepN R k a b → R b c → StepN R (k + 1) a c

private theorem stepN_split {α : Type*} {R : α → α → Prop} {k₁ k₂ : ℕ} {a c : α}
    (h : StepN R (k₁ + k₂) a c) : ∃ b, StepN R k₁ a b ∧ StepN R k₂ b c := by
  induction k₂ generalizing c with
  | zero => exact ⟨c, h, StepN.zero c⟩
  | succ k₂ ih =>
    cases h with
    | succ hprev hstep =>
      obtain ⟨b, hb₁, hb₂⟩ := ih hprev
      exact ⟨b, hb₁, StepN.succ hb₂ hstep⟩

private theorem stepN_to_reflTransGen {α : Type*} {R : α → α → Prop} {k : ℕ} {a b : α}
    (h : StepN R k a b) : Relation.ReflTransGen R a b := by
  induction h with
  | zero => exact Relation.ReflTransGen.refl
  | succ _ hstep ih => exact Relation.ReflTransGen.tail ih hstep

private theorem reflTransGen_to_stepN {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) : ∃ k, StepN R k a b := by
  induction h with
  | refl => exact ⟨0, StepN.zero a⟩
  | tail _ hstep ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, StepN.succ hk hstep⟩

private theorem stepN_unique_of_functional {α : Type*} {R : α → α → Prop}
    {k : ℕ} {a b₁ b₂ : α} (h₁ : StepN R k a b₁) (h₂ : StepN R k a b₂)
    (hfun : ∀ x y₁ y₂, R x y₁ → R x y₂ → y₁ = y₂) : b₁ = b₂ := by
  induction k generalizing b₁ b₂ with
  | zero => cases h₁; cases h₂; rfl
  | succ k ih =>
    cases h₁ with
    | succ h₁' hs₁ =>
      cases h₂ with
      | succ h₂' hs₂ =>
        have hmid := ih h₁' h₂'
        subst hmid
        exact hfun _ _ _ hs₁ hs₂

/-! ### Section 1: Three-way head direction -/

section Dir3

/-- Three-way tape head direction: move left, stay in place, or move right. -/
inductive Dir3 : Type
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Explicit equivalence between `Dir3` and `Fin 3`. -/
def Dir3.equivFin3 : Dir3 ≃ Fin 3 where
  toFun
    | .left => 0
    | .stay => 1
    | .right => 2
  invFun
    | ⟨0, _⟩ => .left
    | ⟨1, _⟩ => .stay
    | ⟨2, _⟩ => .right
  left_inv d := by cases d <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Evaluation of `Dir3.equivFin3` on `.left`. -/
@[simp, grind =] theorem Dir3.equivFin3_left : Dir3.equivFin3 .left = 0 := by rfl

/-- Evaluation of `Dir3.equivFin3` on `.stay`. -/
@[simp, grind =] theorem Dir3.equivFin3_stay : Dir3.equivFin3 .stay = 1 := by rfl

/-- Evaluation of `Dir3.equivFin3` on `.right`. -/
@[simp, grind =] theorem Dir3.equivFin3_right : Dir3.equivFin3 .right = 2 := by rfl

/-- Inverse evaluation of `Dir3.equivFin3` on `0`. -/
@[simp, grind =] theorem Dir3.equivFin3_symm_zero : Dir3.equivFin3.symm 0 = .left := by rfl

/-- Inverse evaluation of `Dir3.equivFin3` on `1`. -/
@[simp, grind =] theorem Dir3.equivFin3_symm_one : Dir3.equivFin3.symm 1 = .stay := by rfl

/-- Inverse evaluation of `Dir3.equivFin3` on `2`. -/
@[simp, grind =] theorem Dir3.equivFin3_symm_two : Dir3.equivFin3.symm 2 = .right := by rfl

/-- Canonical `Fintype` instance on `Dir3`. -/
instance instFintypeDir3 : Fintype Dir3 := Fintype.ofEquiv (Fin 3) Dir3.equivFin3.symm

/-- `Dir3` has cardinality `3`. -/
@[simp] theorem Dir3.card_eq : Fintype.card Dir3 = 3 := by
  simpa using Fintype.card_congr Dir3.equivFin3

/-- Signed integer displacement of a head direction (`-1`, `0`, or `1`). -/
def Dir3.toInt : Dir3 → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- Definitional unfolding of `Dir3.toInt`. -/
theorem Dir3.toInt_def :
    Dir3.toInt = fun d ↦ match d with | .left => -1 | .stay => 0 | .right => 1 := by rfl

/-- Integer displacement of `Dir3.left` is `-1`. -/
@[simp, grind =] theorem Dir3.toInt_left : Dir3.left.toInt = -1 := by rfl

/-- Integer displacement of `Dir3.stay` is `0`. -/
@[simp, grind =] theorem Dir3.toInt_stay : Dir3.stay.toInt = 0 := by rfl

/-- Integer displacement of `Dir3.right` is `1`. -/
@[simp, grind =] theorem Dir3.toInt_right : Dir3.right.toInt = 1 := by rfl

/-- Every head direction has displacement of absolute value at most `1`. -/
theorem Dir3.abs_toInt_le_one (d : Dir3) : |d.toInt| ≤ 1 := by cases d <;> simp

end Dir3

/-! ### Section 2: Bi-infinite tape Turing machines -/

section BiInfiniteTM

/-- A (possibly nondeterministic) single-tape bi-infinite Turing machine with disjoint,
transition-closed accepting and rejecting state sets. Tape cells carry `Option Γ`, where `none`
denotes the blank symbol and `some a` denotes an alphabet symbol. -/
structure BiInfiniteTM (Γ : Type u) (Q : Type v) where
  /-- Initial control state. -/
  init : Q
  /-- Set of accepting control states. -/
  accept : Set Q
  /-- Set of rejecting control states. -/
  reject : Set Q
  /-- Accepting and rejecting state sets are disjoint. -/
  disjoint_accept_reject : Disjoint accept reject
  /-- Transition relation `(q, read, q', write, dir)`. -/
  trans : Q → Option Γ → Q → Option Γ → Dir3 → Prop
  /-- Accepting states are closed under transitions. -/
  accept_closed : ∀ q a q' b d, trans q a q' b d → q ∈ accept → q' ∈ accept
  /-- Rejecting states are closed under transitions. -/
  reject_closed : ∀ q a q' b d, trans q a q' b d → q ∈ reject → q' ∈ reject

namespace BiInfiniteTM

variable {Γ : Type u} {Q : Type v}

/-- A bi-infinite Turing machine is deterministic if each `(state, symbol)` pair admits at most
one outgoing transition `(q', b, d)`. -/
def IsDeterministic (M : BiInfiniteTM Γ Q) : Prop :=
  ∀ q a q₁ b₁ d₁ q₂ b₂ d₂,
    M.trans q a q₁ b₁ d₁ → M.trans q a q₂ b₂ d₂ → q₁ = q₂ ∧ b₁ = b₂ ∧ d₁ = d₂

/-- Definitional unfolding of `BiInfiniteTM.IsDeterministic`. -/
theorem isDeterministic_def (M : BiInfiniteTM Γ Q) :
    M.IsDeterministic = ∀ q a q₁ b₁ d₁ q₂ b₂ d₂,
      M.trans q a q₁ b₁ d₁ → M.trans q a q₂ b₂ d₂ → q₁ = q₂ ∧ b₁ = b₂ ∧ d₁ = d₂ := by rfl

/-- Characterization of `BiInfiniteTM.IsDeterministic`. -/
theorem isDeterministic_iff (M : BiInfiniteTM Γ Q) :
    M.IsDeterministic ↔ ∀ q a q₁ b₁ d₁ q₂ b₂ d₂,
      M.trans q a q₁ b₁ d₁ → M.trans q a q₂ b₂ d₂ → q₁ = q₂ ∧ b₁ = b₂ ∧ d₁ = d₂ := by
  exact Iff.rfl

/-- Head-centered configuration of a bi-infinite Turing machine: the head is at cell `0`. -/
@[ext]
structure Cfg (Γ : Type u) (Q : Type v) where
  /-- Current control state. -/
  state : Q
  /-- Head-centered tape contents (`tape 0` is under the head). -/
  tape : ℤ → Option Γ

/-- Initial bi-infinite tape for `w : List Γ`: `w[i]` at `0 ≤ i < w.length`, blank elsewhere. -/
def initTape (w : List Γ) : ℤ → Option Γ := fun i ↦ if 0 ≤ i then w[i.toNat]? else none

/-- Definitional unfolding of `BiInfiniteTM.initTape`. -/
theorem initTape_def (w : List Γ) :
    initTape w = fun i ↦ if 0 ≤ i then w[i.toNat]? else none := by rfl

/-- Pointwise evaluation of `BiInfiniteTM.initTape`. -/
@[simp, grind =] theorem initTape_apply (w : List Γ) (i : ℤ) :
    initTape w i = if 0 ≤ i then w[i.toNat]? else none := by rfl

/-- Initial configuration of `M` on input word `w`. -/
def initCfg (M : BiInfiniteTM Γ Q) (w : List Γ) : Cfg Γ Q := ⟨M.init, initTape w⟩

/-- Definitional unfolding of `BiInfiniteTM.initCfg`. -/
theorem initCfg_def (M : BiInfiniteTM Γ Q) (w : List Γ) :
    M.initCfg w = ⟨M.init, initTape w⟩ := by rfl

/-- Control state of `M.initCfg w`. -/
@[simp, grind =] theorem initCfg_state (M : BiInfiniteTM Γ Q) (w : List Γ) :
    (M.initCfg w).state = M.init := by rfl

/-- Tape of `M.initCfg w`. -/
@[simp, grind =] theorem initCfg_tape (M : BiInfiniteTM Γ Q) (w : List Γ) :
    (M.initCfg w).tape = initTape w := by rfl

/-- Write `b` at cell `0` of head-centered tape `t`, then shift indices by `d.toInt`. -/
def applyMove (b : Option Γ) (d : Dir3) (t : ℤ → Option Γ) : ℤ → Option Γ :=
  fun i ↦ Function.update t 0 b (i + d.toInt)

/-- Definitional unfolding of `BiInfiniteTM.applyMove`. -/
theorem applyMove_def (b : Option Γ) (d : Dir3) (t : ℤ → Option Γ) :
    applyMove b d t = fun i ↦ Function.update t 0 b (i + d.toInt) := by rfl

/-- Pointwise evaluation of `BiInfiniteTM.applyMove`. -/
@[simp, grind =] theorem applyMove_apply (b : Option Γ) (d : Dir3) (t : ℤ → Option Γ) (i : ℤ) :
    applyMove b d t i = Function.update t 0 b (i + d.toInt) := by rfl

/-- Single exact computation step of `M`. -/
def Step (M : BiInfiniteTM Γ Q) (C C' : Cfg Γ Q) : Prop :=
  ∃ q' b d, M.trans C.state (C.tape 0) q' b d ∧ C'.state = q' ∧ C'.tape = applyMove b d C.tape

/-- Definitional unfolding of `BiInfiniteTM.Step`. -/
theorem step_def (M : BiInfiniteTM Γ Q) (C C' : Cfg Γ Q) :
    M.Step C C' = ∃ q' b d,
      M.trans C.state (C.tape 0) q' b d ∧ C'.state = q' ∧ C'.tape = applyMove b d C.tape := by rfl

/-- Characterization of `BiInfiniteTM.Step`. -/
theorem step_iff (M : BiInfiniteTM Γ Q) (C C' : Cfg Γ Q) :
    M.Step C C' ↔ ∃ q' b d,
      M.trans C.state (C.tape 0) q' b d ∧ C'.state = q' ∧ C'.tape = applyMove b d C.tape := by
  exact Iff.rfl

/-- For a deterministic machine, each configuration has at most one successor under `Step`. -/
theorem IsDeterministic.step_unique {M : BiInfiniteTM Γ Q} (hdet : M.IsDeterministic)
    {C C₁ C₂ : Cfg Γ Q} (h₁ : M.Step C C₁) (h₂ : M.Step C C₂) : C₁ = C₂ := by
  rcases h₁ with ⟨q₁, b₁, d₁, ht₁, hs₁, hp₁⟩
  rcases h₂ with ⟨q₂, b₂, d₂, ht₂, hs₂, hp₂⟩
  obtain ⟨hq, hb, hd⟩ := hdet _ _ _ _ _ _ _ _ ht₁ ht₂
  exact Cfg.ext (by rw [hs₁, hs₂, hq]) (by rw [hp₁, hp₂, hb, hd])

private theorem step_accept_closed {M : BiInfiniteTM Γ Q} {C C' : Cfg Γ Q}
    (h : M.Step C C') (hacc : C.state ∈ M.accept) : C'.state ∈ M.accept := by
  rcases h with ⟨q', b, d, ht, hs, _⟩
  rw [hs]; exact M.accept_closed _ _ _ _ _ ht hacc

private theorem step_reject_closed {M : BiInfiniteTM Γ Q} {C C' : Cfg Γ Q}
    (h : M.Step C C') (hrej : C.state ∈ M.reject) : C'.state ∈ M.reject := by
  rcases h with ⟨q', b, d, ht, hs, _⟩
  rw [hs]; exact M.reject_closed _ _ _ _ _ ht hrej

/-- Reflexive-transitive closure of `M.Step`. -/
def Reaches (M : BiInfiniteTM Γ Q) : Cfg Γ Q → Cfg Γ Q → Prop := Relation.ReflTransGen M.Step

/-- Characterization of `BiInfiniteTM.Reaches`. -/
theorem reaches_iff (M : BiInfiniteTM Γ Q) (C C' : Cfg Γ Q) :
    M.Reaches C C' ↔ Relation.ReflTransGen M.Step C C' := by exact Iff.rfl

/-- Accepting states are preserved along any exact computation. -/
theorem reaches_accept_closed {M : BiInfiniteTM Γ Q} {C C' : Cfg Γ Q}
    (h : M.Reaches C C') (hacc : C.state ∈ M.accept) : C'.state ∈ M.accept := by
  induction h with
  | refl => exact hacc
  | tail _ hstep ih => exact step_accept_closed hstep ih

/-- Rejecting states are preserved along any exact computation. -/
theorem reaches_reject_closed {M : BiInfiniteTM Γ Q} {C C' : Cfg Γ Q}
    (h : M.Reaches C C') (hrej : C.state ∈ M.reject) : C'.state ∈ M.reject := by
  induction h with
  | refl => exact hrej
  | tail _ hstep ih => exact step_reject_closed hstep ih

/-- `M` accepts word `w` if an accepting configuration is reachable from `M.initCfg w`. -/
def Accepts (M : BiInfiniteTM Γ Q) (w : List Γ) : Prop :=
  ∃ C', C'.state ∈ M.accept ∧ M.Reaches (M.initCfg w) C'

/-- Characterization of `BiInfiniteTM.Accepts`. -/
theorem accepts_iff (M : BiInfiniteTM Γ Q) (w : List Γ) :
    M.Accepts w ↔ ∃ C', C'.state ∈ M.accept ∧ M.Reaches (M.initCfg w) C' := by exact Iff.rfl

/-- `M` rejects word `w` if a rejecting configuration is reachable from `M.initCfg w`. -/
def Rejects (M : BiInfiniteTM Γ Q) (w : List Γ) : Prop :=
  ∃ C', C'.state ∈ M.reject ∧ M.Reaches (M.initCfg w) C'

/-- Characterization of `BiInfiniteTM.Rejects`. -/
theorem rejects_iff (M : BiInfiniteTM Γ Q) (w : List Γ) :
    M.Rejects w ↔ ∃ C', C'.state ∈ M.reject ∧ M.Reaches (M.initCfg w) C' := by exact Iff.rfl

/-- Language accepted by `M`. -/
def acceptedLang (M : BiInfiniteTM Γ Q) : Set (List Γ) := {w | M.Accepts w}

/-- Membership in `M.acceptedLang`. -/
@[simp, grind =] theorem mem_acceptedLang (M : BiInfiniteTM Γ Q) (w : List Γ) :
    w ∈ M.acceptedLang ↔ M.Accepts w := by exact Iff.rfl

/-- Language rejected by `M`. -/
def rejectedLang (M : BiInfiniteTM Γ Q) : Set (List Γ) := {w | M.Rejects w}

/-- Membership in `M.rejectedLang`. -/
@[simp, grind =] theorem mem_rejectedLang (M : BiInfiniteTM Γ Q) (w : List Γ) :
    w ∈ M.rejectedLang ↔ M.Rejects w := by exact Iff.rfl

/-- `M` always halts if every input word is either accepted or rejected. -/
def AlwaysHalts (M : BiInfiniteTM Γ Q) : Prop := ∀ w, M.Accepts w ∨ M.Rejects w

/-- Characterization of `BiInfiniteTM.AlwaysHalts`. -/
theorem alwaysHalts_iff (M : BiInfiniteTM Γ Q) :
    M.AlwaysHalts ↔ ∀ w, M.Accepts w ∨ M.Rejects w := by exact Iff.rfl

/-- A deterministic machine cannot both accept and reject the same input word. -/
theorem IsDeterministic.not_accepts_and_rejects {M : BiInfiniteTM Γ Q}
    (hdet : M.IsDeterministic) (w : List Γ) : ¬ (M.Accepts w ∧ M.Rejects w) := by
  rintro ⟨⟨C₁, hacc, hr₁⟩, ⟨C₂, hrej, hr₂⟩⟩
  obtain ⟨k₁, hk₁⟩ := reflTransGen_to_stepN hr₁
  obtain ⟨k₂, hk₂⟩ := reflTransGen_to_stepN hr₂
  rcases le_total k₁ k₂ with hle | hle
  · rw [← Nat.add_sub_cancel' hle] at hk₂
    obtain ⟨Cmid, hmid₁, hmid₂⟩ := stepN_split hk₂
    have heq := stepN_unique_of_functional hk₁ hmid₁ (fun _ _ _ h₁ h₂ ↦ hdet.step_unique h₁ h₂)
    rw [heq] at hacc
    exact Set.disjoint_left.mp M.disjoint_accept_reject
      (M.reaches_accept_closed (stepN_to_reflTransGen hmid₂) hacc) hrej
  · rw [← Nat.add_sub_cancel' hle] at hk₁
    obtain ⟨Cmid, hmid₁, hmid₂⟩ := stepN_split hk₁
    have heq := stepN_unique_of_functional hk₂ hmid₁ (fun _ _ _ h₁ h₂ ↦ hdet.step_unique h₁ h₂)
    rw [heq] at hrej
    exact Set.disjoint_left.mp M.disjoint_accept_reject
      hacc (M.reaches_reject_closed (stepN_to_reflTransGen hmid₂) hrej)

/-- For a deterministic machine, accepted and rejected languages are disjoint. -/
theorem IsDeterministic.disjoint_acceptedLang_rejectedLang {M : BiInfiniteTM Γ Q}
    (hdet : M.IsDeterministic) : Disjoint M.acceptedLang M.rejectedLang := by
  rw [Set.disjoint_left]
  intro w hacc hrej
  exact hdet.not_accepts_and_rejects w ⟨hacc, hrej⟩

/-! ### Section 3: Space-perturbed Turing machines -/

/-- Two configurations agree in state and on all tape cells `|i| ≤ n`. -/
def PerturbOutside (n : ℕ) (C C' : Cfg Γ Q) : Prop :=
  C'.state = C.state ∧ ∀ i : ℤ, |i| ≤ n → C'.tape i = C.tape i

/-- Characterization of `BiInfiniteTM.PerturbOutside`. -/
theorem perturbOutside_iff (n : ℕ) (C C' : Cfg Γ Q) :
    PerturbOutside n C C' ↔ C'.state = C.state ∧ ∀ i : ℤ, |i| ≤ n → C'.tape i = C.tape i := by
  exact Iff.rfl

private theorem perturbOutside_refl (n : ℕ) (C : Cfg Γ Q) : PerturbOutside n C C :=
  ⟨rfl, fun _ _ ↦ rfl⟩

private theorem perturbOutside_trans {n : ℕ} {C₁ C₂ C₃ : Cfg Γ Q}
    (h₁ : PerturbOutside n C₁ C₂) (h₂ : PerturbOutside n C₂ C₃) : PerturbOutside n C₁ C₃ :=
  ⟨h₂.1.trans h₁.1, fun i hi ↦ (h₂.2 i hi).trans (h₁.2 i hi)⟩

private theorem perturbOutside_anti {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) {C C' : Cfg Γ Q}
    (h : PerturbOutside n₂ C C') : PerturbOutside n₁ C C' :=
  ⟨h.1, fun i hi ↦ h.2 i (le_trans hi (Int.ofNat_le.mpr hle))⟩

/-- A single radius-`n` space-perturbed step: perturb cells strictly outside `[-n, n]`, then
execute one exact `M.Step`. -/
def SpacePerturbedStep (M : BiInfiniteTM Γ Q) (n : ℕ) (C C' : Cfg Γ Q) : Prop :=
  ∃ C₁, PerturbOutside n C C₁ ∧ M.Step C₁ C'

/-- Characterization of `BiInfiniteTM.SpacePerturbedStep`. -/
theorem spacePerturbedStep_iff (M : BiInfiniteTM Γ Q) (n : ℕ) (C C' : Cfg Γ Q) :
    M.SpacePerturbedStep n C C' ↔ ∃ C₁, PerturbOutside n C C₁ ∧ M.Step C₁ C' := by exact Iff.rfl

/-- Every exact step is a radius-`n` space-perturbed step. -/
theorem step_imp_spacePerturbedStep {M : BiInfiniteTM Γ Q} (n : ℕ) {C C' : Cfg Γ Q}
    (h : M.Step C C') : M.SpacePerturbedStep n C C' := by exact ⟨C, perturbOutside_refl n C, h⟩

/-- Increasing the protected radius restricts the available space-perturbed transitions. -/
theorem spacePerturbedStep_anti {M : BiInfiniteTM Γ Q} {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    {C C' : Cfg Γ Q} (h : M.SpacePerturbedStep n₂ C C') : M.SpacePerturbedStep n₁ C C' := by
  rcases h with ⟨C₁, hp, hs⟩
  exact ⟨C₁, perturbOutside_anti hle hp, hs⟩

private theorem spacePerturbedStep_reject_closed {M : BiInfiniteTM Γ Q} {n : ℕ} {C C' : Cfg Γ Q}
    (h : M.SpacePerturbedStep n C C') (hrej : C.state ∈ M.reject) : C'.state ∈ M.reject := by
  rcases h with ⟨C₁, hp, hs⟩
  exact step_reject_closed hs (by rwa [hp.1])

/-- Reflexive-transitive closure of `M.SpacePerturbedStep n`. -/
def SpacePerturbedReaches (M : BiInfiniteTM Γ Q) (n : ℕ) : Cfg Γ Q → Cfg Γ Q → Prop :=
  Relation.ReflTransGen (M.SpacePerturbedStep n)

/-- Characterization of `BiInfiniteTM.SpacePerturbedReaches`. -/
theorem spacePerturbedReaches_iff (M : BiInfiniteTM Γ Q) (n : ℕ) (C C' : Cfg Γ Q) :
    M.SpacePerturbedReaches n C C' ↔ Relation.ReflTransGen (M.SpacePerturbedStep n) C C' := by
  exact Iff.rfl

/-- Exact reachability implies radius-`n` space-perturbed reachability. -/
theorem reaches_imp_spacePerturbedReaches {M : BiInfiniteTM Γ Q} (n : ℕ) {C C' : Cfg Γ Q}
    (h : M.Reaches C C') : M.SpacePerturbedReaches n C C' := by
  rw [reaches_iff] at h
  rw [spacePerturbedReaches_iff]
  exact Relation.ReflTransGen.mono (fun _ _ hs ↦ M.step_imp_spacePerturbedStep n hs) C C' h

/-- Space-perturbed reachability is antitone in the radius `n`. -/
theorem spacePerturbedReaches_anti {M : BiInfiniteTM Γ Q} {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    {C C' : Cfg Γ Q} (h : M.SpacePerturbedReaches n₂ C C') : M.SpacePerturbedReaches n₁ C C' := by
  rw [spacePerturbedReaches_iff] at h ⊢
  exact Relation.ReflTransGen.mono (fun _ _ hs ↦ M.spacePerturbedStep_anti hle hs) C C' h

private theorem spacePerturbedReaches_reject_closed {M : BiInfiniteTM Γ Q} {n : ℕ}
    {C C' : Cfg Γ Q} (h : M.SpacePerturbedReaches n C C') (hrej : C.state ∈ M.reject) :
    C'.state ∈ M.reject := by
  induction h with
  | refl => exact hrej
  | tail _ hstep ih => exact spacePerturbedStep_reject_closed hstep ih

/-- Language accepted by `M` under radius-`n` space perturbations. -/
def spacePerturbedLang (M : BiInfiniteTM Γ Q) (n : ℕ) : Set (List Γ) :=
  {w | ∃ C', C'.state ∈ M.accept ∧ M.SpacePerturbedReaches n (M.initCfg w) C'}

/-- Membership characterization of `BiInfiniteTM.spacePerturbedLang`. -/
theorem mem_spacePerturbedLang (M : BiInfiniteTM Γ Q) (n : ℕ) (w : List Γ) :
    w ∈ M.spacePerturbedLang n ↔
      ∃ C', C'.state ∈ M.accept ∧ M.SpacePerturbedReaches n (M.initCfg w) C' := by exact Iff.rfl

/-- Asymptotic (`ω`) space-perturbed language: intersection over all radii `n : ℕ`. -/
def omegaSpacePerturbedLang (M : BiInfiniteTM Γ Q) : Set (List Γ) :=
  ⋂ n : ℕ, M.spacePerturbedLang n

/-- Definitional unfolding of `BiInfiniteTM.omegaSpacePerturbedLang`. -/
theorem omegaSpacePerturbedLang_def (M : BiInfiniteTM Γ Q) :
    M.omegaSpacePerturbedLang = ⋂ n : ℕ, M.spacePerturbedLang n := by rfl

/-- Membership characterization of `BiInfiniteTM.omegaSpacePerturbedLang`. -/
@[simp, grind =] theorem mem_omegaSpacePerturbedLang (M : BiInfiniteTM Γ Q) (w : List Γ) :
    w ∈ M.omegaSpacePerturbedLang ↔ ∀ n : ℕ, w ∈ M.spacePerturbedLang n := by
  exact Set.mem_iInter

/-- Function-indexed space-perturbed language using radius `f |w|` on input `w`. -/
def funSpacePerturbedLang (M : BiInfiniteTM Γ Q) (f : ℕ → ℕ) : Set (List Γ) :=
  {w | w ∈ M.spacePerturbedLang (f w.length)}

/-- Membership characterization of `BiInfiniteTM.funSpacePerturbedLang`. -/
@[simp, grind =] theorem mem_funSpacePerturbedLang (M : BiInfiniteTM Γ Q) (f : ℕ → ℕ)
    (w : List Γ) :
    w ∈ M.funSpacePerturbedLang f ↔ w ∈ M.spacePerturbedLang (f w.length) := by exact Iff.rfl

/-- The exact accepted language is contained in every radius-`n` space-perturbed language. -/
theorem acceptedLang_subset_spacePerturbedLang (M : BiInfiniteTM Γ Q) (n : ℕ) :
    M.acceptedLang ⊆ M.spacePerturbedLang n := by
  rintro w ⟨C', hacc, hr⟩
  exact ⟨C', hacc, M.reaches_imp_spacePerturbedReaches n hr⟩

/-- The family `M.spacePerturbedLang n` is antitone in `n`. -/
theorem spacePerturbedLang_anti (M : BiInfiniteTM Γ Q) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    M.spacePerturbedLang n₂ ⊆ M.spacePerturbedLang n₁ := by
  rintro w ⟨C', hacc, hr⟩
  exact ⟨C', hacc, M.spacePerturbedReaches_anti hle hr⟩

/-- The exact accepted language is contained in the asymptotic space-perturbed language. -/
theorem acceptedLang_subset_omegaSpacePerturbedLang (M : BiInfiniteTM Γ Q) :
    M.acceptedLang ⊆ M.omegaSpacePerturbedLang := by
  exact Set.subset_iInter fun n ↦ M.acceptedLang_subset_spacePerturbedLang n

/-- The asymptotic space-perturbed language is contained in every finite-radius language. -/
theorem omegaSpacePerturbedLang_subset_spacePerturbedLang (M : BiInfiniteTM Γ Q) (n : ℕ) :
    M.omegaSpacePerturbedLang ⊆ M.spacePerturbedLang n := by
  exact Set.iInter_subset _ n

private theorem space_cone_stepN {M : BiInfiniteTM Γ Q} (hdet : M.IsDeterministic) :
    ∀ {k m n : ℕ} {C D C' D' : Cfg Γ Q},
      m + k ≤ n → PerturbOutside (m + k) C D →
      StepN M.Step k C C' → StepN (M.SpacePerturbedStep n) k D D' →
      PerturbOutside m C' D'
  | 0, _, _, _, _, _, _, _, hCD, hC, hD => by cases hC; cases hD; simpa using hCD
  | k + 1, m, n, C, D, C', D', hle, hCD, hC, hD => by
    cases hC with
    | succ hC₁ hsC =>
      cases hD with
      | succ hD₁ hsD =>
        have hCD' : PerturbOutside ((m + 1) + k) C D := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hCD
        have hmid := space_cone_stepN hdet (by omega) hCD' hC₁ hD₁
        rcases hsD with ⟨D₁', hpD, hsD'⟩
        have hagree := perturbOutside_trans hmid (perturbOutside_anti (by omega) hpD)
        rcases hsC with ⟨q₁, b₁, d₁, ht₁, hsq₁, htp₁⟩
        rcases hsD' with ⟨q₂, b₂, d₂, ht₂, hsq₂, htp₂⟩
        have hhead : D₁'.tape 0 = _ := hagree.2 0 (by simp only [abs_zero]; positivity)
        rw [hagree.1, hhead] at ht₂
        obtain ⟨hq, hb, hd⟩ := hdet _ _ _ _ _ _ _ _ ht₁ ht₂
        subst hb; subst hd
        refine ⟨by rw [hsq₁, hsq₂, hq], fun i hi ↦ ?_⟩
        rw [htp₁, htp₂, applyMove_apply, applyMove_apply]
        by_cases h0 : i + d₁.toInt = 0
        · rw [h0, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h0, Function.update_of_ne h0]
          have habs : |i + d₁.toInt| ≤ ((m + 1 : ℕ) : ℤ) := by
            have := d₁.abs_toInt_le_one
            have := abs_add_le i d₁.toInt
            push_cast
            linarith
          exact hagree.2 (i + d₁.toInt) habs

/-- Always-halting robustness under space perturbations: for a deterministic always-halting
machine, the asymptotic space-perturbed language coincides with the exact accepted language. -/
theorem IsDeterministic.omegaSpacePerturbedLang_eq_acceptedLang {M : BiInfiniteTM Γ Q}
    (hdet : M.IsDeterministic) (hhalt : M.AlwaysHalts) :
    M.omegaSpacePerturbedLang = M.acceptedLang := by
  refine Set.Subset.antisymm ?_ M.acceptedLang_subset_omegaSpacePerturbedLang
  intro w hw
  rcases hhalt w with hacc | ⟨CT, hrej, hrT⟩
  · exact hacc
  · exfalso
    obtain ⟨T, hstepT⟩ := reflTransGen_to_stepN hrT
    rcases (mem_omegaSpacePerturbedLang M w).mp hw T with ⟨DK, haccK, hrK⟩
    obtain ⟨K, hstepK⟩ := reflTransGen_to_stepN hrK
    rcases le_total K T with hle | hle
    · rw [← Nat.add_sub_cancel' hle] at hstepT
      obtain ⟨CK, hCK₁, hCK₂⟩ := stepN_split hstepT
      have hcone :=
        space_cone_stepN hdet (m := 0) (by omega) (perturbOutside_refl _ _) hCK₁ hstepK
      have haccCK : CK.state ∈ M.accept := by rwa [← hcone.1]
      exact Set.disjoint_left.mp M.disjoint_accept_reject
        (M.reaches_accept_closed (stepN_to_reflTransGen hCK₂) haccCK) hrej
    · rw [← Nat.add_sub_cancel' hle] at hstepK
      obtain ⟨DT, hDT₁, hDT₂⟩ := stepN_split hstepK
      have hcone :=
        space_cone_stepN hdet (m := 0) (by omega) (perturbOutside_refl _ _) hstepT hDT₁
      have hrejDT : DT.state ∈ M.reject := by rwa [hcone.1]
      exact Set.disjoint_left.mp M.disjoint_accept_reject
        haccK (spacePerturbedReaches_reject_closed (stepN_to_reflTransGen hDT₂) hrejDT)

/-! ### Section 4: Finite radius-`n` window abstraction -/

/-- Radius-`n` window configuration recording the control state and the `2n + 1` tape cells
indexed by `[-n, n]` around the head. -/
@[ext]
structure WindowCfg (Γ : Type u) (Q : Type v) (n : ℕ) where
  /-- Current control state. -/
  state : Q
  /-- Tape symbols at offsets `-n, ..., n`, with `k : Fin (2 * n + 1)` at cell `(k : ℤ) - n`. -/
  window : Fin (2 * n + 1) → Option Γ

/-- Equivalence between `WindowCfg Γ Q n` and `Q × (Fin (2 * n + 1) → Option Γ)`. -/
def windowCfgEquiv (Γ : Type u) (Q : Type v) (n : ℕ) :
    WindowCfg Γ Q n ≃ Q × (Fin (2 * n + 1) → Option Γ) where
  toFun u := (u.state, u.window)
  invFun p := ⟨p.1, p.2⟩
  left_inv u := by cases u; rfl
  right_inv p := by cases p; rfl

/-- Forward evaluation of `BiInfiniteTM.windowCfgEquiv`. -/
@[simp, grind =] theorem windowCfgEquiv_apply (Γ : Type u) (Q : Type v) (n : ℕ)
    (u : WindowCfg Γ Q n) :
    windowCfgEquiv Γ Q n u = (u.state, u.window) := by rfl

/-- Inverse evaluation of `BiInfiniteTM.windowCfgEquiv`. -/
@[simp, grind =] theorem windowCfgEquiv_symm_apply (Γ : Type u) (Q : Type v) (n : ℕ)
    (p : Q × (Fin (2 * n + 1) → Option Γ)) :
    (windowCfgEquiv Γ Q n).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Canonical `DecidableEq` instance on `WindowCfg Γ Q n`. -/
instance instDecidableEqWindowCfg [DecidableEq Γ] [DecidableEq Q] (n : ℕ) :
    DecidableEq (WindowCfg Γ Q n) := (windowCfgEquiv Γ Q n).decidableEq

/-- Canonical `Fintype` instance on `WindowCfg Γ Q n`. -/
instance instFintypeWindowCfg [Fintype Γ] [Fintype Q] (n : ℕ) :
    Fintype (WindowCfg Γ Q n) := Fintype.ofEquiv _ (windowCfgEquiv Γ Q n).symm

/-- Exact cardinality of the radius-`n` window state space. -/
theorem card_windowCfg [Fintype Γ] [Fintype Q] (n : ℕ) :
    Fintype.card (WindowCfg Γ Q n) = Fintype.card Q * (Fintype.card Γ + 1) ^ (2 * n + 1) := by
  rw [Fintype.card_congr (windowCfgEquiv Γ Q n), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_option, Fintype.card_fin]

/-- Projection `φ_n` mapping a bi-infinite configuration to its radius-`n` window. -/
def windowProj (n : ℕ) (C : Cfg Γ Q) : WindowCfg Γ Q n :=
  ⟨C.state, fun k ↦ C.tape ((k : ℤ) - n)⟩

/-- Definitional unfolding of `BiInfiniteTM.windowProj`. -/
theorem windowProj_def (n : ℕ) (C : Cfg Γ Q) :
    windowProj n C = ⟨C.state, fun k ↦ C.tape ((k : ℤ) - n)⟩ := by rfl

/-- State projection of `BiInfiniteTM.windowProj`. -/
@[simp, grind =] theorem windowProj_state (n : ℕ) (C : Cfg Γ Q) :
    (windowProj n C).state = C.state := by rfl

/-- Window entry projection of `BiInfiniteTM.windowProj`. -/
@[simp, grind =] theorem windowProj_window (n : ℕ) (C : Cfg Γ Q) (k : Fin (2 * n + 1)) :
    (windowProj n C).window k = C.tape ((k : ℤ) - n) := by rfl

/-- Lift a radius-`n` window configuration to a full configuration padded with blanks outside
`[-n, n]`. -/
def windowLift (n : ℕ) (u : WindowCfg Γ Q n) : Cfg Γ Q :=
  ⟨u.state, fun i ↦
    if h : |i| ≤ (n : ℤ) then u.window ⟨(i + n).toNat, by have := abs_le.mp h; omega⟩ else none⟩

/-- State of `BiInfiniteTM.windowLift`. -/
@[simp, grind =] theorem windowLift_state (n : ℕ) (u : WindowCfg Γ Q n) :
    (windowLift n u).state = u.state := by rfl

/-- Tape evaluation of `BiInfiniteTM.windowLift`. -/
@[simp] theorem windowLift_tape (n : ℕ) (u : WindowCfg Γ Q n) (i : ℤ) :
    (windowLift n u).tape i =
      if h : |i| ≤ (n : ℤ) then
        u.window ⟨(i + n).toNat, by have := abs_le.mp h; omega⟩
      else none := by rfl

/-- Projecting a lifted window recovers the original window configuration. -/
@[simp] theorem windowProj_windowLift (n : ℕ) (u : WindowCfg Γ Q n) :
    windowProj n (windowLift n u) = u := by
  refine WindowCfg.ext rfl (funext fun k ↦ ?_)
  have habs : |(k : ℤ) - n| ≤ (n : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  simp only [windowProj_window, windowLift_tape, habs, ↓reduceDIte]
  congr 1; ext; dsimp only; omega

/-- Two configurations are related by `PerturbOutside n` iff they have identical radius-`n`
window projections. -/
theorem perturbOutside_iff_windowProj_eq (n : ℕ) (C C' : Cfg Γ Q) :
    PerturbOutside n C C' ↔ windowProj n C = windowProj n C' := by
  constructor
  · intro h
    refine WindowCfg.ext h.1.symm (funext fun k ↦ ?_)
    exact (h.2 ((k : ℤ) - n) (abs_le.mpr ⟨by omega, by omega⟩)).symm
  · intro h
    refine ⟨(congrArg WindowCfg.state h).symm, fun i hi ↦ ?_⟩
    have hbd := abs_le.mp hi
    have hwin := congrFun (congrArg WindowCfg.window h) ⟨(i + n).toNat, by omega⟩
    simp only [windowProj_window] at hwin
    have hidx : ((((i + n).toNat : ℕ) : ℤ) - n) = i := by omega
    rw [hidx] at hwin
    exact hwin.symm

/-- The radius-`n` quotient transition digraph `G_n` on `WindowCfg Γ Q n`. -/
def windowDigraph (M : BiInfiniteTM Γ Q) (n : ℕ) : Digraph (WindowCfg Γ Q n) where
  Adj u v := ∃ C C', windowProj n C = u ∧ windowProj n C' = v ∧ M.SpacePerturbedStep n C C'

/-- Definitional unfolding of adjacency in `BiInfiniteTM.windowDigraph`. -/
theorem windowDigraph_adj_def (M : BiInfiniteTM Γ Q) (n : ℕ) (u v : WindowCfg Γ Q n) :
    (M.windowDigraph n).Adj u v =
      ∃ C C', windowProj n C = u ∧ windowProj n C' = v ∧ M.SpacePerturbedStep n C C' := by rfl

/-- Explicit finite characterization of edges in `M.windowDigraph n` purely in terms of `M.trans`
and shifted window entries. -/
theorem windowDigraph_adj_iff (M : BiInfiniteTM Γ Q) (n : ℕ) (u v : WindowCfg Γ Q n) :
    (M.windowDigraph n).Adj u v ↔
      ∃ b d,
        M.trans u.state (u.window ⟨n, by omega⟩) v.state b d ∧
        ∀ k : Fin (2 * n + 1),
          ((k : ℤ) - n + d.toInt = 0 → v.window k = b) ∧
          (∀ h : ((k : ℤ) - n + d.toInt ≠ 0) ∧ |(k : ℤ) - n + d.toInt| ≤ n,
            v.window k =
              u.window ⟨((k : ℤ) + d.toInt).toNat, by have := abs_le.mp h.2; omega⟩) := by
  constructor
  · rintro ⟨C, C', hCu, hC'v, ⟨C₁, hp, q', b, d, ht, hs, htp⟩⟩
    have hC₁u : windowProj n C₁ = u := by
      rw [← (perturbOutside_iff_windowProj_eq n C C₁).mp hp, hCu]
    have hstate₁ : C₁.state = u.state := by simpa using congrArg WindowCfg.state hC₁u
    have hhead₁ : C₁.tape 0 = u.window ⟨n, by omega⟩ := by
      simpa using congrFun (congrArg WindowCfg.window hC₁u) ⟨n, by omega⟩
    have hstate' : v.state = q' := by rw [← hC'v, windowProj_state, hs]
    refine ⟨b, d, by rwa [← hstate₁, ← hhead₁, hstate'], fun k ↦ ?_⟩
    have hvk : v.window k = Function.update C₁.tape 0 b ((k : ℤ) - n + d.toInt) := by
      rw [← hC'v, windowProj_window, htp, applyMove_apply]
    refine ⟨fun h0 ↦ by rw [hvk, h0, Function.update_self], fun ⟨hne, habs⟩ ↦ ?_⟩
    rw [hvk, Function.update_of_ne hne]
    have hbd := abs_le.mp habs
    have hwin := congrFun (congrArg WindowCfg.window hC₁u) ⟨((k : ℤ) + d.toInt).toNat, by omega⟩
    simp only [windowProj_window] at hwin
    have hidx : ((((k : ℤ) + d.toInt).toNat : ℕ) : ℤ) - n = (k : ℤ) - n + d.toInt := by omega
    rw [hidx] at hwin
    exact hwin
  · rintro ⟨b, d, ht, hcells⟩
    let C₁ : Cfg Γ Q :=
      ⟨u.state, fun j ↦
        if h : |j| ≤ (n : ℤ) then
          u.window ⟨(j + n).toNat, by have := abs_le.mp h; omega⟩
        else if j = (n : ℤ) + 1 then v.window ⟨2 * n, by omega⟩
        else if j = -((n : ℤ) + 1) then v.window ⟨0, by omega⟩
        else none⟩
    let C' : Cfg Γ Q := ⟨v.state, applyMove b d C₁.tape⟩
    have hC₁u : windowProj n C₁ = u := by
      refine WindowCfg.ext rfl (funext fun k ↦ ?_)
      have habs : |(k : ℤ) - n| ≤ (n : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      simp only [windowProj_window, C₁, habs, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
    have hC'v : windowProj n C' = v := by
      refine WindowCfg.ext rfl (funext fun k ↦ ?_)
      simp only [windowProj_window, C', applyMove_apply]
      set j : ℤ := (k : ℤ) - n + d.toInt with hj_def
      by_cases h0 : j = 0
      · rw [h0, Function.update_self]
        exact ((hcells k).1 h0).symm
      · rw [Function.update_of_ne h0]
        simp only [C₁]
        split_ifs with habs hpos hneg
        · rw [(hcells k).2 ⟨h0, habs⟩]
          congr 1; ext; dsimp only; have := abs_le.mp habs; omega
        · have hd := abs_le.mp d.abs_toInt_le_one
          have hk : k = ⟨2 * n, by omega⟩ := by ext; dsimp only; omega
          rw [hk]
        · have hd := abs_le.mp d.abs_toInt_le_one
          have hk : k = ⟨0, by omega⟩ := by ext; dsimp only; omega
          rw [hk]
        · exfalso
          have hd := abs_le.mp d.abs_toInt_le_one
          have hnotle : j < -(n : ℤ) ∨ (n : ℤ) < j := by
            by_contra h
            push Not at h
            exact habs (abs_le.mpr ⟨h.1, h.2⟩)
          rcases hnotle with hlt | hgt
          · exact hneg (by omega)
          · exact hpos (by omega)
    have hstep : M.Step C₁ C' := by
      refine ⟨v.state, b, d, ?_, rfl, rfl⟩
      have hhead : C₁.tape 0 = u.window ⟨n, by omega⟩ := by
        simpa using congrFun (congrArg WindowCfg.window hC₁u) ⟨n, by omega⟩
      simpa [C₁, hhead] using ht
    exact ⟨C₁, C', hC₁u, hC'v, M.step_imp_spacePerturbedStep n hstep⟩

/-- Exact correspondence between space-perturbed reachability on full configurations and
reachability in the finite quotient digraph `M.windowDigraph n`. -/
theorem exists_spacePerturbedReaches_windowProj_eq_iff (M : BiInfiniteTM Γ Q) (n : ℕ)
    (C : Cfg Γ Q) (v : WindowCfg Γ Q n) :
    (∃ C', windowProj n C' = v ∧ M.SpacePerturbedReaches n C C') ↔
      Relation.ReflTransGen (M.windowDigraph n).Adj (windowProj n C) v := by
  constructor
  · rintro ⟨C', rfl, hr⟩
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ⟨_, _, rfl, rfl, hstep⟩
  · intro hr
    induction hr with
    | refl => exact ⟨C, rfl, Relation.ReflTransGen.refl⟩
    | tail _ hadj ih =>
      obtain ⟨C₁, hC₁, hr₁⟩ := ih
      rcases hadj with ⟨D₁, D₂, hD₁, hD₂, ⟨D₁', hpD, hstepD⟩⟩
      have hC₁D₁ := (perturbOutside_iff_windowProj_eq n C₁ D₁).mpr (hC₁.trans hD₁.symm)
      exact ⟨D₂, hD₂, Relation.ReflTransGen.tail hr₁ ⟨D₁', perturbOutside_trans hC₁D₁ hpD, hstepD⟩⟩

/-- Exact acceptance characterization via reachability in the finite window digraph `G_n`. -/
theorem spacePerturbedAccepts_iff_windowDigraph_reaches (M : BiInfiniteTM Γ Q) (n : ℕ)
    (w : List Γ) :
    w ∈ M.spacePerturbedLang n ↔
      ∃ v, v.state ∈ M.accept ∧
        Relation.ReflTransGen (M.windowDigraph n).Adj (windowProj n (M.initCfg w)) v := by
  constructor
  · rintro ⟨C', hacc, hr⟩
    exact ⟨windowProj n C', hacc,
      (exists_spacePerturbedReaches_windowProj_eq_iff M n (M.initCfg w) (windowProj n C')).mp
        ⟨C', rfl, hr⟩⟩
  · rintro ⟨v, hacc, hr⟩
    obtain ⟨C', hproj, hr'⟩ :=
      (exists_spacePerturbedReaches_windowProj_eq_iff M n (M.initCfg w) v).mpr hr
    have hst : C'.state = v.state := by simpa using congrArg WindowCfg.state hproj
    exact ⟨C', by rwa [hst], hr'⟩

/-- Two words with the same prefix of length `n + 1` induce identical radius-`n` initial windows. -/
theorem windowProj_initCfg_congr_take (M : BiInfiniteTM Γ Q) (n : ℕ) {w₁ w₂ : List Γ}
    (h : w₁.take (n + 1) = w₂.take (n + 1)) :
    windowProj n (M.initCfg w₁) = windowProj n (M.initCfg w₂) := by
  refine WindowCfg.ext rfl (funext fun k ↦ ?_)
  simp only [windowProj_window, initCfg_tape, initTape_apply]
  split_ifs with h0
  · have hlt : ((k : ℤ) - n).toNat < n + 1 := by omega
    rw [← List.getElem?_take_of_lt (l := w₁) hlt, ← List.getElem?_take_of_lt (l := w₂) hlt, h]
  · rfl

/-- Prefix invariance of radius-`n` space-perturbed acceptance: membership in
`M.spacePerturbedLang n` depends only on the first `n + 1` symbols of the input word. -/
theorem mem_spacePerturbedLang_congr_take (M : BiInfiniteTM Γ Q) (n : ℕ) {w₁ w₂ : List Γ}
    (h : w₁.take (n + 1) = w₂.take (n + 1)) :
    w₁ ∈ M.spacePerturbedLang n ↔ w₂ ∈ M.spacePerturbedLang n := by
  rw [spacePerturbedAccepts_iff_windowDigraph_reaches,
    spacePerturbedAccepts_iff_windowDigraph_reaches, windowProj_initCfg_congr_take M n h]

/-! ### Section 5: Time-perturbed Turing machines and time-metric distances -/

/-- Single step of the time-perturbed transition system at threshold `n`: the clock increments by
`1`, and either `M` takes an exact step, or once `n ≤ p.1` and the current state is neither
accepting nor rejecting, the control state may jump arbitrarily while leaving the tape fixed. -/
def TimePerturbedStep (M : BiInfiniteTM Γ Q) (n : ℕ) (p p' : ℕ × Cfg Γ Q) : Prop :=
  p'.1 = p.1 + 1 ∧
    (M.Step p.2 p'.2 ∨
      (n ≤ p.1 ∧ p.2.state ∉ M.accept ∧ p.2.state ∉ M.reject ∧ p'.2.tape = p.2.tape))

/-- Characterization of `BiInfiniteTM.TimePerturbedStep`. -/
theorem timePerturbedStep_iff (M : BiInfiniteTM Γ Q) (n : ℕ) (p p' : ℕ × Cfg Γ Q) :
    M.TimePerturbedStep n p p' ↔
      p'.1 = p.1 + 1 ∧
        (M.Step p.2 p'.2 ∨
          (n ≤ p.1 ∧ p.2.state ∉ M.accept ∧ p.2.state ∉ M.reject ∧ p'.2.tape = p.2.tape)) := by
  exact Iff.rfl

/-- Every exact step induces a time-perturbed step advancing the clock by `1`. -/
theorem step_imp_timePerturbedStep {M : BiInfiniteTM Γ Q} (n t : ℕ) {C C' : Cfg Γ Q}
    (h : M.Step C C') : M.TimePerturbedStep n (t, C) (t + 1, C') := by exact ⟨rfl, Or.inl h⟩

/-- Increasing the time threshold restricts the available time-perturbed transitions. -/
theorem timePerturbedStep_anti {M : BiInfiniteTM Γ Q} {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    {p p' : ℕ × Cfg Γ Q} (h : M.TimePerturbedStep n₂ p p') : M.TimePerturbedStep n₁ p p' := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with hs | ⟨hn, hna, hnr, htp⟩
  · exact Or.inl hs
  · exact Or.inr ⟨le_trans hle hn, hna, hnr, htp⟩

private theorem timePerturbedStep_reject_closed {M : BiInfiniteTM Γ Q} {n : ℕ}
    {p p' : ℕ × Cfg Γ Q} (h : M.TimePerturbedStep n p p') (hrej : p.2.state ∈ M.reject) :
    p'.2.state ∈ M.reject := by
  rcases h.2 with hs | ⟨_, _, hnr, _⟩
  · exact step_reject_closed hs hrej
  · exact (hnr hrej).elim

/-- Reflexive-transitive closure of `M.TimePerturbedStep n`. -/
def TimePerturbedReaches (M : BiInfiniteTM Γ Q) (n : ℕ) :
    ℕ × Cfg Γ Q → ℕ × Cfg Γ Q → Prop :=
  Relation.ReflTransGen (M.TimePerturbedStep n)

/-- Characterization of `BiInfiniteTM.TimePerturbedReaches`. -/
theorem timePerturbedReaches_iff (M : BiInfiniteTM Γ Q) (n : ℕ) (p p' : ℕ × Cfg Γ Q) :
    M.TimePerturbedReaches n p p' ↔ Relation.ReflTransGen (M.TimePerturbedStep n) p p' := by
  exact Iff.rfl

/-- Time-perturbed reachability is antitone in the threshold `n`. -/
theorem timePerturbedReaches_anti {M : BiInfiniteTM Γ Q} {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    {p p' : ℕ × Cfg Γ Q} (h : M.TimePerturbedReaches n₂ p p') :
    M.TimePerturbedReaches n₁ p p' := by
  rw [timePerturbedReaches_iff] at h ⊢
  exact Relation.ReflTransGen.mono (fun _ _ hs ↦ M.timePerturbedStep_anti hle hs) p p' h

private theorem timePerturbedReaches_reject_closed {M : BiInfiniteTM Γ Q} {n : ℕ}
    {p p' : ℕ × Cfg Γ Q} (h : M.TimePerturbedReaches n p p') (hrej : p.2.state ∈ M.reject) :
    p'.2.state ∈ M.reject := by
  induction h with
  | refl => exact hrej
  | tail _ hstep ih => exact timePerturbedStep_reject_closed hstep ih

/-- Language accepted by `M` under time perturbations after step `n`. -/
def timePerturbedLang (M : BiInfiniteTM Γ Q) (n : ℕ) : Set (List Γ) :=
  {w | ∃ t C', C'.state ∈ M.accept ∧ M.TimePerturbedReaches n (0, M.initCfg w) (t, C')}

/-- Membership characterization of `BiInfiniteTM.timePerturbedLang`. -/
theorem mem_timePerturbedLang (M : BiInfiniteTM Γ Q) (n : ℕ) (w : List Γ) :
    w ∈ M.timePerturbedLang n ↔
      ∃ t C', C'.state ∈ M.accept ∧ M.TimePerturbedReaches n (0, M.initCfg w) (t, C') := by
  exact Iff.rfl

/-- Asymptotic (`ω`) time-perturbed language: intersection over all thresholds `n : ℕ`. -/
def omegaTimePerturbedLang (M : BiInfiniteTM Γ Q) : Set (List Γ) :=
  ⋂ n : ℕ, M.timePerturbedLang n

/-- Definitional unfolding of `BiInfiniteTM.omegaTimePerturbedLang`. -/
theorem omegaTimePerturbedLang_def (M : BiInfiniteTM Γ Q) :
    M.omegaTimePerturbedLang = ⋂ n : ℕ, M.timePerturbedLang n := by rfl

/-- Membership characterization of `BiInfiniteTM.omegaTimePerturbedLang`. -/
@[simp, grind =] theorem mem_omegaTimePerturbedLang (M : BiInfiniteTM Γ Q) (w : List Γ) :
    w ∈ M.omegaTimePerturbedLang ↔ ∀ n : ℕ, w ∈ M.timePerturbedLang n := by exact Set.mem_iInter

/-- Function-indexed time-perturbed language using threshold `f |w|` on input `w`. -/
def funTimePerturbedLang (M : BiInfiniteTM Γ Q) (f : ℕ → ℕ) : Set (List Γ) :=
  {w | w ∈ M.timePerturbedLang (f w.length)}

/-- Membership characterization of `BiInfiniteTM.funTimePerturbedLang`. -/
@[simp, grind =] theorem mem_funTimePerturbedLang (M : BiInfiniteTM Γ Q) (f : ℕ → ℕ) (w : List Γ) :
    w ∈ M.funTimePerturbedLang f ↔ w ∈ M.timePerturbedLang (f w.length) := by exact Iff.rfl

private theorem stepN_to_timePerturbedReaches {M : BiInfiniteTM Γ Q} (n : ℕ) :
    ∀ {k t : ℕ} {C C' : Cfg Γ Q},
      StepN M.Step k C C' → M.TimePerturbedReaches n (t, C) (t + k, C')
  | 0, _, _, _, h => by cases h; exact Relation.ReflTransGen.refl
  | k + 1, t, C, C', h => by
    cases h with
    | @succ _ _ b _ hprev hstep =>
      have ih := stepN_to_timePerturbedReaches n (t := t) hprev
      have hlast : M.TimePerturbedStep n (t + k, b) (t + (k + 1), C') := by
        simpa [Nat.add_assoc] using M.step_imp_timePerturbedStep n (t + k) hstep
      exact Relation.ReflTransGen.tail ih hlast

/-- The exact accepted language is contained in every threshold-`n` time-perturbed language. -/
theorem acceptedLang_subset_timePerturbedLang (M : BiInfiniteTM Γ Q) (n : ℕ) :
    M.acceptedLang ⊆ M.timePerturbedLang n := by
  rintro w ⟨C', hacc, hr⟩
  obtain ⟨k, hk⟩ := reflTransGen_to_stepN hr
  exact ⟨k, C', hacc, by simpa using stepN_to_timePerturbedReaches n (t := 0) hk⟩

/-- The family `M.timePerturbedLang n` is antitone in `n`. -/
theorem timePerturbedLang_anti (M : BiInfiniteTM Γ Q) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    M.timePerturbedLang n₂ ⊆ M.timePerturbedLang n₁ := by
  rintro w ⟨t, C', hacc, hr⟩
  exact ⟨t, C', hacc, M.timePerturbedReaches_anti hle hr⟩

/-- The exact accepted language is contained in the asymptotic time-perturbed language. -/
theorem acceptedLang_subset_omegaTimePerturbedLang (M : BiInfiniteTM Γ Q) :
    M.acceptedLang ⊆ M.omegaTimePerturbedLang := by
  exact Set.subset_iInter fun n ↦ M.acceptedLang_subset_timePerturbedLang n

/-- The asymptotic time-perturbed language is contained in every threshold-`n` language. -/
theorem omegaTimePerturbedLang_subset_timePerturbedLang (M : BiInfiniteTM Γ Q) (n : ℕ) :
    M.omegaTimePerturbedLang ⊆ M.timePerturbedLang n := by
  exact Set.iInter_subset _ n

private theorem timePerturbedStepN_fst {M : BiInfiniteTM Γ Q} {n : ℕ} :
    ∀ {k : ℕ} {p p' : ℕ × Cfg Γ Q}, StepN (M.TimePerturbedStep n) k p p' → p'.1 = p.1 + k
  | 0, _, _, h => by cases h; rfl
  | k + 1, p, p', h => by
    cases h with
    | succ hprev hstep =>
      have ih := timePerturbedStepN_fst hprev
      have h1 := hstep.1
      omega

private theorem timePerturbedStepN_exact_of_le {M : BiInfiniteTM Γ Q} {n : ℕ} :
    ∀ {k : ℕ} {C : Cfg Γ Q} {p' : ℕ × Cfg Γ Q},
      k ≤ n → StepN (M.TimePerturbedStep n) k (0, C) p' → StepN M.Step k C p'.2
  | 0, _, _, _, h => by cases h; exact StepN.zero _
  | k + 1, C, p', hle, h => by
    cases h with
    | succ hprev hstep =>
      have hfst := timePerturbedStepN_fst hprev
      have ih := timePerturbedStepN_exact_of_le (by omega) hprev
      rcases hstep.2 with hs | ⟨hn, _, _, _⟩
      · exact StepN.succ ih hs
      · omega

/-- Always-halting robustness under time perturbations: for a deterministic always-halting
machine, the asymptotic time-perturbed language coincides with the exact accepted language. -/
theorem IsDeterministic.omegaTimePerturbedLang_eq_acceptedLang {M : BiInfiniteTM Γ Q}
    (hdet : M.IsDeterministic) (hhalt : M.AlwaysHalts) :
    M.omegaTimePerturbedLang = M.acceptedLang := by
  refine Set.Subset.antisymm ?_ M.acceptedLang_subset_omegaTimePerturbedLang
  intro w hw
  rcases hhalt w with hacc | ⟨CT, hrej, hrT⟩
  · exact hacc
  · exfalso
    obtain ⟨T, hstepT⟩ := reflTransGen_to_stepN hrT
    rcases (mem_omegaTimePerturbedLang M w).mp hw T with ⟨t, D, haccD, hrD⟩
    obtain ⟨K, hstepK⟩ := reflTransGen_to_stepN hrD
    rcases le_total K T with hle | hle
    · have hexact : StepN M.Step K (M.initCfg w) D := timePerturbedStepN_exact_of_le hle hstepK
      rw [← Nat.add_sub_cancel' hle] at hstepT
      obtain ⟨CK, hCK₁, hCK₂⟩ := stepN_split hstepT
      have heq :=
        stepN_unique_of_functional hexact hCK₁ (fun _ _ _ h₁ h₂ ↦ hdet.step_unique h₁ h₂)
      rw [heq] at haccD
      exact Set.disjoint_left.mp M.disjoint_accept_reject
        (M.reaches_accept_closed (stepN_to_reflTransGen hCK₂) haccD) hrej
    · rw [← Nat.add_sub_cancel' hle] at hstepK
      obtain ⟨pT, hpT₁, hpT₂⟩ := stepN_split hstepK
      have hexact : StepN M.Step T (M.initCfg w) pT.2 :=
        timePerturbedStepN_exact_of_le le_rfl hpT₁
      have heq :=
        stepN_unique_of_functional hexact hstepT (fun _ _ _ h₁ h₂ ↦ hdet.step_unique h₁ h₂)
      have hrejpT : pT.2.state ∈ M.reject := by rwa [heq]
      exact Set.disjoint_left.mp M.disjoint_accept_reject
        haccD (timePerturbedReaches_reject_closed (stepN_to_reflTransGen hpT₂) hrejpT)

/-- A step-cost function `δ` is a polynomial time metric relative to `cfgSize` if an
everywhere-positive polynomial `p ∈ ℕ[X]` bounds every transition cost via
`1 / p(cfgSize C) ≤ δ C C' ≤ p(cfgSize C)`. -/
def IsTimeMetric (M : BiInfiniteTM Γ Q) (cfgSize : Cfg Γ Q → ℕ)
    (δ : Cfg Γ Q → Cfg Γ Q → ℝ) : Prop :=
  ∃ p : Polynomial ℕ,
    (∀ k, 0 < p.eval k) ∧
    ∀ C C', M.Step C C' →
      (1 : ℝ) / ((p.eval (cfgSize C) : ℕ) : ℝ) ≤ δ C C' ∧
        δ C C' ≤ ((p.eval (cfgSize C) : ℕ) : ℝ)

/-- Characterization of `BiInfiniteTM.IsTimeMetric`. -/
theorem isTimeMetric_iff (M : BiInfiniteTM Γ Q) (cfgSize : Cfg Γ Q → ℕ)
    (δ : Cfg Γ Q → Cfg Γ Q → ℝ) :
    M.IsTimeMetric cfgSize δ ↔
      ∃ p : Polynomial ℕ,
        (∀ k, 0 < p.eval k) ∧
        ∀ C C', M.Step C C' →
          (1 : ℝ) / ((p.eval (cfgSize C) : ℕ) : ℝ) ≤ δ C C' ∧
            δ C C' ≤ ((p.eval (cfgSize C) : ℕ) : ℝ) := by exact Iff.rfl

/-- Total trajectory length obtained by summing `δ` over consecutive configurations. -/
def trajLength (δ : Cfg Γ Q → Cfg Γ Q → ℝ) : List (Cfg Γ Q) → ℝ
  | [] => 0
  | [_] => 0
  | C₁ :: C₂ :: rest => δ C₁ C₂ + trajLength δ (C₂ :: rest)

/-- Trajectory length of the empty list is `0`. -/
@[simp, grind =] theorem trajLength_nil (δ : Cfg Γ Q → Cfg Γ Q → ℝ) :
    trajLength δ [] = 0 := by rfl

/-- Trajectory length of a singleton configuration list is `0`. -/
@[simp, grind =] theorem trajLength_singleton (δ : Cfg Γ Q → Cfg Γ Q → ℝ) (C : Cfg Γ Q) :
    trajLength δ [C] = 0 := by rfl

/-- Recursive step equation for `BiInfiniteTM.trajLength`. -/
@[simp, grind =] theorem trajLength_cons_cons (δ : Cfg Γ Q → Cfg Γ Q → ℝ) (C₁ C₂ : Cfg Γ Q)
    (rest : List (Cfg Γ Q)) :
    trajLength δ (C₁ :: C₂ :: rest) = δ C₁ C₂ + trajLength δ (C₂ :: rest) := by rfl

/-- A list of configurations is a valid run of `M` if it is nonempty and every consecutive pair
satisfies `M.Step`. -/
def IsRun (M : BiInfiniteTM Γ Q) : List (Cfg Γ Q) → Prop
  | [] => False
  | [_] => True
  | C₁ :: C₂ :: rest => M.Step C₁ C₂ ∧ M.IsRun (C₂ :: rest)

/-- The empty list is not a valid computation run. -/
@[simp, grind =] theorem isRun_nil (M : BiInfiniteTM Γ Q) :
    M.IsRun [] ↔ False := by exact Iff.rfl

/-- Every singleton list is a valid zero-step computation run. -/
@[simp, grind =] theorem isRun_singleton (M : BiInfiniteTM Γ Q) (C : Cfg Γ Q) :
    M.IsRun [C] ↔ True := by exact Iff.rfl

/-- Recursive characterization of `BiInfiniteTM.IsRun`. -/
@[simp, grind =] theorem isRun_cons_cons (M : BiInfiniteTM Γ Q) (C₁ C₂ : Cfg Γ Q)
    (rest : List (Cfg Γ Q)) :
    M.IsRun (C₁ :: C₂ :: rest) ↔ M.Step C₁ C₂ ∧ M.IsRun (C₂ :: rest) := by
  exact Iff.rfl

/-- Along any valid run from `C₀` to `C'`, `C'` is reachable from `C₀`. -/
theorem isRun_reaches {M : BiInfiniteTM Γ Q} :
    ∀ {r : List (Cfg Γ Q)} {C₀ C' : Cfg Γ Q},
      M.IsRun r → r.head? = some C₀ → r.getLast? = some C' → M.Reaches C₀ C'
  | [], _, _, h, _, _ => h.elim
  | [C], C₀, C', _, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    rw [← hhead, ← hlast]
    exact Relation.ReflTransGen.refl
  | C₁ :: C₂ :: rest, C₀, C', ⟨hstep, hrest⟩, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    rw [← hhead]
    have hlast' : (C₂ :: rest).getLast? = some C' := by
      simpa [List.getLast?_cons_cons] using hlast
    exact Relation.ReflTransGen.head hstep (isRun_reaches hrest rfl hlast')

/-- Reachability is equivalent to existence of a valid computation run with matching endpoints. -/
theorem reaches_iff_exists_isRun (M : BiInfiniteTM Γ Q) (C₀ C' : Cfg Γ Q) :
    M.Reaches C₀ C' ↔ ∃ r, M.IsRun r ∧ r.head? = some C₀ ∧ r.getLast? = some C' := by
  constructor
  · intro hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[C'], trivial, rfl, rfl⟩
    | head hstep _ ih =>
      obtain ⟨r, hval, hhead, hlast⟩ := ih
      cases r with
      | nil => exact hval.elim
      | cons C₂ rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        exact ⟨_ :: C₂ :: rest, ⟨hstep, hval⟩, rfl, by simpa [List.getLast?_cons_cons] using hlast⟩
  · rintro ⟨r, hval, hhead, hlast⟩
    exact isRun_reaches hval hhead hlast

/-- Under a polynomial time metric, every valid run has nonnegative trajectory length. -/
theorem trajLength_nonneg_of_isTimeMetric {M : BiInfiniteTM Γ Q}
    {cfgSize : Cfg Γ Q → ℕ} {δ : Cfg Γ Q → Cfg Γ Q → ℝ}
    (hmet : M.IsTimeMetric cfgSize δ) :
    ∀ {r : List (Cfg Γ Q)}, M.IsRun r → 0 ≤ trajLength δ r
  | [], h => h.elim
  | [_], _ => le_rfl
  | C₁ :: C₂ :: rest, ⟨hstep, hrest⟩ => by
    rcases hmet with ⟨p, hpos, hbd⟩
    have hp : (0 : ℝ) < ((p.eval (cfgSize C₁) : ℕ) : ℝ) := Nat.cast_pos.mpr (hpos _)
    have hstep_nonneg : 0 ≤ δ C₁ C₂ :=
      le_trans (div_nonneg zero_le_one hp.le) (hbd C₁ C₂ hstep).1
    rw [trajLength_cons_cons]
    exact add_nonneg hstep_nonneg (trajLength_nonneg_of_isTimeMetric ⟨p, hpos, hbd⟩ hrest)

/-- Language of words accepted by `M` via a valid trajectory of `δ`-length at most `L`. -/
def lengthLang (M : BiInfiniteTM Γ Q) (δ : Cfg Γ Q → Cfg Γ Q → ℝ) (L : ℝ) : Set (List Γ) :=
  {w | ∃ r C', M.IsRun r ∧ r.head? = some (M.initCfg w) ∧
    r.getLast? = some C' ∧ C'.state ∈ M.accept ∧ trajLength δ r ≤ L}

/-- Membership characterization of `BiInfiniteTM.lengthLang`. -/
theorem mem_lengthLang (M : BiInfiniteTM Γ Q) (δ : Cfg Γ Q → Cfg Γ Q → ℝ) (L : ℝ) (w : List Γ) :
    w ∈ M.lengthLang δ L ↔
      ∃ r C', M.IsRun r ∧ r.head? = some (M.initCfg w) ∧
        r.getLast? = some C' ∧ C'.state ∈ M.accept ∧ trajLength δ r ≤ L := by exact Iff.rfl

/-- Function-indexed trajectory-length language with length budget `f |w|` on input `w`. -/
def funLengthLang (M : BiInfiniteTM Γ Q) (δ : Cfg Γ Q → Cfg Γ Q → ℝ) (f : ℕ → ℕ) : Set (List Γ) :=
  {w | w ∈ M.lengthLang δ (f w.length)}

/-- Membership characterization of `BiInfiniteTM.funLengthLang`. -/
@[simp, grind =] theorem mem_funLengthLang (M : BiInfiniteTM Γ Q) (δ : Cfg Γ Q → Cfg Γ Q → ℝ)
    (f : ℕ → ℕ) (w : List Γ) :
    w ∈ M.funLengthLang δ f ↔ w ∈ M.lengthLang δ (f w.length) := by exact Iff.rfl

/-- Trajectory-length languages are monotone in the length bound `L`. -/
theorem lengthLang_mono (M : BiInfiniteTM Γ Q) (δ : Cfg Γ Q → Cfg Γ Q → ℝ)
    {L₁ L₂ : ℝ} (hle : L₁ ≤ L₂) : M.lengthLang δ L₁ ⊆ M.lengthLang δ L₂ := by
  rintro w ⟨r, C', hval, hhead, hlast, hacc, hlen⟩
  exact ⟨r, C', hval, hhead, hlast, hacc, le_trans hlen hle⟩

/-- Every trajectory-length language is contained in the exact accepted language. -/
theorem lengthLang_subset_acceptedLang (M : BiInfiniteTM Γ Q) (δ : Cfg Γ Q → Cfg Γ Q → ℝ)
    (L : ℝ) : M.lengthLang δ L ⊆ M.acceptedLang := by
  rintro w ⟨r, C', hval, hhead, hlast, hacc, _⟩
  exact ⟨C', hacc, isRun_reaches hval hhead hlast⟩

/-- The union of `M.lengthLang δ L` over all real bounds equals `M.acceptedLang`. -/
theorem iUnion_lengthLang_eq_acceptedLang (M : BiInfiniteTM Γ Q) (δ : Cfg Γ Q → Cfg Γ Q → ℝ) :
    (⋃ L : ℝ, M.lengthLang δ L) = M.acceptedLang := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun L ↦ M.lengthLang_subset_acceptedLang δ L) ?_
  rintro w ⟨C', hacc, hr⟩
  obtain ⟨r, hval, hhead, hlast⟩ := (reaches_iff_exists_isRun M _ _).mp hr
  exact Set.mem_iUnion.mpr ⟨trajLength δ r, r, C', hval, hhead, hlast, hacc, le_rfl⟩

/-- The unit step metric `δ _ _ = 1` is a polynomial time metric for every machine and size
function. -/
theorem isTimeMetric_const_one (M : BiInfiniteTM Γ Q) (cfgSize : Cfg Γ Q → ℕ) :
    M.IsTimeMetric cfgSize (fun _ _ ↦ (1 : ℝ)) := by
  refine ⟨Polynomial.C 1, fun _ ↦ by simp, fun _ _ _ ↦ by simp⟩

end BiInfiniteTM

end BiInfiniteTM

/-! ### Section 6: Non-vacuity witnesses -/

section Witnesses

/-- Concrete deterministic always-halting Turing machine over `Bool` with three states
(`0` = start, `1` = accept, `2` = reject) accepting a word iff its first symbol is `true`. -/
def headTrueTM : BiInfiniteTM Bool (Fin 3) where
  init := 0
  accept := {1}
  reject := {2}
  disjoint_accept_reject := by rw [Set.disjoint_singleton]; decide
  trans q a q' b d :=
    if q = 0 then
      if a = some true then q' = 1 ∧ b = a ∧ d = .stay
      else q' = 2 ∧ b = a ∧ d = .stay
    else if q = 1 then q' = 1 ∧ b = a ∧ d = .stay
    else q' = 2 ∧ b = a ∧ d = .stay
  accept_closed := by
    intro q a q' b d ht hq
    simp only [Set.mem_singleton_iff] at hq ⊢; subst hq; simpa using ht.1
  reject_closed := by
    intro q a q' b d ht hq
    simp only [Set.mem_singleton_iff] at hq ⊢; subst hq; simpa using ht.1

/-- Initial state of `headTrueTM`. -/
@[simp, grind =] theorem headTrueTM_init : headTrueTM.init = 0 := by rfl

/-- Accepting state set of `headTrueTM`. -/
@[simp, grind =] theorem headTrueTM_accept : headTrueTM.accept = {1} := by rfl

/-- Rejecting state set of `headTrueTM`. -/
@[simp, grind =] theorem headTrueTM_reject : headTrueTM.reject = {2} := by rfl

/-- `headTrueTM` is deterministic. -/
theorem headTrueTM_isDeterministic : headTrueTM.IsDeterministic := by
  intro q a q₁ b₁ d₁ q₂ b₂ d₂ h₁ h₂
  fin_cases q
  · by_cases ha : a = some true
    · simp only [headTrueTM, ↓reduceIte, ha] at h₁ h₂
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.1.trans h₂.2.1.symm, h₁.2.2.trans h₂.2.2.symm⟩
    · simp only [headTrueTM, ↓reduceIte, ha] at h₁ h₂
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.1.trans h₂.2.1.symm, h₁.2.2.trans h₂.2.2.symm⟩
  · simp only [headTrueTM] at h₁ h₂
    exact ⟨h₁.1.trans h₂.1.symm, h₁.2.1.trans h₂.2.1.symm, h₁.2.2.trans h₂.2.2.symm⟩
  · simp only [headTrueTM] at h₁ h₂
    exact ⟨h₁.1.trans h₂.1.symm, h₁.2.1.trans h₂.2.1.symm, h₁.2.2.trans h₂.2.2.symm⟩

private theorem headTrueTM_accepts_of_head {w : List Bool} (hw : w.head? = some true) :
    headTrueTM.Accepts w := by
  have hw0 : w[0]? = some true := by simpa [List.head?_eq_getElem?] using hw
  refine ⟨⟨1, BiInfiniteTM.applyMove (some true) .stay (BiInfiniteTM.initTape w)⟩,
    Set.mem_singleton _, Relation.ReflTransGen.single ⟨1, some true, .stay, ?_, rfl, rfl⟩⟩
  simp [headTrueTM, hw0]

private theorem headTrueTM_rejects_of_head_ne {w : List Bool} (hw : w.head? ≠ some true) :
    headTrueTM.Rejects w := by
  have hw0 : w[0]? ≠ some true := by simpa [List.head?_eq_getElem?] using hw
  refine ⟨⟨2, BiInfiniteTM.applyMove (w[0]?) .stay (BiInfiniteTM.initTape w)⟩,
    Set.mem_singleton _, Relation.ReflTransGen.single ⟨2, w[0]?, .stay, ?_, rfl, rfl⟩⟩
  simp [headTrueTM, hw0]

/-- `headTrueTM` always halts on every Boolean word. -/
theorem headTrueTM_alwaysHalts : headTrueTM.AlwaysHalts := by
  intro w
  by_cases hw : w.head? = some true
  · exact Or.inl (headTrueTM_accepts_of_head hw)
  · exact Or.inr (headTrueTM_rejects_of_head_ne hw)

/-- Exact accepted language of `headTrueTM`: words starting with `true`. -/
theorem headTrueTM_acceptedLang :
    headTrueTM.acceptedLang = {w : List Bool | w.head? = some true} := by
  ext w
  constructor
  · intro hacc
    by_contra hne
    exact headTrueTM_isDeterministic.not_accepts_and_rejects w
      ⟨hacc, headTrueTM_rejects_of_head_ne hne⟩
  · exact headTrueTM_accepts_of_head

/-- `headTrueTM` witnesses `omegaSpacePerturbedLang = acceptedLang`. -/
theorem headTrueTM_omegaSpacePerturbedLang :
    headTrueTM.omegaSpacePerturbedLang = headTrueTM.acceptedLang := by
  exact headTrueTM_isDeterministic.omegaSpacePerturbedLang_eq_acceptedLang headTrueTM_alwaysHalts

/-- `headTrueTM` witnesses `omegaTimePerturbedLang = acceptedLang`. -/
theorem headTrueTM_omegaTimePerturbedLang :
    headTrueTM.omegaTimePerturbedLang = headTrueTM.acceptedLang := by
  exact headTrueTM_isDeterministic.omegaTimePerturbedLang_eq_acceptedLang headTrueTM_alwaysHalts

/-- Concrete deterministic looping Turing machine over `Bool` (`false` = scanning, `true` = accept,
no rejecting states): scans right forever until encountering `some true`. -/
def rightScanTrueTM : BiInfiniteTM Bool Bool where
  init := false
  accept := {true}
  reject := ∅
  disjoint_accept_reject := Set.disjoint_empty _
  trans q a q' b d :=
    if q = false then
      if a = some true then q' = true ∧ b = some true ∧ d = .stay
      else q' = false ∧ b = a ∧ d = .right
    else q' = true ∧ b = a ∧ d = .stay
  accept_closed := by
    intro q a q' b d ht hq
    simp only [Set.mem_singleton_iff] at hq ⊢; subst hq; simpa using ht.1
  reject_closed := by intro _ _ _ _ _ _ hq; exact hq.elim

/-- Initial state of `rightScanTrueTM`. -/
@[simp, grind =] theorem rightScanTrueTM_init : rightScanTrueTM.init = false := by rfl

/-- Accepting state set of `rightScanTrueTM`. -/
@[simp, grind =] theorem rightScanTrueTM_accept : rightScanTrueTM.accept = {true} := by rfl

/-- Rejecting state set of `rightScanTrueTM`. -/
@[simp, grind =] theorem rightScanTrueTM_reject : rightScanTrueTM.reject = ∅ := by rfl

/-- `rightScanTrueTM` is deterministic. -/
theorem rightScanTrueTM_isDeterministic : rightScanTrueTM.IsDeterministic := by
  intro q a q₁ b₁ d₁ q₂ b₂ d₂ h₁ h₂
  cases q
  · by_cases ha : a = some true
    · simp only [rightScanTrueTM, ↓reduceIte, ha] at h₁ h₂
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.1.trans h₂.2.1.symm, h₁.2.2.trans h₂.2.2.symm⟩
    · simp only [rightScanTrueTM, ↓reduceIte, ha] at h₁ h₂
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.1.trans h₂.2.1.symm, h₁.2.2.trans h₂.2.2.symm⟩
  · simp only [rightScanTrueTM] at h₁ h₂
    exact ⟨h₁.1.trans h₂.1.symm, h₁.2.1.trans h₂.2.1.symm, h₁.2.2.trans h₂.2.2.symm⟩

private theorem rightScanTrueTM_blank_step :
    rightScanTrueTM.Step (rightScanTrueTM.initCfg []) (rightScanTrueTM.initCfg []) := by
  refine ⟨false, none, .right, by simp [rightScanTrueTM], rfl, funext fun i ↦ ?_⟩
  simp only [BiInfiniteTM.initCfg_tape, BiInfiniteTM.applyMove_apply, Dir3.toInt_right]
  by_cases h0 : i + 1 = 0
  · rw [h0, Function.update_self]; simp
  · rw [Function.update_of_ne h0]; simp

/-- `rightScanTrueTM` does not accept the empty word `[]` under exact execution. -/
theorem rightScanTrueTM_not_mem_acceptedLang_nil :
    ([] : List Bool) ∉ rightScanTrueTM.acceptedLang := by
  rintro ⟨C', hacc, hr⟩
  have hstay : ∀ {C : BiInfiniteTM.Cfg Bool Bool},
      rightScanTrueTM.Reaches (rightScanTrueTM.initCfg []) C → C = rightScanTrueTM.initCfg [] := by
    intro C h
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
      rw [ih] at hstep
      exact rightScanTrueTM_isDeterministic.step_unique hstep rightScanTrueTM_blank_step
  rw [hstay hr] at hacc
  simp [rightScanTrueTM] at hacc

private def singleTrueTape (k : ℤ) : ℤ → Option Bool := fun i ↦ if i = k then some true else none

private theorem rightScanTrueTM_shift_singleTrue (k : ℕ) :
    rightScanTrueTM.Step ⟨false, singleTrueTape ((k + 1 : ℕ) : ℤ)⟩
      ⟨false, singleTrueTape (k : ℤ)⟩ := by
  refine ⟨false, none, .right, ?_, rfl, funext fun i ↦ ?_⟩
  · simp [rightScanTrueTM, singleTrueTape]; omega
  · simp only [BiInfiniteTM.applyMove_apply, Dir3.toInt_right]
    by_cases h0 : i + 1 = 0
    · rw [h0, Function.update_self]
      dsimp only [singleTrueTape]
      split_ifs with h <;> first | rfl | omega
    · rw [Function.update_of_ne h0]
      dsimp only [singleTrueTape]
      split_ifs <;> first | rfl | omega

private theorem rightScanTrueTM_shift_to_zero :
    ∀ k : ℕ, rightScanTrueTM.Reaches ⟨false, singleTrueTape (k : ℤ)⟩ ⟨false, singleTrueTape 0⟩
  | 0 => Relation.ReflTransGen.refl
  | k + 1 =>
    Relation.ReflTransGen.head (rightScanTrueTM_shift_singleTrue k)
      (rightScanTrueTM_shift_to_zero k)

private theorem rightScanTrueTM_accept_at_zero :
    rightScanTrueTM.Step ⟨false, singleTrueTape 0⟩ ⟨true, singleTrueTape 0⟩ := by
  refine ⟨true, some true, .stay, by simp [rightScanTrueTM, singleTrueTape], rfl, funext fun i ↦ ?_⟩
  simp only [BiInfiniteTM.applyMove_apply, Dir3.toInt_stay, add_zero]
  by_cases h0 : i = 0
  · subst h0; simp [singleTrueTape]
  · rw [Function.update_of_ne h0]

/-- The empty word `[]` lies in `rightScanTrueTM.spacePerturbedLang n` for every `n : ℕ`. -/
theorem rightScanTrueTM_mem_spacePerturbedLang_nil (n : ℕ) :
    ([] : List Bool) ∈ rightScanTrueTM.spacePerturbedLang n := by
  have hp : BiInfiniteTM.PerturbOutside n (rightScanTrueTM.initCfg [])
      ⟨false, singleTrueTape ((n + 1 : ℕ) : ℤ)⟩ := by
    refine ⟨rfl, fun i hi ↦ ?_⟩
    have hbd := abs_le.mp hi
    have hne : i ≠ (n : ℤ) + 1 := by omega
    simp [singleTrueTape, hne]
  have h1 : rightScanTrueTM.SpacePerturbedStep n (rightScanTrueTM.initCfg [])
      ⟨false, singleTrueTape (n : ℤ)⟩ :=
    ⟨⟨false, singleTrueTape ((n + 1 : ℕ) : ℤ)⟩, hp, rightScanTrueTM_shift_singleTrue n⟩
  have h2 := rightScanTrueTM.reaches_imp_spacePerturbedReaches n (rightScanTrueTM_shift_to_zero n)
  have h3 := rightScanTrueTM.step_imp_spacePerturbedStep n rightScanTrueTM_accept_at_zero
  exact ⟨⟨true, singleTrueTape 0⟩, Set.mem_singleton _,
    Relation.ReflTransGen.tail (Relation.ReflTransGen.head h1 h2) h3⟩

/-- The empty word `[]` lies in `rightScanTrueTM.omegaSpacePerturbedLang`. -/
theorem rightScanTrueTM_mem_omegaSpacePerturbedLang_nil :
    ([] : List Bool) ∈ rightScanTrueTM.omegaSpacePerturbedLang := by
  exact (BiInfiniteTM.mem_omegaSpacePerturbedLang rightScanTrueTM []).mpr
    rightScanTrueTM_mem_spacePerturbedLang_nil

/-- Strict inclusion `acceptedLang ⊂ omegaSpacePerturbedLang` for `rightScanTrueTM`. -/
theorem rightScanTrueTM_acceptedLang_ssubset_omegaSpacePerturbedLang :
    rightScanTrueTM.acceptedLang ⊂ rightScanTrueTM.omegaSpacePerturbedLang := by
  exact Set.ssubset_iff_subset_ne.mpr
    ⟨rightScanTrueTM.acceptedLang_subset_omegaSpacePerturbedLang, fun heq ↦
      rightScanTrueTM_not_mem_acceptedLang_nil
        (heq ▸ rightScanTrueTM_mem_omegaSpacePerturbedLang_nil)⟩

private theorem rightScanTrueTM_blank_time_steps (n : ℕ) :
    ∀ k : ℕ, rightScanTrueTM.TimePerturbedReaches n (0, rightScanTrueTM.initCfg [])
      (k, rightScanTrueTM.initCfg [])
  | 0 => Relation.ReflTransGen.refl
  | k + 1 =>
    Relation.ReflTransGen.tail (rightScanTrueTM_blank_time_steps n k)
      (rightScanTrueTM.step_imp_timePerturbedStep n k rightScanTrueTM_blank_step)

/-- The empty word `[]` lies in `rightScanTrueTM.omegaTimePerturbedLang`. -/
theorem rightScanTrueTM_mem_omegaTimePerturbedLang_nil :
    ([] : List Bool) ∈ rightScanTrueTM.omegaTimePerturbedLang := by
  rw [BiInfiniteTM.mem_omegaTimePerturbedLang]
  intro n
  refine ⟨n + 1, ⟨true, BiInfiniteTM.initTape []⟩, Set.mem_singleton _, ?_⟩
  have hjump : rightScanTrueTM.TimePerturbedStep n
      (n, rightScanTrueTM.initCfg []) (n + 1, ⟨true, BiInfiniteTM.initTape []⟩) :=
    ⟨rfl, Or.inr ⟨le_rfl, by simp [rightScanTrueTM], by simp [rightScanTrueTM], rfl⟩⟩
  exact Relation.ReflTransGen.tail (rightScanTrueTM_blank_time_steps n n) hjump

/-- Strict inclusion `acceptedLang ⊂ omegaTimePerturbedLang` for `rightScanTrueTM`. -/
theorem rightScanTrueTM_acceptedLang_ssubset_omegaTimePerturbedLang :
    rightScanTrueTM.acceptedLang ⊂ rightScanTrueTM.omegaTimePerturbedLang := by
  exact Set.ssubset_iff_subset_ne.mpr
    ⟨rightScanTrueTM.acceptedLang_subset_omegaTimePerturbedLang, fun heq ↦
      rightScanTrueTM_not_mem_acceptedLang_nil
        (heq ▸ rightScanTrueTM_mem_omegaTimePerturbedLang_nil)⟩

end Witnesses

end Turing
