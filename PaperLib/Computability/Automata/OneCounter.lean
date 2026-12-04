/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.Pushdown

import Mathlib.Tactic.FinCases

/-!
# Deterministic One-Counter Automata

This module develops deterministic one-counter automata
(`Computability.DeterministicOneCounterAutomaton`) over arbitrary input alphabets and state types,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Counter operations (`Computability.CounterOp`)**: elementary operations (`stay`, `inc`, `dec`),
   their total action `Computability.CounterOp.apply` on `ℕ`, and translations `toStackOp` and
   `toZeroStackOp` into stack operations over `Unit`.
2. **Operational semantics (`Computability.DeterministicOneCounterAutomaton.Step`)**: small-step
   and multi-step transitions inspecting only whether the counter is `0` or positive, determinism
   (`Computability.DeterministicOneCounterAutomaton.step_deterministic`), recognized languages, and
   the class `Language.IsDeterministicOneCounter`.
3. **Unary stack embedding into DPDAs (`Computability.DeterministicOneCounterAutomaton.toDPDA`)**:
   encoding counter `c : ℕ` as `List.replicate c ()` preserves single-step and multi-step execution
   and recognized languages (`Computability.DeterministicOneCounterAutomaton.language_toDPDA`),
   yielding `Language.IsDeterministicOneCounter.isDeterministicContextFree` and
   `Language.IsDeterministicOneCounter.isContextFree`.
4. **Balanced two-symbol example (`Computability.balancedBoolDOCA`)**: concrete 5-state DOCA
   recognizing `{w : List Bool | ∃ n, w = List.replicate n true ++ List.replicate n false}`, with
   explicit positive and negative word membership proofs.

## Main definitions

* `Computability.CounterOp`, `Computability.CounterOp.apply`, `Computability.CounterOp.toStackOp`,
  `Computability.CounterOp.toZeroStackOp`: elementary counter operations, their `ℕ` semantics, and
  their translations to `StackOp Unit`.
* `Computability.DeterministicOneCounterAutomaton`,
  `Computability.DeterministicOneCounterAutomaton.Cfg`,
  `Computability.DeterministicOneCounterAutomaton.Step`,
  `Computability.DeterministicOneCounterAutomaton.Steps`,
  `Computability.DeterministicOneCounterAutomaton.Accepts`,
  `Computability.DeterministicOneCounterAutomaton.language`: deterministic one-counter automata,
  configurations, operational semantics, and recognized languages.
* `Language.IsDeterministicOneCounter`: class of deterministic one-counter languages.
* `Computability.DeterministicOneCounterAutomaton.toDPDA`: unary stack embedding of a DOCA into a
  deterministic pushdown automaton over `Unit`.
* `Computability.balancedBoolDOCA`: 5-state DOCA recognizing `{true^n false^n | n ∈ ℕ}`.

## Main results

* `Computability.CounterOp.toStackOp_apply?`, `Computability.CounterOp.toZeroStackOp_apply?`:
  compatibility of counter updates with unary stack operations at positive and zero counter values.
* `Computability.DeterministicOneCounterAutomaton.step_deterministic`: determinism of single-step
  DOCA execution.
* `Computability.DeterministicOneCounterAutomaton.toDPDA_step_iff`,
  `Computability.DeterministicOneCounterAutomaton.toDPDA_steps_iff`,
  `Computability.DeterministicOneCounterAutomaton.language_toDPDA`: single-step, multi-step, and
  language preservation under the unary DPDA embedding.
* `Language.IsDeterministicOneCounter.isDeterministicContextFree`,
  `Language.IsDeterministicOneCounter.isContextFree`: language-class inclusions
  `DOCL ⊆ DCFL ⊆ CFL`.
* `Computability.balancedBoolDOCA_language`, `Computability.mem_balancedBoolDOCA_language`,
  `Computability.not_mem_balancedBoolDOCA_language`,
  `Computability.isDeterministicOneCounter_balancedBool`,
  `Computability.isContextFree_balancedBool_of_doca`: exact language characterization and hierarchy
  membership for `{true^n false^n | n ∈ ℕ}`.

## References

* L. G. Valiant and M. S. Paterson, *Deterministic one-counter automata*, *J. Comput. System Sci.*
  10 (1975), no. 3, 340–350.
* J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*
  (1979), Addison-Wesley, Reading, MA, Ch. 5, 7, and 10, ISBN 0-201-02988-X.
* [D. F. Holt, S. Rees, and C. E. Röver, *Groups, languages and automata*][HoltReesRover2017]
  (2017), London Mathematical Society Student Texts 88, Cambridge University Press, Cambridge,
  Ch. 4, doi:10.1017/9781316588246, ISBN 978-1-107-15235-9.

## Tags

one-counter automaton, deterministic pushdown automaton, deterministic context-free language,
formal language
-/

public section

namespace Computability

/-! ### Counter Operations -/

/-- Elementary counter operation performed by a deterministic one-counter automaton transition. -/
inductive CounterOp
  /-- Leave the counter unchanged. -/
  | stay
  /-- Increment the counter by `1`. -/
  | inc
  /-- Decrement the counter by `1`, clamping at `0`. -/
  | dec
  deriving DecidableEq, Repr

namespace CounterOp

/-- Finite enumeration of the three elementary counter operations. -/
instance instFintype : Fintype CounterOp :=
  Fintype.ofList [.stay, .inc, .dec] fun op ↦ by cases op <;> simp

/-- Action of a counter operation on a natural-number counter value. -/
@[expose]
def apply : CounterOp → ℕ → ℕ
  | .stay, c => c
  | .inc, c => c + 1
  | .dec, c => c - 1

/-- Definitional unfolding of `Computability.CounterOp.apply`. -/
lemma apply_def (op : CounterOp) (c : ℕ) :
    op.apply c =
      match op with
      | .stay => c
      | .inc => c + 1
      | .dec => c - 1 := by
  cases op <;> rfl

@[simp, grind =]
lemma apply_stay (c : ℕ) : CounterOp.stay.apply c = c :=
  rfl

@[simp, grind =]
lemma apply_inc (c : ℕ) : CounterOp.inc.apply c = c + 1 :=
  rfl

@[simp, grind =]
lemma apply_dec (c : ℕ) : CounterOp.dec.apply c = c - 1 :=
  rfl

/-- Translate a counter operation into a stack operation over the singleton alphabet `Unit`. -/
@[expose]
def toStackOp : CounterOp → StackOp Unit
  | .stay => .stay
  | .inc => .push ()
  | .dec => .pop

/-- Definitional unfolding of `Computability.CounterOp.toStackOp`. -/
lemma toStackOp_def (op : CounterOp) :
    op.toStackOp =
      match op with
      | .stay => .stay
      | .inc => .push ()
      | .dec => .pop := by
  cases op <;> rfl

@[simp, grind =]
lemma toStackOp_stay : CounterOp.stay.toStackOp = StackOp.stay :=
  rfl

@[simp, grind =]
lemma toStackOp_inc : CounterOp.inc.toStackOp = StackOp.push () :=
  rfl

@[simp, grind =]
lemma toStackOp_dec : CounterOp.dec.toStackOp = StackOp.pop :=
  rfl

/-- Unary stack updates commute with `Computability.CounterOp.apply` whenever `StackOp.pop` is not
applied to an empty stack (`op = .dec → 0 < c`). -/
@[simp, grind =]
theorem toStackOp_apply? (op : CounterOp) (c : ℕ) (h : op = .dec → 0 < c) :
    op.toStackOp.apply? (List.replicate c ()) = some (List.replicate (op.apply c) ()) := by
  cases op with
  | stay => rfl
  | inc => simp [List.replicate_succ]
  | dec =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (h rfl))
    rfl

/-- Translate a counter operation at zero counter into a stack operation over `Unit`, mapping
`.dec` to `.stay` so that empty-stack transitions preserve `[]`. -/
@[expose]
def toZeroStackOp : CounterOp → StackOp Unit
  | .stay => .stay
  | .inc => .push ()
  | .dec => .stay

/-- Definitional unfolding of `Computability.CounterOp.toZeroStackOp`. -/
lemma toZeroStackOp_def (op : CounterOp) :
    op.toZeroStackOp =
      match op with
      | .stay => .stay
      | .inc => .push ()
      | .dec => .stay := by
  cases op <;> rfl

@[simp, grind =]
lemma toZeroStackOp_stay : CounterOp.stay.toZeroStackOp = StackOp.stay :=
  rfl

@[simp, grind =]
lemma toZeroStackOp_inc : CounterOp.inc.toZeroStackOp = StackOp.push () :=
  rfl

@[simp, grind =]
lemma toZeroStackOp_dec : CounterOp.dec.toZeroStackOp = StackOp.stay :=
  rfl

/-- At counter `0`, `Computability.CounterOp.toZeroStackOp` acts on `[]` as
`Computability.CounterOp.apply`. -/
@[simp, grind =]
theorem toZeroStackOp_apply? (op : CounterOp) :
    op.toZeroStackOp.apply? ([] : List Unit) = some (List.replicate (op.apply 0) ()) := by
  cases op <;> rfl

end CounterOp

/-! ### Deterministic One-Counter Automata -/

/-- A deterministic one-counter automaton over input alphabet `α` and state type `Q`, accepting by
final state. On state `q` and positivity flag `decide (0 < c)` (`false` when `c = 0` and `true`
when `c > 0`), `step q (decide (0 < c))` returns either `.inl (q', op)` for an `ε`-transition or
`.inr f` for a deterministic input-reading transition. -/
@[ext]
structure DeterministicOneCounterAutomaton (α Q : Type*) where
  /-- Initial control state. -/
  start : Q
  /-- Boolean acceptance predicate on control states. -/
  accept : Q → Bool
  /-- Deterministic transition function inspecting the current state and zero-test flag. -/
  step : Q → Bool → (Q × CounterOp) ⊕ (α → Q × CounterOp)

namespace DeterministicOneCounterAutomaton

variable {α Q : Type*}

/-- Instantaneous configuration `(q, w, c)` of a deterministic one-counter automaton, consisting of
control state `q`, remaining unread input `w`, and natural-number counter value `c`. -/
abbrev Cfg (α Q : Type*) := Q × List α × ℕ

/-- Single-step operational semantics of `C` on configurations. -/
inductive Step (C : DeterministicOneCounterAutomaton α Q) :
    Cfg α Q → Cfg α Q → Prop
  /-- An `ε`-transition reading no input symbol. -/
  | eps {q : Q} {w : List α} {c : ℕ} {q' : Q} {op : CounterOp}
      (hstep : C.step q (decide (0 < c)) = .inl (q', op)) :
      C.Step (q, w, c) (q', w, op.apply c)
  /-- An input-reading transition consuming the next input symbol `a`. -/
  | read {q : Q} {a : α} {w : List α} {c : ℕ} {f : α → Q × CounterOp}
      (hstep : C.step q (decide (0 < c)) = .inr f) :
      C.Step (q, a :: w, c) ((f a).1, w, (f a).2.apply c)

/-- Helper constructor for an input-reading step when `f a` evaluates to `(q', op)`. -/
lemma Step.of_read {C : DeterministicOneCounterAutomaton α Q}
    {q q' : Q} {a : α} {w : List α} {c : ℕ}
    {f : α → Q × CounterOp} {op : CounterOp}
    (hstep : C.step q (decide (0 < c)) = .inr f) (ha : f a = (q', op)) :
    C.Step (q, a :: w, c) (q', w, op.apply c) := by
  have h1 : (f a).1 = q' := congrArg Prod.fst ha
  have h2 : (f a).2 = op := congrArg Prod.snd ha
  rw [← h1, ← h2]
  exact Step.read hstep

/-- Definitional characterization of a single transition step of `C`. -/
theorem step_iff (C : DeterministicOneCounterAutomaton α Q) (c₁ c₂ : Cfg α Q) :
    C.Step c₁ c₂ ↔
      (∃ q' op, C.step c₁.1 (decide (0 < c₁.2.2)) = .inl (q', op) ∧
        c₂ = (q', c₁.2.1, op.apply c₁.2.2)) ∨
      (∃ a w' f, c₁.2.1 = a :: w' ∧ C.step c₁.1 (decide (0 < c₁.2.2)) = .inr f ∧
        c₂ = ((f a).1, w', (f a).2.apply c₁.2.2)) := by
  constructor
  · intro h
    cases h with
    | eps hstep => exact Or.inl ⟨_, _, hstep, rfl⟩
    | read hstep => exact Or.inr ⟨_, _, _, rfl, hstep, rfl⟩
  · rintro (⟨q', op, hstep, rfl⟩ | ⟨a, w', f, hw, hstep, rfl⟩)
    · exact Step.eps hstep
    · rcases c₁ with ⟨q, w, c⟩
      dsimp at hw hstep
      subst hw
      exact Step.read hstep

/-- Determinism of the single-step relation `C.Step`. -/
theorem step_deterministic (C : DeterministicOneCounterAutomaton α Q)
    {c c₁ c₂ : Cfg α Q} (h₁ : C.Step c c₁) (h₂ : C.Step c c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨hstep₁⟩ | ⟨hstep₁⟩ <;>
    rcases h₂ with ⟨hstep₂⟩ | ⟨hstep₂⟩
  · rw [hstep₁] at hstep₂
    obtain ⟨rfl, rfl⟩ := Sum.inl.inj hstep₂
    rfl
  · rw [hstep₁] at hstep₂
    exact absurd hstep₂ Sum.inl_ne_inr
  · rw [hstep₁] at hstep₂
    exact absurd hstep₂ Sum.inr_ne_inl
  · rw [hstep₁] at hstep₂
    obtain rfl := Sum.inr.inj hstep₂
    rfl

/-- Multi-step execution relation of `C`. -/
abbrev Steps (C : DeterministicOneCounterAutomaton α Q) :
    Cfg α Q → Cfg α Q → Prop :=
  Relation.ReflTransGen C.Step

/-- Acceptance predicate of `C` on an input word `w`, starting from `(C.start, w, 0)` and
reaching some configuration `(q, [], c)` with `C.accept q = true`. -/
def Accepts (C : DeterministicOneCounterAutomaton α Q) (w : List α) : Prop :=
  ∃ q : Q, ∃ c : ℕ, C.Steps (C.start, w, 0) (q, [], c) ∧ C.accept q = true

/-- Definitional unfolding of `Computability.DeterministicOneCounterAutomaton.Accepts`. -/
lemma accepts_def (C : DeterministicOneCounterAutomaton α Q) (w : List α) :
    C.Accepts w =
      (∃ q : Q, ∃ c : ℕ, C.Steps (C.start, w, 0) (q, [], c) ∧ C.accept q = true) := by rfl

lemma accepts_iff (C : DeterministicOneCounterAutomaton α Q) (w : List α) :
    C.Accepts w ↔
      ∃ q : Q, ∃ c : ℕ, C.Steps (C.start, w, 0) (q, [], c) ∧ C.accept q = true := by rfl

/-- The formal language recognized by a deterministic one-counter automaton `C`. -/
def language (C : DeterministicOneCounterAutomaton α Q) : Language α :=
  { w : List α | C.Accepts w }

/-- Definitional unfolding of `Computability.DeterministicOneCounterAutomaton.language`. -/
lemma language_def (C : DeterministicOneCounterAutomaton α Q) :
    C.language = { w : List α | C.Accepts w } := by rfl

@[simp, grind =]
lemma mem_language_iff (C : DeterministicOneCounterAutomaton α Q) (w : List α) :
    w ∈ C.language ↔ C.Accepts w := by rfl

end DeterministicOneCounterAutomaton

end Computability

namespace Language

/-- A language `L` over `α` is deterministic one-counter if `α` is finite and `L` is recognized by
some finite-state deterministic one-counter automaton. -/
def IsDeterministicOneCounter {α : Type*} (L : Language α) : Prop :=
  ∃ (_ : Finite α) (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q)
    (C : Computability.DeterministicOneCounterAutomaton α Q), C.language = L

/-- Definitional unfolding of `Language.IsDeterministicOneCounter`. -/
lemma isDeterministicOneCounter_def {α : Type*} (L : Language α) :
    L.IsDeterministicOneCounter =
      (∃ (_ : Finite α) (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q)
        (C : Computability.DeterministicOneCounterAutomaton α Q), C.language = L) := by rfl

/-- Characterization of `Language.IsDeterministicOneCounter`. -/
lemma isDeterministicOneCounter_iff {α : Type*} (L : Language α) :
    L.IsDeterministicOneCounter ↔
      ∃ (_ : Finite α) (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q)
        (C : Computability.DeterministicOneCounterAutomaton α Q), C.language = L := by rfl

/-- Constructor for `Language.IsDeterministicOneCounter` from a concrete finite-state DOCA over a
finite alphabet. -/
lemma IsDeterministicOneCounter.of_doca {α : Type*} [Finite α] {Q : Type}
    [Finite Q] (C : Computability.DeterministicOneCounterAutomaton α Q) :
    C.language.IsDeterministicOneCounter := by
  classical
  exact ⟨inferInstance, Q, Fintype.ofFinite Q, Classical.decEq Q, C, rfl⟩

end Language

/-! ### Unary Stack Embedding into Deterministic Pushdown Automata -/

namespace Computability.DeterministicOneCounterAutomaton

variable {α Q : Type*}

/-- Embed a deterministic one-counter automaton `C` into a deterministic pushdown automaton over
the unary stack alphabet `Unit`, encoding counter `c : ℕ` as `List.replicate c ()`. -/
def toDPDA (C : DeterministicOneCounterAutomaton α Q) :
    DeterministicPushdownAutomaton α Q Unit where
  start := C.start
  accept := C.accept
  step q X :=
    match X with
    | none =>
      match C.step q false with
      | .inl (q', op) => .inl (q', op.toZeroStackOp)
      | .inr f => .inr fun a ↦ ((f a).1, (f a).2.toZeroStackOp)
    | some () =>
      match C.step q true with
      | .inl (q', op) => .inl (q', op.toStackOp)
      | .inr f => .inr fun a ↦ ((f a).1, (f a).2.toStackOp)

/-- Definitional unfolding of `Computability.DeterministicOneCounterAutomaton.toDPDA`. -/
lemma toDPDA_def (C : DeterministicOneCounterAutomaton α Q) :
    C.toDPDA =
      { start := C.start
        accept := C.accept
        step := fun q X ↦
          match X with
          | none =>
            match C.step q false with
            | .inl (q', op) => .inl (q', op.toZeroStackOp)
            | .inr f => .inr fun a ↦ ((f a).1, (f a).2.toZeroStackOp)
          | some () =>
            match C.step q true with
            | .inl (q', op) => .inl (q', op.toStackOp)
            | .inr f => .inr fun a ↦ ((f a).1, (f a).2.toStackOp) } := by rfl

@[simp, grind =]
lemma toDPDA_start (C : DeterministicOneCounterAutomaton α Q) :
    C.toDPDA.start = C.start := by rfl

@[simp, grind =]
lemma toDPDA_accept (C : DeterministicOneCounterAutomaton α Q) :
    C.toDPDA.accept = C.accept := by rfl

@[simp, grind =]
lemma toDPDA_step_none (C : DeterministicOneCounterAutomaton α Q) (q : Q) :
    C.toDPDA.step q none =
      match C.step q false with
      | .inl (q', op) => .inl (q', op.toZeroStackOp)
      | .inr f => .inr fun a ↦ ((f a).1, (f a).2.toZeroStackOp) := by rfl

@[simp, grind =]
lemma toDPDA_step_some (C : DeterministicOneCounterAutomaton α Q) (q : Q) :
    C.toDPDA.step q (some ()) =
      match C.step q true with
      | .inl (q', op) => .inl (q', op.toStackOp)
      | .inr f => .inr fun a ↦ ((f a).1, (f a).2.toStackOp) := by rfl

private lemma eq_replicate_unit (stk : List Unit) : stk = List.replicate stk.length () := by
  induction stk with
  | nil => rfl
  | cons u s ih =>
    cases u
    simpa [List.replicate_succ] using ih

private lemma toDPDA_step_zero_iff (C : DeterministicOneCounterAutomaton α Q)
    (q q' : Q) (w w' : List α) (c' : ℕ) :
    C.toDPDA.Step (q, w, []) (q', w', List.replicate c' ()) ↔
      C.Step (q, w, 0) (q', w', c') := by
  constructor
  · intro h
    cases h with
    | eps hstep hop =>
      rw [List.head?_nil, toDPDA_step_none] at hstep
      cases hC : C.step q false with
      | inl val =>
        rcases val with ⟨q₁, op₁⟩
        rw [hC] at hstep
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inl.inj hstep)
        dsimp at hop ⊢
        rw [op₁.toZeroStackOp_apply?, Option.some.injEq] at hop
        have hlen := congrArg List.length hop
        simp only [List.length_replicate] at hlen
        subst hlen
        exact Step.eps hC
      | inr f =>
        rw [hC] at hstep
        exact absurd hstep Sum.inr_ne_inl
    | read hstep hop =>
      rw [List.head?_nil, toDPDA_step_none] at hstep
      cases hC : C.step q false with
      | inl val =>
        rw [hC] at hstep
        exact absurd hstep Sum.inl_ne_inr
      | inr f₁ =>
        rw [hC] at hstep
        obtain rfl := Sum.inr.inj hstep
        dsimp at hop ⊢
        rw [(f₁ _).2.toZeroStackOp_apply?, Option.some.injEq] at hop
        have hlen := congrArg List.length hop
        simp only [List.length_replicate] at hlen
        subst hlen
        exact Step.read hC
  · intro h
    cases h with
    | eps hstep =>
      change C.step q false = _ at hstep
      exact DeterministicPushdownAutomaton.Step.eps
        (by rw [List.head?_nil, toDPDA_step_none, hstep])
        (by simp)
    | @read _ a _ _ f hstep =>
      change C.step q false = _ at hstep
      refine DeterministicPushdownAutomaton.Step.read
        (f := fun x ↦ ((f x).1, (f x).2.toZeroStackOp))
        (by rw [List.head?_nil, toDPDA_step_none, hstep])
        (by simp)

private lemma toDPDA_step_succ_iff (C : DeterministicOneCounterAutomaton α Q)
    (q q' : Q) (w w' : List α) (k c' : ℕ) :
    C.toDPDA.Step (q, w, () :: List.replicate k ()) (q', w', List.replicate c' ()) ↔
      C.Step (q, w, k + 1) (q', w', c') := by
  have hpos : ∀ op : CounterOp, op = .dec → 0 < k + 1 := fun _ _ ↦ Nat.succ_pos k
  constructor
  · intro h
    cases h with
    | eps hstep hop =>
      rw [List.head?_cons, toDPDA_step_some] at hstep
      cases hC : C.step q true with
      | inl val =>
        rcases val with ⟨q₁, op₁⟩
        rw [hC] at hstep
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inl.inj hstep)
        dsimp at hop ⊢
        have hop' := op₁.toStackOp_apply? (k + 1) (hpos op₁)
        simp only [List.replicate_succ] at hop'
        rw [hop', Option.some.injEq] at hop
        have hlen := congrArg List.length hop
        simp only [List.length_replicate] at hlen
        subst hlen
        exact Step.eps hC
      | inr f =>
        rw [hC] at hstep
        exact absurd hstep Sum.inr_ne_inl
    | @read _ a _ _ _ f hstep hop =>
      rw [List.head?_cons, toDPDA_step_some] at hstep
      cases hC : C.step q true with
      | inl val =>
        rw [hC] at hstep
        exact absurd hstep Sum.inl_ne_inr
      | inr f₁ =>
        rw [hC] at hstep
        obtain rfl := Sum.inr.inj hstep
        dsimp at hop ⊢
        have hop' := (f₁ a).2.toStackOp_apply? (k + 1) (hpos (f₁ a).2)
        simp only [List.replicate_succ] at hop'
        rw [hop', Option.some.injEq] at hop
        have hlen := congrArg List.length hop
        simp only [List.length_replicate] at hlen
        subst hlen
        exact Step.read hC
  · intro h
    cases h with
    | eps hstep =>
      change C.step q true = _ at hstep
      exact DeterministicPushdownAutomaton.Step.eps
        (by rw [List.head?_cons, toDPDA_step_some, hstep])
        (by simpa [List.replicate_succ] using CounterOp.toStackOp_apply? _ (k + 1) (hpos _))
    | @read _ a _ _ f hstep =>
      change C.step q true = _ at hstep
      refine DeterministicPushdownAutomaton.Step.read
        (f := fun x ↦ ((f x).1, (f x).2.toStackOp))
        (by rw [List.head?_cons, toDPDA_step_some, hstep])
        (by simpa [List.replicate_succ] using
          CounterOp.toStackOp_apply? (f a).2 (k + 1) (hpos (f a).2))

/-- Single-step simulation between `C` and `C.toDPDA` under unary stack encoding
`c ↦ List.replicate c ()`. -/
theorem toDPDA_step_iff (C : DeterministicOneCounterAutomaton α Q)
    (q q' : Q) (w w' : List α) (c c' : ℕ) :
    C.toDPDA.Step (q, w, List.replicate c ()) (q', w', List.replicate c' ()) ↔
      C.Step (q, w, c) (q', w', c') := by
  cases c with
  | zero => exact toDPDA_step_zero_iff C q q' w w' c'
  | succ k => exact toDPDA_step_succ_iff C q q' w w' k c'

/-- Multi-step simulation between `C` and `C.toDPDA` under unary stack encoding
`c ↦ List.replicate c ()`. -/
theorem toDPDA_steps_iff (C : DeterministicOneCounterAutomaton α Q)
    (q q' : Q) (w w' : List α) (c c' : ℕ) :
    C.toDPDA.Steps (q, w, List.replicate c ()) (q', w', List.replicate c' ()) ↔
      C.Steps (q, w, c) (q', w', c') := by
  constructor
  · intro h
    suffices ∀ cfg₁ cfg₂ : DeterministicPushdownAutomaton.Cfg α Q Unit,
        C.toDPDA.Steps cfg₁ cfg₂ →
        C.Steps (cfg₁.1, cfg₁.2.1, cfg₁.2.2.length) (cfg₂.1, cfg₂.2.1, cfg₂.2.2.length) by
      simpa using this (q, w, List.replicate c ()) (q', w', List.replicate c' ()) h
    intro cfg₁ cfg₂ hrun
    induction hrun using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b hab _ ih =>
      rcases a with ⟨qa, wa, stka⟩
      rcases b with ⟨qb, wb, stkb⟩
      have hab' : C.toDPDA.Step (qa, wa, List.replicate stka.length ())
          (qb, wb, List.replicate stkb.length ()) := by
        simpa [← eq_replicate_unit stka, ← eq_replicate_unit stkb] using hab
      exact Relation.ReflTransGen.head
        ((toDPDA_step_iff C qa qb wa wb stka.length stkb.length).mp hab') ih
  · intro h
    suffices ∀ cfg₁ cfg₂ : Cfg α Q,
        C.Steps cfg₁ cfg₂ →
        C.toDPDA.Steps (cfg₁.1, cfg₁.2.1, List.replicate cfg₁.2.2 ())
          (cfg₂.1, cfg₂.2.1, List.replicate cfg₂.2.2 ()) from
      this (q, w, c) (q', w', c') h
    intro cfg₁ cfg₂ hrun
    induction hrun using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b hab _ ih =>
      rcases a with ⟨qa, wa, ca⟩
      rcases b with ⟨qb, wb, cb⟩
      exact Relation.ReflTransGen.head
        ((toDPDA_step_iff C qa qb wa wb ca cb).mpr hab) ih

/-- The deterministic pushdown automaton `C.toDPDA` recognizes the exact same language as `C`. -/
@[simp]
theorem language_toDPDA (C : DeterministicOneCounterAutomaton α Q) :
    C.toDPDA.language = C.language := by
  ext w
  simp only [DeterministicPushdownAutomaton.mem_language_iff,
    DeterministicPushdownAutomaton.accepts_iff, mem_language_iff, accepts_iff,
    toDPDA_start, toDPDA_accept]
  constructor
  · rintro ⟨q, stk, hsteps, hacc⟩
    have hsteps' : C.toDPDA.Steps (C.start, w, List.replicate 0 ())
        (q, [], List.replicate stk.length ()) := by
      simpa [← eq_replicate_unit stk] using hsteps
    exact ⟨q, stk.length, (toDPDA_steps_iff C C.start q w [] 0 stk.length).mp hsteps', hacc⟩
  · rintro ⟨q, c, hsteps, hacc⟩
    exact ⟨q, List.replicate c (),
      (toDPDA_steps_iff C C.start q w [] 0 c).mpr hsteps, hacc⟩

end Computability.DeterministicOneCounterAutomaton

namespace Language

/-- Every deterministic one-counter language is deterministic context-free. -/
theorem IsDeterministicOneCounter.isDeterministicContextFree {α : Type*}
    {L : Language α} (h : L.IsDeterministicOneCounter) :
    L.IsDeterministicContextFree := by
  classical
  rcases h with ⟨_, Q, _, _, C, rfl⟩
  rw [← C.language_toDPDA]
  exact Language.IsDeterministicContextFree.of_dpda C.toDPDA

/-- Every deterministic one-counter language is context-free. -/
theorem IsDeterministicOneCounter.isContextFree {α : Type*}
    {L : Language α} (h : L.IsDeterministicOneCounter) :
    L.IsContextFree :=
  h.isDeterministicContextFree.isContextFree

end Language

namespace Computability

/-! ### Concrete Witness: Balanced Boolean Words -/

/-- Concrete 5-state deterministic one-counter automaton over `Bool` recognizing
`{w : List Bool | ∃ n, w = List.replicate n true ++ List.replicate n false}`. -/
def balancedBoolDOCA : DeterministicOneCounterAutomaton Bool (Fin 5) where
  start := 0
  accept q := q == 0 || q == 3
  step q pos :=
    match q, pos with
    | ⟨0, _⟩, false => .inr fun b ↦ if b then (1, .inc) else (4, .stay)
    | ⟨1, _⟩, true => .inr fun b ↦ if b then (1, .inc) else (2, .dec)
    | ⟨2, _⟩, true => .inr fun b ↦ if b then (4, .stay) else (2, .dec)
    | ⟨2, _⟩, false => .inl (3, .stay)
    | _, _ => .inr fun _ ↦ (4, .stay)

/-- Definitional unfolding of `Computability.balancedBoolDOCA`. -/
lemma balancedBoolDOCA_def :
    balancedBoolDOCA =
      { start := 0
        accept := fun q ↦ q == 0 || q == 3
        step := fun q pos ↦
          match q, pos with
          | ⟨0, _⟩, false => .inr fun b ↦ if b then (1, .inc) else (4, .stay)
          | ⟨1, _⟩, true => .inr fun b ↦ if b then (1, .inc) else (2, .dec)
          | ⟨2, _⟩, true => .inr fun b ↦ if b then (4, .stay) else (2, .dec)
          | ⟨2, _⟩, false => .inl (3, .stay)
          | _, _ => .inr fun _ ↦ (4, .stay) } := by rfl

private lemma balancedBoolDOCA_toDPDA :
    balancedBoolDOCA.toDPDA = balancedBoolDPDA := by
  rw [balancedBoolDPDA_def]
  ext q X
  · rfl
  · rfl
  · fin_cases q <;> rcases X with _ | ⟨⟨⟩⟩ <;>
      first
      | rfl
      | (apply congrArg Sum.inr; funext b; cases b <;> rfl)

/-- Exact language recognized by `Computability.balancedBoolDOCA`:
`{true^n false^n | n ∈ ℕ}`. -/
theorem balancedBoolDOCA_language :
    balancedBoolDOCA.language =
      { w : List Bool | ∃ n : ℕ, w = List.replicate n true ++ List.replicate n false } := by
  rw [← balancedBoolDOCA.language_toDPDA, balancedBoolDOCA_toDPDA, balancedBoolDPDA_language]

/-- The balanced word `[true, true, false, false]` is accepted by
`Computability.balancedBoolDOCA`. -/
theorem mem_balancedBoolDOCA_language :
    [true, true, false, false] ∈ balancedBoolDOCA.language := by
  rw [balancedBoolDOCA_language]
  exact ⟨2, rfl⟩

/-- The unbalanced word `[true, false, true]` is rejected by `Computability.balancedBoolDOCA`. -/
theorem not_mem_balancedBoolDOCA_language :
    [true, false, true] ∉ balancedBoolDOCA.language := by
  rw [balancedBoolDOCA_language]
  rintro ⟨n, h⟩
  rcases n with _ | _ | k <;> simp [List.replicate_succ] at h

/-- The balanced Boolean language `{true^n false^n | n ∈ ℕ}` is deterministic one-counter. -/
theorem isDeterministicOneCounter_balancedBool :
    Language.IsDeterministicOneCounter balancedBoolDOCA.language :=
  Language.IsDeterministicOneCounter.of_doca balancedBoolDOCA

/-- The balanced Boolean language `{true^n false^n | n ∈ ℕ}` is context-free, deduced from its
deterministic one-counter recognizer. -/
theorem isContextFree_balancedBool_of_doca :
    balancedBoolDOCA.language.IsContextFree :=
  isDeterministicOneCounter_balancedBool.isContextFree

end Computability
