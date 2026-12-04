/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TMComputable.FinitaryTM

import Mathlib.Tactic.FinCases

/-!
# Strictly Alternating Bounded-Space Turing Machines

This module develops a model of strictly alternating, $2$-branching Turing machines operating in
bounded space (`Turing.AlternatingTM`), together with an exponential-space ($2^{|w|}$)
specialization and a concrete finite-state representation (`Turing.FinAlternatingTM`) suited for
syntactic encodings and complexity-theoretic reductions.

The well-formedness predicate `Turing.AlternatingTM.IsWellFormed` and computation-tree predicate
`Turing.AlternatingTM.IsAcceptingTree` formalize the strictly alternating, non-stationary,
$2$-branching infinite-tree normal form: universal initial state, $0$-or-$2$ outgoing transitions,
strict quantifier alternation, and acceptance witnessed by an infinite accepting computation tree.

## Main definitions

* `Turing.AltQuantifier`, `Turing.AltQuantifier.flip`: universal (`univ`) and existential (`exist`)
  control-state quantifier modes and duality involution.
* `Turing.isLRMove`, `Turing.moveFin`: non-stationary head movement predicate on `HeadDir` and
  clamped bounded-tape head update on `Fin S`.
* `Turing.AltTransition`, `Turing.AlternatingTM`, `Turing.AlternatingTM.IsWellFormed`: transition
  records, strictly alternating $2$-branching machine records, and normal-form well-formedness
  invariants (universal initial state, $0$-or-$2$ branching, non-stationary moves, strict
  alternation).
* `Turing.SpaceConfig`, `Turing.SpaceConfig.read`, `Turing.SpaceConfig.quant`,
  `Turing.SpaceConfig.step`, `Turing.SpaceConfig.IsStep`,
  `Turing.AlternatingTM.initConfigInSpace`, `Turing.AlternatingTM.initConfig`:
  bounded-tape configurations of size $S$, single-step transition semantics, initial configurations
  in arbitrary positive space $S$, and the exponential-space specialization $S = 2^{|w|}$.
* `Turing.AlternatingTM.IsAcceptingTree`, `Turing.AlternatingTM.AcceptsFrom`,
  `Turing.AlternatingTM.AcceptsInSpace`, `Turing.AlternatingTM.AcceptsLangInSpace`,
  `Turing.AlternatingTM.Accepts`, `Turing.AlternatingTM.AcceptsLang`: infinite computation-tree
  acceptance semantics and recognized languages in arbitrary or exponential space.
* `Turing.altLoopAcceptTM`, `Turing.altRejectTM`, `Turing.altHeadTrueTM`: explicit $2$-state
  well-formed Boolean alternating Turing machine witnesses.
* `Turing.FinAlternatingTM`, `Turing.FinAlternatingTM.toAlternatingTM`,
  `Turing.FinAlternatingTM.IsWellFormed`, `Turing.FinAlternatingTM.AcceptsInSpace`,
  `Turing.FinAlternatingTM.AcceptsLangInSpace`, `Turing.FinAlternatingTM.Accepts`,
  `Turing.FinAlternatingTM.AcceptsLang`: concrete finite-alphabet alternating Turing machine backed
  by `Fin numQ` and `Fin numΓ`.

## Main results

* `Turing.AltQuantifier.flip_flip`, `Turing.AltQuantifier.flip_ne_self`,
  `Turing.AltQuantifier.flip_inj`: involution, fixed-point-freeness, and injectivity of
  `AltQuantifier.flip`.
* `Turing.moveFin_left_of_pos`, `Turing.moveFin_right_of_lt`, `Turing.pred_le_moveFin_val`,
  `Turing.moveFin_val_le_succ`, `Turing.moveFin_val_eq_move_of_lt`: clamped bounded-head bounds
  and agreement with `HeadDir.move`.
* `Turing.AlternatingTM.AcceptsFrom.unfold`, `Turing.AlternatingTM.acceptsFrom_univ_iff`,
  `Turing.AlternatingTM.acceptsFrom_exist_iff`,
  `Turing.AlternatingTM.not_acceptsFrom_of_trans_empty`: root unfolding, universal and existential
  one-step characterizations, and empty-transition rejection.
* `Turing.AlternatingTM.AcceptsFrom.exists_strict_tree`,
  `Turing.AlternatingTM.IsWellFormed.quant_of_prefixClosed_tree`: prefix-closed strict existential
  strategy extraction and strict quantifier-mode alternation along paths.
* `Turing.altLoopAcceptTM_isWellFormed`, `Turing.altLoopAcceptTM_accepts`,
  `Turing.altRejectTM_isWellFormed`, `Turing.not_altRejectTM_accepts`,
  `Turing.altHeadTrueTM_isWellFormed`, `Turing.altHeadTrueTM_accepts_singleton_true`,
  `Turing.not_altHeadTrueTM_accepts_singleton_false`: well-formedness, universal acceptance,
  universal rejection, and non-constant language separation witnesses.

## References

* A. K. Chandra, D. C. Kozen, and L. J. Stockmeyer, *Alternation*, J. ACM **28** (1981),
  no. 1, 114–133.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (2009), Cambridge
  University Press, Ch. 5 (§5.4, Alternating Turing machines), ISBN 978-0-521-42426-4.
* [D. F. Holt, S. Rees, and C. E. Röver, *Groups, languages and automata*][HoltReesRover2017]
  (2017), London Mathematical Society Student Texts **88**, Cambridge University Press,
  doi:10.1017/9781316588246, ISBN 978-1-107-15235-9.

## Tags

alternating Turing machine, bounded space, computation tree, alternation, finite-state machine
-/

public section

namespace Turing

universe u v

section AltQuantifier

/-- Quantifier mode of a control state in an alternating Turing machine: universal (`univ`) or
existential (`exist`). -/
inductive AltQuantifier : Type
  /-- Universal ($\forall$) control state: all outgoing branches must accept. -/
  | univ : AltQuantifier
  /-- Existential ($\exists$) control state: at least one outgoing branch must accept. -/
  | exist : AltQuantifier
  deriving DecidableEq, Repr, Inhabited

namespace AltQuantifier

/-- Explicit finite enumeration of `AltQuantifier`. -/
instance instFintype : Fintype AltQuantifier where
  elems := {.univ, .exist}
  complete q := by cases q <;> simp

/-- `AltQuantifier` has cardinality $2$. -/
@[simp]
theorem card : Fintype.card AltQuantifier = 2 := rfl

/-- `AltQuantifier` is nontrivial since `univ ≠ exist`. -/
theorem nontrivial : Nontrivial AltQuantifier := ⟨⟨.univ, .exist, by decide⟩⟩

/-- Canonical `Nontrivial` instance on `AltQuantifier`. -/
instance instNontrivial : Nontrivial AltQuantifier :=
  AltQuantifier.nontrivial

/-- Alternates a quantifier mode between `univ` and `exist`. -/
def flip : AltQuantifier → AltQuantifier
  | .univ => .exist
  | .exist => .univ

/-- Definitional unfolding of `Turing.AltQuantifier.flip`. -/
lemma flip_def (q : AltQuantifier) :
    q.flip = match q with | .univ => .exist | .exist => .univ := by cases q <;> rfl

/-- Flipping `AltQuantifier.univ` gives `AltQuantifier.exist`. -/
@[simp, grind =]
lemma flip_univ : AltQuantifier.univ.flip = .exist := by rfl

/-- Flipping `AltQuantifier.exist` gives `AltQuantifier.univ`. -/
@[simp, grind =]
lemma flip_exist : AltQuantifier.exist.flip = .univ := by rfl

/-- Applying `AltQuantifier.flip` twice returns the original quantifier mode. -/
@[simp, grind =]
theorem flip_flip (q : AltQuantifier) : q.flip.flip = q := by
  cases q <;> rfl

/-- No quantifier mode equals its flip. -/
theorem flip_ne_self (q : AltQuantifier) : q.flip ≠ q := by
  cases q <;> simp [flip]

/-- `AltQuantifier.flip` is injective. -/
theorem flip_inj {q₁ q₂ : AltQuantifier} : q₁.flip = q₂.flip ↔ q₁ = q₂ := by
  cases q₁ <;> cases q₂ <;> simp

end AltQuantifier

end AltQuantifier

section HeadMove

/-- Non-stationary head movement predicate: true for `HeadDir.left` and `HeadDir.right`, false
for `HeadDir.stay`. -/
def isLRMove (d : HeadDir) : Prop := d ≠ .stay

/-- Definitional unfolding of `Turing.isLRMove`. -/
lemma isLRMove_def (d : HeadDir) : isLRMove d = (d ≠ .stay) := by rfl

/-- Equivalence characterization of `Turing.isLRMove`. -/
@[simp, grind =]
lemma isLRMove_iff {d : HeadDir} : isLRMove d ↔ d ≠ .stay := Iff.rfl

/-- `HeadDir.left` is a non-stationary left/right move. -/
theorem isLRMove_left : isLRMove HeadDir.left := by simp

/-- `HeadDir.stay` is not a non-stationary left/right move. -/
theorem not_isLRMove_stay : ¬ isLRMove HeadDir.stay := by simp

/-- `HeadDir.right` is a non-stationary left/right move. -/
theorem isLRMove_right : isLRMove HeadDir.right := by simp

/-- Updates a bounded tape head index $i \in \mathrm{Fin}\, S$ according to direction $d$,
clamping `HeadDir.left` at $0$ and `HeadDir.right` at $S - 1$. -/
def moveFin {S : ℕ} (d : HeadDir) (i : Fin S) : Fin S :=
  match d with
  | .left => ⟨i.1 - 1, by omega⟩
  | .stay => i
  | .right => ⟨min (i.1 + 1) (S - 1), by omega⟩

/-- Definitional unfolding of `Turing.moveFin`. -/
lemma moveFin_def {S : ℕ} (d : HeadDir) (i : Fin S) :
    moveFin d i =
      match d with
      | .left => ⟨i.1 - 1, by omega⟩
      | .stay => i
      | .right => ⟨min (i.1 + 1) (S - 1), by omega⟩ := by
  cases d <;> rfl

/-- Staying leaves the bounded tape head unchanged. -/
@[simp, grind =]
lemma moveFin_stay {S : ℕ} (i : Fin S) : moveFin HeadDir.stay i = i := by rfl

/-- Numeric head index after a clamped left move. -/
@[simp, grind =]
lemma moveFin_left_val {S : ℕ} (i : Fin S) : (moveFin HeadDir.left i).1 = i.1 - 1 := by rfl

/-- Numeric head index after a clamped right move. -/
@[simp, grind =]
lemma moveFin_right_val {S : ℕ} (i : Fin S) :
    (moveFin HeadDir.right i).1 = min (i.1 + 1) (S - 1) := by rfl

/-- Moving left from a strictly positive cell index decrements the position by $1$. -/
theorem moveFin_left_of_pos {S : ℕ} {i : Fin S} (hi : 0 < i.1) :
    (moveFin HeadDir.left i).1 + 1 = i.1 := by
  simp only [moveFin_left_val]; omega

/-- Moving right when $i + 1 < S$ increments the cell index by $1$. -/
theorem moveFin_right_of_lt {S : ℕ} {i : Fin S} (hi : i.1 + 1 < S) :
    (moveFin HeadDir.right i).1 = i.1 + 1 := by
  simp only [moveFin_right_val]; omega

/-- Moving `d` on `Fin S` never decreases the index by more than $1$. -/
theorem pred_le_moveFin_val {S : ℕ} (d : HeadDir) (i : Fin S) :
    i.1 - 1 ≤ (moveFin d i).1 := by
  cases d <;> simp; omega

/-- Moving `d` on `Fin S` never increases the index by more than $1$. -/
theorem moveFin_val_le_succ {S : ℕ} (d : HeadDir) (i : Fin S) :
    (moveFin d i).1 ≤ i.1 + 1 := by
  cases d <;> simp; omega

/-- In the interior where `d.move i.1 < S`, `moveFin d i` agrees numerically with `d.move i.1`. -/
theorem moveFin_val_eq_move_of_lt {S : ℕ} (d : HeadDir) {i : Fin S} (hi : d.move i.1 < S) :
    (moveFin d i).1 = d.move i.1 := by
  cases d
  · simp
  · simp
  · simp at hi ⊢; omega

end HeadMove

section MachineAndConfig

/-- Single transition branch of an alternating Turing machine over control state type `Q` and
tape alphabet `Γ`. -/
@[ext]
structure AltTransition (Q : Type u) (Γ : Type v) where
  /-- Control state entered after taking this transition. -/
  nextState : Q
  /-- Symbol written to the currently scanned tape cell. -/
  writeSym : Γ
  /-- Head movement direction applied after writing. -/
  dir : HeadDir
  deriving DecidableEq, Repr

/-- Strictly alternating $2$-branching alternating Turing machine over control state type `Q`
and tape alphabet `Γ`. -/
@[ext]
structure AlternatingTM (Q : Type u) (Γ : Type v) where
  /-- Initial control state. -/
  initState : Q
  /-- Blank tape symbol used to pad cells beyond the input word. -/
  blank : Γ
  /-- Quantifier mode (`univ` or `exist`) assigned to each control state. -/
  quant : Q → AltQuantifier
  /-- Outgoing transition list available from `(q, a)`. -/
  trans : Q → Γ → List (AltTransition Q Γ)

namespace AlternatingTM

/-- Well-formedness invariants for a strictly alternating $2$-branching ATM:
1. the initial state is universal (`univ`),
2. every state-symbol pair `(q, a)` has either $0$ or $2$ transitions, and
3. every transition moves left or right (`isLRMove`) and flips the quantifier mode. -/
def IsWellFormed {Q : Type u} {Γ : Type v} (M : AlternatingTM Q Γ) : Prop :=
  M.quant M.initState = .univ ∧
    (∀ q a, (M.trans q a).length = 0 ∨ (M.trans q a).length = 2) ∧
    ∀ q a t, t ∈ M.trans q a → isLRMove t.dir ∧ M.quant t.nextState = (M.quant q).flip

/-- Definitional unfolding of `Turing.AlternatingTM.IsWellFormed`. -/
lemma isWellFormed_def {Q : Type u} {Γ : Type v} (M : AlternatingTM Q Γ) :
    M.IsWellFormed =
      (M.quant M.initState = .univ ∧
        (∀ q a, (M.trans q a).length = 0 ∨ (M.trans q a).length = 2) ∧
        ∀ q a t, t ∈ M.trans q a → isLRMove t.dir ∧ M.quant t.nextState = (M.quant q).flip) := by
  rfl

/-- Equivalence characterization of `Turing.AlternatingTM.IsWellFormed`. -/
@[simp, grind =]
lemma isWellFormed_iff {Q : Type u} {Γ : Type v} {M : AlternatingTM Q Γ} :
    M.IsWellFormed ↔
      M.quant M.initState = .univ ∧
        (∀ q a, (M.trans q a).length = 0 ∨ (M.trans q a).length = 2) ∧
        ∀ q a t, t ∈ M.trans q a → isLRMove t.dir ∧ M.quant t.nextState = (M.quant q).flip :=
  Iff.rfl

end AlternatingTM

/-- Bounded-space configuration of an alternating Turing machine with workspace size `S`. -/
@[ext]
structure SpaceConfig (Q : Type u) (Γ : Type v) (S : ℕ) where
  /-- Current control state. -/
  state : Q
  /-- Current tape head position in `Fin S`. -/
  head : Fin S
  /-- Current tape contents indexed by `Fin S`. -/
  tape : Fin S → Γ

namespace SpaceConfig

variable {Q : Type u} {Γ : Type v} {S : ℕ}

/-- Tape symbol currently scanned under the head in configuration `c`. -/
def read (c : SpaceConfig Q Γ S) : Γ := c.tape c.head

/-- Definitional unfolding of `Turing.SpaceConfig.read`. -/
lemma read_def (c : SpaceConfig Q Γ S) : c.read = c.tape c.head := by rfl

/-- Evaluation of `Turing.SpaceConfig.read`. -/
@[simp, grind =]
lemma read_apply (c : SpaceConfig Q Γ S) : c.read = c.tape c.head := by rfl

/-- Quantifier mode of the control state of configuration `c` in machine `M`. -/
def quant (M : AlternatingTM Q Γ) (c : SpaceConfig Q Γ S) : AltQuantifier := M.quant c.state

/-- Definitional unfolding of `Turing.SpaceConfig.quant`. -/
lemma quant_def (M : AlternatingTM Q Γ) (c : SpaceConfig Q Γ S) :
    c.quant M = M.quant c.state := by rfl

/-- Evaluation of `Turing.SpaceConfig.quant`. -/
@[simp, grind =]
lemma quant_apply (M : AlternatingTM Q Γ) (c : SpaceConfig Q Γ S) :
    c.quant M = M.quant c.state := by rfl

/-- Applies transition `t` to configuration `c`, updating the control state, overwriting the
scanned cell, and updating the head index via `moveFin`. -/
def step (c : SpaceConfig Q Γ S) (t : AltTransition Q Γ) : SpaceConfig Q Γ S :=
  { state := t.nextState
    head := moveFin t.dir c.head
    tape := fun j ↦ if j = c.head then t.writeSym else c.tape j }

/-- Definitional unfolding of `Turing.SpaceConfig.step`. -/
lemma step_def (c : SpaceConfig Q Γ S) (t : AltTransition Q Γ) :
    c.step t =
      { state := t.nextState
        head := moveFin t.dir c.head
        tape := fun j ↦ if j = c.head then t.writeSym else c.tape j } := by rfl

/-- Control state after taking a transition step. -/
@[simp, grind =]
lemma step_state (c : SpaceConfig Q Γ S) (t : AltTransition Q Γ) :
    (c.step t).state = t.nextState := by rfl

/-- Tape head position after taking a transition step. -/
@[simp, grind =]
lemma step_head (c : SpaceConfig Q Γ S) (t : AltTransition Q Γ) :
    (c.step t).head = moveFin t.dir c.head := by rfl

/-- Taking a transition step overwrites the previously scanned tape cell. -/
@[simp, grind =]
lemma step_tape_self (c : SpaceConfig Q Γ S) (t : AltTransition Q Γ) :
    (c.step t).tape c.head = t.writeSym := by
  simp [step]

/-- Taking a transition step preserves every tape cell other than the scanned one. -/
@[simp, grind =]
lemma step_tape_of_ne (c : SpaceConfig Q Γ S) (t : AltTransition Q Γ) {j : Fin S}
    (hj : j ≠ c.head) : (c.step t).tape j = c.tape j := by
  simp [step, hj]

/-- Single-step transition relation `IsStep M c₀ c₁ t`: `t` is an outgoing transition from
`(c₀.state, c₀.read)` and `c₁ = c₀.step t`. -/
def IsStep (M : AlternatingTM Q Γ) (c₀ c₁ : SpaceConfig Q Γ S)
    (t : AltTransition Q Γ) : Prop :=
  t ∈ M.trans c₀.state c₀.read ∧ c₁ = c₀.step t

/-- Definitional unfolding of `Turing.SpaceConfig.IsStep`. -/
lemma isStep_def (M : AlternatingTM Q Γ) (c₀ c₁ : SpaceConfig Q Γ S)
    (t : AltTransition Q Γ) :
    IsStep M c₀ c₁ t = (t ∈ M.trans c₀.state c₀.read ∧ c₁ = c₀.step t) := by rfl

/-- Equivalence characterization of `Turing.SpaceConfig.IsStep`. -/
@[simp, grind =]
lemma isStep_iff {M : AlternatingTM Q Γ} {c₀ c₁ : SpaceConfig Q Γ S}
    {t : AltTransition Q Γ} :
    IsStep M c₀ c₁ t ↔ t ∈ M.trans c₀.state c₀.read ∧ c₁ = c₀.step t := Iff.rfl

end SpaceConfig

namespace AlternatingTM

/-- Initial configuration of `M` on input word `w` using workspace size $2^{|w|}$, with head at
cell $0$ and cells beyond `w` filled by `M.blank`. -/
def initConfig {Q : Type u} {Γ : Type v} (M : AlternatingTM Q Γ) (w : List Γ) :
    SpaceConfig Q Γ (2 ^ w.length) :=
  { state := M.initState
    head := ⟨0, Nat.two_pow_pos w.length⟩
    tape := fun i ↦ w.getD i.1 M.blank }

/-- Definitional unfolding of `Turing.AlternatingTM.initConfig`. -/
lemma initConfig_def {Q : Type u} {Γ : Type v} (M : AlternatingTM Q Γ) (w : List Γ) :
    M.initConfig w =
      { state := M.initState
        head := ⟨0, Nat.two_pow_pos w.length⟩
        tape := fun i ↦ w.getD i.1 M.blank } := by rfl

/-- Initial configuration starts in `M.initState`. -/
@[simp, grind =]
lemma initConfig_state {Q : Type u} {Γ : Type v} (M : AlternatingTM Q Γ) (w : List Γ) :
    (M.initConfig w).state = M.initState := by rfl

/-- Initial configuration places the tape head at cell $0$. -/
@[simp, grind =]
lemma initConfig_head {Q : Type u} {Γ : Type v} (M : AlternatingTM Q Γ) (w : List Γ) :
    (M.initConfig w).head = ⟨0, Nat.two_pow_pos w.length⟩ := by rfl

/-- Initial configuration tape contents match `w` padded with `M.blank`. -/
@[simp, grind =]
lemma initConfig_tape {Q : Type u} {Γ : Type v} (M : AlternatingTM Q Γ) (w : List Γ)
    (i : Fin (2 ^ w.length)) : (M.initConfig w).tape i = w.getD i.1 M.blank := by rfl

end AlternatingTM

end MachineAndConfig

section Acceptance

namespace AlternatingTM

variable {Q : Type u} {Γ : Type v}

/-- Predicate stating that `(valid, cfg)` forms an accepting infinite binary computation tree of
`M` in space `S`: the root `[]` is valid, every valid node has exactly $2$ outgoing transitions,
both children are valid and match transitions `0` and `1` at universal states, and at least one
child is valid and matches transition `i` at existential states. -/
def IsAcceptingTree (M : AlternatingTM Q Γ) {S : ℕ}
    (valid : List (Fin 2) → Prop) (cfg : List (Fin 2) → SpaceConfig Q Γ S) : Prop :=
  valid [] ∧
  ∀ p : List (Fin 2), valid p →
    ∃ hlen : (M.trans (cfg p).state (cfg p).read).length = 2,
      match M.quant (cfg p).state with
      | .univ => ∀ i : Fin 2,
          valid (p ++ [i]) ∧
          cfg (p ++ [i]) =
            (cfg p).step ((M.trans (cfg p).state (cfg p).read)[i.1]'(by omega))
      | .exist => ∃ i : Fin 2,
          valid (p ++ [i]) ∧
          cfg (p ++ [i]) =
            (cfg p).step ((M.trans (cfg p).state (cfg p).read)[i.1]'(by omega))

/-- Definitional unfolding of `Turing.AlternatingTM.IsAcceptingTree`. -/
lemma isAcceptingTree_def (M : AlternatingTM Q Γ) {S : ℕ}
    (valid : List (Fin 2) → Prop) (cfg : List (Fin 2) → SpaceConfig Q Γ S) :
    M.IsAcceptingTree valid cfg =
      (valid [] ∧
        ∀ p : List (Fin 2), valid p →
          ∃ hlen : (M.trans (cfg p).state (cfg p).read).length = 2,
            match M.quant (cfg p).state with
            | .univ => ∀ i : Fin 2,
                valid (p ++ [i]) ∧
                cfg (p ++ [i]) =
                  (cfg p).step ((M.trans (cfg p).state (cfg p).read)[i.1]'(by omega))
            | .exist => ∃ i : Fin 2,
                valid (p ++ [i]) ∧
                cfg (p ++ [i]) =
                  (cfg p).step ((M.trans (cfg p).state (cfg p).read)[i.1]'(by omega))) := by
  rfl

/-- Equivalence characterization of `Turing.AlternatingTM.IsAcceptingTree`. -/
@[simp, grind =]
lemma isAcceptingTree_iff {M : AlternatingTM Q Γ} {S : ℕ}
    {valid : List (Fin 2) → Prop} {cfg : List (Fin 2) → SpaceConfig Q Γ S} :
    M.IsAcceptingTree valid cfg ↔
      valid [] ∧
        ∀ p : List (Fin 2), valid p →
          ∃ hlen : (M.trans (cfg p).state (cfg p).read).length = 2,
            match M.quant (cfg p).state with
            | .univ => ∀ i : Fin 2,
                valid (p ++ [i]) ∧
                cfg (p ++ [i]) =
                  (cfg p).step ((M.trans (cfg p).state (cfg p).read)[i.1]'(by omega))
            | .exist => ∃ i : Fin 2,
                valid (p ++ [i]) ∧
                cfg (p ++ [i]) =
                  (cfg p).step ((M.trans (cfg p).state (cfg p).read)[i.1]'(by omega)) :=
  Iff.rfl

/-- Acceptance of `M` starting from configuration `c` in space `S`. -/
def AcceptsFrom (M : AlternatingTM Q Γ) {S : ℕ} (c : SpaceConfig Q Γ S) : Prop :=
  ∃ (valid : List (Fin 2) → Prop) (cfg : List (Fin 2) → SpaceConfig Q Γ S),
    M.IsAcceptingTree valid cfg ∧ cfg [] = c

/-- Definitional unfolding of `Turing.AlternatingTM.AcceptsFrom`. -/
lemma acceptsFrom_def (M : AlternatingTM Q Γ) {S : ℕ} (c : SpaceConfig Q Γ S) :
    M.AcceptsFrom c =
      (∃ (valid : List (Fin 2) → Prop) (cfg : List (Fin 2) → SpaceConfig Q Γ S),
        M.IsAcceptingTree valid cfg ∧ cfg [] = c) := by rfl

/-- Equivalence characterization of `Turing.AlternatingTM.AcceptsFrom`. -/
@[simp, grind =]
lemma acceptsFrom_iff {M : AlternatingTM Q Γ} {S : ℕ} {c : SpaceConfig Q Γ S} :
    M.AcceptsFrom c ↔
      ∃ (valid : List (Fin 2) → Prop) (cfg : List (Fin 2) → SpaceConfig Q Γ S),
        M.IsAcceptingTree valid cfg ∧ cfg [] = c := Iff.rfl

/-- Exponential-space acceptance predicate of `M` on input word `w`. -/
def Accepts (M : AlternatingTM Q Γ) (w : List Γ) : Prop :=
  M.AcceptsFrom (M.initConfig w)

/-- Definitional unfolding of `Turing.AlternatingTM.Accepts`. -/
lemma accepts_def (M : AlternatingTM Q Γ) (w : List Γ) :
    M.Accepts w = M.AcceptsFrom (M.initConfig w) := by rfl

/-- Equivalence characterization of `Turing.AlternatingTM.Accepts`. -/
@[simp, grind =]
lemma accepts_iff {M : AlternatingTM Q Γ} {w : List Γ} :
    M.Accepts w ↔ M.AcceptsFrom (M.initConfig w) := Iff.rfl

/-- Language of input words over `Γ` accepted by `M` in space $2^{|w|}$. -/
def AcceptsLang (M : AlternatingTM Q Γ) : Set (List Γ) := {w | M.Accepts w}

/-- Definitional unfolding of `Turing.AlternatingTM.AcceptsLang`. -/
lemma acceptsLang_def (M : AlternatingTM Q Γ) : M.AcceptsLang = {w | M.Accepts w} := by rfl

/-- Membership characterization for `Turing.AlternatingTM.AcceptsLang`. -/
@[simp, grind =]
lemma mem_acceptsLang {M : AlternatingTM Q Γ} {w : List Γ} :
    w ∈ M.AcceptsLang ↔ M.Accepts w := Iff.rfl

private lemma isAcceptingTree_shift {M : AlternatingTM Q Γ} {S : ℕ}
    {valid : List (Fin 2) → Prop} {cfg : List (Fin 2) → SpaceConfig Q Γ S}
    (htree : M.IsAcceptingTree valid cfg) (i : Fin 2) (hvi : valid [i]) :
    M.IsAcceptingTree (fun p ↦ valid (i :: p)) (fun p ↦ cfg (i :: p)) := by
  refine ⟨hvi, fun p hp ↦ ?_⟩
  rcases htree.2 (i :: p) hp with ⟨hlen, hbr⟩
  refine ⟨hlen, ?_⟩
  cases hq : M.quant (cfg (i :: p)).state <;> simp only [hq] at hbr ⊢
  · intro j
    simpa [List.cons_append] using hbr j
  · rcases hbr with ⟨j, hj, hcfg⟩
    exact ⟨j, by simpa [List.cons_append] using hj, by simpa [List.cons_append] using hcfg⟩

/-- Root unfolding of `AcceptsFrom`: any accepting configuration has $2$ outgoing transitions
and yields accepting subtrees according to the root quantifier mode. -/
theorem AcceptsFrom.unfold {M : AlternatingTM Q Γ} {S : ℕ} {c : SpaceConfig Q Γ S}
    (h : M.AcceptsFrom c) :
    ∃ hlen : (M.trans c.state c.read).length = 2,
      match M.quant c.state with
      | .univ => ∀ i : Fin 2,
          M.AcceptsFrom (c.step ((M.trans c.state c.read)[i.1]'(by omega)))
      | .exist => ∃ i : Fin 2,
          M.AcceptsFrom (c.step ((M.trans c.state c.read)[i.1]'(by omega))) := by
  rcases h with ⟨valid, cfg, htree, rfl⟩
  rcases htree.2 [] htree.1 with ⟨hlen, hbr⟩
  refine ⟨hlen, ?_⟩
  cases hq : M.quant (cfg []).state <;> simp only [hq] at hbr ⊢
  · intro i
    rcases hbr i with ⟨hvi, hci⟩
    exact ⟨fun p ↦ valid (i :: p), fun p ↦ cfg (i :: p),
      isAcceptingTree_shift htree i hvi, hci⟩
  · rcases hbr with ⟨i, hvi, hci⟩
    exact ⟨i, fun p ↦ valid (i :: p), fun p ↦ cfg (i :: p),
      isAcceptingTree_shift htree i hvi, hci⟩

/-- One-step characterization of acceptance at a universal ($\forall$) configuration. -/
theorem acceptsFrom_univ_iff {M : AlternatingTM Q Γ} {S : ℕ} {c : SpaceConfig Q Γ S}
    (hq : M.quant c.state = .univ) :
    M.AcceptsFrom c ↔
      ∃ hlen : (M.trans c.state c.read).length = 2,
        ∀ i : Fin 2, M.AcceptsFrom (c.step ((M.trans c.state c.read)[i.1]'(by omega))) := by
  refine ⟨fun h ↦ ?_, fun ⟨hlen, hall⟩ ↦ ?_⟩
  · have hu := h.unfold
    rw [hq] at hu
    exact hu
  · choose valid0 cfg0 ht0 hc0 using hall 0
    choose valid1 cfg1 ht1 hc1 using hall 1
    let valid : List (Fin 2) → Prop
      | [] => True
      | b :: p => if b = 0 then valid0 p else valid1 p
    let cfg : List (Fin 2) → SpaceConfig Q Γ S
      | [] => c
      | b :: p => if b = 0 then cfg0 p else cfg1 p
    refine ⟨valid, cfg, ⟨trivial, fun p hp ↦ ?_⟩, rfl⟩
    cases p with
    | nil =>
      refine ⟨hlen, ?_⟩
      rw [hq]
      intro i
      fin_cases i
      · exact ⟨by simp [valid, ht0.1], by simp [cfg, hc0]⟩
      · exact ⟨by simp [valid, ht1.1], by simp [cfg, hc1]⟩
    | cons b p =>
      fin_cases b
      · simpa [valid, cfg, List.cons_append] using ht0.2 p hp
      · simpa [valid, cfg, List.cons_append] using ht1.2 p hp

/-- One-step characterization of acceptance at an existential ($\exists$) configuration. -/
theorem acceptsFrom_exist_iff {M : AlternatingTM Q Γ} {S : ℕ} {c : SpaceConfig Q Γ S}
    (hq : M.quant c.state = .exist) :
    M.AcceptsFrom c ↔
      ∃ hlen : (M.trans c.state c.read).length = 2,
        ∃ i : Fin 2, M.AcceptsFrom (c.step ((M.trans c.state c.read)[i.1]'(by omega))) := by
  refine ⟨fun h ↦ ?_, fun ⟨hlen, i₀, hi₀⟩ ↦ ?_⟩
  · have hu := h.unfold
    rw [hq] at hu
    exact hu
  · rcases hi₀ with ⟨valid0, cfg0, ht0, hc0⟩
    let valid : List (Fin 2) → Prop
      | [] => True
      | j :: p => j = i₀ ∧ valid0 p
    let cfg : List (Fin 2) → SpaceConfig Q Γ S
      | [] => c
      | _ :: p => cfg0 p
    refine ⟨valid, cfg, ⟨trivial, fun p hp ↦ ?_⟩, rfl⟩
    cases p with
    | nil =>
      refine ⟨hlen, ?_⟩
      rw [hq]
      exact ⟨i₀, ⟨rfl, ht0.1⟩, hc0⟩
    | cons j p =>
      rcases hp with ⟨rfl, hp0⟩
      rcases ht0.2 p hp0 with ⟨hlenp, hbrp⟩
      refine ⟨hlenp, ?_⟩
      cases hqp : M.quant (cfg0 p).state <;> simp only [hqp] at hbrp ⊢
      · intro k
        rcases hbrp k with ⟨hvk, hck⟩
        exact ⟨⟨rfl, by simpa [List.cons_append] using hvk⟩,
          by simpa [cfg, List.cons_append] using hck⟩
      · rcases hbrp with ⟨k, hvk, hck⟩
        exact ⟨k, ⟨rfl, by simpa [List.cons_append] using hvk⟩,
          by simpa [cfg, List.cons_append] using hck⟩

/-- Any configuration with an empty transition list is non-accepting. -/
theorem not_acceptsFrom_of_trans_empty {M : AlternatingTM Q Γ} {S : ℕ}
    {c : SpaceConfig Q Γ S} (h : M.trans c.state c.read = []) : ¬ M.AcceptsFrom c := by
  intro ha
  rcases ha.unfold with ⟨hlen, _⟩
  rw [h, List.length_nil] at hlen
  cases hlen

private inductive StrictValid {Q : Type u} {Γ : Type v} {S : ℕ}
    (M : AlternatingTM Q Γ) (cfg : List (Fin 2) → SpaceConfig Q Γ S)
    (chosen : List (Fin 2) → Fin 2) : List (Fin 2) → Prop
  | nil : StrictValid M cfg chosen []
  | univ {p : List (Fin 2)} (i : Fin 2) :
      StrictValid M cfg chosen p → M.quant (cfg p).state = .univ →
      StrictValid M cfg chosen (p ++ [i])
  | exist {p : List (Fin 2)} :
      StrictValid M cfg chosen p → M.quant (cfg p).state = .exist →
      StrictValid M cfg chosen (p ++ [chosen p])

private lemma append_singleton_inj {α : Type*} {p q : List α} {a b : α}
    (h : p ++ [a] = q ++ [b]) : p = q ∧ a = b :=
  ⟨List.append_inj_left' h rfl, List.singleton_inj.mp (List.append_inj_right' h rfl)⟩

private lemma strictValid_append_inv {Q : Type u} {Γ : Type v} {S : ℕ}
    {M : AlternatingTM Q Γ} {cfg : List (Fin 2) → SpaceConfig Q Γ S}
    {chosen : List (Fin 2) → Fin 2} {p : List (Fin 2)} {j : Fin 2}
    (h : StrictValid M cfg chosen (p ++ [j])) :
    StrictValid M cfg chosen p ∧
      (M.quant (cfg p).state = .exist → j = chosen p) := by
  generalize hpath : p ++ [j] = path at h
  cases h with
  | nil => exact absurd hpath (List.append_ne_nil_of_right_ne_nil _ (by simp))
  | @univ q i hq hu =>
    rcases append_singleton_inj hpath.symm with ⟨rfl, rfl⟩
    exact ⟨hq, fun he ↦ by rw [hu] at he; cases he⟩
  | @exist q hq he =>
    rcases append_singleton_inj hpath.symm with ⟨rfl, rfl⟩
    exact ⟨hq, fun _ ↦ rfl⟩

private def HasTreeEdge {Q : Type u} {Γ : Type v} {S : ℕ}
    (M : AlternatingTM Q Γ) (valid : List (Fin 2) → Prop)
    (cfg : List (Fin 2) → SpaceConfig Q Γ S) (p : List (Fin 2)) (i : Fin 2) : Prop :=
  valid (p ++ [i]) ∧
    ∃ hlen : (M.trans (cfg p).state (cfg p).read).length = 2,
      cfg (p ++ [i]) = (cfg p).step ((M.trans (cfg p).state (cfg p).read)[i.1]'(by omega))

/-- Every accepting computation from `c` admits a prefix-closed, edge-consistent accepting
computation tree with a unique valid child at every valid existential node. -/
theorem AcceptsFrom.exists_strict_tree {M : AlternatingTM Q Γ} {S : ℕ}
    {c : SpaceConfig Q Γ S} (h : M.AcceptsFrom c) :
    ∃ (valid : List (Fin 2) → Prop) (cfg : List (Fin 2) → SpaceConfig Q Γ S),
      M.IsAcceptingTree valid cfg ∧ cfg [] = c ∧
      (∀ p i, valid (p ++ [i]) →
        valid p ∧ ∃ hlen : (M.trans (cfg p).state (cfg p).read).length = 2,
          cfg (p ++ [i]) =
            (cfg p).step ((M.trans (cfg p).state (cfg p).read)[i.1]'(by omega))) ∧
      ∀ p, valid p → M.quant (cfg p).state = .exist →
        ∃! i : Fin 2, valid (p ++ [i]) ∧
          ∃ hlen : (M.trans (cfg p).state (cfg p).read).length = 2,
            cfg (p ++ [i]) =
              (cfg p).step ((M.trans (cfg p).state (cfg p).read)[i.1]'(by omega)) := by
  classical
  -- Step 1: pick one accepting child at each existential node and restrict validity inductively.
  rcases h with ⟨valid0, cfg, htree, hroot⟩
  let chosen (p : List (Fin 2)) : Fin 2 :=
    if hex : ∃ i : Fin 2, HasTreeEdge M valid0 cfg p i then Classical.choose hex else 0
  let validS : List (Fin 2) → Prop := StrictValid M cfg chosen
  have hchosen_spec : ∀ p, (∃ i : Fin 2, HasTreeEdge M valid0 cfg p i) →
      HasTreeEdge M valid0 cfg p (chosen p) := by
    intro p hex
    have hc : chosen p = Classical.choose hex := by
      dsimp only [chosen]
      simp [hex]
    rw [hc]
    exact Classical.choose_spec hex
  -- Step 2: prove `validS` refines `valid0` and satisfies prefix-closed edge consistency.
  have hsub : ∀ p, validS p → valid0 p := fun p hp ↦ by
    induction hp with
    | nil => exact htree.1
    | @univ q i _ hu ih =>
      rcases htree.2 q ih with ⟨hlen, hbr⟩
      rw [hu] at hbr
      exact (hbr i).1
    | @exist q _ he ih =>
      rcases htree.2 q ih with ⟨hlen, hbr⟩
      rw [he] at hbr
      rcases hbr with ⟨i, hvi, hci⟩
      exact (hchosen_spec q ⟨i, hvi, hlen, hci⟩).1
  have hprefEdge : ∀ p i, validS (p ++ [i]) →
      validS p ∧ ∃ hlen : (M.trans (cfg p).state (cfg p).read).length = 2,
        cfg (p ++ [i]) =
          (cfg p).step ((M.trans (cfg p).state (cfg p).read)[i.1]'(by omega)) := by
    intro p i hpi
    rcases strictValid_append_inv hpi with ⟨hp, hexist⟩
    refine ⟨hp, ?_⟩
    rcases htree.2 p (hsub p hp) with ⟨hlen, hbr⟩
    cases hq : M.quant (cfg p).state <;> simp only [hq] at hbr
    · exact ⟨hlen, (hbr i).2⟩
    · have hid : i = chosen p := hexist hq
      subst hid
      rcases hbr with ⟨j, hvj, hcj⟩
      exact ⟨hlen, (hchosen_spec p ⟨j, hvj, hlen, hcj⟩).2.2⟩
  -- Step 3: assemble the accepting tree axioms and existential child uniqueness.
  refine ⟨validS, cfg, ⟨StrictValid.nil, fun p hp ↦ ?_⟩, hroot, hprefEdge, fun p hp he ↦ ?_⟩
  · rcases htree.2 p (hsub p hp) with ⟨hlen, hbr⟩
    refine ⟨hlen, ?_⟩
    cases hq : M.quant (cfg p).state <;> simp only [hq] at hbr ⊢
    · intro i
      exact ⟨StrictValid.univ i hp hq, (hbr i).2⟩
    · rcases hbr with ⟨i, hvi, hci⟩
      exact ⟨chosen p, StrictValid.exist hp hq, (hchosen_spec p ⟨i, hvi, hlen, hci⟩).2.2⟩
  · rcases htree.2 p (hsub p hp) with ⟨hlen, hbr⟩
    rw [he] at hbr
    rcases hbr with ⟨i, hvi, hci⟩
    refine ⟨chosen p, ⟨StrictValid.exist hp he, hlen, (hchosen_spec p ⟨i, hvi, hlen, hci⟩).2.2⟩,
      fun j hj ↦ (strictValid_append_inv hj.1).2 he⟩

/-- In a well-formed ATM, every valid node at depth `p.length` in a prefix-closed, edge-consistent
accepting tree alternates quantifier mode according to the parity of `p.length`. -/
theorem IsWellFormed.quant_of_prefixClosed_tree {M : AlternatingTM Q Γ} (hwf : M.IsWellFormed)
    {S : ℕ} {valid : List (Fin 2) → Prop} {cfg : List (Fin 2) → SpaceConfig Q Γ S}
    (hprefEdge : ∀ p i, valid (p ++ [i]) →
      valid p ∧ ∃ hlen : (M.trans (cfg p).state (cfg p).read).length = 2,
        cfg (p ++ [i]) =
          (cfg p).step ((M.trans (cfg p).state (cfg p).read)[i.1]'(by omega)))
    (p : List (Fin 2)) (hp : valid p) :
    M.quant (cfg p).state =
      if p.length % 2 = 0 then M.quant (cfg []).state else (M.quant (cfg []).state).flip := by
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton q i ih =>
    rcases hprefEdge q i hp with ⟨hq, hlen, hcfg⟩
    have ihq := ih hq
    have hmem : (M.trans (cfg q).state (cfg q).read)[i.1]'(by omega) ∈
        M.trans (cfg q).state (cfg q).read := List.getElem_mem _
    have hflip := (hwf.2.2 _ _ _ hmem).2
    rw [hcfg, SpaceConfig.step_state, hflip, ihq]
    simp only [List.length_append, List.length_singleton]
    by_cases hpar : q.length % 2 = 0
    · simp [hpar, show (q.length + 1) % 2 ≠ 0 by omega]
    · simp [hpar, show (q.length + 1) % 2 = 0 by omega]

end AlternatingTM

end Acceptance

section Witnesses

/-- A $2$-state well-formed ATM over `Bool` that loops universally and existentially, accepting
every input word. -/
def altLoopAcceptTM : AlternatingTM (Fin 2) Bool where
  initState := 0
  blank := false
  quant := fun | 0 => .univ | 1 => .exist
  trans q _ :=
    match q with
    | 0 => [⟨1, false, .right⟩, ⟨1, true, .left⟩]
    | 1 => [⟨0, false, .left⟩, ⟨0, true, .right⟩]

/-- Definitional unfolding of `Turing.altLoopAcceptTM`. -/
lemma altLoopAcceptTM_def :
    altLoopAcceptTM =
      { initState := (0 : Fin 2)
        blank := false
        quant := fun | 0 => .univ | 1 => .exist
        trans := fun q _ ↦
          match q with
          | 0 => [⟨1, false, .right⟩, ⟨1, true, .left⟩]
          | 1 => [⟨0, false, .left⟩, ⟨0, true, .right⟩] } := by rfl

/-- `Turing.altLoopAcceptTM` satisfies `AlternatingTM.IsWellFormed`. -/
theorem altLoopAcceptTM_isWellFormed : altLoopAcceptTM.IsWellFormed := by
  refine ⟨by rfl, fun q a ↦ ?_, fun q a t ht ↦ ?_⟩
  · fin_cases q <;> simp [altLoopAcceptTM]
  · fin_cases q <;>
      simp only [altLoopAcceptTM, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      rcases ht with rfl | rfl <;> exact ⟨by simp [isLRMove], by rfl⟩

/-- `Turing.altLoopAcceptTM` accepts every input word `w : List Bool`. -/
theorem altLoopAcceptTM_accepts (w : List Bool) : altLoopAcceptTM.Accepts w := by
  have hlen : ∀ q a, (altLoopAcceptTM.trans q a).length = 2 := fun q a ↦ by
    fin_cases q <;> rfl
  let stepFn (c : SpaceConfig (Fin 2) Bool (2 ^ w.length)) (i : Fin 2) :
      SpaceConfig (Fin 2) Bool (2 ^ w.length) :=
    c.step ((altLoopAcceptTM.trans c.state c.read)[i.1]'(by rw [hlen]; exact i.2))
  let cfg : List (Fin 2) → SpaceConfig (Fin 2) Bool (2 ^ w.length) :=
    fun p ↦ p.foldl stepFn (altLoopAcceptTM.initConfig w)
  refine ⟨fun _ ↦ True, cfg, ⟨trivial, fun p _ ↦ ?_⟩, rfl⟩
  refine ⟨hlen _ _, ?_⟩
  cases hq : altLoopAcceptTM.quant (cfg p).state
  · intro i
    refine ⟨trivial, ?_⟩
    simp [cfg, List.foldl_append, stepFn]
  · refine ⟨0, trivial, ?_⟩
    simp [cfg, List.foldl_append, stepFn]

/-- A $2$-state well-formed ATM over `Bool` that branches from state `0` into state `1` and then
halts with an empty transition list at state `1`, rejecting every input word. -/
def altRejectTM : AlternatingTM (Fin 2) Bool where
  initState := 0
  blank := false
  quant := fun | 0 => .univ | 1 => .exist
  trans q _ :=
    match q with
    | 0 => [⟨1, false, .right⟩, ⟨1, false, .left⟩]
    | 1 => []

/-- Definitional unfolding of `Turing.altRejectTM`. -/
lemma altRejectTM_def :
    altRejectTM =
      { initState := (0 : Fin 2)
        blank := false
        quant := fun | 0 => .univ | 1 => .exist
        trans := fun q _ ↦
          match q with
          | 0 => [⟨1, false, .right⟩, ⟨1, false, .left⟩]
          | 1 => [] } := by rfl

/-- `Turing.altRejectTM` satisfies `AlternatingTM.IsWellFormed`. -/
theorem altRejectTM_isWellFormed : altRejectTM.IsWellFormed := by
  refine ⟨by rfl, fun q a ↦ ?_, fun q a t ht ↦ ?_⟩
  · fin_cases q <;> simp [altRejectTM]
  · fin_cases q
    · simp only [altRejectTM, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> exact ⟨by simp [isLRMove], by rfl⟩
    · simp [altRejectTM] at ht

/-- `Turing.altRejectTM` rejects every input word `w : List Bool`. -/
theorem not_altRejectTM_accepts (w : List Bool) : ¬ altRejectTM.Accepts w := by
  intro ha
  rcases ha.unfold with ⟨_, hbr⟩
  have hq0 : altRejectTM.quant (altRejectTM.initConfig w).state = .univ := by rfl
  rw [hq0] at hbr
  have h1 := hbr 0
  exact AlternatingTM.not_acceptsFrom_of_trans_empty (M := altRejectTM) rfl h1

/-- A $2$-state well-formed ATM over `Bool` that accepts `[true]` and rejects `[false]`,
demonstrating non-constant language recognition. -/
def altHeadTrueTM : AlternatingTM (Fin 2) Bool where
  initState := 0
  blank := false
  quant := fun | 0 => .univ | 1 => .exist
  trans q a :=
    match q, a with
    | 0, true => [⟨1, true, .right⟩, ⟨1, true, .left⟩]
    | 0, false => []
    | 1, _ => [⟨0, true, .left⟩, ⟨0, true, .right⟩]

/-- Definitional unfolding of `Turing.altHeadTrueTM`. -/
lemma altHeadTrueTM_def :
    altHeadTrueTM =
      { initState := (0 : Fin 2)
        blank := false
        quant := fun | 0 => .univ | 1 => .exist
        trans := fun q a ↦
          match q, a with
          | 0, true => [⟨1, true, .right⟩, ⟨1, true, .left⟩]
          | 0, false => []
          | 1, _ => [⟨0, true, .left⟩, ⟨0, true, .right⟩] } := by rfl

/-- `Turing.altHeadTrueTM` satisfies `AlternatingTM.IsWellFormed`. -/
theorem altHeadTrueTM_isWellFormed : altHeadTrueTM.IsWellFormed := by
  refine ⟨by rfl, fun q a ↦ ?_, fun q a t ht ↦ ?_⟩
  · fin_cases q <;> cases a <;> simp [altHeadTrueTM]
  · fin_cases q <;> cases a <;>
      simp only [altHeadTrueTM, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      rcases ht with rfl | rfl <;> exact ⟨by simp [isLRMove], by decide⟩

/-- `Turing.altHeadTrueTM` accepts the singleton word `[true]`. -/
theorem altHeadTrueTM_accepts_singleton_true : altHeadTrueTM.Accepts [true] := by
  -- Step 1: define trajectory `cfg` returning to cell `0` after each `0 → 1 → 0` cycle.
  let S := 2 ^ ([true] : List Bool).length
  let stepFn (c : SpaceConfig (Fin 2) Bool S) (i : Fin 2) : SpaceConfig (Fin 2) Bool S :=
    if c.state = 0 then
      c.step (if i = 0 then ⟨1, true, .right⟩ else ⟨1, true, .left⟩)
    else
      c.step ⟨0, true, .left⟩
  let cfg : List (Fin 2) → SpaceConfig (Fin 2) Bool S :=
    fun p ↦ p.foldl stepFn (altHeadTrueTM.initConfig [true])
  let valid : List (Fin 2) → Prop := fun p ↦
    ((cfg p).state = 0 ∧ (cfg p).head.1 = 0 ∧ (cfg p).tape ⟨0, Nat.two_pow_pos 1⟩ = true) ∨
    ((cfg p).state = 1 ∧ (cfg p).tape ⟨0, Nat.two_pow_pos 1⟩ = true)
  refine ⟨valid, cfg, ⟨Or.inl ⟨rfl, rfl, rfl⟩, fun p hp ↦ ?_⟩, rfl⟩
  -- Step 2: verify the branching invariant at universal state `0` and existential state `1`.
  rcases hp with ⟨hs0, hh0, ht0⟩ | ⟨hs1, ht0⟩
  · have hhd : (cfg p).head = ⟨0, Nat.two_pow_pos 1⟩ := Fin.ext hh0
    have hread : (cfg p).read = true := by
      rw [SpaceConfig.read_apply, hhd, ht0]
    have hlen : (altHeadTrueTM.trans (cfg p).state (cfg p).read).length = 2 := by
      rw [hs0, hread]; rfl
    refine ⟨hlen, ?_⟩
    rw [show altHeadTrueTM.quant (cfg p).state = .univ by rw [hs0]; rfl]
    intro i
    have hstep_cfg : cfg (p ++ [i]) =
        (cfg p).step (if i = 0 then ⟨1, true, .right⟩ else ⟨1, true, .left⟩) := by
      simp [cfg, List.foldl_append, stepFn, hs0]
    have htr : (altHeadTrueTM.trans (cfg p).state (cfg p).read)[i.1]'(by omega) =
        if i = 0 then ⟨1, true, .right⟩ else ⟨1, true, .left⟩ := by
      simp only [hs0, hread]
      fin_cases i <;> rfl
    dsimp only [valid]
    rw [hstep_cfg, htr]
    refine ⟨Or.inr ⟨?_, ?_⟩, rfl⟩
    · fin_cases i <;> simp
    · rw [← hhd, SpaceConfig.step_tape_self]
      fin_cases i <;> simp
  · have hlen : (altHeadTrueTM.trans (cfg p).state (cfg p).read).length = 2 := by
      rw [hs1]; cases (cfg p).read <;> rfl
    refine ⟨hlen, ?_⟩
    rw [show altHeadTrueTM.quant (cfg p).state = .exist by rw [hs1]; rfl]
    have hcfg0 : cfg (p ++ [0]) = (cfg p).step ⟨0, true, .left⟩ := by
      simp [cfg, List.foldl_append, stepFn, hs1]
    refine ⟨0, ?_, ?_⟩
    · dsimp only [valid]
      rw [hcfg0]
      refine Or.inl ⟨rfl, ?_, ?_⟩
      · have hlt : (cfg p).head.1 < 2 := (cfg p).head.2
        simp only [SpaceConfig.step_head, moveFin_left_val]
        omega
      · by_cases hhd : ⟨0, Nat.two_pow_pos 1⟩ = (cfg p).head
        · rw [hhd, SpaceConfig.step_tape_self]
        · rw [SpaceConfig.step_tape_of_ne _ _ hhd, ht0]
    · rw [hcfg0]
      simp only [hs1]
      rfl

/-- `Turing.altHeadTrueTM` rejects the singleton word `[false]`. -/
theorem not_altHeadTrueTM_accepts_singleton_false : ¬ altHeadTrueTM.Accepts [false] :=
  AlternatingTM.not_acceptsFrom_of_trans_empty (M := altHeadTrueTM) rfl

-- Non-vacuity and separation sanity check on the explicit 2-state witness machines.
example :
    altLoopAcceptTM.IsWellFormed ∧ altLoopAcceptTM.Accepts [false] ∧
      altRejectTM.IsWellFormed ∧ ¬ altRejectTM.Accepts [true] ∧
      altHeadTrueTM.IsWellFormed ∧ altHeadTrueTM.Accepts [true] ∧
      ¬ altHeadTrueTM.Accepts [false] :=
  ⟨altLoopAcceptTM_isWellFormed, altLoopAcceptTM_accepts [false],
    altRejectTM_isWellFormed, not_altRejectTM_accepts [true],
    altHeadTrueTM_isWellFormed, altHeadTrueTM_accepts_singleton_true,
    not_altHeadTrueTM_accepts_singleton_false⟩

end Witnesses

section FinAlternatingTM

/-- Concrete finite-state alternating Turing machine with state space `Fin numQ` and tape
alphabet `Fin numΓ`. -/
@[ext]
structure FinAlternatingTM : Type where
  /-- Number of control states. -/
  numQ : ℕ
  /-- Number of tape alphabet symbols. -/
  numΓ : ℕ
  /-- Initial control state in `Fin numQ`. -/
  initState : Fin numQ
  /-- Distinguished blank symbol in `Fin numΓ`. -/
  blank : Fin numΓ
  /-- Quantifier assignment on `Fin numQ`. -/
  quant : Fin numQ → AltQuantifier
  /-- Outgoing transition list for each `(q, a) : Fin numQ × Fin numΓ`. -/
  trans : Fin numQ → Fin numΓ → List (AltTransition (Fin numQ) (Fin numΓ))

namespace FinAlternatingTM

/-- Converts a concrete `FinAlternatingTM` into a general
`AlternatingTM (Fin M.numQ) (Fin M.numΓ)`. -/
def toAlternatingTM (M : FinAlternatingTM) : AlternatingTM (Fin M.numQ) (Fin M.numΓ) where
  initState := M.initState
  blank := M.blank
  quant := M.quant
  trans := M.trans

/-- Definitional unfolding of `Turing.FinAlternatingTM.toAlternatingTM`. -/
lemma toAlternatingTM_def (M : FinAlternatingTM) :
    M.toAlternatingTM =
      { initState := M.initState
        blank := M.blank
        quant := M.quant
        trans := M.trans } := by rfl

/-- Initial control state of the converted `AlternatingTM`. -/
@[simp, grind =]
lemma toAlternatingTM_initState (M : FinAlternatingTM) :
    M.toAlternatingTM.initState = M.initState := by rfl

/-- Blank symbol of the converted `AlternatingTM`. -/
@[simp, grind =]
lemma toAlternatingTM_blank (M : FinAlternatingTM) :
    M.toAlternatingTM.blank = M.blank := by rfl

/-- Quantifier assignment of the converted `AlternatingTM`. -/
@[simp, grind =]
lemma toAlternatingTM_quant (M : FinAlternatingTM) :
    M.toAlternatingTM.quant = M.quant := by rfl

/-- Transition table of the converted `AlternatingTM`. -/
@[simp, grind =]
lemma toAlternatingTM_trans (M : FinAlternatingTM) :
    M.toAlternatingTM.trans = M.trans := by rfl

/-- Well-formedness of a concrete `FinAlternatingTM`, delegated to `AlternatingTM.IsWellFormed`. -/
def IsWellFormed (M : FinAlternatingTM) : Prop := M.toAlternatingTM.IsWellFormed

/-- Definitional unfolding of `Turing.FinAlternatingTM.IsWellFormed`. -/
lemma isWellFormed_def (M : FinAlternatingTM) :
    M.IsWellFormed = M.toAlternatingTM.IsWellFormed := by rfl

/-- Equivalence characterization of `Turing.FinAlternatingTM.IsWellFormed`. -/
@[simp, grind =]
lemma isWellFormed_iff {M : FinAlternatingTM} :
    M.IsWellFormed ↔ M.toAlternatingTM.IsWellFormed := Iff.rfl

/-- Acceptance of a word `w : List (Fin M.numΓ)` by a concrete `FinAlternatingTM`. -/
def Accepts (M : FinAlternatingTM) (w : List (Fin M.numΓ)) : Prop :=
  M.toAlternatingTM.Accepts w

/-- Definitional unfolding of `Turing.FinAlternatingTM.Accepts`. -/
lemma accepts_def (M : FinAlternatingTM) (w : List (Fin M.numΓ)) :
    M.Accepts w = M.toAlternatingTM.Accepts w := by rfl

/-- Equivalence characterization of `Turing.FinAlternatingTM.Accepts`. -/
@[simp, grind =]
lemma accepts_iff {M : FinAlternatingTM} {w : List (Fin M.numΓ)} :
    M.Accepts w ↔ M.toAlternatingTM.Accepts w := Iff.rfl

/-- Language of words over `Fin M.numΓ` accepted by `M` in space $2^{|w|}$. -/
def AcceptsLang (M : FinAlternatingTM) : Set (List (Fin M.numΓ)) :=
  M.toAlternatingTM.AcceptsLang

/-- Definitional unfolding of `Turing.FinAlternatingTM.AcceptsLang`. -/
lemma acceptsLang_def (M : FinAlternatingTM) :
    M.AcceptsLang = M.toAlternatingTM.AcceptsLang := by rfl

/-- Membership characterization for `Turing.FinAlternatingTM.AcceptsLang`. -/
@[simp, grind =]
lemma mem_acceptsLang {M : FinAlternatingTM} {w : List (Fin M.numΓ)} :
    w ∈ M.AcceptsLang ↔ M.Accepts w := Iff.rfl

end FinAlternatingTM

end FinAlternatingTM

end Turing
