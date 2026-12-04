/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Computability.TuringMachine.Tape

/-!
# Normalized Alternating Turing Machines

This module develops the single-tape model of normalized alternating Turing machines over arbitrary
state and tape-alphabet universes `Q : Type u` and `Γ : Type v`, reusing `Turing.Dir` from Mathlib
for head movement directions:

- Control-state roles (`PaperLib.Computability.ATMStateKind`), binary-branching machine records
  (`PaperLib.Computability.NormalizedATM`), and finite-tape configurations
  (`PaperLib.Computability.ATMConfig`) tracking `left`, `headSym`, and `right` explicitly with exact
  tape word `tape`, materialized cell count `tapeLength`, and head position `headIndex`.
- Single-step transition semantics (`PaperLib.Computability.NormalizedATM.applyMove`,
  `PaperLib.Computability.NormalizedATM.Step`,
  `PaperLib.Computability.NormalizedATM.initialConfig`) and finite space-bounded accepting run
  trees (`PaperLib.Computability.NormalizedATM.AcceptsWithin`,
  `PaperLib.Computability.NormalizedATM.AcceptsConfig`,
  `PaperLib.Computability.NormalizedATM.Accepts`).
- Left-endmarker normalization (`PaperLib.Computability.NormalizedATM.IsNormalized`) and
  invariance of the single left endmarker at tape index `0`, polynomial space bounds
  (`PaperLib.Computability.NormalizedATM.SpaceBounded`), and the standard binary-tape convention
  (`PaperLib.Computability.NormalizedATM.IsStandardBoolTape`).
- Concrete 2-state normalized machines `PaperLib.Computability.acceptBoolATM` and
  `PaperLib.Computability.rejectBoolATM`, establishing unconditional non-vacuity, rejection, and
  sharpness of the `n + 2` tape-length bound at `n = 0`.

All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.ATMStateKind`: control-state roles (`«forall»`, `«exists»`, `accept`,
  `reject`).
- `PaperLib.Computability.NormalizedATM`: single-tape alternating Turing machine over `(Q, Γ)` with
  binary-branching transition table over `Turing.Dir`, distinct blank `blank` and left endmarker
  `leftEnd`.
- `PaperLib.Computability.ATMConfig`, `PaperLib.Computability.ATMConfig.tape`,
  `PaperLib.Computability.ATMConfig.tapeLength`, `PaperLib.Computability.ATMConfig.headIndex`:
  instantaneous single-tape configurations and tape-coordinate accessors.
- `PaperLib.Computability.NormalizedATM.applyMove`, `PaperLib.Computability.NormalizedATM.Step`,
  `PaperLib.Computability.NormalizedATM.initialConfig`: move execution, single-step relation, and
  initial configuration.
- `PaperLib.Computability.NormalizedATM.AcceptsWithin`,
  `PaperLib.Computability.NormalizedATM.AcceptsConfig`,
  `PaperLib.Computability.NormalizedATM.Accepts`: finite space-bounded accepting run trees and
  acceptance predicates.
- `PaperLib.Computability.NormalizedATM.IsNormalized`,
  `PaperLib.Computability.NormalizedATM.SpaceBounded`,
  `PaperLib.Computability.NormalizedATM.IsStandardBoolTape`: normalization, polynomial space
  bounds, and standard binary-tape convention.
- `PaperLib.Computability.acceptBoolATM`, `PaperLib.Computability.rejectBoolATM`: explicit 2-state
  normalized accepting and rejecting machines over `Fin 4`.

## Main results

- `PaperLib.Computability.ATMConfig.tape_length_eq`,
  `PaperLib.Computability.ATMConfig.headIndex_lt_tapeLength`,
  `PaperLib.Computability.ATMConfig.tape_getElem_headIndex`,
  `PaperLib.Computability.ATMConfig.tape_getElem?_eq`,
  `PaperLib.Computability.NormalizedATM.applyMove_tapeLength_le`: tape-coordinate formulas and
  single-step tape-length bound.
- `PaperLib.Computability.NormalizedATM.AcceptsWithin.tapeLength_le`,
  `PaperLib.Computability.NormalizedATM.AcceptsWithin.mono`,
  `PaperLib.Computability.NormalizedATM.acceptsWithin_not_reject`,
  `PaperLib.Computability.NormalizedATM.accepts_iff_exists_acceptsWithin`: soundness and
  monotonicity of space-bounded accepting run trees.
- `PaperLib.Computability.NormalizedATM.IsNormalized.applyMove_leftEnd_of_left_nil`,
  `PaperLib.Computability.NormalizedATM.IsNormalized.step_preserves_leftEnd_invariant`: preservation
  of the left-endmarker invariant along normalized transitions.
- `PaperLib.Computability.NormalizedATM.acceptsWithin_map_of_spaceBounded`,
  `PaperLib.Computability.NormalizedATM.acceptsWithin_boolTape_of_accepts`: subtype-free space
  extraction for encoded and binary-tape inputs.
- `PaperLib.Computability.acceptBoolATM_isStandardBoolTape`,
  `PaperLib.Computability.acceptBoolATM_acceptsWithin`,
  `PaperLib.Computability.acceptBoolATM_accepts`,
  `PaperLib.Computability.acceptBoolATM_spaceBounded`,
  `PaperLib.Computability.not_acceptBoolATM_acceptsWithin_one_nil`,
  `PaperLib.Computability.not_acceptBoolATM_spaceBounded_add_one`,
  `PaperLib.Computability.rejectBoolATM_isStandardBoolTape`,
  `PaperLib.Computability.not_rejectBoolATM_accepts`: acceptance, rejection, and `n + 2` sharpness
  witnesses under standard Lean axioms.

## References

* A. K. Chandra, D. C. Kozen, and L. J. Stockmeyer, *Alternation* (1981), Journal of the ACM 28(1),
  114--133, Sections 2--3, doi:10.1145/322234.322243.

## Tags

alternating Turing machine, space complexity, normalized tape, run tree
-/

public section

namespace PaperLib.Computability

universe u v

/-! ### 1. Alternating Turing Machine Carriers, Tape Configurations, and Transitions -/

/-- Role of a control state in an alternating Turing machine. -/
inductive ATMStateKind : Type
  /-- Universal branching state: both transitions must lead to accepting run trees. -/
  | «forall»
  /-- Existential branching state: at least one transition must lead to an accepting run tree. -/
  | «exists»
  /-- Halting accepting state. -/
  | accept
  /-- Halting rejecting state. -/
  | reject
  deriving DecidableEq, Repr, Inhabited

namespace ATMStateKind

/-- `ATMStateKind` has distinct halting roles `accept` and `reject`. -/
instance instNontrivial : Nontrivial ATMStateKind :=
  ⟨⟨.accept, .reject, by decide⟩⟩

end ATMStateKind

/-- Single-tape alternating Turing machine with binary branching transition table `delta` over
`Turing.Dir`, distinguished blank symbol `blank`, and left endmarker `leftEnd`. -/
@[ext]
structure NormalizedATM (Q : Type u) (Γ : Type v) : Type (max u v) where
  /-- Assignment of universal, existential, accepting, or rejecting role to each state. -/
  kind : Q → ATMStateKind
  /-- Initial control state. -/
  init : Q
  /-- Distinguished blank tape symbol. -/
  blank : Γ
  /-- Distinguished left endmarker symbol. -/
  leftEnd : Γ
  /-- Two-branch transition function returning left and right candidate transitions. -/
  delta : Q → Γ → (Q × Γ × Turing.Dir) × (Q × Γ × Turing.Dir)
  /-- The blank symbol and left endmarker are distinct. -/
  blank_ne_leftEnd : blank ≠ leftEnd

/-- Instantaneous single-tape configuration `w (q, a) w'` of an alternating Turing machine, with
`left = w`, `state = q`, `headSym = a`, and `right = w'`. -/
@[ext]
structure ATMConfig (Q : Type u) (Γ : Type v) : Type (max u v) where
  /-- Tape symbols strictly to the left of the head, ordered from left to right. -/
  left : List Γ
  /-- Current control state. -/
  state : Q
  /-- Symbol currently under the tape head. -/
  headSym : Γ
  /-- Tape symbols strictly to the right of the head, ordered from left to right. -/
  right : List Γ
  deriving DecidableEq, Repr

namespace ATMConfig

variable {Q : Type u} {Γ : Type v}

/-- Full linear tape word `c.left ++ [c.headSym] ++ c.right` of configuration `c`. -/
def tape (c : ATMConfig Q Γ) : List Γ :=
  c.left ++ [c.headSym] ++ c.right

/-- Decomposition of `c.tape` as `c.left ++ [c.headSym] ++ c.right`. -/
lemma tape_eq_append (c : ATMConfig Q Γ) :
    c.tape = c.left ++ [c.headSym] ++ c.right := by
  rfl

/-- Tape word of a configuration constructed from `(l, q, a, r)`. -/
@[simp, grind =]
lemma tape_mk (l : List Γ) (q : Q) (a : Γ) (r : List Γ) :
    (ATMConfig.mk l q a r).tape = l ++ [a] ++ r := by
  rfl

/-- Total number of materialized tape cells in configuration `c`. -/
def tapeLength (c : ATMConfig Q Γ) : ℕ :=
  c.left.length + 1 + c.right.length

/-- Formula expressing `c.tapeLength` in terms of `c.left.length` and `c.right.length`. -/
lemma tapeLength_eq_add (c : ATMConfig Q Γ) :
    c.tapeLength = c.left.length + 1 + c.right.length := by
  rfl

/-- Tape length of a configuration constructed from `(l, q, a, r)`. -/
@[simp, grind =]
lemma tapeLength_mk (l : List Γ) (q : Q) (a : Γ) (r : List Γ) :
    (ATMConfig.mk l q a r).tapeLength = l.length + 1 + r.length := by
  rfl

/-- Zero-indexed position `c.left.length` of the tape head within `c.tape`. -/
def headIndex (c : ATMConfig Q Γ) : ℕ :=
  c.left.length

/-- Characterization of `c.headIndex` as `c.left.length`. -/
lemma headIndex_eq_left_length (c : ATMConfig Q Γ) : c.headIndex = c.left.length := by
  rfl

/-- Head index of a configuration constructed from `(l, q, a, r)`. -/
@[simp, grind =]
lemma headIndex_mk (l : List Γ) (q : Q) (a : Γ) (r : List Γ) :
    (ATMConfig.mk l q a r).headIndex = l.length := by
  rfl

/-- The length of `c.tape` equals `c.tapeLength`. -/
@[simp, grind =]
theorem tape_length_eq (c : ATMConfig Q Γ) : c.tape.length = c.tapeLength := by
  rw [tape_eq_append, tapeLength_eq_add, List.length_append, List.length_append,
    List.length_singleton]

/-- Every configuration has strictly positive tape length. -/
theorem tapeLength_pos (c : ATMConfig Q Γ) : 0 < c.tapeLength := by
  rw [tapeLength_eq_add]; omega

/-- The head index is strictly less than `c.tapeLength`. -/
@[simp]
theorem headIndex_lt_tapeLength (c : ATMConfig Q Γ) : c.headIndex < c.tapeLength := by
  rw [headIndex_eq_left_length, tapeLength_eq_add]; omega

/-- Reading `c.tape` at `c.headIndex` recovers `c.headSym`. -/
@[simp, grind =]
theorem tape_getElem_headIndex (c : ATMConfig Q Γ) :
    c.tape[c.headIndex]'(c.tape_length_eq.symm ▸ c.headIndex_lt_tapeLength) = c.headSym := by
  simp only [tape_eq_append, headIndex_eq_left_length, List.append_assoc]
  rw [List.getElem_append_right (le_refl _)]
  simp

/-- Piecewise indexing formula for `c.tape[i]?` in terms of `c.left`, `c.headSym`, and
`c.right`. -/
theorem tape_getElem?_eq (c : ATMConfig Q Γ) (i : ℕ) :
    c.tape[i]? =
      if i < c.left.length then c.left[i]?
      else if i = c.left.length then some c.headSym
      else c.right[i - (c.left.length + 1)]? := by
  rw [tape_eq_append, List.append_assoc]
  by_cases hlt : i < c.left.length
  · simp [hlt, List.getElem?_append_left]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h)),
      List.getElem?_append_right (Nat.le_of_not_lt hlt)]
    cases hsub : i - c.left.length with
    | zero =>
      have heq : i = c.left.length := by omega
      simp [heq]
    | succ k =>
      have hne : i ≠ c.left.length := by omega
      have hsub' : i - (c.left.length + 1) = k := by omega
      simp [hne, hsub']

/-- Reading `c.tape[c.headIndex]?` yields `some c.headSym`. -/
@[grind =]
theorem tape_getElem?_headIndex (c : ATMConfig Q Γ) :
    c.tape[c.headIndex]? = some c.headSym := by
  rw [List.getElem?_eq_getElem (c.tape_length_eq.symm ▸ c.headIndex_lt_tapeLength),
    tape_getElem_headIndex]

/-- When `c.left = []`, cell `0` of `c.tape` holds `c.headSym`. -/
theorem tape_getElem?_zero_of_left_nil {c : ATMConfig Q Γ} (h : c.left = []) :
    c.tape[0]? = some c.headSym := by
  rw [tape_eq_append, h]; rfl

/-- When `c.left ≠ []`, cell `0` of `c.tape` coincides with `c.left[0]?`. -/
theorem tape_getElem?_zero_of_left_ne_nil {c : ATMConfig Q Γ} (h : c.left ≠ []) :
    c.tape[0]? = c.left[0]? := by
  cases hl : c.left with
  | nil => exact absurd hl h
  | cons x xs => rw [tape_eq_append, hl]; rfl

end ATMConfig

namespace NormalizedATM

variable {Q : Type u} {Γ : Type v}

/-- Executes a single transition triple `tr = (q', b, d)` on configuration `c`. Moving left from
`c.left = []` returns `none`; moving right from `c.right = []` allocates one fresh `M.blank`
cell at the right end. -/
def applyMove (M : NormalizedATM Q Γ) (c : ATMConfig Q Γ) (tr : Q × Γ × Turing.Dir) :
    Option (ATMConfig Q Γ) :=
  match tr with
  | (q', b, .left) =>
    if h : c.left = [] then none
    else some ⟨c.left.dropLast, q', c.left.getLast h, b :: c.right⟩
  | (q', b, .right) =>
    match c.right with
    | [] => some ⟨c.left ++ [b], q', M.blank, []⟩
    | r :: rs => some ⟨c.left ++ [b], q', r, rs⟩

/-- Moving left with `c.left = []` fails (`none`). -/
theorem applyMove_left_of_left_nil (M : NormalizedATM Q Γ) {c : ATMConfig Q Γ}
    (h : c.left = []) (q' : Q) (b : Γ) :
    M.applyMove c (q', b, .left) = none := by
  simp [applyMove, h]

/-- Moving left when `c.left ≠ []` pops the rightmost symbol of `c.left` under the head. -/
theorem applyMove_left_of_left_ne_nil (M : NormalizedATM Q Γ) {c : ATMConfig Q Γ}
    (h : c.left ≠ []) (q' : Q) (b : Γ) :
    M.applyMove c (q', b, .left) =
      some ⟨c.left.dropLast, q', c.left.getLast h, b :: c.right⟩ := by
  simp [applyMove, h]

/-- Moving left from `c.left = l ++ [x]` yields `⟨l, q', x, b :: c.right⟩`. -/
theorem applyMove_left_concat (M : NormalizedATM Q Γ) {c : ATMConfig Q Γ}
    {l : List Γ} {x : Γ} (h : c.left = l ++ [x]) (q' : Q) (b : Γ) :
    M.applyMove c (q', b, .left) = some ⟨l, q', x, b :: c.right⟩ := by
  have hne : c.left ≠ [] := by rw [h]; simp
  rw [applyMove_left_of_left_ne_nil M hne q' b]
  congr 1
  ext <;> simp [h]

/-- Moving right when `c.right = []` extends the tape by one `M.blank` cell. -/
theorem applyMove_right_of_right_nil (M : NormalizedATM Q Γ) {c : ATMConfig Q Γ}
    (h : c.right = []) (q' : Q) (b : Γ) :
    M.applyMove c (q', b, .right) = some ⟨c.left ++ [b], q', M.blank, []⟩ := by
  simp [applyMove, h]

/-- Moving right when `c.right = r :: rs` shifts `r` under the head. -/
theorem applyMove_right_of_right_cons (M : NormalizedATM Q Γ) {c : ATMConfig Q Γ}
    {r : Γ} {rs : List Γ} (h : c.right = r :: rs) (q' : Q) (b : Γ) :
    M.applyMove c (q', b, .right) = some ⟨c.left ++ [b], q', r, rs⟩ := by
  simp [applyMove, h]

/-- A valid left move preserves `tapeLength`. -/
theorem applyMove_left_tapeLength (M : NormalizedATM Q Γ) {c c' : ATMConfig Q Γ}
    {q' : Q} {b : Γ} (h : M.applyMove c (q', b, .left) = some c') :
    c'.tapeLength = c.tapeLength := by
  by_cases hl : c.left = []
  · rw [applyMove_left_of_left_nil M hl] at h; cases h
  · rw [applyMove_left_of_left_ne_nil M hl] at h
    obtain rfl : c' = ⟨c.left.dropLast, q', c.left.getLast hl, b :: c.right⟩ :=
      Option.some.inj h.symm
    have hpos : 0 < c.left.length := List.length_pos_of_ne_nil hl
    rw [ATMConfig.tapeLength_mk, ATMConfig.tapeLength_eq_add, List.length_dropLast,
      List.length_cons]
    omega

/-- Moving right when `c.right = r :: rs` preserves `tapeLength`. -/
theorem applyMove_right_tapeLength_of_right_cons (M : NormalizedATM Q Γ) {c c' : ATMConfig Q Γ}
    {r : Γ} {rs : List Γ} (hr : c.right = r :: rs) {q' : Q} {b : Γ}
    (h : M.applyMove c (q', b, .right) = some c') :
    c'.tapeLength = c.tapeLength := by
  rw [applyMove_right_of_right_cons M hr] at h
  obtain rfl : c' = ⟨c.left ++ [b], q', r, rs⟩ := Option.some.inj h.symm
  rw [ATMConfig.tapeLength_mk, ATMConfig.tapeLength_eq_add, hr]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- Moving right when `c.right = []` increases `tapeLength` by `1`. -/
theorem applyMove_right_tapeLength_of_right_nil (M : NormalizedATM Q Γ) {c c' : ATMConfig Q Γ}
    (hr : c.right = []) {q' : Q} {b : Γ}
    (h : M.applyMove c (q', b, .right) = some c') :
    c'.tapeLength = c.tapeLength + 1 := by
  rw [applyMove_right_of_right_nil M hr] at h
  obtain rfl : c' = ⟨c.left ++ [b], q', M.blank, []⟩ := Option.some.inj h.symm
  simp [ATMConfig.tapeLength_eq_add, hr]

/-- Any valid transition changes `tapeLength` by at most `+1`. -/
theorem applyMove_tapeLength_le (M : NormalizedATM Q Γ) {c c' : ATMConfig Q Γ}
    {tr : Q × Γ × Turing.Dir} (h : M.applyMove c tr = some c') :
    c'.tapeLength ≤ c.tapeLength + 1 := by
  rcases tr with ⟨q', b, dir⟩
  cases dir with
  | left => exact (applyMove_left_tapeLength M h).le.trans (Nat.le_succ _)
  | right =>
    cases hr : c.right with
    | nil => exact (applyMove_right_tapeLength_of_right_nil M hr h).le
    | cons r rs => exact (applyMove_right_tapeLength_of_right_cons M hr h).le.trans (Nat.le_succ _)

/-- Single-step nondeterministic transition relation `Step M c c'` between configurations: `c'`
is obtained from `c` via either the first or second branch of `M.delta c.state c.headSym`. -/
def Step (M : NormalizedATM Q Γ) (c c' : ATMConfig Q Γ) : Prop :=
  M.applyMove c (M.delta c.state c.headSym).1 = some c' ∨
    M.applyMove c (M.delta c.state c.headSym).2 = some c'

/-- Equivalence characterization of `PaperLib.Computability.NormalizedATM.Step`. -/
lemma step_iff {M : NormalizedATM Q Γ} {c c' : ATMConfig Q Γ} :
    M.Step c c' ↔
      M.applyMove c (M.delta c.state c.headSym).1 = some c' ∨
        M.applyMove c (M.delta c.state c.headSym).2 = some c' :=
  Iff.rfl

/-- A valid first-branch move gives a single-step transition. -/
theorem Step.of_applyMove_fst {M : NormalizedATM Q Γ} {c c' : ATMConfig Q Γ}
    (h : M.applyMove c (M.delta c.state c.headSym).1 = some c') : M.Step c c' :=
  Or.inl h

/-- A valid second-branch move gives a single-step transition. -/
theorem Step.of_applyMove_snd {M : NormalizedATM Q Γ} {c c' : ATMConfig Q Γ}
    (h : M.applyMove c (M.delta c.state c.headSym).2 = some c') : M.Step c c' :=
  Or.inr h

/-- Any single-step transition increases `tapeLength` by at most `1`. -/
theorem Step.tapeLength_le {M : NormalizedATM Q Γ} {c c' : ATMConfig Q Γ} (h : M.Step c c') :
    c'.tapeLength ≤ c.tapeLength + 1 := by
  rcases step_iff.mp h with h₁ | h₂
  · exact applyMove_tapeLength_le M h₁
  · exact applyMove_tapeLength_le M h₂

/-- Initial configuration `initialConfig M w` on input word `w : List Γ`: head on `M.leftEnd` at
index `0`, control state `M.init`, and `w` placed immediately to the right. -/
def initialConfig (M : NormalizedATM Q Γ) (w : List Γ) : ATMConfig Q Γ :=
  ⟨[], M.init, M.leftEnd, w⟩

/-- The left tape portion of `M.initialConfig w` is empty. -/
@[simp, grind =]
lemma initialConfig_left (M : NormalizedATM Q Γ) (w : List Γ) :
    (M.initialConfig w).left = [] := by
  rfl

/-- The control state of `M.initialConfig w` is `M.init`. -/
@[simp, grind =]
lemma initialConfig_state (M : NormalizedATM Q Γ) (w : List Γ) :
    (M.initialConfig w).state = M.init := by
  rfl

/-- The scanned symbol of `M.initialConfig w` is `M.leftEnd`. -/
@[simp, grind =]
lemma initialConfig_headSym (M : NormalizedATM Q Γ) (w : List Γ) :
    (M.initialConfig w).headSym = M.leftEnd := by
  rfl

/-- The right tape portion of `M.initialConfig w` is `w`. -/
@[simp, grind =]
lemma initialConfig_right (M : NormalizedATM Q Γ) (w : List Γ) :
    (M.initialConfig w).right = w := by
  rfl

/-- The tape length of `M.initialConfig w` is `w.length + 1`. -/
@[simp, grind =]
lemma initialConfig_tapeLength (M : NormalizedATM Q Γ) (w : List Γ) :
    (M.initialConfig w).tapeLength = w.length + 1 := by
  simp [initialConfig, ATMConfig.tapeLength_mk, Nat.add_comm]

/-- The full tape word of `M.initialConfig w` is `M.leftEnd :: w`. -/
@[simp, grind =]
lemma initialConfig_tape (M : NormalizedATM Q Γ) (w : List Γ) :
    (M.initialConfig w).tape = M.leftEnd :: w := by
  rfl

/-! ### 2. Finite Accepting Run Trees, Normalization, Space Bounds, and Bool-Tape Bridge -/

/-- Existence of a finite accepting run tree rooted at configuration `c` in which every visited
configuration has `tapeLength ≤ K`. -/
inductive AcceptsWithin (M : NormalizedATM Q Γ) (K : ℕ) : ATMConfig Q Γ → Prop where
  /-- An accepting state with `c.tapeLength ≤ K` forms an accepting leaf. -/
  | accept {c : ATMConfig Q Γ} :
      M.kind c.state = .accept → c.tapeLength ≤ K → AcceptsWithin M K c
  /-- A universal state with `c.tapeLength ≤ K` accepts if both successor moves succeed and
  lead to space-`K` accepting subtrees. -/
  | forallStep {c c₁ c₂ : ATMConfig Q Γ} :
      M.kind c.state = .«forall» → c.tapeLength ≤ K →
      M.applyMove c (M.delta c.state c.headSym).1 = some c₁ →
      M.applyMove c (M.delta c.state c.headSym).2 = some c₂ →
      AcceptsWithin M K c₁ → AcceptsWithin M K c₂ → AcceptsWithin M K c
  /-- An existential state with `c.tapeLength ≤ K` accepts if its first branch succeeds and
  leads to a space-`K` accepting subtree. -/
  | existsLeft {c c₁ : ATMConfig Q Γ} :
      M.kind c.state = .«exists» → c.tapeLength ≤ K →
      M.applyMove c (M.delta c.state c.headSym).1 = some c₁ →
      AcceptsWithin M K c₁ → AcceptsWithin M K c
  /-- An existential state with `c.tapeLength ≤ K` accepts if its second branch succeeds and
  leads to a space-`K` accepting subtree. -/
  | existsRight {c c₂ : ATMConfig Q Γ} :
      M.kind c.state = .«exists» → c.tapeLength ≤ K →
      M.applyMove c (M.delta c.state c.headSym).2 = some c₂ →
      AcceptsWithin M K c₂ → AcceptsWithin M K c

/-- Acceptance from configuration `c`: there exists a finite space bound `K` such that
`M.AcceptsWithin K c`. -/
def AcceptsConfig (M : NormalizedATM Q Γ) (c : ATMConfig Q Γ) : Prop :=
  ∃ K : ℕ, M.AcceptsWithin K c

/-- Characterization of `AcceptsConfig` in terms of `AcceptsWithin`. -/
lemma acceptsConfig_iff {M : NormalizedATM Q Γ} {c : ATMConfig Q Γ} :
    M.AcceptsConfig c ↔ ∃ K : ℕ, M.AcceptsWithin K c :=
  Iff.rfl

/-- Any configuration accepting within space `K` satisfies `AcceptsConfig`. -/
theorem AcceptsWithin.acceptsConfig {M : NormalizedATM Q Γ} {K : ℕ} {c : ATMConfig Q Γ}
    (h : M.AcceptsWithin K c) : M.AcceptsConfig c :=
  ⟨K, h⟩

/-- Acceptance of an input word `w : List Γ` by `M`: `M.AcceptsConfig (M.initialConfig w)`. -/
def Accepts (M : NormalizedATM Q Γ) (w : List Γ) : Prop :=
  M.AcceptsConfig (M.initialConfig w)

/-- Characterization of `Accepts` as `AcceptsConfig` at `M.initialConfig w`. -/
lemma accepts_iff {M : NormalizedATM Q Γ} {w : List Γ} :
    M.Accepts w ↔ M.AcceptsConfig (M.initialConfig w) :=
  Iff.rfl

/-- Characterization of `M.Accepts w` directly as `∃ K, M.AcceptsWithin K (M.initialConfig w)`. -/
theorem accepts_iff_exists_acceptsWithin {M : NormalizedATM Q Γ} {w : List Γ} :
    M.Accepts w ↔ ∃ K : ℕ, M.AcceptsWithin K (M.initialConfig w) :=
  Iff.rfl

/-- Any configuration admitted by `M.AcceptsWithin K c` satisfies `c.tapeLength ≤ K`. -/
theorem AcceptsWithin.tapeLength_le {M : NormalizedATM Q Γ} {K : ℕ} {c : ATMConfig Q Γ}
    (h : M.AcceptsWithin K c) : c.tapeLength ≤ K := by
  cases h with
  | accept _ hlen => exact hlen
  | forallStep _ hlen _ _ _ _ => exact hlen
  | existsLeft _ hlen _ _ => exact hlen
  | existsRight _ hlen _ _ => exact hlen

/-- Monotonicity of `AcceptsWithin` in the space bound `K`. -/
theorem AcceptsWithin.mono {M : NormalizedATM Q Γ} {K₁ K₂ : ℕ} {c : ATMConfig Q Γ}
    (h : M.AcceptsWithin K₁ c) (hK : K₁ ≤ K₂) : M.AcceptsWithin K₂ c := by
  induction h with
  | accept hk hlen => exact .accept hk (hlen.trans hK)
  | forallStep hk hlen hm₁ hm₂ _ _ ih₁ ih₂ =>
    exact .forallStep hk (hlen.trans hK) hm₁ hm₂ ih₁ ih₂
  | existsLeft hk hlen hm₁ _ ih₁ =>
    exact .existsLeft hk (hlen.trans hK) hm₁ ih₁
  | existsRight hk hlen hm₂ _ ih₂ =>
    exact .existsRight hk (hlen.trans hK) hm₂ ih₂

/-- A configuration whose control state has kind `.reject` never satisfies `AcceptsWithin`. -/
theorem acceptsWithin_not_reject {M : NormalizedATM Q Γ} {K : ℕ} {c : ATMConfig Q Γ}
    (hrej : M.kind c.state = .reject) : ¬ M.AcceptsWithin K c := by
  intro h
  cases h with
  | accept hk => rw [hrej] at hk; cases hk
  | forallStep hk => rw [hrej] at hk; cases hk
  | existsLeft hk => rw [hrej] at hk; cases hk
  | existsRight hk => rw [hrej] at hk; cases hk

/-- A configuration whose control state has kind `.reject` never satisfies `AcceptsConfig`. -/
theorem acceptsConfig_not_reject {M : NormalizedATM Q Γ} {c : ATMConfig Q Γ}
    (hrej : M.kind c.state = .reject) : ¬ M.AcceptsConfig c :=
  fun ⟨_, h⟩ ↦ acceptsWithin_not_reject hrej h

/-- Normalization conditions on `M : NormalizedATM Q Γ`:
1. the initial state is universal;
2. no transition targets `M.init`;
3. reading `M.leftEnd` always rewrites `M.leftEnd` and moves `.right` on both branches;
4. reading any symbol other than `M.leftEnd` never writes `M.leftEnd`. -/
def IsNormalized (M : NormalizedATM Q Γ) : Prop :=
  M.kind M.init = .«forall» ∧
    (∀ q a, (M.delta q a).1.1 ≠ M.init ∧ (M.delta q a).2.1 ≠ M.init) ∧
    (∀ q, (M.delta q M.leftEnd).1.2.1 = M.leftEnd ∧
      (M.delta q M.leftEnd).1.2.2 = .right ∧
      (M.delta q M.leftEnd).2.2.1 = M.leftEnd ∧
      (M.delta q M.leftEnd).2.2.2 = .right) ∧
    (∀ q a, a ≠ M.leftEnd →
      (M.delta q a).1.2.1 ≠ M.leftEnd ∧ (M.delta q a).2.2.1 ≠ M.leftEnd)

/-- Characterization of `IsNormalized` in terms of its four structural invariants. -/
lemma isNormalized_iff {M : NormalizedATM Q Γ} :
    M.IsNormalized ↔
      M.kind M.init = .«forall» ∧
        (∀ q a, (M.delta q a).1.1 ≠ M.init ∧ (M.delta q a).2.1 ≠ M.init) ∧
        (∀ q, (M.delta q M.leftEnd).1.2.1 = M.leftEnd ∧
          (M.delta q M.leftEnd).1.2.2 = .right ∧
          (M.delta q M.leftEnd).2.2.1 = M.leftEnd ∧
          (M.delta q M.leftEnd).2.2.2 = .right) ∧
        (∀ q a, a ≠ M.leftEnd →
          (M.delta q a).1.2.1 ≠ M.leftEnd ∧ (M.delta q a).2.2.1 ≠ M.leftEnd) :=
  Iff.rfl

/-- In a normalized ATM, the initial state is universal. -/
theorem IsNormalized.kind_init {M : NormalizedATM Q Γ} (h : M.IsNormalized) :
    M.kind M.init = .«forall» :=
  h.1

/-- In a normalized ATM, no first-branch transition targets `M.init`. -/
theorem IsNormalized.delta_fst_state_ne_init {M : NormalizedATM Q Γ} (h : M.IsNormalized)
    (q : Q) (a : Γ) : (M.delta q a).1.1 ≠ M.init :=
  (h.2.1 q a).1

/-- In a normalized ATM, no second-branch transition targets `M.init`. -/
theorem IsNormalized.delta_snd_state_ne_init {M : NormalizedATM Q Γ} (h : M.IsNormalized)
    (q : Q) (a : Γ) : (M.delta q a).2.1 ≠ M.init :=
  (h.2.1 q a).2

/-- In a normalized ATM, reading `M.leftEnd` always rewrites `M.leftEnd` and moves `.right` on
both branches. -/
theorem IsNormalized.delta_leftEnd {M : NormalizedATM Q Γ} (h : M.IsNormalized) (q : Q) :
    (M.delta q M.leftEnd).1.2 = (M.leftEnd, .right) ∧
      (M.delta q M.leftEnd).2.2 = (M.leftEnd, .right) := by
  rcases h.2.2.1 q with ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨Prod.ext h₁ h₂, Prod.ext h₃ h₄⟩

/-- In a normalized ATM, reading `a ≠ M.leftEnd` never writes `M.leftEnd` on the first branch. -/
theorem IsNormalized.delta_fst_write_ne_leftEnd {M : NormalizedATM Q Γ} (h : M.IsNormalized)
    (q : Q) {a : Γ} (ha : a ≠ M.leftEnd) : (M.delta q a).1.2.1 ≠ M.leftEnd :=
  (h.2.2.2 q a ha).1

/-- In a normalized ATM, reading `a ≠ M.leftEnd` never writes `M.leftEnd` on the second branch. -/
theorem IsNormalized.delta_snd_write_ne_leftEnd {M : NormalizedATM Q Γ} (h : M.IsNormalized)
    (q : Q) {a : Γ} (ha : a ≠ M.leftEnd) : (M.delta q a).2.2.1 ≠ M.leftEnd :=
  (h.2.2.2 q a ha).2

private lemma applyMove_right_leftEnd {M : NormalizedATM Q Γ} {c : ATMConfig Q Γ}
    (hleft : c.left = []) (q' : Q) :
    ∃ c', M.applyMove c (q', M.leftEnd, .right) = some c' ∧
      c'.left = [M.leftEnd] ∧ c'.state = q' ∧ c'.tape[0]? = some M.leftEnd := by
  cases hr : c.right with
  | nil =>
    refine ⟨⟨[M.leftEnd], q', M.blank, []⟩, ?_, rfl, rfl, rfl⟩
    rw [applyMove_right_of_right_nil M hr, hleft]; rfl
  | cons r rs =>
    refine ⟨⟨[M.leftEnd], q', r, rs⟩, ?_, rfl, rfl, rfl⟩
    rw [applyMove_right_of_right_cons M hr, hleft]; rfl

/-- When `M` is normalized and `c` has `c.left = []` and `c.headSym = M.leftEnd`, both branches
of `M.delta c.state c.headSym` move `.right` cleanly to `some c₁` and `some c₂` with `M.leftEnd`
preserved at tape index `0` and `state ≠ M.init`. -/
theorem IsNormalized.applyMove_leftEnd_of_left_nil {M : NormalizedATM Q Γ}
    (hnorm : M.IsNormalized) {c : ATMConfig Q Γ} (hleft : c.left = [])
    (hhead : c.headSym = M.leftEnd) :
    (∃ c₁, M.applyMove c (M.delta c.state c.headSym).1 = some c₁ ∧
      c₁.left = [M.leftEnd] ∧ c₁.tape[0]? = some M.leftEnd ∧ c₁.state ≠ M.init) ∧
    (∃ c₂, M.applyMove c (M.delta c.state c.headSym).2 = some c₂ ∧
      c₂.left = [M.leftEnd] ∧ c₂.tape[0]? = some M.leftEnd ∧ c₂.state ≠ M.init) := by
  rcases hnorm.delta_leftEnd c.state with ⟨hpair₁, hpair₂⟩
  rw [hhead]
  have htr₁ : (M.delta c.state M.leftEnd).1 =
      ((M.delta c.state M.leftEnd).1.1, M.leftEnd, .right) :=
    Prod.ext rfl hpair₁
  have htr₂ : (M.delta c.state M.leftEnd).2 =
      ((M.delta c.state M.leftEnd).2.1, M.leftEnd, .right) :=
    Prod.ext rfl hpair₂
  obtain ⟨c₁, h₁, hl₁, hs₁, ht₁⟩ := applyMove_right_leftEnd (M := M) hleft
    (M.delta c.state M.leftEnd).1.1
  obtain ⟨c₂, h₂, hl₂, hs₂, ht₂⟩ := applyMove_right_leftEnd (M := M) hleft
    (M.delta c.state M.leftEnd).2.1
  exact ⟨⟨c₁, htr₁ ▸ h₁, hl₁, ht₁, hs₁ ▸ hnorm.delta_fst_state_ne_init c.state M.leftEnd⟩,
    ⟨c₂, htr₂ ▸ h₂, hl₂, ht₂, hs₂ ▸ hnorm.delta_snd_state_ne_init c.state M.leftEnd⟩⟩

/-- In the initial configuration on any word `w`, cell `0` holds `M.leftEnd`. -/
theorem initialConfig_tape_getElem?_zero (M : NormalizedATM Q Γ) (w : List Γ) :
    (M.initialConfig w).tape[0]? = some M.leftEnd := by
  rfl

/-- If `M.leftEnd ∉ w`, then no positive tape cell of `M.initialConfig w` holds `M.leftEnd`. -/
theorem initialConfig_tape_getElem?_pos_ne_leftEnd (M : NormalizedATM Q Γ) {w : List Γ}
    (hw : M.leftEnd ∉ w) :
    ∀ i, 0 < i → (M.initialConfig w).tape[i]? ≠ some M.leftEnd := by
  rw [initialConfig_tape]
  intro i hi hmem
  cases i with
  | zero => omega
  | succ k => exact hw (List.mem_of_getElem? hmem)

private lemma applyMove_left_nil_preserves_leftEnd {M : NormalizedATM Q Γ}
    (hnorm : M.IsNormalized) {c : ATMConfig Q Γ} (hleft : c.left = [])
    (h0 : c.tape[0]? = some M.leftEnd)
    (hpos : ∀ i, 0 < i → c.tape[i]? ≠ some M.leftEnd)
    {tr : Q × Γ × Turing.Dir}
    (htr : tr = (M.delta c.state c.headSym).1 ∨ tr = (M.delta c.state c.headSym).2) :
    ∃ c', M.applyMove c tr = some c' ∧ c'.state ≠ M.init ∧
      c'.tape[0]? = some M.leftEnd ∧ ∀ i, 0 < i → c'.tape[i]? ≠ some M.leftEnd := by
  have hhead : c.headSym = M.leftEnd := by
    have h0' := h0
    rw [ATMConfig.tape_getElem?_zero_of_left_nil hleft] at h0'
    exact Option.some.inj h0'
  have hq : tr.1 ≠ M.init := by
    rcases htr with rfl | rfl
    · exact hnorm.delta_fst_state_ne_init c.state c.headSym
    · exact hnorm.delta_snd_state_ne_init c.state c.headSym
  rcases hnorm.delta_leftEnd c.state with ⟨hp₁, hp₂⟩
  have htr_eq : tr = (tr.1, M.leftEnd, .right) := by
    rw [hhead] at htr
    rcases htr with rfl | rfl
    · exact Prod.ext rfl hp₁
    · exact Prod.ext rfl hp₂
  rw [htr_eq]
  obtain ⟨c', hm, hl', hs', ht0'⟩ := applyMove_right_leftEnd (M := M) hleft tr.1
  refine ⟨c', hm, hs' ▸ hq, ht0', fun i hi ↦ ?_⟩
  rw [ATMConfig.tape_getElem?_eq, hl']
  have hnot : ¬ i < 1 := by omega
  simp only [List.length_singleton, hnot, ↓reduceIte]
  cases hr : c.right with
  | nil =>
    have hc' : c' = ⟨[M.leftEnd], tr.1, M.blank, []⟩ := by
      rw [applyMove_right_of_right_nil M hr, hleft] at hm
      exact (Option.some.inj hm).symm
    rw [hc']
    split_ifs
    · exact fun h ↦ M.blank_ne_leftEnd (Option.some.inj h)
    · simp
  | cons r rs =>
    have hc' : c' = ⟨[M.leftEnd], tr.1, r, rs⟩ := by
      rw [applyMove_right_of_right_cons M hr, hleft] at hm
      exact (Option.some.inj hm).symm
    rw [hc']
    split_ifs with heq
    · have hr0 : c.tape[1]? = some r := by rw [ATMConfig.tape_eq_append, hleft, hr]; rfl
      rw [← hr0]; exact hpos 1 (by decide)
    · have hpos_r : c.tape[i]? = rs[i - 2]? := by
        rw [ATMConfig.tape_getElem?_eq, hleft, hr]
        have h1 : ¬ i < 0 := by omega
        have h2 : i ≠ 0 := by omega
        simp only [List.length_nil, h1, ↓reduceIte, h2]
        cases hsub : i - 1 with
        | zero => omega
        | succ k =>
          have hk : i - 2 = k := by omega
          simp [hk]
      rw [← hpos_r]; exact hpos i hi

private lemma left_ne_nil_tape_components {M : NormalizedATM Q Γ} {c : ATMConfig Q Γ}
    (hleft : c.left ≠ []) (h0 : c.tape[0]? = some M.leftEnd)
    (hpos : ∀ i, 0 < i → c.tape[i]? ≠ some M.leftEnd) :
    c.headSym ≠ M.leftEnd ∧ c.left[0]? = some M.leftEnd ∧
      (∀ j, 0 < j → j < c.left.length → c.left[j]? ≠ some M.leftEnd) ∧
      (∀ k : ℕ, c.right[k]? ≠ some M.leftEnd) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hidx_pos : 0 < c.headIndex := List.length_pos_of_ne_nil hleft
    have hidx_get : c.tape[c.headIndex]? = some c.headSym := c.tape_getElem?_headIndex
    intro heq
    rw [heq] at hidx_get
    exact hpos c.headIndex hidx_pos hidx_get
  · rw [← ATMConfig.tape_getElem?_zero_of_left_ne_nil hleft]; exact h0
  · intro j hj0 hjlen
    have hget : c.tape[j]? = c.left[j]? := by
      rw [ATMConfig.tape_getElem?_eq, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjlen))]
    rw [← hget]; exact hpos j hj0
  · intro k
    have hget : c.tape[c.left.length + 1 + k]? = c.right[k]? := by
      rw [ATMConfig.tape_getElem?_eq, ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega)]
      simp
    rw [← hget]; exact hpos (c.left.length + 1 + k) (by omega)

private lemma applyMove_left_ne_nil_left_dir {M : NormalizedATM Q Γ} {c : ATMConfig Q Γ}
    (hleft : c.left ≠ []) (hl0 : c.left[0]? = some M.leftEnd)
    (hl_pos : ∀ j, 0 < j → j < c.left.length → c.left[j]? ≠ some M.leftEnd)
    (hr_all : ∀ k : ℕ, c.right[k]? ≠ some M.leftEnd)
    {q' : Q} {b : Γ} (hq : q' ≠ M.init) (hb_ne : b ≠ M.leftEnd) :
    ∃ c', M.applyMove c (q', b, .left) = some c' ∧ c'.state ≠ M.init ∧
      c'.tape[0]? = some M.leftEnd ∧ ∀ i, 0 < i → c'.tape[i]? ≠ some M.leftEnd := by
  refine ⟨⟨c.left.dropLast, q', c.left.getLast hleft, b :: c.right⟩,
    applyMove_left_of_left_ne_nil M hleft q' b, hq, ?_, ?_⟩
  · cases hdrop : c.left.dropLast with
    | nil =>
      rw [ATMConfig.tape_getElem?_zero_of_left_nil rfl]
      have hlen1 : c.left.length = 1 := by
        have hdl := congrArg List.length hdrop
        simp only [List.length_dropLast, List.length_nil] at hdl
        have hpos_len : 0 < c.left.length := List.length_pos_of_ne_nil hleft
        omega
      rcases List.length_eq_one_iff.mp hlen1 with ⟨x, hx⟩
      have hx0 : c.left[0]? = some x := by rw [hx]; rfl
      have hx_eq : x = M.leftEnd := Option.some.inj (hx0.symm.trans hl0)
      have hlast : c.left.getLast hleft = x := by simp [hx]
      rw [hlast, hx_eq]
    | cons y ys =>
      have hne' : (y :: ys : List Γ) ≠ [] := by simp
      rw [ATMConfig.tape_getElem?_zero_of_left_ne_nil hne', ← hdrop]
      have h0lt : 0 < c.left.dropLast.length := by rw [hdrop]; simp
      rw [List.getElem?_eq_getElem h0lt, List.getElem_dropLast]
      have h0c : 0 < c.left.length := List.length_pos_of_ne_nil hleft
      rw [← List.getElem?_eq_getElem h0c]; exact hl0
  · intro i hi
    rw [ATMConfig.tape_getElem?_eq]
    split_ifs with h1 h2
    · rw [List.getElem?_eq_getElem h1, List.getElem_dropLast]
      rw [← List.getElem?_eq_getElem (by rw [List.length_dropLast] at h1; omega)]
      exact hl_pos i hi (by rw [List.length_dropLast] at h1; omega)
    · rw [List.getLast_eq_getElem]
      have hsub_pos : 0 < c.left.length - 1 := by
        rw [h2, List.length_dropLast] at hi; exact hi
      have hsub_lt : c.left.length - 1 < c.left.length := by omega
      rw [← List.getElem?_eq_getElem hsub_lt]
      exact hl_pos (c.left.length - 1) hsub_pos hsub_lt
    · have hsub : i - (c.left.dropLast.length + 1) = i - c.left.length := by
        have hpos_len : 0 < c.left.length := List.length_pos_of_ne_nil hleft
        rw [List.length_dropLast]; omega
      rw [hsub]
      cases hdiff : i - c.left.length with
      | zero => rw [List.getElem?_cons_zero]; exact fun h ↦ hb_ne (Option.some.inj h)
      | succ k => rw [List.getElem?_cons_succ]; exact hr_all k

private lemma applyMove_left_ne_nil_right_dir {M : NormalizedATM Q Γ} {c : ATMConfig Q Γ}
    (hleft : c.left ≠ []) (hl0 : c.left[0]? = some M.leftEnd)
    (hl_pos : ∀ j, 0 < j → j < c.left.length → c.left[j]? ≠ some M.leftEnd)
    (hr_all : ∀ k : ℕ, c.right[k]? ≠ some M.leftEnd)
    {q' : Q} {b : Γ} (hq : q' ≠ M.init) (hb_ne : b ≠ M.leftEnd) :
    ∃ c', M.applyMove c (q', b, .right) = some c' ∧ c'.state ≠ M.init ∧
      c'.tape[0]? = some M.leftEnd ∧ ∀ i, 0 < i → c'.tape[i]? ≠ some M.leftEnd := by
  have hzero_left : ∀ (l' : List Γ) (hd' : Γ) (r' : List Γ), l' ≠ [] → l'[0]? = c.left[0]? →
      (⟨l', q', hd', r'⟩ : ATMConfig Q Γ).tape[0]? = some M.leftEnd := by
    intro l' hd' r' hne' hl0'
    rw [ATMConfig.tape_getElem?_zero_of_left_ne_nil hne', hl0']; exact hl0
  have hleft_append : ∀ i, 0 < i → i < (c.left ++ [b]).length →
      (c.left ++ [b])[i]? ≠ some M.leftEnd := by
    intro i hi hil_app
    rw [List.length_append, List.length_singleton] at hil_app
    by_cases hil : i < c.left.length
    · rw [List.getElem?_append_left hil]; exact hl_pos i hi hil
    · have hieq : i = c.left.length := by omega
      rw [hieq, List.getElem?_append_right (le_refl _)]
      simp [hb_ne]
  have hne' : c.left ++ [b] ≠ [] := by simp
  have hl0' : (c.left ++ [b])[0]? = c.left[0]? :=
    List.getElem?_append_left (List.length_pos_of_ne_nil hleft)
  cases hr : c.right with
  | nil =>
    refine ⟨⟨c.left ++ [b], q', M.blank, []⟩,
      applyMove_right_of_right_nil M hr q' b, hq, hzero_left _ M.blank [] hne' hl0',
      fun i hi ↦ ?_⟩
    rw [ATMConfig.tape_getElem?_eq]
    split_ifs with h1 h2
    · exact hleft_append i hi h1
    · exact fun h ↦ M.blank_ne_leftEnd (Option.some.inj h)
    · simp
  | cons r rs =>
    refine ⟨⟨c.left ++ [b], q', r, rs⟩,
      applyMove_right_of_right_cons M hr q' b, hq, hzero_left _ r rs hne' hl0', fun i hi ↦ ?_⟩
    rw [ATMConfig.tape_getElem?_eq]
    split_ifs with h1 h2
    · exact hleft_append i hi h1
    · have hr0 := hr_all 0
      rw [hr] at hr0; exact hr0
    · have hrk := hr_all (i - (c.left.length + 1))
      rw [hr] at hrk
      have hsub : i - ((c.left ++ [b]).length + 1) + 1 = i - (c.left.length + 1) := by
        rw [List.length_append, List.length_singleton] at h1 h2 ⊢
        omega
      rw [← hsub] at hrk
      simpa using hrk

private lemma applyMove_preserves_leftEnd_inv {M : NormalizedATM Q Γ} (hnorm : M.IsNormalized)
    {c : ATMConfig Q Γ}
    (h0 : c.tape[0]? = some M.leftEnd)
    (hpos : ∀ i, 0 < i → c.tape[i]? ≠ some M.leftEnd)
    {tr : Q × Γ × Turing.Dir}
    (htr : tr = (M.delta c.state c.headSym).1 ∨ tr = (M.delta c.state c.headSym).2) :
    ∃ c', M.applyMove c tr = some c' ∧ c'.state ≠ M.init ∧
      c'.tape[0]? = some M.leftEnd ∧ ∀ i, 0 < i → c'.tape[i]? ≠ some M.leftEnd := by
  -- Step 1: Handle the boundary case `c.left = []` where normalization forces `.right` on
  -- `leftEnd`.
  by_cases hleft : c.left = []
  · exact applyMove_left_nil_preserves_leftEnd hnorm hleft h0 hpos htr
  -- Step 2: When `c.left ≠ []`, `c.headSym ≠ M.leftEnd`, so neither branch writes `M.leftEnd`.
  obtain ⟨hhead_ne, hl0, hl_pos, hr_all⟩ := left_ne_nil_tape_components hleft h0 hpos
  have hq : tr.1 ≠ M.init := by
    rcases htr with rfl | rfl
    · exact hnorm.delta_fst_state_ne_init c.state c.headSym
    · exact hnorm.delta_snd_state_ne_init c.state c.headSym
  have hb_ne : tr.2.1 ≠ M.leftEnd := by
    rcases htr with rfl | rfl
    · exact hnorm.delta_fst_write_ne_leftEnd c.state hhead_ne
    · exact hnorm.delta_snd_write_ne_leftEnd c.state hhead_ne
  rcases tr with ⟨q', b, dir⟩
  dsimp only at hq hb_ne
  cases dir with
  | left => exact applyMove_left_ne_nil_left_dir hleft hl0 hl_pos hr_all hq hb_ne
  | right => exact applyMove_left_ne_nil_right_dir hleft hl0 hl_pos hr_all hq hb_ne

/-- In any normalized ATM `M`, if configuration `c` places `M.leftEnd` exclusively at tape index
`0`, then both transitions of `M.delta c.state c.headSym` return `some`, and every successor `c'`
with `M.Step c c'` preserves this endmarker invariant and satisfies `c'.state ≠ M.init`. -/
theorem IsNormalized.step_preserves_leftEnd_invariant {M : NormalizedATM Q Γ}
    (hnorm : M.IsNormalized) {c : ATMConfig Q Γ}
    (h0 : c.tape[0]? = some M.leftEnd)
    (hpos : ∀ i, 0 < i → c.tape[i]? ≠ some M.leftEnd) :
    (∃ c₁, M.applyMove c (M.delta c.state c.headSym).1 = some c₁) ∧
    (∃ c₂, M.applyMove c (M.delta c.state c.headSym).2 = some c₂) ∧
    ∀ c', M.Step c c' →
      c'.tape[0]? = some M.leftEnd ∧
        (∀ i, 0 < i → c'.tape[i]? ≠ some M.leftEnd) ∧ c'.state ≠ M.init := by
  obtain ⟨c₁, h₁, _⟩ := applyMove_preserves_leftEnd_inv hnorm h0 hpos (Or.inl rfl)
  obtain ⟨c₂, h₂, _⟩ := applyMove_preserves_leftEnd_inv hnorm h0 hpos (Or.inr rfl)
  refine ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, fun c' hc' ↦ ?_⟩
  rcases step_iff.mp hc' with hc'₁ | hc'₂
  · obtain ⟨d₁, hd₁, hq₁, hd0₁, hdpos₁⟩ :=
      applyMove_preserves_leftEnd_inv hnorm h0 hpos (Or.inl rfl)
    obtain rfl : c' = d₁ := Option.some.inj (hc'₁.symm.trans hd₁)
    exact ⟨hd0₁, hdpos₁, hq₁⟩
  · obtain ⟨d₂, hd₂, hq₂, hd0₂, hdpos₂⟩ :=
      applyMove_preserves_leftEnd_inv hnorm h0 hpos (Or.inr rfl)
    obtain rfl : c' = d₂ := Option.some.inj (hc'₂.symm.trans hd₂)
    exact ⟨hd0₂, hdpos₂, hq₂⟩

/-- `M.SpaceBounded P`: every accepted input word `w` avoiding `M.blank` and `M.leftEnd` admits
an accepting run tree within tape length `P.eval w.length`. -/
def SpaceBounded (M : NormalizedATM Q Γ) (P : Polynomial ℕ) : Prop :=
  ∀ w : List {a : Γ // a ≠ M.blank ∧ a ≠ M.leftEnd},
    M.Accepts (w.map Subtype.val) →
      M.AcceptsWithin (P.eval w.length) (M.initialConfig (w.map Subtype.val))

/-- Characterization of `SpaceBounded` on input words avoiding `M.blank` and `M.leftEnd`. -/
lemma spaceBounded_iff {M : NormalizedATM Q Γ} {P : Polynomial ℕ} :
    M.SpaceBounded P ↔
      ∀ w : List {a : Γ // a ≠ M.blank ∧ a ≠ M.leftEnd},
        M.Accepts (w.map Subtype.val) →
          M.AcceptsWithin (P.eval w.length) (M.initialConfig (w.map Subtype.val)) :=
  Iff.rfl

/-- Applying `SpaceBounded P` directly to an accepted input word `w` over the non-control
alphabet. -/
theorem SpaceBounded.acceptsWithin {M : NormalizedATM Q Γ} {P : Polynomial ℕ}
    (h : M.SpaceBounded P) (w : List {a : Γ // a ≠ M.blank ∧ a ≠ M.leftEnd})
    (hacc : M.Accepts (w.map Subtype.val)) :
    M.AcceptsWithin (P.eval w.length) (M.initialConfig (w.map Subtype.val)) :=
  h w hacc

/-- Monotonicity of `SpaceBounded` in the bounding polynomial. -/
theorem SpaceBounded.mono {M : NormalizedATM Q Γ} {P₁ P₂ : Polynomial ℕ}
    (h : M.SpaceBounded P₁) (hP : ∀ n, P₁.eval n ≤ P₂.eval n) : M.SpaceBounded P₂ :=
  fun w hacc ↦ (h w hacc).mono (hP w.length)

/-- Standard binary-input normalized tape convention on `Fin nQ` states and `Fin nΓ` tape
symbols: `0 < nQ`, `4 ≤ nΓ`, `M.blank.val = 0`, `M.leftEnd.val = 1`, and `M.IsNormalized`. -/
def IsStandardBoolTape {nQ nΓ : ℕ} (M : NormalizedATM (Fin nQ) (Fin nΓ)) : Prop :=
  0 < nQ ∧ 4 ≤ nΓ ∧ M.blank.val = 0 ∧ M.leftEnd.val = 1 ∧ M.IsNormalized

/-- Characterization of `IsStandardBoolTape`. -/
lemma isStandardBoolTape_iff {nQ nΓ : ℕ} {M : NormalizedATM (Fin nQ) (Fin nΓ)} :
    M.IsStandardBoolTape ↔
      0 < nQ ∧ 4 ≤ nΓ ∧ M.blank.val = 0 ∧ M.leftEnd.val = 1 ∧ M.IsNormalized :=
  Iff.rfl

/-- `IsStandardBoolTape` implies `0 < nQ`. -/
theorem IsStandardBoolTape.pos_nQ {nQ nΓ : ℕ} {M : NormalizedATM (Fin nQ) (Fin nΓ)}
    (h : M.IsStandardBoolTape) : 0 < nQ :=
  h.1

/-- `IsStandardBoolTape` implies `4 ≤ nΓ`. -/
theorem IsStandardBoolTape.four_le_nGamma {nQ nΓ : ℕ} {M : NormalizedATM (Fin nQ) (Fin nΓ)}
    (h : M.IsStandardBoolTape) : 4 ≤ nΓ :=
  h.2.1

/-- `IsStandardBoolTape` fixes `M.blank.val = 0`. -/
theorem IsStandardBoolTape.blank_val {nQ nΓ : ℕ} {M : NormalizedATM (Fin nQ) (Fin nΓ)}
    (h : M.IsStandardBoolTape) : M.blank.val = 0 :=
  h.2.2.1

/-- `IsStandardBoolTape` fixes `M.leftEnd.val = 1`. -/
theorem IsStandardBoolTape.leftEnd_val {nQ nΓ : ℕ} {M : NormalizedATM (Fin nQ) (Fin nΓ)}
    (h : M.IsStandardBoolTape) : M.leftEnd.val = 1 :=
  h.2.2.2.1

/-- `IsStandardBoolTape` implies `M.IsNormalized`. -/
theorem IsStandardBoolTape.isNormalized {nQ nΓ : ℕ} {M : NormalizedATM (Fin nQ) (Fin nΓ)}
    (h : M.IsStandardBoolTape) : M.IsNormalized :=
  h.2.2.2.2

/-- Applying `SpaceBounded P` through any symbol encoding `f : β → Γ` that avoids `M.blank` and
`M.leftEnd`. -/
theorem acceptsWithin_map_of_spaceBounded {M : NormalizedATM Q Γ} {P : Polynomial ℕ}
    (hspace : M.SpaceBounded P) {β : Type*} (f : β → Γ)
    (hf : ∀ b : β, f b ≠ M.blank ∧ f b ≠ M.leftEnd) (w : List β)
    (hacc : M.Accepts (w.map f)) :
    M.AcceptsWithin (P.eval w.length) (M.initialConfig (w.map f)) := by
  let w' : List {a : Γ // a ≠ M.blank ∧ a ≠ M.leftEnd} := w.map fun b ↦ ⟨f b, hf b⟩
  have hmap : w'.map Subtype.val = w.map f := by simp [w']
  have hlen : w'.length = w.length := by simp [w']
  rw [← hmap, ← hlen]
  exact hspace w' (hmap ▸ hacc)

/-- Helper eliminating `Subtype` wrapping for callers of `SpaceBounded P` on binary inputs mapped
to `{2, 3}` under `IsStandardBoolTape`. -/
theorem acceptsWithin_boolTape_of_accepts {nQ nΓ : ℕ}
    {M : NormalizedATM (Fin nQ) (Fin nΓ)} {P : Polynomial ℕ}
    (hstd : M.IsStandardBoolTape) (hspace : M.SpaceBounded P) (w : List Bool)
    (hacc : M.Accepts (w.map fun b : Bool ↦
      if b then (⟨3, Nat.lt_of_lt_of_le (by decide) hstd.four_le_nGamma⟩ : Fin nΓ)
      else ⟨2, Nat.lt_of_lt_of_le (by decide) hstd.four_le_nGamma⟩)) :
    M.AcceptsWithin (P.eval w.length) (M.initialConfig (w.map fun b : Bool ↦
      if b then (⟨3, Nat.lt_of_lt_of_le (by decide) hstd.four_le_nGamma⟩ : Fin nΓ)
      else ⟨2, Nat.lt_of_lt_of_le (by decide) hstd.four_le_nGamma⟩)) := by
  refine acceptsWithin_map_of_spaceBounded hspace _ (fun b ↦ ?_) w hacc
  cases b <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have hv := congrArg Fin.val h
  · rw [hstd.blank_val] at hv; cases hv
  · rw [hstd.leftEnd_val] at hv; cases hv
  · rw [hstd.blank_val] at hv; cases hv
  · rw [hstd.leftEnd_val] at hv; cases hv

end NormalizedATM

/-! ### 3. Base Cases and Space-Bound Sharpness Witnesses (Standard Lean Axioms) -/

private def constMoveBoolATM (k1 : ATMStateKind) : NormalizedATM (Fin 2) (Fin 4) where
  kind q := if q = 0 then .«forall» else k1
  init := 0
  blank := 0
  leftEnd := 1
  delta _ a :=
    let next : Fin 2 × Fin 4 × Turing.Dir :=
      if a = 1 then (1, 1, .right) else (1, 0, .right)
    (next, next)
  blank_ne_leftEnd := by decide

private lemma constMoveBoolATM_isStandardBoolTape (k1 : ATMStateKind) :
    (constMoveBoolATM k1).IsStandardBoolTape := by
  refine ⟨by decide, by decide, rfl, rfl, ?_⟩
  rw [NormalizedATM.isNormalized_iff]
  refine ⟨rfl, fun q a ↦ ?_, fun q ↦ ?_, fun q a ha ↦ ?_⟩
  · dsimp only [constMoveBoolATM]; split_ifs <;> simp
  · dsimp only [constMoveBoolATM]; simp
  · dsimp only [constMoveBoolATM] at ha ⊢; simp [ha]

private lemma constMoveBoolATM_delta_one (k1 : ATMStateKind) :
    (constMoveBoolATM k1).delta 0 1 = ((1, 1, .right), (1, 1, .right)) :=
  rfl

/-- Explicit 2-state normalized ATM over a 4-symbol standard tape alphabet `{0, 1, 2, 3}` that
steps right once from the initial universal state `0` into the accepting state `1`. -/
def acceptBoolATM : NormalizedATM (Fin 2) (Fin 4) :=
  constMoveBoolATM .accept

/-- The initial state of `acceptBoolATM` is `0`. -/
@[simp]
lemma acceptBoolATM_init : acceptBoolATM.init = 0 := by
  rfl

/-- The blank symbol of `acceptBoolATM` is `0`. -/
@[simp]
lemma acceptBoolATM_blank : acceptBoolATM.blank = 0 := by
  rfl

/-- The left endmarker of `acceptBoolATM` is `1`. -/
@[simp]
lemma acceptBoolATM_leftEnd : acceptBoolATM.leftEnd = 1 := by
  rfl

/-- The initial state `0` of `acceptBoolATM` is universal. -/
@[simp]
lemma acceptBoolATM_kind_zero : acceptBoolATM.kind 0 = .«forall» := by
  rfl

/-- Every non-initial state `q ≠ 0` of `acceptBoolATM` is accepting. -/
@[simp]
lemma acceptBoolATM_kind_ne_zero {q : Fin 2} (hq : q ≠ 0) :
    acceptBoolATM.kind q = .accept := by
  dsimp only [acceptBoolATM, constMoveBoolATM]
  simp [hq]

/-- Transition of `acceptBoolATM` on `1` (`leftEnd`) moves right to state `1` preserving `1`. -/
@[simp]
lemma acceptBoolATM_delta_leftEnd (q : Fin 2) :
    acceptBoolATM.delta q 1 = ((1, 1, .right), (1, 1, .right)) := by
  rfl

/-- Transition of `acceptBoolATM` on `a ≠ 1` writes `0` and moves right to state `1`. -/
@[simp]
lemma acceptBoolATM_delta_ne_leftEnd (q : Fin 2) {a : Fin 4} (ha : a ≠ 1) :
    acceptBoolATM.delta q a = ((1, 0, .right), (1, 0, .right)) := by
  dsimp only [acceptBoolATM, constMoveBoolATM]
  simp [ha]

/-- `acceptBoolATM` satisfies `IsStandardBoolTape` (and hence `IsNormalized`). -/
theorem acceptBoolATM_isStandardBoolTape : acceptBoolATM.IsStandardBoolTape :=
  constMoveBoolATM_isStandardBoolTape .accept

/-- `acceptBoolATM` accepts every input word `w : List (Fin 4)` within tape length
`w.length + 2`. -/
theorem acceptBoolATM_acceptsWithin (w : List (Fin 4)) :
    acceptBoolATM.AcceptsWithin (w.length + 2) (acceptBoolATM.initialConfig w) := by
  have hk1 : acceptBoolATM.kind (1 : Fin 2) = .accept := by decide
  have hdelta : acceptBoolATM.delta 0 1 = ((1, 1, .right), (1, 1, .right)) :=
    constMoveBoolATM_delta_one .accept
  cases w with
  | nil =>
    let c₁ : ATMConfig (Fin 2) (Fin 4) := ⟨[1], 1, 0, []⟩
    have hm : acceptBoolATM.applyMove (acceptBoolATM.initialConfig [])
        (acceptBoolATM.delta 0 1).1 = some c₁ := by
      rw [hdelta, NormalizedATM.applyMove_right_of_right_nil _ rfl]
      rfl
    have hacc₁ : acceptBoolATM.AcceptsWithin (([] : List (Fin 4)).length + 2) c₁ :=
      .accept hk1 (by simp [c₁, ATMConfig.tapeLength_mk])
    exact .forallStep rfl (by simp) hm hm hacc₁ hacc₁
  | cons r rs =>
    let c₁ : ATMConfig (Fin 2) (Fin 4) := ⟨[1], 1, r, rs⟩
    have hm : acceptBoolATM.applyMove (acceptBoolATM.initialConfig (r :: rs))
        (acceptBoolATM.delta 0 1).1 = some c₁ := by
      rw [hdelta, NormalizedATM.applyMove_right_of_right_cons _ rfl]
      rfl
    have hacc₁ : acceptBoolATM.AcceptsWithin ((r :: rs).length + 2) c₁ :=
      .accept hk1 (by
        simp only [c₁, ATMConfig.tapeLength_mk, List.length_cons, List.length_nil]
        omega)
    exact .forallStep rfl (by simp) hm hm hacc₁ hacc₁

/-- `acceptBoolATM` accepts every input word `w : List (Fin 4)`. -/
theorem acceptBoolATM_accepts (w : List (Fin 4)) : acceptBoolATM.Accepts w :=
  ⟨w.length + 2, acceptBoolATM_acceptsWithin w⟩

/-- `acceptBoolATM` is space-bounded by `Polynomial.X + Polynomial.C 2`. -/
theorem acceptBoolATM_spaceBounded :
    acceptBoolATM.SpaceBounded (Polynomial.X + Polynomial.C 2) := by
  intro w _
  simpa using acceptBoolATM_acceptsWithin (w.map Subtype.val)

/-- Sharpness witness: on the empty word `[]`, `acceptBoolATM` does NOT accept within space
`1 = [].length + 1`, because stepping right allocates one `blank` cell at index `1` and reaches
tape length `2`. -/
theorem not_acceptBoolATM_acceptsWithin_one_nil :
    ¬ acceptBoolATM.AcceptsWithin 1 (acceptBoolATM.initialConfig []) := by
  intro h
  cases h with
  | accept hk => cases hk
  | existsLeft hk => cases hk
  | existsRight hk => cases hk
  | @forallStep _ c₁ _ _ _ hm₁ _ h₁ _ =>
    have hdelta : acceptBoolATM.delta 0 1 = ((1, 1, .right), (1, 1, .right)) :=
      constMoveBoolATM_delta_one .accept
    rw [NormalizedATM.initialConfig_state, NormalizedATM.initialConfig_headSym,
      acceptBoolATM_init, acceptBoolATM_leftEnd, hdelta,
      NormalizedATM.applyMove_right_of_right_nil _ rfl] at hm₁
    have hc₁ : (⟨[1], 1, 0, []⟩ : ATMConfig (Fin 2) (Fin 4)) = c₁ := Option.some.inj hm₁
    have hlen : c₁.tapeLength ≤ 1 := h₁.tapeLength_le
    rw [← hc₁, ATMConfig.tapeLength_mk] at hlen
    simp only [List.length_cons, List.length_nil] at hlen
    omega

/-- Consequently, `acceptBoolATM` is NOT space-bounded by `Polynomial.X + Polynomial.C 1`, showing
that the `n + 2` tape-length lower bound for normalized ATMs is sharp at `n = 0`. -/
theorem not_acceptBoolATM_spaceBounded_add_one :
    ¬ acceptBoolATM.SpaceBounded (Polynomial.X + Polynomial.C 1) := by
  intro hsp
  have hacc : acceptBoolATM.Accepts (([] : List {a : Fin 4 //
      a ≠ acceptBoolATM.blank ∧ a ≠ acceptBoolATM.leftEnd}).map Subtype.val) :=
    ⟨2, acceptBoolATM_acceptsWithin []⟩
  have h1 := hsp [] hacc
  simp only [List.length_nil, List.map_nil, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, zero_add] at h1
  exact not_acceptBoolATM_acceptsWithin_one_nil h1

/-- Explicit 2-state normalized ATM over a 4-symbol standard tape alphabet `{0, 1, 2, 3}` that
steps right once from the initial universal state `0` into the rejecting state `1`. -/
def rejectBoolATM : NormalizedATM (Fin 2) (Fin 4) :=
  constMoveBoolATM .reject

/-- The initial state of `rejectBoolATM` is `0`. -/
@[simp]
lemma rejectBoolATM_init : rejectBoolATM.init = 0 := by
  rfl

/-- The blank symbol of `rejectBoolATM` is `0`. -/
@[simp]
lemma rejectBoolATM_blank : rejectBoolATM.blank = 0 := by
  rfl

/-- The left endmarker of `rejectBoolATM` is `1`. -/
@[simp]
lemma rejectBoolATM_leftEnd : rejectBoolATM.leftEnd = 1 := by
  rfl

/-- The initial state `0` of `rejectBoolATM` is universal. -/
@[simp]
lemma rejectBoolATM_kind_zero : rejectBoolATM.kind 0 = .«forall» := by
  rfl

/-- Every non-initial state `q ≠ 0` of `rejectBoolATM` is rejecting. -/
@[simp]
lemma rejectBoolATM_kind_ne_zero {q : Fin 2} (hq : q ≠ 0) :
    rejectBoolATM.kind q = .reject := by
  dsimp only [rejectBoolATM, constMoveBoolATM]
  simp [hq]

/-- Transition of `rejectBoolATM` on `1` (`leftEnd`) moves right to state `1` preserving `1`. -/
@[simp]
lemma rejectBoolATM_delta_leftEnd (q : Fin 2) :
    rejectBoolATM.delta q 1 = ((1, 1, .right), (1, 1, .right)) := by
  rfl

/-- Transition of `rejectBoolATM` on `a ≠ 1` writes `0` and moves right to state `1`. -/
@[simp]
lemma rejectBoolATM_delta_ne_leftEnd (q : Fin 2) {a : Fin 4} (ha : a ≠ 1) :
    rejectBoolATM.delta q a = ((1, 0, .right), (1, 0, .right)) := by
  dsimp only [rejectBoolATM, constMoveBoolATM]
  simp [ha]

/-- `rejectBoolATM` satisfies `IsStandardBoolTape`. -/
theorem rejectBoolATM_isStandardBoolTape : rejectBoolATM.IsStandardBoolTape :=
  constMoveBoolATM_isStandardBoolTape .reject

/-- `rejectBoolATM` rejects (never accepts) every input word `w : List (Fin 4)`. -/
theorem not_rejectBoolATM_accepts (w : List (Fin 4)) : ¬ rejectBoolATM.Accepts w := by
  rintro ⟨K, hK⟩
  cases hK with
  | accept hk => cases hk
  | existsLeft hk => cases hk
  | existsRight hk => cases hk
  | @forallStep _ c₁ _ _ _ hm₁ _ h₁ _ =>
    have hdelta : rejectBoolATM.delta 0 1 = ((1, 1, .right), (1, 1, .right)) :=
      constMoveBoolATM_delta_one .reject
    have hc₁_state : c₁.state = 1 := by
      cases hw : w with
      | nil =>
        rw [NormalizedATM.initialConfig_state, NormalizedATM.initialConfig_headSym,
          rejectBoolATM_init, rejectBoolATM_leftEnd, hdelta,
          NormalizedATM.applyMove_right_of_right_nil _ (by simp [hw])] at hm₁
        rw [← Option.some.inj hm₁]
      | cons r rs =>
        rw [NormalizedATM.initialConfig_state, NormalizedATM.initialConfig_headSym,
          rejectBoolATM_init, rejectBoolATM_leftEnd, hdelta,
          NormalizedATM.applyMove_right_of_right_cons _ (r := r) (rs := rs) (by simp [hw])] at hm₁
        rw [← Option.some.inj hm₁]
    have hrej : rejectBoolATM.kind c₁.state = .reject := by
      rw [hc₁_state]; decide
    exact NormalizedATM.acceptsWithin_not_reject hrej h₁

-- Sanity check verifying `acceptsWithin_boolTape_of_accepts` on `acceptBoolATM`.
example :
    acceptBoolATM.AcceptsWithin 4 (acceptBoolATM.initialConfig [2, 3]) := by
  have h := NormalizedATM.acceptsWithin_boolTape_of_accepts acceptBoolATM_isStandardBoolTape
    acceptBoolATM_spaceBounded [false, true] (acceptBoolATM_accepts [2, 3])
  simpa using h

end PaperLib.Computability
