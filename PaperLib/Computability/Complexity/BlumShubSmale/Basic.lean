module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.PFun

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Blum–Shub–Smale Machines over Ordered Rings: Syntax, Semantics, and Computability

This module formalizes the core syntax, operational and denotational semantics, and computability
predicates for deterministic Blum–Shub–Smale (BSS) machines over an ordered ring `R`, following
Blum, Shub, and Smale (1989):

- **Machine syntax**: tape-head shift directions (`BSSShiftDir`, `BSSShiftDir.delta`), elementary
  register/tape operations (`BSSOp`, `BSSOp.dst`, `BSSOp.value`, `BSSOp.apply`), control-graph
  nodes (`BSSNode`), machines (`BSSMachine`), and execution configurations (`BSSConfig`).
- **Operational and denotational semantics**: initial tape embedding `initTape`, initial
  configuration `BSSMachine.initConfig`, single-step transition `BSSMachine.step`, bounded-step
  execution (`BSSMachine.runFrom`, `BSSMachine.runSteps`) with monotonicity and output uniqueness,
  and partial-function evaluation (`BSSMachine.evalFrom`, `BSSMachine.eval`) via `PFun.fix`.
- **Computability predicates and concrete witnesses**: `IsBSSPartialComputable`, `IsBSSComputable`,
  `IsBSSDecidable`, `IsBSSSemidecidable`, coordinate-free variants `IsBSSDecidableOn` and
  `IsBSSSemidecidableOn` on `ι → R` (`[Fintype ι]`), decidability of `∅` and `Set.univ`,
  degenerate-ring decidability `subsingleton_decidable_and_semidecidable`, and concrete real
  witnesses `isBSSDecidable_pos_fin_one` and `isBSSSemidecidable_nat_range_fin_one`.

## Main definitions

- `PaperLib.Computability.BSSShiftDir`, `PaperLib.Computability.BSSOp`,
  `PaperLib.Computability.BSSNode`, `PaperLib.Computability.BSSMachine`,
  `PaperLib.Computability.BSSConfig`: BSS syntax and configurations.
- `PaperLib.Computability.initTape`, `PaperLib.Computability.BSSMachine.initConfig`,
  `PaperLib.Computability.BSSMachine.step`, `PaperLib.Computability.BSSMachine.runFrom`,
  `PaperLib.Computability.BSSMachine.runSteps`, `PaperLib.Computability.BSSMachine.evalFrom`,
  `PaperLib.Computability.BSSMachine.eval`: operational and denotational semantics.
- `PaperLib.Computability.IsBSSPartialComputable`, `PaperLib.Computability.IsBSSComputable`,
  `PaperLib.Computability.IsBSSDecidable`, `PaperLib.Computability.IsBSSSemidecidable`,
  `PaperLib.Computability.IsBSSDecidableOn`, `PaperLib.Computability.IsBSSSemidecidableOn`:
  computability predicates.

## Main results

- `PaperLib.Computability.BSSMachine.runFrom_mono`,
  `PaperLib.Computability.BSSMachine.runFrom_unique`,
  `PaperLib.Computability.BSSMachine.mem_evalFrom_iff`,
  `PaperLib.Computability.BSSMachine.mem_eval_iff`: finite-step execution and partial-evaluation
  equivalence.
- `PaperLib.Computability.isBSSComputable_iff_partial_coe`,
  `PaperLib.Computability.isBSSDecidable_iff_exists_eval`: computability characterizations.
- `PaperLib.Computability.isBSSDecidable_empty`, `PaperLib.Computability.isBSSDecidable_univ`,
  `PaperLib.Computability.subsingleton_decidable_and_semidecidable`,
  `PaperLib.Computability.isBSSDecidable_pos_fin_one`,
  `PaperLib.Computability.isBSSSemidecidable_nat_range_fin_one`: basic decidability and
  semidecidability theorems.

## References

- L. Blum, M. Shub, and S. Smale, *On a theory of computation and complexity over the real
  numbers: NP-completeness, recursive functions and universal machines*, Bulletin of the American
  Mathematical Society 21 (1989), no. 1, 1–46, doi:10.1090/s0273-0979-1989-15750-9.
- L. Blum, F. Cucker, M. Shub, and S. Smale, *Complexity and Real Computation*, Springer-Verlag,
  1998, ISBN 978-0-387-98281-6, doi:10.1007/978-1-4612-0701-6.
-/

public section

namespace PaperLib.Computability

section Syntax

/-- Tape-head shift direction for a Blum–Shub–Smale machine: one cell left (`-1`) or right (`1`). -/
inductive BSSShiftDir : Type
  /-- Move the tape head one cell left (decrementing the head index by `1`). -/
  | left : BSSShiftDir
  /-- Move the tape head one cell right (incrementing the head index by `1`). -/
  | right : BSSShiftDir
  deriving DecidableEq, Repr

/-- Default head shift direction (`BSSShiftDir.right`). -/
instance : Inhabited BSSShiftDir := ⟨.right⟩

namespace BSSShiftDir

/-- Integer displacement of the tape head (`-1` for `left`, `1` for `right`). -/
@[expose] def delta : BSSShiftDir → ℤ | .left => -1 | .right => 1

/-- Definitional unfolding lemma for `BSSShiftDir.delta`. -/
lemma delta_def (d : BSSShiftDir) :
    d.delta = match d with | .left => -1 | .right => 1 := by cases d <;> rfl

@[simp, grind =] lemma delta_left : BSSShiftDir.left.delta = -1 := rfl

@[simp, grind =] lemma delta_right : BSSShiftDir.right.delta = 1 := rfl

end BSSShiftDir

/-- Elementary register/tape operation of a BSS machine over a ring `R`, addressed relative to
the current tape head `head : ℤ`. -/
inductive BSSOp (R : Type*) : Type _
  /-- Write a constant `c : R` into cell `head + dst`. -/
  | const (dst : ℤ) (c : R) : BSSOp R
  /-- Copy cell `head + src` into cell `head + dst`. -/
  | copy (dst src : ℤ) : BSSOp R
  /-- Store the sum of cells `head + src₁` and `head + src₂` into cell `head + dst`. -/
  | add (dst src₁ src₂ : ℤ) : BSSOp R
  /-- Store the difference of cells `head + src₁` and `head + src₂` into cell `head + dst`. -/
  | sub (dst src₁ src₂ : ℤ) : BSSOp R
  /-- Store the product of cells `head + src₁` and `head + src₂` into cell `head + dst`. -/
  | mul (dst src₁ src₂ : ℤ) : BSSOp R
  deriving DecidableEq, Repr

namespace BSSOp

/-- Relative destination offset `dst : ℤ` modified by a `BSSOp`. -/
@[expose] def dst {R : Type*} : BSSOp R → ℤ
  | .const d _ => d | .copy d _ => d | .add d _ _ => d | .sub d _ _ => d | .mul d _ _ => d

@[simp, grind =] lemma dst_const {R : Type*} (d : ℤ) (c : R) : (BSSOp.const d c).dst = d := rfl

@[simp, grind =] lemma dst_copy {R : Type*} (d s : ℤ) :
    (BSSOp.copy d s : BSSOp R).dst = d := rfl

@[simp, grind =] lemma dst_add {R : Type*} (d s₁ s₂ : ℤ) :
    (BSSOp.add d s₁ s₂ : BSSOp R).dst = d := rfl

@[simp, grind =] lemma dst_sub {R : Type*} (d s₁ s₂ : ℤ) :
    (BSSOp.sub d s₁ s₂ : BSSOp R).dst = d := rfl

@[simp, grind =] lemma dst_mul {R : Type*} (d s₁ s₂ : ℤ) :
    (BSSOp.mul d s₁ s₂ : BSSOp R).dst = d := rfl

/-- Value computed by `op` from `tape` relative to `head`, written into `head + op.dst`. -/
@[expose] def value {R : Type*} [Ring R] (head : ℤ) (op : BSSOp R) (tape : ℤ → R) : R :=
  match op with
  | .const _ c => c | .copy _ src => tape (head + src)
  | .add _ src₁ src₂ => tape (head + src₁) + tape (head + src₂)
  | .sub _ src₁ src₂ => tape (head + src₁) - tape (head + src₂)
  | .mul _ src₁ src₂ => tape (head + src₁) * tape (head + src₂)

@[simp, grind =] lemma value_const {R : Type*} [Ring R] (head d : ℤ) (c : R) (tape : ℤ → R) :
    (BSSOp.const d c).value head tape = c := rfl

@[simp, grind =] lemma value_copy {R : Type*} [Ring R] (head d s : ℤ) (tape : ℤ → R) :
    (BSSOp.copy d s : BSSOp R).value head tape = tape (head + s) := rfl

@[simp, grind =] lemma value_add {R : Type*} [Ring R] (head d s₁ s₂ : ℤ) (tape : ℤ → R) :
    (BSSOp.add d s₁ s₂ : BSSOp R).value head tape = tape (head + s₁) + tape (head + s₂) := rfl

@[simp, grind =] lemma value_sub {R : Type*} [Ring R] (head d s₁ s₂ : ℤ) (tape : ℤ → R) :
    (BSSOp.sub d s₁ s₂ : BSSOp R).value head tape = tape (head + s₁) - tape (head + s₂) := rfl

@[simp, grind =] lemma value_mul {R : Type*} [Ring R] (head d s₁ s₂ : ℤ) (tape : ℤ → R) :
    (BSSOp.mul d s₁ s₂ : BSSOp R).value head tape = tape (head + s₁) * tape (head + s₂) := rfl

/-- Apply `op` at tape head `head` to `tape`, updating cell `head + op.dst` only. -/
@[expose] def apply {R : Type*} [Ring R] (head : ℤ) (op : BSSOp R) (tape : ℤ → R) : ℤ → R :=
  fun i ↦ if i = head + op.dst then op.value head tape else tape i

/-- Definitional unfolding lemma for `BSSOp.apply`. -/
lemma apply_def {R : Type*} [Ring R] (head : ℤ) (op : BSSOp R) (tape : ℤ → R) (i : ℤ) :
    op.apply head tape i = if i = head + op.dst then op.value head tape else tape i := rfl

@[simp, grind =] lemma apply_self {R : Type*} [Ring R] (head : ℤ) (op : BSSOp R) (tape : ℤ → R) :
    op.apply head tape (head + op.dst) = op.value head tape := ite_eq_left rfl

@[simp, grind =] lemma apply_zero_self {R : Type*} [Ring R] (op : BSSOp R) (tape : ℤ → R) :
    op.apply 0 tape op.dst = op.value 0 tape := by simpa only [zero_add] using apply_self 0 op tape

@[simp, grind =] lemma apply_of_ne {R : Type*} [Ring R] (head : ℤ) (op : BSSOp R) (tape : ℤ → R)
    {i : ℤ} (hi : i ≠ head + op.dst) : op.apply head tape i = tape i := ite_eq_right hi

end BSSOp

/-- Control-graph node of a Blum–Shub–Smale machine with `numNodes` nodes over `R`. -/
inductive BSSNode (R : Type*) (numNodes : ℕ) : Type _
  /-- Input node advancing control to `next`. -/
  | input (next : Fin numNodes) : BSSNode R numNodes
  /-- Computation node applying `op` relative to the head and advancing to `next`. -/
  | compute (op : BSSOp R) (next : Fin numNodes) : BSSNode R numNodes
  /-- Three-way sign branch testing whether cell `head + src` is `< 0`, `= 0`, or `> 0`. -/
  | branch (src : ℤ) (ltNext eqNext gtNext : Fin numNodes) : BSSNode R numNodes
  /-- Shift node moving the tape head by `dir.delta` and advancing to `next`. -/
  | shift (dir : BSSShiftDir) (next : Fin numNodes) : BSSNode R numNodes
  /-- Halting output node returning `outputDim` cells starting at the current head. -/
  | output : BSSNode R numNodes
  deriving DecidableEq, Repr

/-- Deterministic Blum–Shub–Smale machine over `R` with `inputDim` inputs and `outputDim`
outputs. -/
structure BSSMachine (R : Type*) (inputDim outputDim : ℕ) : Type _ where
  /-- Number of control nodes in the machine graph. -/
  numNodes : ℕ
  /-- Distinguished start node. -/
  start : Fin numNodes
  /-- Control-graph transition table assigning a `BSSNode` to each node index. -/
  nodes : Fin numNodes → BSSNode R numNodes

/-- Default trivial halting BSS machine with a single `.output` node. -/
instance {R : Type*} {N K : ℕ} : Inhabited (BSSMachine R N K) :=
  ⟨{ numNodes := 1, start := 0, nodes := fun _ ↦ .output }⟩

/-- Instantaneous execution configuration of a BSS machine with `numNodes` control nodes. -/
@[ext]
structure BSSConfig (R : Type*) (numNodes : ℕ) : Type _ where
  /-- Active control node. -/
  node : Fin numNodes
  /-- Current tape-head position on `ℤ`. -/
  head : ℤ
  /-- Bi-infinite tape contents indexed by `ℤ`. -/
  tape : ℤ → R

end Syntax

section Semantics

/-- Embed an input vector `x : Fin N → R` onto `ℤ → R` at `0, ..., N - 1`, padded by `0`. -/
@[expose] def initTape {R : Type*} [Zero R] {N : ℕ} (x : Fin N → R) (i : ℤ) : R :=
  if h : 0 ≤ i ∧ i < (N : ℤ) then x ⟨i.toNat, by omega⟩ else 0

/-- Definitional unfolding lemma for `initTape`. -/
lemma initTape_def {R : Type*} [Zero R] {N : ℕ} (x : Fin N → R) (i : ℤ) :
    initTape x i = if h : 0 ≤ i ∧ i < (N : ℤ) then x ⟨i.toNat, by omega⟩ else 0 := rfl

@[simp, grind =] lemma initTape_coe_fin {R : Type*} [Zero R] {N : ℕ} (x : Fin N → R)
    (j : Fin N) : initTape x (j.1 : ℤ) = x j := by
  rw [initTape_def, dite_eq_left ⟨Nat.cast_nonneg j.1, Int.ofNat_lt.mpr j.2⟩]
  simp

@[simp, grind =] lemma initTape_of_lt_zero {R : Type*} [Zero R] {N : ℕ} (x : Fin N → R) {i : ℤ}
    (hi : i < 0) : initTape x i = 0 := dite_eq_right fun h ↦ absurd h.1 (not_le.mpr hi)

@[simp, grind =] lemma initTape_of_ge {R : Type*} [Zero R] {N : ℕ} (x : Fin N → R) {i : ℤ}
    (hi : (N : ℤ) ≤ i) : initTape x i = 0 := dite_eq_right fun h ↦ absurd h.2 (not_lt.mpr hi)

namespace BSSMachine

/-- Initial configuration of `M` on input `x : Fin N → R`: node `M.start`, head `0`,
tape `initTape x`. -/
@[expose] def initConfig {R : Type*} [Zero R] {N K : ℕ} (M : BSSMachine R N K) (x : Fin N → R) :
    BSSConfig R M.numNodes := ⟨M.start, 0, initTape x⟩

@[simp, grind =] lemma initConfig_node {R : Type*} [Zero R] {N K : ℕ} (M : BSSMachine R N K)
    (x : Fin N → R) : (M.initConfig x).node = M.start := rfl

@[simp, grind =] lemma initConfig_head {R : Type*} [Zero R] {N K : ℕ} (M : BSSMachine R N K)
    (x : Fin N → R) : (M.initConfig x).head = 0 := rfl

@[simp, grind =] lemma initConfig_tape {R : Type*} [Zero R] {N K : ℕ} (M : BSSMachine R N K)
    (x : Fin N → R) : (M.initConfig x).tape = initTape x := rfl

/-- Single-step transition of `M` from `cfg`, returning `Sum.inl out` at `.output` and
`Sum.inr nextCfg` otherwise. -/
noncomputable def step {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ} (M : BSSMachine R N K)
    (cfg : BSSConfig R M.numNodes) : (Fin K → R) ⊕ BSSConfig R M.numNodes := by
  classical
  exact match M.nodes cfg.node with
    | .input next => Sum.inr ⟨next, cfg.head, cfg.tape⟩
    | .compute op next => Sum.inr ⟨next, cfg.head, op.apply cfg.head cfg.tape⟩
    | .branch src ltNext eqNext gtNext =>
      let v := cfg.tape (cfg.head + src)
      Sum.inr ⟨if v < 0 then ltNext else if v = 0 then eqNext else gtNext, cfg.head, cfg.tape⟩
    | .shift dir next => Sum.inr ⟨next, cfg.head + dir.delta, cfg.tape⟩
    | .output => Sum.inl (fun j : Fin K ↦ cfg.tape (cfg.head + (j.1 : ℤ)))

section StepLemmas
variable {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ} (M : BSSMachine R N K)
  (cfg : BSSConfig R M.numNodes)
lemma step_of_input {next : Fin M.numNodes} (h : M.nodes cfg.node = .input next) :
    M.step cfg = Sum.inr ⟨next, cfg.head, cfg.tape⟩ := by classical simp [step, h]

lemma step_of_compute {op : BSSOp R} {next : Fin M.numNodes}
    (h : M.nodes cfg.node = .compute op next) :
    M.step cfg = Sum.inr ⟨next, cfg.head, op.apply cfg.head cfg.tape⟩ := by classical simp [step, h]

lemma step_of_branch_lt {src : ℤ} {l e g : Fin M.numNodes}
    (h : M.nodes cfg.node = .branch src l e g) (hv : cfg.tape (cfg.head + src) < 0) :
    M.step cfg = Sum.inr ⟨l, cfg.head, cfg.tape⟩ := by classical simp [step, h, ite_eq_left hv]

lemma step_of_branch_eq {src : ℤ} {l e g : Fin M.numNodes}
    (h : M.nodes cfg.node = .branch src l e g) (hv : cfg.tape (cfg.head + src) = 0) :
    M.step cfg = Sum.inr ⟨e, cfg.head, cfg.tape⟩ := by classical simp [step, h, hv]

lemma step_of_branch_gt {src : ℤ} {l e g : Fin M.numNodes}
    (h : M.nodes cfg.node = .branch src l e g) (hv : 0 < cfg.tape (cfg.head + src)) :
    M.step cfg = Sum.inr ⟨g, cfg.head, cfg.tape⟩ := by
  classical simp [step, h, ite_eq_right (not_lt.mpr (le_of_lt hv)), ite_eq_right (ne_of_gt hv)]

lemma step_of_shift {dir : BSSShiftDir} {next : Fin M.numNodes}
    (h : M.nodes cfg.node = .shift dir next) :
    M.step cfg = Sum.inr ⟨next, cfg.head + dir.delta, cfg.tape⟩ := by classical simp [step, h]

lemma step_of_output (h : M.nodes cfg.node = .output) :
    M.step cfg = Sum.inl (fun j : Fin K ↦ cfg.tape (cfg.head + (j.1 : ℤ))) := by
  classical simp [step, h]
end StepLemmas

/-- Execute `M` for at most `n` steps from `cfg`, returning `some out` if `.output` is reached. -/
@[expose] noncomputable def runFrom {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) : ℕ → BSSConfig R M.numNodes → Option (Fin K → R)
  | 0, _ => none
  | n + 1, cfg =>
    match M.step cfg with | .inl out => some out | .inr nextCfg => M.runFrom n nextCfg

@[simp, grind =] lemma runFrom_zero {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) (cfg : BSSConfig R M.numNodes) : M.runFrom 0 cfg = none := rfl

lemma runFrom_succ {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ} (M : BSSMachine R N K)
    (n : ℕ) (cfg : BSSConfig R M.numNodes) :
    M.runFrom (n + 1) cfg =
      match M.step cfg with | .inl out => some out | .inr nextCfg => M.runFrom n nextCfg := rfl

lemma runFrom_succ_of_step_inl {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) (n : ℕ) {cfg : BSSConfig R M.numNodes} {out : Fin K → R}
    (h : M.step cfg = .inl out) : M.runFrom (n + 1) cfg = some out := by rw [runFrom_succ, h]

lemma runFrom_succ_of_step_inr {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) (n : ℕ) {cfg nextCfg : BSSConfig R M.numNodes}
    (h : M.step cfg = .inr nextCfg) : M.runFrom (n + 1) cfg = M.runFrom n nextCfg := by
  rw [runFrom_succ, h]

/-- Execute `M` for at most `n` steps starting from `M.initConfig x`. -/
@[expose] noncomputable def runSteps {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) (n : ℕ) (x : Fin N → R) : Option (Fin K → R) :=
  M.runFrom n (M.initConfig x)

/-- Definitional unfolding lemma for `BSSMachine.runSteps`. -/
lemma runSteps_def {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ} (M : BSSMachine R N K)
    (n : ℕ) (x : Fin N → R) : M.runSteps n x = M.runFrom n (M.initConfig x) := rfl

/-- Halting outputs of `runFrom` are preserved when increasing the step budget. -/
theorem runFrom_mono {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ} (M : BSSMachine R N K)
    {m n : ℕ} (hmn : m ≤ n) {cfg : BSSConfig R M.numNodes} {out : Fin K → R}
    (h : M.runFrom m cfg = some out) : M.runFrom n cfg = some out := by
  induction m generalizing n cfg with
  | zero => simp at h
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [runFrom_succ] at h ⊢
      cases hs : M.step cfg with
      | inl out' => rw [hs] at h; exact h
      | inr nextCfg => rw [hs] at h; exact ih (Nat.le_of_succ_le_succ hmn) h

/-- Halting outputs of `runSteps` are preserved when increasing the step budget. -/
theorem runSteps_mono {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ} (M : BSSMachine R N K)
    {m n : ℕ} (hmn : m ≤ n) {x : Fin N → R} {out : Fin K → R}
    (h : M.runSteps m x = some out) : M.runSteps n x = some out := M.runFrom_mono hmn h

/-- Any two halting runs of `M` from `cfg` produce the same output tuple. -/
theorem runFrom_unique {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ} (M : BSSMachine R N K)
    {m n : ℕ} {cfg : BSSConfig R M.numNodes} {out₁ out₂ : Fin K → R}
    (h₁ : M.runFrom m cfg = some out₁) (h₂ : M.runFrom n cfg = some out₂) : out₁ = out₂ := by
  rcases le_total m n with hmn | hnm
  · exact Option.some.inj ((M.runFrom_mono hmn h₁).symm.trans h₂)
  · exact Option.some.inj (h₁.symm.trans (M.runFrom_mono hnm h₂))

/-- Any two halting runs of `M` on input `x` produce the same output tuple. -/
theorem runSteps_unique {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ} (M : BSSMachine R N K)
    {m n : ℕ} {x : Fin N → R} {out₁ out₂ : Fin K → R}
    (h₁ : M.runSteps m x = some out₁) (h₂ : M.runSteps n x = some out₂) : out₁ = out₂ :=
  M.runFrom_unique h₁ h₂

/-- Partial-function evaluation of `M` starting from an arbitrary configuration `cfg`. -/
@[expose] noncomputable def evalFrom {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) (cfg : BSSConfig R M.numNodes) : Part (Fin K → R) :=
  PFun.fix (fun c ↦ Part.some (M.step c)) cfg

/-- Partial function `(Fin N → R) →. (Fin K → R)` computed by a Blum–Shub–Smale machine `M`. -/
@[expose] noncomputable def eval {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) (x : Fin N → R) : Part (Fin K → R) :=
  M.evalFrom (M.initConfig x)

/-- Definitional unfolding lemma for `BSSMachine.eval`. -/
lemma eval_def {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ} (M : BSSMachine R N K)
    (x : Fin N → R) : M.eval x = M.evalFrom (M.initConfig x) := rfl

/-- Characterization of membership in `M.evalFrom cfg` via finite-step execution `runFrom`. -/
theorem mem_evalFrom_iff {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ} (M : BSSMachine R N K)
    (cfg : BSSConfig R M.numNodes) (out : Fin K → R) :
    out ∈ M.evalFrom cfg ↔ ∃ n : ℕ, M.runFrom n cfg = some out := by
  constructor
  · intro h
    refine PFun.fixInduction' (f := fun c ↦ Part.some (M.step c)) h ?_ ?_
    · intro c hc; rw [Part.mem_some_iff] at hc
      exact ⟨1, M.runFrom_succ_of_step_inl 0 hc.symm⟩
    · intro c₀ c₁ _ hc₀ ⟨n, hn⟩
      rw [Part.mem_some_iff] at hc₀
      exact ⟨n + 1, by rw [M.runFrom_succ_of_step_inr n hc₀.symm, hn]⟩
  · rintro ⟨n, hn⟩
    induction n generalizing cfg with
    | zero => simp at hn
    | succ n ih =>
      rw [runFrom_succ] at hn
      cases hs : M.step cfg with
      | inl out' =>
        rw [hs] at hn; cases Option.some.inj hn
        exact PFun.fix_stop (Part.mem_some_iff.mpr hs.symm)
      | inr nextCfg =>
        rw [hs] at hn
        rw [evalFrom, PFun.fix_fwd_eq (f := fun c ↦ Part.some (M.step c))
          (Part.mem_some_iff.mpr hs.symm)]
        exact ih nextCfg hn

/-- Membership characterization for `M.eval x`: `out ∈ M.eval x` iff `M` halts on `x` with
output `out` in finitely many steps. -/
@[grind =] theorem mem_eval_iff {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) (x : Fin N → R) (out : Fin K → R) :
    out ∈ M.eval x ↔ ∃ n : ℕ, M.runSteps n x = some out :=
  M.mem_evalFrom_iff (M.initConfig x) out

/-- Domain characterization for `M.evalFrom cfg`. -/
theorem dom_evalFrom_iff {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ} (M : BSSMachine R N K)
    (cfg : BSSConfig R M.numNodes) :
    (M.evalFrom cfg).Dom ↔ ∃ n : ℕ, (M.runFrom n cfg).isSome := by
  rw [Part.dom_iff_mem]
  exact ⟨fun ⟨out, hout⟩ ↦
      let ⟨n, hn⟩ := (M.mem_evalFrom_iff cfg out).mp hout
      ⟨n, by simp [hn]⟩,
    fun ⟨n, hn⟩ ↦
      let ⟨out, hout⟩ := Option.isSome_iff_exists.mp hn
      ⟨out, (M.mem_evalFrom_iff cfg out).mpr ⟨n, hout⟩⟩⟩

/-- Domain characterization for `M.eval x`: `(M.eval x).Dom` iff `M` halts on `x` within
finitely many steps. -/
theorem dom_eval_iff {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ} (M : BSSMachine R N K)
    (x : Fin N → R) : (M.eval x).Dom ↔ ∃ n : ℕ, (M.runSteps n x).isSome :=
  M.dom_evalFrom_iff (M.initConfig x)

end BSSMachine

end Semantics

section ComputabilityPredicates

/-- A partial function `f : (Fin N → R) →. (Fin K → R)` is BSS-partial-computable if there is a
BSS machine `M : BSSMachine R N K` whose evaluation agrees with `f` pointwise. -/
@[expose] def IsBSSPartialComputable {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (f : (Fin N → R) →. (Fin K → R)) : Prop := ∃ M : BSSMachine R N K, ∀ x, M.eval x = f x

/-- Definitional unfolding lemma for `IsBSSPartialComputable`. -/
lemma isBSSPartialComputable_def {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (f : (Fin N → R) →. (Fin K → R)) :
    IsBSSPartialComputable f = ∃ M : BSSMachine R N K, ∀ x, M.eval x = f x := rfl

@[grind =] theorem isBSSPartialComputable_iff {R : Type*} [Ring R] [LinearOrder R]
    {N K : ℕ} {f : (Fin N → R) →. (Fin K → R)} :
    IsBSSPartialComputable f ↔ ∃ M : BSSMachine R N K, ∀ x, M.eval x = f x := Iff.rfl

/-- A total function `f : (Fin N → R) → (Fin K → R)` is BSS-computable if there is a BSS machine
`M : BSSMachine R N K` halting on every `x` with output `f x`. -/
@[expose] def IsBSSComputable {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (f : (Fin N → R) → (Fin K → R)) : Prop := ∃ M : BSSMachine R N K, ∀ x, f x ∈ M.eval x

/-- Definitional unfolding lemma for `IsBSSComputable`. -/
lemma isBSSComputable_def {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (f : (Fin N → R) → (Fin K → R)) :
    IsBSSComputable f = ∃ M : BSSMachine R N K, ∀ x, f x ∈ M.eval x := rfl

@[grind =] theorem isBSSComputable_iff {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    {f : (Fin N → R) → (Fin K → R)} :
    IsBSSComputable f ↔ ∃ M : BSSMachine R N K, ∀ x, f x ∈ M.eval x := Iff.rfl

/-- A total function is BSS-computable iff its coercion to a partial function is
BSS-partial-computable. -/
theorem isBSSComputable_iff_partial_coe {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (f : (Fin N → R) → (Fin K → R)) :
    IsBSSComputable f ↔ IsBSSPartialComputable (f : (Fin N → R) →. (Fin K → R)) := by
  simp only [isBSSComputable_iff, isBSSPartialComputable_iff, PFun.coe_val, Part.eq_some_iff]

/-- A subset `A : Set (Fin N → R)` is BSS-decidable if there is a BSS machine `M : BSSMachine R N 1`
outputting `1` on `A` and `0` on `Aᶜ`. -/
@[expose] def IsBSSDecidable {R : Type*} [Ring R] [LinearOrder R] {N : ℕ}
    (A : Set (Fin N → R)) : Prop :=
  ∃ M : BSSMachine R N 1,
    ∀ x, (fun _ : Fin 1 ↦ @ite R (x ∈ A) (Classical.propDecidable (x ∈ A)) 1 0) ∈ M.eval x

/-- Definitional unfolding lemma for `IsBSSDecidable`. -/
lemma isBSSDecidable_def {R : Type*} [Ring R] [LinearOrder R] {N : ℕ} (A : Set (Fin N → R)) :
    IsBSSDecidable A = ∃ M : BSSMachine R N 1,
      ∀ x, (fun _ : Fin 1 ↦ @ite R (x ∈ A) (Classical.propDecidable (x ∈ A)) 1 0) ∈ M.eval x :=
  rfl

@[grind =] theorem isBSSDecidable_iff {R : Type*} [Ring R] [LinearOrder R] {N : ℕ}
    {A : Set (Fin N → R)} :
    IsBSSDecidable A ↔ ∃ M : BSSMachine R N 1,
      ∀ x, (fun _ : Fin 1 ↦ @ite R (x ∈ A) (Classical.propDecidable (x ∈ A)) 1 0) ∈ M.eval x :=
  Iff.rfl

/-- Instance-independent characterization of `IsBSSDecidable` by separate membership and
non-membership output conditions. -/
theorem isBSSDecidable_iff_exists_eval {R : Type*} [Ring R] [LinearOrder R] {N : ℕ}
    (A : Set (Fin N → R)) :
    IsBSSDecidable A ↔
      ∃ M : BSSMachine R N 1,
        (∀ x ∈ A, (fun _ : Fin 1 ↦ (1 : R)) ∈ M.eval x) ∧
        (∀ x ∉ A, (fun _ : Fin 1 ↦ (0 : R)) ∈ M.eval x) := by
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun ⟨M, h1, h0⟩ ↦ ⟨M, fun x ↦ ?_⟩⟩
  · have h := hM x; simp only [ite_eq_left hx] at h; exact h
  · have h := hM x; simp only [ite_eq_right hx] at h; exact h
  · by_cases hx : x ∈ A
    · have h := h1 x hx; simpa only [ite_eq_left hx]
    · have h := h0 x hx; simpa only [ite_eq_right hx]

/-- A subset `A : Set (Fin N → R)` is BSS-semidecidable if it is the halting domain of some
BSS machine `M : BSSMachine R N 0`. -/
@[expose] def IsBSSSemidecidable {R : Type*} [Ring R] [LinearOrder R] {N : ℕ}
    (A : Set (Fin N → R)) : Prop := ∃ M : BSSMachine R N 0, ∀ x, (M.eval x).Dom ↔ x ∈ A

/-- Definitional unfolding lemma for `IsBSSSemidecidable`. -/
lemma isBSSSemidecidable_def {R : Type*} [Ring R] [LinearOrder R] {N : ℕ}
    (A : Set (Fin N → R)) :
    IsBSSSemidecidable A = ∃ M : BSSMachine R N 0, ∀ x, (M.eval x).Dom ↔ x ∈ A := rfl

@[grind =] theorem isBSSSemidecidable_iff {R : Type*} [Ring R] [LinearOrder R] {N : ℕ}
    {A : Set (Fin N → R)} :
    IsBSSSemidecidable A ↔ ∃ M : BSSMachine R N 0, ∀ x, (M.eval x).Dom ↔ x ∈ A := Iff.rfl

/-- A subset `A : Set (ι → R)` indexed by a finite type `ι` is BSS-decidable if its preimage
under coordinate reindexing along `Fintype.equivFin ι` is BSS-decidable. -/
@[expose] def IsBSSDecidableOn {R : Type*} [Ring R] [LinearOrder R] {ι : Type*} [Fintype ι]
    (A : Set (ι → R)) : Prop :=
  IsBSSDecidable ((fun y : Fin (Fintype.card ι) → R ↦ y ∘ Fintype.equivFin ι) ⁻¹' A)

/-- Definitional unfolding lemma for `IsBSSDecidableOn`. -/
lemma isBSSDecidableOn_def {R : Type*} [Ring R] [LinearOrder R] {ι : Type*} [Fintype ι]
    (A : Set (ι → R)) :
    IsBSSDecidableOn A =
      IsBSSDecidable ((fun y : Fin (Fintype.card ι) → R ↦ y ∘ Fintype.equivFin ι) ⁻¹' A) := rfl

@[grind =] theorem isBSSDecidableOn_iff {R : Type*} [Ring R] [LinearOrder R] {ι : Type*}
    [Fintype ι] {A : Set (ι → R)} :
    IsBSSDecidableOn A ↔
      IsBSSDecidable ((fun y : Fin (Fintype.card ι) → R ↦ y ∘ Fintype.equivFin ι) ⁻¹' A) := Iff.rfl

/-- A subset `A : Set (ι → R)` indexed by a finite type `ι` is BSS-semidecidable if its preimage
under coordinate reindexing along `Fintype.equivFin ι` is BSS-semidecidable. -/
@[expose] def IsBSSSemidecidableOn {R : Type*} [Ring R] [LinearOrder R] {ι : Type*} [Fintype ι]
    (A : Set (ι → R)) : Prop :=
  IsBSSSemidecidable ((fun y : Fin (Fintype.card ι) → R ↦ y ∘ Fintype.equivFin ι) ⁻¹' A)

/-- Definitional unfolding lemma for `IsBSSSemidecidableOn`. -/
lemma isBSSSemidecidableOn_def {R : Type*} [Ring R] [LinearOrder R] {ι : Type*} [Fintype ι]
    (A : Set (ι → R)) :
    IsBSSSemidecidableOn A =
      IsBSSSemidecidable ((fun y : Fin (Fintype.card ι) → R ↦ y ∘ Fintype.equivFin ι) ⁻¹' A) :=
  rfl

@[grind =] theorem isBSSSemidecidableOn_iff {R : Type*} [Ring R] [LinearOrder R]
    {ι : Type*} [Fintype ι] {A : Set (ι → R)} :
    IsBSSSemidecidableOn A ↔
      IsBSSSemidecidable ((fun y : Fin (Fintype.card ι) → R ↦ y ∘ Fintype.equivFin ι) ⁻¹' A) :=
  Iff.rfl

end ComputabilityPredicates

section BasicWitnesses

private def constDeciderMachine {R : Type*} (N : ℕ) (c : R) : BSSMachine R N 1 where
  numNodes := 2
  start := 0
  nodes | ⟨0, _⟩ => .compute (.const 0 c) 1 | ⟨1, _⟩ => .output

private lemma constDeciderMachine_eval {R : Type*} [Ring R] [LinearOrder R] {N : ℕ} (c : R)
    (x : Fin N → R) : (fun _ : Fin 1 ↦ c) ∈ (constDeciderMachine N c).eval x := by
  rw [BSSMachine.mem_eval_iff]; refine ⟨2, ?_⟩
  rw [BSSMachine.runSteps_def,
    (constDeciderMachine N c).runFrom_succ_of_step_inr 1 (BSSMachine.step_of_compute _ _ rfl),
    (constDeciderMachine N c).runFrom_succ_of_step_inl 0 (BSSMachine.step_of_output _ _ rfl)]
  congr 1; ext j; fin_cases j
  simpa [BSSMachine.initConfig_head, BSSMachine.initConfig_tape] using
    BSSOp.apply_zero_self (BSSOp.const 0 c) (initTape x)

/-- The empty subset `∅ : Set (Fin N → R)` is BSS-decidable. -/
theorem isBSSDecidable_empty {R : Type*} [Ring R] [LinearOrder R] {N : ℕ} :
    IsBSSDecidable (∅ : Set (Fin N → R)) :=
  (isBSSDecidable_iff_exists_eval ∅).mpr
    ⟨constDeciderMachine N 0, fun _ hx ↦ False.elim hx, fun x _ ↦ constDeciderMachine_eval 0 x⟩

/-- The full space `Set.univ : Set (Fin N → R)` is BSS-decidable. -/
theorem isBSSDecidable_univ {R : Type*} [Ring R] [LinearOrder R] {N : ℕ} :
    IsBSSDecidable (Set.univ : Set (Fin N → R)) :=
  (isBSSDecidable_iff_exists_eval Set.univ).mpr
    ⟨constDeciderMachine N 1, fun x _ ↦ constDeciderMachine_eval 1 x,
      fun x hx ↦ absurd (Set.mem_univ x) hx⟩

/-- Over a degenerate ordered ring with `0 = 1`, every subset `A : Set (Fin N → R)` is both
BSS-decidable and BSS-semidecidable. -/
theorem subsingleton_decidable_and_semidecidable {R : Type*} [Ring R] [LinearOrder R]
    {N : ℕ} (h01 : (0 : R) = 1) (A : Set (Fin N → R)) :
    IsBSSDecidable A ∧ IsBSSSemidecidable A := by
  have hsub : Subsingleton R :=
    ⟨fun a b ↦ by rw [← mul_one a, ← mul_one b, ← h01, mul_zero, mul_zero]⟩
  refine ⟨(isBSSDecidable_iff_exists_eval A).mpr
    ⟨constDeciderMachine N 0, fun x _ ↦ by convert constDeciderMachine_eval (0 : R) x,
      fun x _ ↦ constDeciderMachine_eval 0 x⟩, ?_⟩
  by_cases hA : A.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hA
    let M₁ : BSSMachine R N 0 := ⟨1, 0, fun _ ↦ .output⟩
    exact ⟨M₁, fun x ↦ ⟨fun _ ↦ Subsingleton.elim (α := Fin N → R) x₀ x ▸ hx₀,
      fun _ ↦ (M₁.dom_eval_iff x).mpr ⟨1, by
        rw [BSSMachine.runSteps_def, M₁.runFrom_succ_of_step_inl 0 (M₁.step_of_output _ rfl)]
        simp⟩⟩⟩
  · let M₀ : BSSMachine R N 0 := ⟨1, 0, fun _ ↦ .input 0⟩
    refine ⟨M₀, fun x ↦ ⟨fun hdom ↦ ?_, fun h ↦ absurd ⟨x, h⟩ hA⟩⟩
    obtain ⟨n, hn⟩ := (M₀.dom_eval_iff x).mp hdom
    have hnone : ∀ m, M₀.runFrom m (M₀.initConfig x) = none := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rwa [M₀.runFrom_succ_of_step_inr m (M₀.step_of_input _ rfl)]
    rw [BSSMachine.runSteps_def, hnone n] at hn; simp at hn

private abbrev posFinOneMachine : BSSMachine ℝ 1 1 where
  numNodes := 4
  start := 0
  nodes
    | ⟨0, _⟩ => .branch 0 2 2 1
    | ⟨1, _⟩ => .compute (.const 0 1) 3
    | ⟨2, _⟩ => .compute (.const 0 0) 3
    | ⟨3, _⟩ => .output

/-- The positive half-line `{x : Fin 1 → ℝ | 0 < x 0}` is BSS-decidable over `ℝ`. -/
theorem isBSSDecidable_pos_fin_one : IsBSSDecidable {x : Fin 1 → ℝ | 0 < x 0} := by
  rw [isBSSDecidable_iff_exists_eval]; refine ⟨posFinOneMachine, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [posFinOneMachine.mem_eval_iff]; refine ⟨3, ?_⟩
    have hx' : (0 : ℝ) < x 0 := hx
    have hgt : (0 : ℝ) < (posFinOneMachine.initConfig x).tape
        ((posFinOneMachine.initConfig x).head + 0) := by
      rw [BSSMachine.initConfig_head, BSSMachine.initConfig_tape, zero_add,
        ← show ((0 : Fin 1).1 : ℤ) = 0 from rfl, initTape_coe_fin]
      exact hx'
    rw [BSSMachine.runSteps_def,
      posFinOneMachine.runFrom_succ_of_step_inr 2 (posFinOneMachine.step_of_branch_gt _ rfl hgt),
      posFinOneMachine.runFrom_succ_of_step_inr 1 (posFinOneMachine.step_of_compute _ rfl),
      posFinOneMachine.runFrom_succ_of_step_inl 0 (posFinOneMachine.step_of_output _ rfl)]
    congr 1; ext j; fin_cases j
    simpa [BSSMachine.initConfig_head, BSSMachine.initConfig_tape] using
      BSSOp.apply_zero_self (BSSOp.const 0 (1 : ℝ)) (initTape x)
  · rw [posFinOneMachine.mem_eval_iff]; refine ⟨3, ?_⟩
    have hx' : ¬ (0 : ℝ) < x 0 := hx
    rcases lt_or_eq_of_le (not_lt.mp hx') with hlt | heq
    · have hlt' : (posFinOneMachine.initConfig x).tape
          ((posFinOneMachine.initConfig x).head + 0) < 0 := by
        rw [BSSMachine.initConfig_head, BSSMachine.initConfig_tape, zero_add,
          ← show ((0 : Fin 1).1 : ℤ) = 0 from rfl, initTape_coe_fin]
        exact hlt
      rw [BSSMachine.runSteps_def,
        posFinOneMachine.runFrom_succ_of_step_inr 2 (posFinOneMachine.step_of_branch_lt _ rfl hlt'),
        posFinOneMachine.runFrom_succ_of_step_inr 1 (posFinOneMachine.step_of_compute _ rfl),
        posFinOneMachine.runFrom_succ_of_step_inl 0 (posFinOneMachine.step_of_output _ rfl)]
      congr 1; ext j; fin_cases j
      simpa [BSSMachine.initConfig_head, BSSMachine.initConfig_tape] using
        BSSOp.apply_zero_self (BSSOp.const 0 (0 : ℝ)) (initTape x)
    · have heq' : (posFinOneMachine.initConfig x).tape
          ((posFinOneMachine.initConfig x).head + 0) = 0 := by
        rw [BSSMachine.initConfig_head, BSSMachine.initConfig_tape, zero_add,
          ← show ((0 : Fin 1).1 : ℤ) = 0 from rfl, initTape_coe_fin]
        exact heq
      rw [BSSMachine.runSteps_def,
        posFinOneMachine.runFrom_succ_of_step_inr 2 (posFinOneMachine.step_of_branch_eq _ rfl heq'),
        posFinOneMachine.runFrom_succ_of_step_inr 1 (posFinOneMachine.step_of_compute _ rfl),
        posFinOneMachine.runFrom_succ_of_step_inl 0 (posFinOneMachine.step_of_output _ rfl)]
      congr 1; ext j; fin_cases j
      simpa [BSSMachine.initConfig_head, BSSMachine.initConfig_tape] using
        BSSOp.apply_zero_self (BSSOp.const 0 (0 : ℝ)) (initTape x)

private abbrev natRangeFinOneMachine : BSSMachine ℝ 1 0 where
  numNodes := 5
  start := 0
  nodes
    | ⟨0, _⟩ => .compute (.const 1 1) 1 | ⟨1, _⟩ => .branch 0 4 3 2
    | ⟨2, _⟩ => .compute (.sub 0 0 1) 1 | ⟨3, _⟩ => .output | ⟨4, _⟩ => .input 4

/-- The natural-number range `{x : Fin 1 → ℝ | ∃ n : ℕ, x 0 = (n : ℝ)}` is BSS-semidecidable
over `ℝ`. -/
theorem isBSSSemidecidable_nat_range_fin_one :
    IsBSSSemidecidable {x : Fin 1 → ℝ | ∃ n : ℕ, x 0 = (n : ℝ)} := by
  refine ⟨natRangeFinOneMachine, fun x ↦ ?_⟩; rw [natRangeFinOneMachine.dom_eval_iff]
  have hloop : ∀ k t, natRangeFinOneMachine.runFrom k ⟨4, 0, t⟩ = none := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro t
      rw [natRangeFinOneMachine.runFrom_succ_of_step_inr k
        (natRangeFinOneMachine.step_of_input _ rfl)]
      exact ih t
  let t₀ := (BSSOp.const 1 (1 : ℝ)).apply 0 (initTape x)
  have ht₀1 : t₀ 1 = 1 := by
    simpa [t₀] using BSSOp.apply_zero_self (BSSOp.const 1 (1 : ℝ)) (initTape x)
  have ht₀0 : t₀ 0 = x 0 := by
    dsimp only [t₀]
    rw [BSSOp.apply_of_ne 0 (BSSOp.const 1 (1 : ℝ)) (initTape x) (i := 0) (by decide)]
    exact initTape_coe_fin x 0
  constructor
  · rintro ⟨m, hm⟩; obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp hm
    cases m with
    | zero => simp [BSSMachine.runSteps_def] at hout
    | succ m =>
      rw [BSSMachine.runSteps_def, natRangeFinOneMachine.runFrom_succ_of_step_inr m
        (natRangeFinOneMachine.step_of_compute _ rfl)] at hout
      suffices ∀ k (t : ℤ → ℝ), t 1 = 1 → natRangeFinOneMachine.runFrom k ⟨1, 0, t⟩ = some out →
          ∃ n : ℕ, t 0 = (n : ℝ) by
        obtain ⟨n, hn⟩ := this m t₀ ht₀1 hout; exact ⟨n, ht₀0 ▸ hn⟩
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro t ht1 hk
        cases k with
        | zero => simp at hk
        | succ k =>
          rcases lt_trichotomy (t 0) 0 with hlt | heq | hgt
          · rw [natRangeFinOneMachine.runFrom_succ_of_step_inr k
              (natRangeFinOneMachine.step_of_branch_lt _ rfl (by simpa using hlt)), hloop] at hk
            simp at hk
          · exact ⟨0, by simpa using heq⟩
          · rw [natRangeFinOneMachine.runFrom_succ_of_step_inr k
              (natRangeFinOneMachine.step_of_branch_gt _ rfl (by simpa using hgt))] at hk
            cases k with
            | zero => simp at hk
            | succ k =>
              rw [natRangeFinOneMachine.runFrom_succ_of_step_inr k
                (natRangeFinOneMachine.step_of_compute _ rfl)] at hk
              let t' := (BSSOp.sub 0 0 1 : BSSOp ℝ).apply 0 t
              have ht'1 : t' 1 = 1 := by
                dsimp only [t']
                rw [BSSOp.apply_of_ne 0 (BSSOp.sub 0 0 1) t (i := 1) (by decide), ht1]
              obtain ⟨n, hn⟩ := ih k (by omega) t' ht'1 hk
              exact ⟨n + 1, by
                have h0 := BSSOp.apply_zero_self (BSSOp.sub 0 0 1 : BSSOp ℝ) t
                simp only [BSSOp.dst_sub, BSSOp.value_sub, zero_add, ht1] at h0
                change t' 0 = (n : ℝ) at hn
                push_cast; linarith⟩
  · rintro ⟨n, hn⟩
    suffices ∀ m : ℕ, ∀ (t : ℤ → ℝ), t 1 = 1 → t 0 = (m : ℝ) →
        ∃ k, (natRangeFinOneMachine.runFrom k ⟨1, 0, t⟩).isSome by
      obtain ⟨k, hk⟩ := this n t₀ ht₀1 (ht₀0.trans hn)
      exact ⟨k + 1, by
        rw [BSSMachine.runSteps_def, natRangeFinOneMachine.runFrom_succ_of_step_inr k
          (natRangeFinOneMachine.step_of_compute _ rfl)]
        exact hk⟩
    intro m; induction m with
    | zero =>
      intro t _ ht0; refine ⟨2, ?_⟩
      rw [natRangeFinOneMachine.runFrom_succ_of_step_inr 1
          (natRangeFinOneMachine.step_of_branch_eq _ rfl (by simpa using ht0)),
        natRangeFinOneMachine.runFrom_succ_of_step_inl 0
          (natRangeFinOneMachine.step_of_output _ rfl)]
      simp
    | succ m ih =>
      intro t ht1 ht0; have hpos : (0 : ℝ) < t 0 := by rw [ht0]; positivity
      let t' := (BSSOp.sub 0 0 1 : BSSOp ℝ).apply 0 t
      have ht'0 : t' 0 = (m : ℝ) := by
        have h0 := BSSOp.apply_zero_self (BSSOp.sub 0 0 1 : BSSOp ℝ) t
        simp only [BSSOp.dst_sub, BSSOp.value_sub, zero_add, ht1, ht0] at h0
        dsimp only [t']
        rw [h0]
        push_cast; ring
      have ht'1 : t' 1 = 1 := by
        dsimp only [t']
        rw [BSSOp.apply_of_ne 0 (BSSOp.sub 0 0 1) t (i := 1) (by decide), ht1]
      obtain ⟨k, hk⟩ := ih t' ht'1 ht'0
      exact ⟨k + 2, by
        rw [natRangeFinOneMachine.runFrom_succ_of_step_inr (k + 1)
            (natRangeFinOneMachine.step_of_branch_gt _ rfl (by simpa using hpos)),
          natRangeFinOneMachine.runFrom_succ_of_step_inr k
            (natRangeFinOneMachine.step_of_compute _ rfl)]
        exact hk⟩

end BasicWitnesses

end PaperLib.Computability
