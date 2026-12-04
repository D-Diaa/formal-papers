module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.MiddleStep
public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import Mathlib.Data.Nat.Log
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases

/-!
# Space-Bounded Multi-Stack Machines, Logspace Transducers, and Space Hierarchy Classes

Develops read-only-input multi-stack space Turing machines (`FinSpaceTM`), configuration bounds,
Savitch reachability (`BoundedCfg`, `SavitchReachCfg`), work-space complexity classes
(`InStackDSPACE`, `InStackNSPACE`, `InLOGSPACE` through `InNTwoEXPSPACE`), deterministic logspace
transducers, polynomial output-length bounds, and logspace/polytime hardness (`FinSpaceTransducer`,
`ComputableInLogSpace`, `LogSpaceManyOneReducible`, `IsNLHard`, `IsExpSpaceHard`).

## Main declarations

- `Computability.FinSpaceTM`, `Computability.FinSpaceTM.StepWithin`,
  `Computability.FinSpaceTM.ReachesInSpace`, `Computability.FinSpaceTM.AcceptsInSpace`,
  `Computability.FinSpaceTM.DecidesInSpace`: multi-stack space Turing machines and semantics.
- `Computability.FinSpaceTM.BoundedCfg`, `Computability.FinSpaceTM.card_boundedCfg_le`,
  `Computability.FinSpaceTM.savitchDepth_le`, `Computability.FinSpaceTM.SavitchReachCfg`,
  `Computability.FinSpaceTM.savitchDecCfg`: configuration bounds and Savitch reachability.
- `Computability.InStackDSPACE`, `Computability.InStackNSPACE`, `Computability.InLOGSPACE`,
  `Computability.InNL`, `Computability.InWorkPSPACE`, `Computability.InWorkNPSPACE`,
  `Computability.InWorkEXPSPACE`, `Computability.InNEXPSPACE`, `Computability.InTwoEXPSPACE`,
  `Computability.InNTwoEXPSPACE`: work-space complexity classes and tower inclusions.
- `Computability.FinSpaceTransducer`, `Computability.ComputableInLogSpace`,
  `Computability.ComputableInLogSpace.exists_poly_output_length`,
  `Computability.LogSpaceManyOneReducible`, `Computability.IsNLHard`,
  `Computability.IsExpSpaceHard`: logspace transducers, polynomial output bounds, and hardness.
-/

public section
namespace Computability
universe u v w z

/-! ### 1. Multi-Stack Read-Only-Input Space Turing Machines (`FinSpaceTM`) -/

/-- Read-only input tape head movement direction for a `FinSpaceTM` or `FinSpaceTransducer`. -/
inductive SpaceDir : Type
  /-- Move left (clamped at `0`). -/ | left
  /-- Stay at the current cell. -/ | stay
  /-- Move right (clamped at input length). -/ | right
  deriving DecidableEq, Repr
/-- Finite enumeration of `SpaceDir` (`Fintype.card SpaceDir = 3`). -/
instance instFintypeSpaceDir : Fintype SpaceDir :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun | 0 => .left | 1 => .stay | 2 => .right
      invFun := fun | .left => 0 | .stay => 1 | .right => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun d ↦ by cases d <;> rfl }

/-- Work-stack operation on a Boolean stack of a `FinSpaceTM` or `FinSpaceTransducer`. -/
inductive SpaceStackOp : Type
  /-- Leave the work stack unchanged. -/ | noop
  /-- Push a Boolean symbol onto the top of the work stack. -/ | push (b : Bool)
  /-- Pop the top symbol from the work stack (`[]` stays `[]`). -/ | pop
  deriving DecidableEq, Repr
/-- Finite enumeration of `SpaceStackOp` (`Fintype.card SpaceStackOp = 4`). -/
instance instFintypeSpaceStackOp : Fintype SpaceStackOp :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun | 0 => .noop | 1 => .push false | 2 => .push true | 3 => .pop
      invFun := fun | .noop => 0 | .push false => 1 | .push true => 2 | .pop => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun op ↦ by rcases op with _ | (_ | _) | _ <;> rfl }

/-- Finite-state multi-stack space-bounded Turing machine with a read-only input tape over `αΓ`
and `numStacks` Boolean work stacks. -/
structure FinSpaceTM (αΓ : Type u) : Type u where
  /-- Number of finite control states. -/ numStates : ℕ
  /-- Number of Boolean work stacks. -/ numStacks : ℕ
  /-- Initial control state. -/ start : Fin numStates
  /-- Acceptance indicator on control states. -/ accept : Fin numStates → Bool
  /-- Transition relation on `(state, inputSymbol?, stackHeads?)`. -/
  step : Fin numStates → Option αΓ → (Fin numStacks → Option Bool) →
    Finset (Fin numStates × SpaceDir × (Fin numStacks → SpaceStackOp))

namespace FinSpaceTM
section MachineOps
variable {αΓ : Type u}

/-- Every `FinSpaceTM` has strictly positive state count (`M.start : Fin M.numStates`). -/
theorem stateCount_pos (M : FinSpaceTM αΓ) : 0 < M.numStates := M.start.pos

/-- Configuration of a read-only-input multi-stack space machine `M`. -/
@[ext] structure Cfg (M : FinSpaceTM αΓ) : Type where
  /-- Current control state. -/ state : Fin M.numStates
  /-- Current read-only input head position (`0`-based; `xs.length` is right endmarker). -/
  inPos : ℕ
  /-- Contents of the `M.numStacks` Boolean work stacks (top symbol at list head). -/
  stks : Fin M.numStacks → List Bool
/-- Decidable equality on machine configurations `M.Cfg`. -/
instance instDecidableEqCfg (M : FinSpaceTM αΓ) : DecidableEq M.Cfg := fun c₁ c₂ ↦
  let _ : DecidableEq (Fin M.numStacks → List Bool) := Fintype.decidablePiFintype
  decidable_of_iff (c₁.state = c₂.state ∧ c₁.inPos = c₂.inPos ∧ c₁.stks = c₂.stks)
    ⟨fun ⟨h₁, h₂, h₃⟩ ↦ Cfg.ext h₁ h₂ h₃, fun h ↦ by cases h; exact ⟨rfl, rfl, rfl⟩⟩

/-- Initial configuration of `M`: start state, input head at `0`, and empty work stacks. -/
def initCfg (M : FinSpaceTM αΓ) : M.Cfg := ⟨M.start, 0, fun _ ↦ []⟩
lemma initCfg_def (M : FinSpaceTM αΓ) : M.initCfg = ⟨M.start, 0, fun _ ↦ []⟩ := by rfl
@[simp, grind =] lemma initCfg_state (M : FinSpaceTM αΓ) : M.initCfg.state = M.start := by rfl
@[simp, grind =] lemma initCfg_inPos (M : FinSpaceTM αΓ) : M.initCfg.inPos = 0 := by rfl
@[simp, grind =] lemma initCfg_stks (M : FinSpaceTM αΓ) (i : Fin M.numStacks) :
    M.initCfg.stks i = [] := by rfl

/-- Total work space (sum of Boolean stack lengths) used by configuration `c`. -/
def Cfg.workSpace {M : FinSpaceTM αΓ} (c : M.Cfg) : ℕ := ∑ i : Fin M.numStacks, (c.stks i).length
lemma Cfg.workSpace_def {M : FinSpaceTM αΓ} (c : M.Cfg) :
    c.workSpace = ∑ i : Fin M.numStacks, (c.stks i).length := by rfl
@[simp, grind =] lemma Cfg.workSpace_initCfg (M : FinSpaceTM αΓ) : M.initCfg.workSpace = 0 := by
  simp [Cfg.workSpace_def]

/-- Update input head position `pos` on an input of length `n` according to `d`, clamped to
`[0, n]`. -/
def movePos (n pos : ℕ) : SpaceDir → ℕ
  | .left => pos - 1 | .stay => pos | .right => min (pos + 1) n
lemma movePos_def (n pos : ℕ) (d : SpaceDir) : movePos n pos d =
    match d with | .left => pos - 1 | .stay => pos | .right => min (pos + 1) n := by
  cases d <;> rfl
@[simp, grind =] lemma movePos_left (n pos : ℕ) : movePos n pos .left = pos - 1 := by rfl
@[simp, grind =] lemma movePos_stay (n pos : ℕ) : movePos n pos .stay = pos := by rfl
@[simp, grind =] lemma movePos_right (n pos : ℕ) : movePos n pos .right = min (pos + 1) n := by rfl
/-- `movePos` preserves the invariant `pos ≤ n`. -/
theorem movePos_le {n pos : ℕ} (h : pos ≤ n) (d : SpaceDir) : movePos n pos d ≤ n := by
  cases d <;> simp <;> omega

/-- Apply a single work-stack operation `op` to a Boolean stack `s`. -/
def applyStackOp (s : List Bool) : SpaceStackOp → List Bool
  | .noop => s | .push b => b :: s | .pop => s.tail
lemma applyStackOp_def (s : List Bool) (op : SpaceStackOp) : applyStackOp s op =
    match op with | .noop => s | .push b => b :: s | .pop => s.tail := by cases op <;> rfl
@[simp, grind =] lemma applyStackOp_noop (s : List Bool) : applyStackOp s .noop = s := by rfl
@[simp, grind =] lemma applyStackOp_push (s : List Bool) (b : Bool) :
    applyStackOp s (.push b) = b :: s := by rfl
@[simp, grind =] lemma applyStackOp_pop (s : List Bool) : applyStackOp s .pop = s.tail := by rfl
/-- A single stack operation increases stack length by at most `1`. -/
theorem length_applyStackOp_le (s : List Bool) (op : SpaceStackOp) :
    (applyStackOp s op).length ≤ s.length + 1 := by cases op <;> simp [Nat.le_succ_of_le]

/-- Single-step configuration transition relation of `M` on read-only input `xs`. -/
def StepRel (M : FinSpaceTM αΓ) (xs : List αΓ) (c₁ c₂ : M.Cfg) : Prop :=
  ∃ q' d ops, (q', d, ops) ∈ M.step c₁.state xs[c₁.inPos]? (fun i ↦ (c₁.stks i).head?) ∧
    c₂ = ⟨q', movePos xs.length c₁.inPos d, fun i ↦ applyStackOp (c₁.stks i) (ops i)⟩
lemma stepRel_def (M : FinSpaceTM αΓ) (xs : List αΓ) (c₁ c₂ : M.Cfg) : M.StepRel xs c₁ c₂ =
    (∃ q' d ops, (q', d, ops) ∈ M.step c₁.state xs[c₁.inPos]? (fun i ↦ (c₁.stks i).head?) ∧
      c₂ = ⟨q', movePos xs.length c₁.inPos d, fun i ↦ applyStackOp (c₁.stks i) (ops i)⟩) := by rfl
@[simp, grind =] lemma stepRel_iff {M : FinSpaceTM αΓ} {xs : List αΓ} {c₁ c₂ : M.Cfg} :
    M.StepRel xs c₁ c₂ ↔ ∃ q' d ops,
      (q', d, ops) ∈ M.step c₁.state xs[c₁.inPos]? (fun i ↦ (c₁.stks i).head?) ∧
      c₂ = ⟨q', movePos xs.length c₁.inPos d, fun i ↦ applyStackOp (c₁.stks i) (ops i)⟩ := Iff.rfl
/-- `StepRel` preserves the input-head bound `inPos ≤ xs.length`. -/
theorem StepRel.inPos_le {M : FinSpaceTM αΓ} {xs : List αΓ} {c₁ c₂ : M.Cfg}
    (hstep : M.StepRel xs c₁ c₂) (hin : c₁.inPos ≤ xs.length) : c₂.inPos ≤ xs.length := by
  rcases hstep with ⟨_, d, _, _, rfl⟩; exact movePos_le hin d

/-- Single transition of `M` on `xs` staying within work-space budget `s` (`inPos ≤ xs.length`). -/
def StepWithin (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ) (c₁ c₂ : M.Cfg) : Prop :=
  c₁.inPos ≤ xs.length ∧ c₁.workSpace ≤ s ∧ c₂.workSpace ≤ s ∧ M.StepRel xs c₁ c₂
lemma stepWithin_def (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ) (c₁ c₂ : M.Cfg) :
    M.StepWithin xs s c₁ c₂ =
      (c₁.inPos ≤ xs.length ∧ c₁.workSpace ≤ s ∧ c₂.workSpace ≤ s ∧ M.StepRel xs c₁ c₂) := by rfl
@[simp, grind =] lemma stepWithin_iff {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ} {c₁ c₂ : M.Cfg} :
    M.StepWithin xs s c₁ c₂ ↔
      c₁.inPos ≤ xs.length ∧ c₁.workSpace ≤ s ∧ c₂.workSpace ≤ s ∧ M.StepRel xs c₁ c₂ := Iff.rfl
/-- Monotone weakening of space bounds for `StepWithin`. -/
theorem StepWithin.mono {M : FinSpaceTM αΓ} {xs : List αΓ} {s₁ s₂ : ℕ} {c₁ c₂ : M.Cfg}
    (h : M.StepWithin xs s₁ c₁ c₂) (hs : s₁ ≤ s₂) : M.StepWithin xs s₂ c₁ c₂ :=
  ⟨h.1, h.2.1.trans hs, h.2.2.1.trans hs, h.2.2.2⟩
/-- Right configuration of a `StepWithin` transition satisfies `inPos ≤ xs.length`. -/
theorem StepWithin.inPos_le_right {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ} {c₁ c₂ : M.Cfg}
    (h : M.StepWithin xs s c₁ c₂) : c₂.inPos ≤ xs.length := h.2.2.2.inPos_le h.1

/-- Multi-step space-`s`-bounded reachability of `M` on input `xs`. -/
def ReachesInSpace (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ) (c₁ c₂ : M.Cfg) : Prop :=
  Relation.ReflTransGen (M.StepWithin xs s) c₁ c₂
lemma reachesInSpace_def (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ) (c₁ c₂ : M.Cfg) :
    M.ReachesInSpace xs s c₁ c₂ = Relation.ReflTransGen (M.StepWithin xs s) c₁ c₂ := by rfl
@[simp, grind =] lemma reachesInSpace_iff {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ}
    {c₁ c₂ : M.Cfg} :
    M.ReachesInSpace xs s c₁ c₂ ↔ Relation.ReflTransGen (M.StepWithin xs s) c₁ c₂ := Iff.rfl
/-- Reflexivity of `ReachesInSpace`. -/
theorem ReachesInSpace.refl (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ) (c : M.Cfg) :
    M.ReachesInSpace xs s c c := Relation.ReflTransGen.refl
/-- Transitivity of `ReachesInSpace`. -/
theorem ReachesInSpace.trans {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ} {c₁ c₂ c₃ : M.Cfg}
    (h₁ : M.ReachesInSpace xs s c₁ c₂) (h₂ : M.ReachesInSpace xs s c₂ c₃) :
    M.ReachesInSpace xs s c₁ c₃ := Relation.ReflTransGen.trans h₁ h₂
/-- Monotone weakening of space bounds for `ReachesInSpace`. -/
theorem ReachesInSpace.mono {M : FinSpaceTM αΓ} {xs : List αΓ} {s₁ s₂ : ℕ} {c₁ c₂ : M.Cfg}
    (h : M.ReachesInSpace xs s₁ c₁ c₂) (hs : s₁ ≤ s₂) : M.ReachesInSpace xs s₂ c₁ c₂ :=
  Relation.ReflTransGen.mono (fun _ _ hst ↦ StepWithin.mono hst hs) _ _ h
/-- `ReachesInSpace` preserves the input-head bound `inPos ≤ xs.length`. -/
theorem ReachesInSpace.inPos_le {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ} {c₁ c₂ : M.Cfg}
    (h : M.ReachesInSpace xs s c₁ c₂) (hc₁ : c₁.inPos ≤ xs.length) : c₂.inPos ≤ xs.length := by
  induction h with | refl => exact hc₁ | tail _ hstep _ => exact hstep.inPos_le_right
/-- `ReachesInSpace` preserves the work-space bound `workSpace ≤ s`. -/
theorem ReachesInSpace.workSpace_le {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ} {c₁ c₂ : M.Cfg}
    (h : M.ReachesInSpace xs s c₁ c₂) (hc₁ : c₁.workSpace ≤ s) : c₂.workSpace ≤ s := by
  induction h with | refl => exact hc₁ | tail _ hstep _ => exact hstep.2.2.1

/-- Nondeterministic space-`s` acceptance: `M` reaches an accepting configuration within space `s`.
-/
def AcceptsInSpace (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ) : Prop :=
  ∃ c : M.Cfg, M.ReachesInSpace xs s M.initCfg c ∧ M.accept c.state = true
lemma acceptsInSpace_def (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ) : M.AcceptsInSpace xs s =
    (∃ c : M.Cfg, M.ReachesInSpace xs s M.initCfg c ∧ M.accept c.state = true) := by rfl
@[simp, grind =] lemma acceptsInSpace_iff {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ} :
    M.AcceptsInSpace xs s ↔
      ∃ c : M.Cfg, M.ReachesInSpace xs s M.initCfg c ∧ M.accept c.state = true := Iff.rfl
/-- Monotone weakening of space bounds for `AcceptsInSpace`. -/
theorem AcceptsInSpace.mono {M : FinSpaceTM αΓ} {xs : List αΓ} {s₁ s₂ : ℕ}
    (h : M.AcceptsInSpace xs s₁) (hs : s₁ ≤ s₂) : M.AcceptsInSpace xs s₂ :=
  let ⟨c, hreach, hacc⟩ := h; ⟨c, hreach.mono hs, hacc⟩

/-- Terminal (halting) configuration predicate: no transitions are enabled from `c` on `xs`. -/
def IsTerminal (M : FinSpaceTM αΓ) (xs : List αΓ) (c : M.Cfg) : Prop :=
  M.step c.state xs[c.inPos]? (fun i ↦ (c.stks i).head?) = ∅
lemma isTerminal_def (M : FinSpaceTM αΓ) (xs : List αΓ) (c : M.Cfg) :
    M.IsTerminal xs c = (M.step c.state xs[c.inPos]? (fun i ↦ (c.stks i).head?) = ∅) := by rfl
@[simp, grind =] lemma isTerminal_iff {M : FinSpaceTM αΓ} {xs : List αΓ} {c : M.Cfg} :
    M.IsTerminal xs c ↔ M.step c.state xs[c.inPos]? (fun i ↦ (c.stks i).head?) = ∅ := Iff.rfl
/-- A terminal configuration has no outgoing `StepRel` transitions. -/
theorem IsTerminal.not_stepRel {M : FinSpaceTM αΓ} {xs : List αΓ} {c₁ c₂ : M.Cfg}
    (ht : M.IsTerminal xs c₁) (hstep : M.StepRel xs c₁ c₂) : False := by
  rcases hstep with ⟨q', d, ops, hmem, _⟩
  rw [isTerminal_iff.mp ht] at hmem; exact Finset.notMem_empty _ hmem

/-- `M` halts within work space `s` on `xs` if a terminal configuration is reachable in space `s`.
-/
def HaltsInSpace (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ) : Prop :=
  ∃ c : M.Cfg, M.ReachesInSpace xs s M.initCfg c ∧ M.IsTerminal xs c
lemma haltsInSpace_def (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ) : M.HaltsInSpace xs s =
    (∃ c : M.Cfg, M.ReachesInSpace xs s M.initCfg c ∧ M.IsTerminal xs c) := by rfl
@[simp, grind =] lemma haltsInSpace_iff {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ} :
    M.HaltsInSpace xs s ↔
      ∃ c : M.Cfg, M.ReachesInSpace xs s M.initCfg c ∧ M.IsTerminal xs c := Iff.rfl
/-- Monotone weakening of space bounds for `HaltsInSpace`. -/
theorem HaltsInSpace.mono {M : FinSpaceTM αΓ} {xs : List αΓ} {s₁ s₂ : ℕ}
    (h : M.HaltsInSpace xs s₁) (hs : s₁ ≤ s₂) : M.HaltsInSpace xs s₂ :=
  let ⟨c, hreach, ht⟩ := h; ⟨c, hreach.mono hs, ht⟩

/-- Decider space-`s` outcome: `M` reaches a terminal configuration `c` within space `s` with
acceptance bit `M.accept c.state = b`. -/
def DecidesInSpace (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ) (b : Bool) : Prop :=
  ∃ c : M.Cfg, M.ReachesInSpace xs s M.initCfg c ∧ M.IsTerminal xs c ∧ M.accept c.state = b
lemma decidesInSpace_def (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ) (b : Bool) :
    M.DecidesInSpace xs s b = (∃ c : M.Cfg, M.ReachesInSpace xs s M.initCfg c ∧
      M.IsTerminal xs c ∧ M.accept c.state = b) := by rfl
@[simp, grind =] lemma decidesInSpace_iff {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ} {b : Bool} :
    M.DecidesInSpace xs s b ↔ ∃ c : M.Cfg, M.ReachesInSpace xs s M.initCfg c ∧
      M.IsTerminal xs c ∧ M.accept c.state = b := Iff.rfl
/-- Monotone weakening of space bounds for `DecidesInSpace`. -/
theorem DecidesInSpace.mono {M : FinSpaceTM αΓ} {xs : List αΓ} {s₁ s₂ : ℕ} {b : Bool}
    (h : M.DecidesInSpace xs s₁ b) (hs : s₁ ≤ s₂) : M.DecidesInSpace xs s₂ b :=
  let ⟨c, hreach, ht, hacc⟩ := h; ⟨c, hreach.mono hs, ht, hacc⟩
/-- Any deciding computation halts within the same space bound. -/
theorem DecidesInSpace.haltsInSpace {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ} {b : Bool}
    (h : M.DecidesInSpace xs s b) : M.HaltsInSpace xs s :=
  let ⟨c, hreach, ht, _⟩ := h; ⟨c, hreach, ht⟩
/-- Any computation deciding `true` accepts within the same space bound. -/
theorem DecidesInSpace.acceptsInSpace {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ}
    (h : M.DecidesInSpace xs s true) : M.AcceptsInSpace xs s :=
  let ⟨c, hreach, _, hacc⟩ := h; ⟨c, hreach, hacc⟩

/-- Determinism predicate for `FinSpaceTM`: at most one transition is enabled at each snapshot. -/
def IsDeterministic (M : FinSpaceTM αΓ) : Prop := ∀ q a h, (M.step q a h).card ≤ 1
lemma isDeterministic_def (M : FinSpaceTM αΓ) :
    M.IsDeterministic = (∀ q a h, (M.step q a h).card ≤ 1) := by rfl
@[simp, grind =] lemma isDeterministic_iff {M : FinSpaceTM αΓ} :
    M.IsDeterministic ↔ ∀ q a h, (M.step q a h).card ≤ 1 := Iff.rfl
/-- In a deterministic `FinSpaceTM`, `StepRel` is single-valued. -/
theorem IsDeterministic.stepRel_unique {M : FinSpaceTM αΓ} (hdet : M.IsDeterministic)
    {xs : List αΓ} {c c₁ c₂ : M.Cfg}
    (h₁ : M.StepRel xs c c₁) (h₂ : M.StepRel xs c c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨q₁, d₁, ops₁, hm₁, rfl⟩; rcases h₂ with ⟨q₂, d₂, ops₂, hm₂, rfl⟩
  cases Finset.card_le_one.mp (hdet c.state xs[c.inPos]? (fun i ↦ (c.stks i).head?))
    (q₁, d₁, ops₁) hm₁ (q₂, d₂, ops₂) hm₂; rfl
/-- In a deterministic `FinSpaceTM`, `StepWithin` is single-valued. -/
theorem IsDeterministic.stepWithin_unique {M : FinSpaceTM αΓ} (hdet : M.IsDeterministic)
    {xs : List αΓ} {s : ℕ} {c c₁ c₂ : M.Cfg}
    (h₁ : M.StepWithin xs s c c₁) (h₂ : M.StepWithin xs s c c₂) : c₁ = c₂ :=
  hdet.stepRel_unique h₁.2.2.2 h₂.2.2.2

private lemma reflTransGen_terminal_unique {V : Type*} {R : V → V → Prop}
    (hfun : ∀ x y z, R x y → R x z → y = z) {x y₁ y₂ : V}
    (h₁ : Relation.ReflTransGen R x y₁) (ht₁ : ∀ z, ¬ R y₁ z)
    (h₂ : Relation.ReflTransGen R x y₂) (ht₂ : ∀ z, ¬ R y₂ z) : y₁ = y₂ := by
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl => rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨z, hxz, _⟩
            · rfl
            · exact (ht₁ z hxz).elim
  | @head a b hab _ ih =>
    rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨z, haz, hzy₂⟩
    · exact (ht₂ b hab).elim
    · obtain rfl := hfun a b z hab haz; exact ih hzy₂

/-- In a deterministic `FinSpaceTM`, any two terminal configurations reachable from `initCfg`
coincide. -/
theorem IsDeterministic.terminal_unique {M : FinSpaceTM αΓ} (hdet : M.IsDeterministic)
    {xs : List αΓ} {s₁ s₂ : ℕ} {c₁ c₂ : M.Cfg}
    (h₁ : M.ReachesInSpace xs s₁ M.initCfg c₁) (ht₁ : M.IsTerminal xs c₁)
    (h₂ : M.ReachesInSpace xs s₂ M.initCfg c₂) (ht₂ : M.IsTerminal xs c₂) : c₁ = c₂ :=
  reflTransGen_terminal_unique (R := M.StepWithin xs (max s₁ s₂))
    (fun _ _ _ hA hB ↦ hdet.stepWithin_unique hA hB)
    (reachesInSpace_iff.mp (h₁.mono (le_max_left s₁ s₂))) (fun _ hst ↦ ht₁.not_stepRel hst.2.2.2)
    (reachesInSpace_iff.mp (h₂.mono (le_max_right s₁ s₂))) (fun _ hst ↦ ht₂.not_stepRel hst.2.2.2)
/-- In a deterministic `FinSpaceTM`, the decision outcome `DecidesInSpace xs s b` is unique. -/
theorem IsDeterministic.decidesInSpace_unique {M : FinSpaceTM αΓ} (hdet : M.IsDeterministic)
    {xs : List αΓ} {s₁ s₂ : ℕ} {b₁ b₂ : Bool}
    (h₁ : M.DecidesInSpace xs s₁ b₁) (h₂ : M.DecidesInSpace xs s₂ b₂) : b₁ = b₂ := by
  rcases h₁ with ⟨c₁, hr₁, ht₁, ha₁⟩; rcases h₂ with ⟨c₂, hr₂, ht₂, ha₂⟩
  obtain rfl := hdet.terminal_unique hr₁ ht₁ hr₂ ht₂; exact ha₁.symm.trans ha₂

private lemma mapCfg_reaches {M₁ M₂ : FinSpaceTM αΓ} (f : M₁.Cfg → M₂.Cfg)
    (hf : ∀ {xs s c₁ c₂}, M₁.StepWithin xs s c₁ c₂ → M₂.StepWithin xs s (f c₁) (f c₂))
    {xs : List αΓ} {s : ℕ} {c₁ c₂ : M₁.Cfg} (h : M₁.ReachesInSpace xs s c₁ c₂) :
    M₂.ReachesInSpace xs s (f c₁) (f c₂) := by
  induction h with | refl => exact ReachesInSpace.refl _ _ _ _ | tail _ hstep ih =>
    exact ih.trans (Relation.ReflTransGen.single (hf hstep))

/-- Flip the acceptance predicate of `M` while keeping states, stacks, and transitions identical. -/
def flipAccept (M : FinSpaceTM αΓ) : FinSpaceTM αΓ where
  numStates := M.numStates; numStacks := M.numStacks; start := M.start
  accept q := !M.accept q; step := M.step
lemma flipAccept_def (M : FinSpaceTM αΓ) : M.flipAccept =
    { numStates := M.numStates, numStacks := M.numStacks, start := M.start,
      accept := fun q ↦ !M.accept q, step := M.step } := by rfl
@[simp, grind =] lemma flipAccept_numStates (M : FinSpaceTM αΓ) :
    M.flipAccept.numStates = M.numStates := by rfl
@[simp, grind =] lemma flipAccept_numStacks (M : FinSpaceTM αΓ) :
    M.flipAccept.numStacks = M.numStacks := by rfl
/-- `M.flipAccept` preserves determinism. -/
theorem isDeterministic_flipAccept {M : FinSpaceTM αΓ} (hdet : M.IsDeterministic) :
    M.flipAccept.IsDeterministic := hdet

private def flipCfg {M : FinSpaceTM αΓ} (c : M.Cfg) : M.flipAccept.Cfg := ⟨c.state, c.inPos, c.stks⟩
private def unflipCfg {M : FinSpaceTM αΓ} (c : M.flipAccept.Cfg) : M.Cfg :=
  ⟨c.state, c.inPos, c.stks⟩

/-- `M.flipAccept` decides `!b` iff `M` decides `b`. -/
theorem decidesInSpace_flipAccept {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ} {b : Bool} :
    M.flipAccept.DecidesInSpace xs s b ↔ M.DecidesInSpace xs s (!b) := by
  constructor
  · rintro ⟨c, hr, ht, hacc⟩
    refine ⟨unflipCfg c, mapCfg_reaches unflipCfg (fun hst ↦ ⟨hst.1, hst.2.1, hst.2.2.1, ?_⟩) hr,
      ht, ?_⟩
    · rcases hst.2.2.2 with ⟨q', d, ops, hm, rfl⟩; exact ⟨q', d, ops, hm, rfl⟩
    · have h' : (!(M.accept (unflipCfg c).state)) = b := hacc
      cases b <;> cases h : M.accept (unflipCfg c).state <;> simp_all
  · rintro ⟨c, hr, ht, hacc⟩
    refine ⟨flipCfg c, mapCfg_reaches flipCfg (fun hst ↦ ⟨hst.1, hst.2.1, hst.2.2.1, ?_⟩) hr,
      ht, ?_⟩
    · rcases hst.2.2.2 with ⟨q', d, ops, hm, rfl⟩; exact ⟨q', d, ops, hm, rfl⟩
    · change (!(M.accept c.state)) = b; cases b <;> cases h : M.accept c.state <;> simp_all

/-- Convert a decider machine `M` into an acceptor machine `M.toAcceptor` with a single fresh
terminal accepting state `Fin.last M.numStates`. -/
def toAcceptor (M : FinSpaceTM αΓ) : FinSpaceTM αΓ where
  numStates := M.numStates + 1; numStacks := M.numStacks; start := Fin.castSucc M.start
  accept q := decide (q = Fin.last M.numStates)
  step q a h := Fin.lastCases ∅ (fun q₀ ↦
    if (M.step q₀ a h).card = 0 ∧ M.accept q₀ = true then
      {(Fin.last M.numStates, .stay, fun _ ↦ .noop)}
    else (M.step q₀ a h).image fun t ↦ (Fin.castSucc t.1, t.2.1, t.2.2)) q
lemma toAcceptor_def (M : FinSpaceTM αΓ) : M.toAcceptor =
    { numStates := M.numStates + 1, numStacks := M.numStacks, start := Fin.castSucc M.start,
      accept := fun q ↦ decide (q = Fin.last M.numStates),
      step := fun q a h ↦ Fin.lastCases ∅ (fun q₀ ↦
        if (M.step q₀ a h).card = 0 ∧ M.accept q₀ = true then
          {(Fin.last M.numStates, .stay, fun _ ↦ .noop)}
        else (M.step q₀ a h).image fun t ↦ (Fin.castSucc t.1, t.2.1, t.2.2)) q } := by rfl
@[simp, grind =] lemma toAcceptor_numStates (M : FinSpaceTM αΓ) :
    M.toAcceptor.numStates = M.numStates + 1 := by rfl
@[simp, grind =] lemma toAcceptor_numStacks (M : FinSpaceTM αΓ) :
    M.toAcceptor.numStacks = M.numStacks := by rfl
/-- `M.toAcceptor` preserves determinism. -/
theorem isDeterministic_toAcceptor {M : FinSpaceTM αΓ} (hdet : M.IsDeterministic) :
    M.toAcceptor.IsDeterministic := by
  intro q a h; dsimp only [toAcceptor] at q a h ⊢; refine Fin.lastCases (by simp) (fun q₀ ↦ ?_) q
  rw [Fin.lastCases_castSucc]; split_ifs <;> [simp; exact Finset.card_image_le.trans (hdet q₀ a h)]

private def liftCfgToAcceptor {M : FinSpaceTM αΓ} (c : M.Cfg) : M.toAcceptor.Cfg :=
  ⟨Fin.castSucc c.state, c.inPos, c.stks⟩

private lemma toAcceptor_reaches_lift {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ}
    {c₁ c₂ : M.Cfg} (hreach : M.ReachesInSpace xs s c₁ c₂) :
    M.toAcceptor.ReachesInSpace xs s (liftCfgToAcceptor c₁) (liftCfgToAcceptor c₂) :=
  mapCfg_reaches liftCfgToAcceptor (fun {xs s b c} hstep ↦ by
    refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, ?_⟩
    rcases hstep.2.2.2 with ⟨q', d, ops, hm, rfl⟩
    dsimp only [StepRel, toAcceptor, liftCfgToAcceptor]
    refine ⟨Fin.castSucc q', d, ops, ?_, rfl⟩; rw [Fin.lastCases_castSucc]
    have hne : ¬ ((M.step b.state xs[b.inPos]? (fun i ↦ (b.stks i).head?)).card = 0 ∧
        M.accept b.state = true) :=
      fun h0 ↦ by rw [Finset.card_eq_zero.mp h0.1] at hm; exact Finset.notMem_empty _ hm
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), Finset.mem_image]
    exact ⟨(q', d, ops), hm, rfl⟩) hreach

private lemma toAcceptor_step_last {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ} {c : M.Cfg}
    (hreach : M.ReachesInSpace xs s M.initCfg c) (ht : M.IsTerminal xs c)
    (hacc : M.accept c.state = true) :
    M.toAcceptor.ReachesInSpace xs s M.toAcceptor.initCfg
      ⟨Fin.last M.numStates, c.inPos, c.stks⟩ := by
  have hws := hreach.workSpace_le (by simp); have hin := hreach.inPos_le (by simp)
  refine (toAcceptor_reaches_lift hreach).trans (Relation.ReflTransGen.single ⟨hin, hws, hws, ?_⟩)
  dsimp only [StepRel, toAcceptor, liftCfgToAcceptor]
  refine ⟨Fin.last M.numStates, .stay, fun _ ↦ .noop, ?_, by ext <;> simp⟩
  rw [Fin.lastCases_castSucc, ite_eq_left_iff.mpr
    (fun h0 ↦ (h0 ⟨Finset.card_eq_zero.mpr (isTerminal_iff.mp ht), hacc⟩).elim)]
  exact Finset.mem_singleton_self _

private lemma DecidesInSpace.toAcceptor_haltsInSpace {M : FinSpaceTM αΓ} {xs : List αΓ}
    {s : ℕ} {b : Bool} (h : M.DecidesInSpace xs s b) : M.toAcceptor.HaltsInSpace xs s := by
  rcases h with ⟨c, hreach, ht, hacc⟩; cases b
  · refine ⟨liftCfgToAcceptor c, toAcceptor_reaches_lift hreach, ?_⟩
    rw [isTerminal_iff]; dsimp only [toAcceptor, liftCfgToAcceptor]
    rw [Fin.lastCases_castSucc, ite_eq_right_iff.mpr (fun h0 ↦ by rw [h0.2] at hacc; cases hacc),
      isTerminal_iff.mp ht, Finset.image_empty]; rfl
  · exact ⟨_, toAcceptor_step_last hreach ht hacc, by
      rw [isTerminal_iff]; dsimp only [toAcceptor]; rw [Fin.lastCases_last]; rfl⟩

private lemma mem_toAcceptor_step {M : FinSpaceTM αΓ} {q₀ : Fin M.numStates} {a : Option αΓ}
    {h : Fin M.numStacks → Option Bool}
    {t : Fin M.toAcceptor.numStates × SpaceDir × (Fin M.toAcceptor.numStacks → SpaceStackOp)}
    (ht : t ∈ M.toAcceptor.step (Fin.castSucc q₀) a h) :
    ((M.step q₀ a h).card = 0 ∧ M.accept q₀ = true ∧
      t = (Fin.last M.numStates, .stay, fun _ ↦ .noop)) ∨
    (∃ q₀' d₀ ops₀, (q₀', d₀, ops₀) ∈ M.step q₀ a h ∧
      t = (Fin.castSucc q₀', d₀, ops₀)) := by
  dsimp only [toAcceptor] at ht
  rw [Fin.lastCases_castSucc] at ht
  split_ifs at ht with hcond
  · exact Or.inl ⟨hcond.1, hcond.2, Finset.mem_singleton.mp ht⟩
  · rcases Finset.mem_image.mp ht with ⟨⟨q₀', d₀, ops₀⟩, hm₀, heq⟩
    exact Or.inr ⟨q₀', d₀, ops₀, hm₀, heq.symm⟩

private lemma toAcceptor_reaches_inv {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ}
    {d : M.toAcceptor.Cfg} (hd : M.toAcceptor.ReachesInSpace xs s M.toAcceptor.initCfg d) :
    (∃ c₀ : M.Cfg, M.ReachesInSpace xs s M.initCfg c₀ ∧ d = liftCfgToAcceptor c₀) ∨
      (∃ c₀ : M.Cfg, M.ReachesInSpace xs s M.initCfg c₀ ∧ M.IsTerminal xs c₀ ∧
        M.accept c₀.state = true ∧ d = ⟨Fin.last M.numStates, c₀.inPos, c₀.stks⟩) := by
  induction hd with
  | refl => exact Or.inl ⟨M.initCfg, ReachesInSpace.refl _ _ _ _, rfl⟩
  | @tail d₁ d₂ _ hstep ih =>
    rcases ih with ⟨c₀, hr₀, rfl⟩ | ⟨c₀, hr₀, ht₀, ha₀, rfl⟩
    · rcases hstep.2.2.2 with ⟨q', d, ops, hmem, rfl⟩
      rcases mem_toAcceptor_step hmem with ⟨hc1, hc2, heq⟩ | ⟨q₀', d₀, ops₀, hm₀, heq⟩
      · rcases Prod.mk.inj heq with ⟨rfl, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        dsimp only [liftCfgToAcceptor] at hc1 ⊢
        exact Or.inr ⟨c₀, hr₀, Finset.card_eq_zero.mp hc1, hc2, by ext <;> simp⟩
      · rcases Prod.mk.inj heq with ⟨rfl, hrest⟩; rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        exact Or.inl ⟨⟨q₀', movePos xs.length c₀.inPos d,
          fun i ↦ applyStackOp (c₀.stks i) (ops i)⟩, hr₀.trans (Relation.ReflTransGen.single
          ⟨hstep.1, hstep.2.1, hstep.2.2.1, ⟨q₀', d, ops, hm₀, rfl⟩⟩), rfl⟩
    · exfalso; rcases hstep.2.2.2 with ⟨_, _, _, hmem, _⟩
      dsimp only [toAcceptor] at hmem; rw [Fin.lastCases_last] at hmem
      exact Finset.notMem_empty _ hmem

/-- `M.toAcceptor` accepts within space `s` iff `M` decides `true` within space `s`. -/
theorem acceptsInSpace_toAcceptor_iff {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ} :
    M.toAcceptor.AcceptsInSpace xs s ↔ M.DecidesInSpace xs s true := by
  constructor
  · rintro ⟨c, hreach, hacc⟩
    rcases toAcceptor_reaches_inv hreach with ⟨c₀, _, rfl⟩ | ⟨c₀, hr₀, ht₀, ha₀, _⟩
    · simp only [toAcceptor, liftCfgToAcceptor, decide_eq_true_eq] at hacc
      exact (Fin.castSucc_ne_last c₀.state hacc).elim
    · exact ⟨c₀, hr₀, ht₀, ha₀⟩
  · rintro ⟨c, hreach, ht, hacc⟩
    exact ⟨_, toAcceptor_step_last hreach ht hacc, by simp [toAcceptor]⟩

end MachineOps
end FinSpaceTM

/-! ### 2. Bounded Configurations, Cardinality Bounds, and Savitch Middle-Step Reachability -/

private lemma card_sigma_fin_bool_le (s : ℕ) :
    Fintype.card (Σ k : Fin (s + 1), Fin k.1 → Bool) ≤ 2 ^ (s + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fin.sum_univ_eq_sum_range]
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, pow_succ]; omega

namespace FinSpaceTM
section SavitchBounds
variable {αΓ : Type u}

/-- Constructive decidability of `M.StepRel xs`. -/
instance instDecidableRelStepRel (M : FinSpaceTM αΓ) (xs : List αΓ) :
    DecidableRel (M.StepRel xs) := fun c₁ c₂ ↦
  decidable_of_iff
    (∃ t ∈ M.step c₁.state xs[c₁.inPos]? (fun i ↦ (c₁.stks i).head?),
      c₂ = ⟨t.1, movePos xs.length c₁.inPos t.2.1, fun i ↦ applyStackOp (c₁.stks i) (t.2.2 i)⟩)
    ⟨fun ⟨⟨q', d, ops⟩, hm, heq⟩ ↦ stepRel_iff.mpr ⟨q', d, ops, hm, heq⟩,
     fun h ↦ let ⟨q', d, ops, hm, heq⟩ := stepRel_iff.mp h; ⟨(q', d, ops), hm, heq⟩⟩

/-- Space- and input-head-bounded machine configuration (`c.inPos ≤ n` and `c.workSpace ≤ s`).
-/
@[ext] structure BoundedCfg (M : FinSpaceTM αΓ) (n s : ℕ) : Type where
  /-- Underlying machine configuration. -/ cfg : M.Cfg
  /-- Input head position stays within `[0, n]`. -/ inPos_le : cfg.inPos ≤ n
  /-- Total work-stack length stays within `s`. -/ workSpace_le : cfg.workSpace ≤ s

/-- Decidable equality on `M.BoundedCfg n s`. -/
instance BoundedCfg.instDecidableEq (M : FinSpaceTM αΓ) (n s : ℕ) :
    DecidableEq (M.BoundedCfg n s) := fun a b ↦
  decidable_of_iff (a.cfg = b.cfg) ⟨fun h ↦ BoundedCfg.ext h, congrArg BoundedCfg.cfg⟩

/-- Initial configuration packaged as a bounded configuration in `M.BoundedCfg n s`. -/
def initBoundedCfg (M : FinSpaceTM αΓ) (n s : ℕ) : M.BoundedCfg n s :=
  ⟨M.initCfg, by simp, by simp⟩
lemma initBoundedCfg_def (M : FinSpaceTM αΓ) (n s : ℕ) :
    M.initBoundedCfg n s = ⟨M.initCfg, by simp, by simp⟩ := by rfl
@[simp, grind =] lemma initBoundedCfg_cfg (M : FinSpaceTM αΓ) (n s : ℕ) :
    (M.initBoundedCfg n s).cfg = M.initCfg := by rfl

/-- Constructive finite enumeration of `M.BoundedCfg n s`. -/
instance BoundedCfg.instFintype (M : FinSpaceTM αΓ) (n s : ℕ) : Fintype (M.BoundedCfg n s) :=
  Fintype.ofEquiv
    { p : Fin M.numStates × Fin (n + 1) ×
        (Fin M.numStacks → Σ k : Fin (s + 1), Fin k.1 → Bool) //
      (∑ i : Fin M.numStacks, (p.2.2 i).1.1) ≤ s }
    { toFun := fun ⟨⟨q, pos, f⟩, hsum⟩ ↦
        ⟨⟨q, pos.1, fun i ↦ List.ofFn (f i).2⟩, Nat.le_of_lt_succ pos.2, by
          simpa only [Cfg.workSpace_def, List.length_ofFn] using hsum⟩
      invFun := fun c ↦
        ⟨⟨c.cfg.state, ⟨c.cfg.inPos, Nat.lt_succ_of_le c.inPos_le⟩, fun i ↦
          ⟨⟨(c.cfg.stks i).length, Nat.lt_succ_of_le <| ((Nat.le_add_right _ _).trans_eq
            (Finset.add_sum_erase Finset.univ (fun j ↦ (c.cfg.stks j).length)
              (Finset.mem_univ i))).trans
            (by simpa only [Cfg.workSpace_def] using c.workSpace_le)⟩,
           fun j ↦ (c.cfg.stks i)[j.1]⟩⟩,
         by simpa only [Cfg.workSpace_def] using c.workSpace_le⟩
      left_inv := fun ⟨⟨q, ⟨pos, hpos⟩, f⟩, hsum⟩ ↦ by
        refine Subtype.ext (Prod.ext rfl (Prod.ext (Fin.ext rfl) (funext fun i ↦ ?_)))
        refine Sigma.ext (Fin.ext List.length_ofFn) ?_
        refine Function.hfunext (congrArg Fin List.length_ofFn) fun a b hab ↦ ?_
        simp [List.getElem_ofFn, (Fin.heq_ext_iff List.length_ofFn).mp hab]
      right_inv := fun _ ↦ BoundedCfg.ext (Cfg.ext rfl rfl (funext fun _ ↦ List.ofFn_getElem)) }

/-- Explicit cardinality upper bound on bounded configurations of `M`. -/
theorem card_boundedCfg_le (M : FinSpaceTM αΓ) (n s : ℕ) :
    Fintype.card (M.BoundedCfg n s) ≤ M.numStates * (n + 1) * (2 ^ (s + 1)) ^ M.numStacks := by
  let g : M.BoundedCfg n s →
      Fin M.numStates × Fin (n + 1) × (Fin M.numStacks → Σ k : Fin (s + 1), Fin k.1 → Bool) :=
    fun c ↦ ⟨c.cfg.state, ⟨c.cfg.inPos, Nat.lt_succ_of_le c.inPos_le⟩, fun i ↦
      ⟨⟨(c.cfg.stks i).length, Nat.lt_succ_of_le <| ((Nat.le_add_right _ _).trans_eq
        (Finset.add_sum_erase Finset.univ (fun j ↦ (c.cfg.stks j).length)
          (Finset.mem_univ i))).trans
        (by simpa only [Cfg.workSpace_def] using c.workSpace_le)⟩,
       fun j ↦ (c.cfg.stks i)[j.1]⟩⟩
  have hginj : Function.Injective g := fun a b hab ↦ BoundedCfg.ext (Cfg.ext
    (congrArg Prod.fst hab) (congrArg Fin.val (congrArg (Prod.fst ∘ Prod.snd) hab))
    (funext fun i ↦ by
      have hi := congrFun (congrArg (Prod.snd ∘ Prod.snd) hab) i
      have hlen : (a.cfg.stks i).length = (b.cfg.stks i).length :=
        congrArg (Fin.val ∘ Sigma.fst) hi
      refine List.ext_getElem hlen fun j h₁ h₂ ↦ ?_
      have hcast : (⟨j, h₁⟩ : Fin (a.cfg.stks i).length) ≍
          (⟨j, h₂⟩ : Fin (b.cfg.stks i).length) := (Fin.heq_ext_iff hlen).mpr rfl
      simpa using congr_heq (Sigma.ext_iff.mp hi).2 hcast))
  have hle := Fintype.card_le_of_injective g hginj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi] at hle
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
  have hpow : (Fintype.card (Σ k : Fin (s + 1), Fin k.1 → Bool)) ^ M.numStacks ≤
      (2 ^ (s + 1)) ^ M.numStacks := Nat.pow_le_pow_left (card_sigma_fin_bool_le s) M.numStacks
  rw [mul_assoc]
  exact hle.trans (Nat.mul_le_mul_left M.numStates (Nat.mul_le_mul_left (n + 1) hpow))

/-- `Nat.card` upper bound on bounded configurations of `M`. -/
theorem natCard_boundedCfg_le (M : FinSpaceTM αΓ) (n s : ℕ) :
    Nat.card (M.BoundedCfg n s) ≤ M.numStates * (n + 1) * (2 ^ (s + 1)) ^ M.numStacks := by
  rw [Nat.card_eq_fintype_card]; exact card_boundedCfg_le M n s

/-- Logarithmic Savitch recursion depth bound on `M.BoundedCfg n s`. -/
theorem savitchDepth_le (M : FinSpaceTM αΓ) (n s : ℕ) :
    Nat.clog 2 (Fintype.card (M.BoundedCfg n s)) ≤
      Nat.clog 2 M.numStates + Nat.clog 2 (n + 1) + M.numStacks * (s + 1) := by
  refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
  have hpow : (2 ^ (s + 1)) ^ M.numStacks = 2 ^ (M.numStacks * (s + 1)) := by
    rw [← pow_mul, mul_comm]
  calc Fintype.card (M.BoundedCfg n s)
      ≤ M.numStates * (n + 1) * (2 ^ (s + 1)) ^ M.numStacks := card_boundedCfg_le M n s
    _ ≤ 2 ^ Nat.clog 2 M.numStates * 2 ^ Nat.clog 2 (n + 1) * 2 ^ (M.numStacks * (s + 1)) := by
        rw [hpow]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
    _ = 2 ^ (Nat.clog 2 M.numStates + Nat.clog 2 (n + 1) + M.numStacks * (s + 1)) := by
        simp only [pow_add]

/-- Single-step relation induced by `M.StepRel` on `M.BoundedCfg xs.length s`. -/
def BoundedStep (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ)
    (u v : M.BoundedCfg xs.length s) : Prop := M.StepRel xs u.cfg v.cfg
lemma boundedStep_def (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ)
    (u v : M.BoundedCfg xs.length s) : M.BoundedStep xs s u v = M.StepRel xs u.cfg v.cfg := by rfl
@[simp, grind =] lemma boundedStep_iff {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ}
    {u v : M.BoundedCfg xs.length s} : M.BoundedStep xs s u v ↔ M.StepRel xs u.cfg v.cfg := Iff.rfl
/-- Constructive decidability of `M.BoundedStep xs s`. -/
instance instDecidableRelBoundedStep (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ) :
    DecidableRel (M.BoundedStep xs s) := fun u v ↦
  decidable_of_iff (M.StepRel xs u.cfg v.cfg) boundedStep_iff.symm

/-- Bounded space-`s` reachability on `M.Cfg` agrees with `ReflTransGen (M.BoundedStep xs s)`. -/
theorem reachesInSpace_iff_reflTransGen_bounded {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ}
    {u v : M.BoundedCfg xs.length s} :
    M.ReachesInSpace xs s u.cfg v.cfg ↔ Relation.ReflTransGen (M.BoundedStep xs s) u v := by
  constructor
  · intro h
    have h' : ∀ c₂ : M.Cfg, M.ReachesInSpace xs s u.cfg c₂ →
        ∀ h₂ : c₂.inPos ≤ xs.length ∧ c₂.workSpace ≤ s,
          Relation.ReflTransGen (M.BoundedStep xs s) u ⟨c₂, h₂.1, h₂.2⟩ := by
      intro c₂ hr; rw [reachesInSpace_iff] at hr
      induction hr with
      | refl => intro _; obtain ⟨_, _, _⟩ := u; exact Relation.ReflTransGen.refl
      | @tail a b _ hstep ih =>
        intro _; rw [stepWithin_iff] at hstep
        exact (ih ⟨hstep.1, hstep.2.1⟩).trans
          (Relation.ReflTransGen.single (boundedStep_iff.mpr hstep.2.2.2))
    simpa using h' v.cfg h ⟨v.inPos_le, v.workSpace_le⟩
  · intro h; induction h with
    | refl => exact ReachesInSpace.refl _ _ _ _
    | @tail a b _ hstep ih =>
      exact ih.trans (Relation.ReflTransGen.single
        (stepWithin_iff.mpr ⟨a.inPos_le, a.workSpace_le, b.workSpace_le, boundedStep_iff.mp hstep⟩))

/-- Shortest-walk trimming: `M.ReachesInSpace xs s u.cfg v.cfg` holds iff `u` reaches `v` in at
most `Fintype.card (M.BoundedCfg xs.length s) - 1` steps of `M.BoundedStep xs s`. -/
theorem reachesInSpace_iff_reachesWithin_card_sub_one {M : FinSpaceTM αΓ} {xs : List αΓ}
    {s : ℕ} {u v : M.BoundedCfg xs.length s} :
    M.ReachesInSpace xs s u.cfg v.cfg ↔
      Relation.ReachesWithin (M.BoundedStep xs s)
        (Fintype.card (M.BoundedCfg xs.length s) - 1) u v :=
  reachesInSpace_iff_reflTransGen_bounded.trans
    (Relation.reachesWithin_card_sub_one_iff_reflTransGen u v).symm

/-- Explicit configuration-count step bound for space-`s` reachability. -/
theorem reachesInSpace_implies_reachesWithin_bound {M : FinSpaceTM αΓ} {xs : List αΓ} {s : ℕ}
    {u v : M.BoundedCfg xs.length s} (h : M.ReachesInSpace xs s u.cfg v.cfg) :
    Relation.ReachesWithin (M.BoundedStep xs s)
      (M.numStates * (xs.length + 1) * (2 ^ (s + 1)) ^ M.numStacks) u v :=
  (reachesInSpace_iff_reachesWithin_card_sub_one.mp h).mono_steps
    ((Nat.sub_le _ 1).trans (card_boundedCfg_le M xs.length s))

/-- Savitch middle-step reachability on bounded configurations of `M`. -/
def SavitchReachCfg (M : FinSpaceTM αΓ) (xs : List αΓ) (s k : ℕ)
    (u v : M.BoundedCfg xs.length s) : Prop := Relation.SavitchReach (M.BoundedStep xs s) k u v
lemma savitchReachCfg_def (M : FinSpaceTM αΓ) (xs : List αΓ) (s k : ℕ)
    (u v : M.BoundedCfg xs.length s) :
    M.SavitchReachCfg xs s k u v = Relation.SavitchReach (M.BoundedStep xs s) k u v := by rfl
@[simp, grind =] lemma savitchReachCfg_iff {M : FinSpaceTM αΓ} {xs : List αΓ} {s k : ℕ}
    {u v : M.BoundedCfg xs.length s} :
    M.SavitchReachCfg xs s k u v ↔ Relation.SavitchReach (M.BoundedStep xs s) k u v := Iff.rfl

/-- Savitch reachability at depth `Nat.clog 2 (Fintype.card (M.BoundedCfg xs.length s))` equals
`M.ReachesInSpace xs s`. -/
theorem savitchReachCfg_clog_iff (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ)
    (u v : M.BoundedCfg xs.length s) :
    M.SavitchReachCfg xs s (Nat.clog 2 (Fintype.card (M.BoundedCfg xs.length s))) u v ↔
      M.ReachesInSpace xs s u.cfg v.cfg :=
  (Relation.savitchReach_clog_iff_reflTransGen (M.BoundedStep xs s) u v).trans
    reachesInSpace_iff_reflTransGen_bounded.symm

/-- Savitch middle-step characterization of `M.AcceptsInSpace xs s`. -/
theorem acceptsInSpace_iff_exists_savitchReachCfg (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ) :
    M.AcceptsInSpace xs s ↔
      ∃ v : M.BoundedCfg xs.length s,
        M.SavitchReachCfg xs s (Nat.clog 2 (Fintype.card (M.BoundedCfg xs.length s)))
          (M.initBoundedCfg xs.length s) v ∧ M.accept v.cfg.state = true :=
  ⟨fun ⟨c, hreach, hacc⟩ ↦ ⟨⟨c, hreach.inPos_le (by simp), hreach.workSpace_le (by simp)⟩,
      (savitchReachCfg_clog_iff M xs s _ _).mpr hreach, hacc⟩,
   fun ⟨v, hsav, hacc⟩ ↦ ⟨v.cfg, (savitchReachCfg_clog_iff M xs s _ _).mp hsav, hacc⟩⟩

/-- Executable finite Boolean Savitch reachability decider on bounded configurations of `M`. -/
def savitchDecCfg (M : FinSpaceTM αΓ) (xs : List αΓ) (s k : ℕ)
    (u v : M.BoundedCfg xs.length s) : Bool := Relation.savitchDec (M.BoundedStep xs s) k u v
lemma savitchDecCfg_def (M : FinSpaceTM αΓ) (xs : List αΓ) (s k : ℕ)
    (u v : M.BoundedCfg xs.length s) :
    M.savitchDecCfg xs s k u v = Relation.savitchDec (M.BoundedStep xs s) k u v := by rfl
@[simp, grind =] lemma savitchDecCfg_eq_true_iff {M : FinSpaceTM αΓ} {xs : List αΓ} {s k : ℕ}
    {u v : M.BoundedCfg xs.length s} :
    M.savitchDecCfg xs s k u v = true ↔ M.SavitchReachCfg xs s k u v :=
  Relation.savitchDec_eq_true_iff (M.BoundedStep xs s) k u v

/-- Executable Savitch decision characterization of `M.AcceptsInSpace xs s`. -/
theorem acceptsInSpace_iff_exists_savitchDecCfg (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ) :
    M.AcceptsInSpace xs s ↔
      ∃ v : M.BoundedCfg xs.length s,
        M.savitchDecCfg xs s (Nat.clog 2 (Fintype.card (M.BoundedCfg xs.length s)))
          (M.initBoundedCfg xs.length s) v = true ∧ M.accept v.cfg.state = true := by
  simp_rw [savitchDecCfg_eq_true_iff]; exact acceptsInSpace_iff_exists_savitchReachCfg M xs s

end SavitchBounds
end FinSpaceTM

/-! ### 3. Work-Space Decision Complexity Classes and Tower Inclusions -/

section WorkSpaceClasses
variable {α : Type u} {αΓ : Type v}

/-- Deterministic work-space-$S$ decision class (`InStackDSPACE ea S L`): `L` is decided within
work space `S (ea x).length` by a deterministic `FinSpaceTM αΓ`. -/
def InStackDSPACE (ea : α → List αΓ) (S : ℕ → ℕ) (L : Set α) : Prop :=
  ∃ M : FinSpaceTM αΓ, M.IsDeterministic ∧
    ∀ x, (x ∈ L → M.DecidesInSpace (ea x) (S (ea x).length) true) ∧
         (x ∉ L → M.DecidesInSpace (ea x) (S (ea x).length) false)
lemma inStackDSPACE_def (ea : α → List αΓ) (S : ℕ → ℕ) (L : Set α) : InStackDSPACE ea S L =
    (∃ M : FinSpaceTM αΓ, M.IsDeterministic ∧
      ∀ x, (x ∈ L → M.DecidesInSpace (ea x) (S (ea x).length) true) ∧
           (x ∉ L → M.DecidesInSpace (ea x) (S (ea x).length) false)) := by rfl
@[simp, grind =] lemma inStackDSPACE_iff {ea : α → List αΓ} {S : ℕ → ℕ} {L : Set α} :
    InStackDSPACE ea S L ↔ ∃ M : FinSpaceTM αΓ, M.IsDeterministic ∧
      ∀ x, (x ∈ L → M.DecidesInSpace (ea x) (S (ea x).length) true) ∧
           (x ∉ L → M.DecidesInSpace (ea x) (S (ea x).length) false) := Iff.rfl

/-- A space machine `M` respects work-space budget `s` on `xs` if no configuration reachable
within space `s` from `M.initCfg` steps beyond work space `s`. -/
def FinSpaceTM.RespectsSpace {αΓ : Type v} (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ) : Prop :=
  ∀ c₁ c₂ : M.Cfg, M.ReachesInSpace xs s M.initCfg c₁ → M.StepRel xs c₁ c₂ → c₂.workSpace ≤ s
lemma FinSpaceTM.respectsSpace_def {αΓ : Type v} (M : FinSpaceTM αΓ) (xs : List αΓ) (s : ℕ) :
    M.RespectsSpace xs s = (∀ c₁ c₂ : M.Cfg,
      M.ReachesInSpace xs s M.initCfg c₁ → M.StepRel xs c₁ c₂ → c₂.workSpace ≤ s) := by rfl
@[simp, grind =] lemma FinSpaceTM.respectsSpace_iff {αΓ : Type v} {M : FinSpaceTM αΓ}
    {xs : List αΓ} {s : ℕ} : M.RespectsSpace xs s ↔ ∀ c₁ c₂ : M.Cfg,
      M.ReachesInSpace xs s M.initCfg c₁ → M.StepRel xs c₁ c₂ → c₂.workSpace ≤ s := Iff.rfl

private lemma FinSpaceTM.RespectsSpace.reachesInSpace_iff {αΓ : Type v} {M : FinSpaceTM αΓ}
    {xs : List αΓ} {s₁ s₂ : ℕ} (hresp : M.RespectsSpace xs s₁) (hs : s₁ ≤ s₂) (c : M.Cfg) :
    M.ReachesInSpace xs s₂ M.initCfg c ↔ M.ReachesInSpace xs s₁ M.initCfg c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono hs⟩; rw [FinSpaceTM.reachesInSpace_iff] at h
  induction h with
  | refl => exact FinSpaceTM.ReachesInSpace.refl _ _ _ _
  | @tail a b _ hstep ih =>
    rw [FinSpaceTM.stepWithin_iff] at hstep
    exact ih.trans (Relation.ReflTransGen.single (FinSpaceTM.stepWithin_iff.mpr
      ⟨hstep.1, ih.workSpace_le (by simp), hresp a b ih hstep.2.2.2, hstep.2.2.2⟩))

private lemma FinSpaceTM.RespectsSpace.mono {αΓ : Type v} {M : FinSpaceTM αΓ} {xs : List αΓ}
    {s₁ s₂ : ℕ} (hresp : M.RespectsSpace xs s₁) (hs : s₁ ≤ s₂) : M.RespectsSpace xs s₂ :=
  fun c₁ c₂ hr hstep ↦ (hresp c₁ c₂ ((hresp.reachesInSpace_iff hs c₁).mp hr) hstep).trans hs

private lemma FinSpaceTM.IsDeterministic.respectsSpace_of_haltsInSpace {αΓ : Type v}
    {M : FinSpaceTM αΓ} (hdet : M.IsDeterministic) {xs : List αΓ} {s : ℕ}
    (hhalt : M.HaltsInSpace xs s) : M.RespectsSpace xs s := by
  rcases hhalt with ⟨ct, hrt, ht⟩; intro c₁ c₂ hr₁ hstep
  have haux : ∀ a : M.Cfg, Relation.ReflTransGen (M.StepWithin xs s) a c₁ →
      Relation.ReflTransGen (M.StepWithin xs s) a ct → c₂.workSpace ≤ s := by
    intro a ha₁ hat; induction ha₁ using Relation.ReflTransGen.head_induction_on with
    | refl => rcases Relation.ReflTransGen.cases_head hat with rfl | ⟨b, hab, _⟩
              · exact (ht.not_stepRel hstep).elim
              · rw [FinSpaceTM.stepWithin_iff] at hab
                obtain rfl := hdet.stepRel_unique hstep hab.2.2.2; exact hab.2.2.1
    | @head x y hxy _ ih =>
      rcases Relation.ReflTransGen.cases_head hat with rfl | ⟨b, hxb, hbt⟩
      · rw [FinSpaceTM.stepWithin_iff] at hxy; exact (ht.not_stepRel hxy.2.2.2).elim
      · rw [FinSpaceTM.stepWithin_iff] at hxy hxb
        obtain rfl := hdet.stepRel_unique hxy.2.2.2 hxb.2.2.2; exact ih hbt
  exact haux M.initCfg (FinSpaceTM.reachesInSpace_iff.mp hr₁) (FinSpaceTM.reachesInSpace_iff.mp hrt)

/-- Nondeterministic work-space-$S$ decision class (`InStackNSPACE ea S L`): `L` is accepted
within work space `S (ea x).length` by a space-respecting `FinSpaceTM αΓ`. -/
def InStackNSPACE (ea : α → List αΓ) (S : ℕ → ℕ) (L : Set α) : Prop :=
  ∃ M : FinSpaceTM αΓ, (∀ x, M.RespectsSpace (ea x) (S (ea x).length)) ∧
    ∀ x, x ∈ L ↔ M.AcceptsInSpace (ea x) (S (ea x).length)
lemma inStackNSPACE_def (ea : α → List αΓ) (S : ℕ → ℕ) (L : Set α) : InStackNSPACE ea S L =
    (∃ M : FinSpaceTM αΓ, (∀ x, M.RespectsSpace (ea x) (S (ea x).length)) ∧
      ∀ x, x ∈ L ↔ M.AcceptsInSpace (ea x) (S (ea x).length)) := by rfl
@[simp, grind =] lemma inStackNSPACE_iff {ea : α → List αΓ} {S : ℕ → ℕ} {L : Set α} :
    InStackNSPACE ea S L ↔ ∃ M : FinSpaceTM αΓ, (∀ x, M.RespectsSpace (ea x) (S (ea x).length)) ∧
      ∀ x, x ∈ L ↔ M.AcceptsInSpace (ea x) (S (ea x).length) := Iff.rfl

/-- Deterministic logarithmic work-space decision class ($\mathrm{L} = \mathrm{LOGSPACE}$). -/
def InLOGSPACE (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ C : ℕ, InStackDSPACE ea (fun n ↦ C * (Nat.log 2 (n + 2) + 1)) L
lemma inLOGSPACE_def (ea : α → List αΓ) (L : Set α) :
    InLOGSPACE ea L = (∃ C : ℕ, InStackDSPACE ea (fun n ↦ C * (Nat.log 2 (n + 2) + 1)) L) := by rfl
@[simp, grind =] lemma inLOGSPACE_iff {ea : α → List αΓ} {L : Set α} :
    InLOGSPACE ea L ↔ ∃ C : ℕ, InStackDSPACE ea (fun n ↦ C * (Nat.log 2 (n + 2) + 1)) L := Iff.rfl
/-- Nondeterministic logarithmic work-space decision class ($\mathrm{NL}$). -/
def InNL (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ C : ℕ, InStackNSPACE ea (fun n ↦ C * (Nat.log 2 (n + 2) + 1)) L
lemma inNL_def (ea : α → List αΓ) (L : Set α) :
    InNL ea L = (∃ C : ℕ, InStackNSPACE ea (fun n ↦ C * (Nat.log 2 (n + 2) + 1)) L) := by rfl
@[simp, grind =] lemma inNL_iff {ea : α → List αΓ} {L : Set α} :
    InNL ea L ↔ ∃ C : ℕ, InStackNSPACE ea (fun n ↦ C * (Nat.log 2 (n + 2) + 1)) L := Iff.rfl
/-- Deterministic polynomial work-space decision class ($\mathrm{PSPACE}$ on `FinSpaceTM`). -/
def InWorkPSPACE (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ p : Polynomial ℕ, InStackDSPACE ea (fun n ↦ p.eval n) L
lemma inWorkPSPACE_def (ea : α → List αΓ) (L : Set α) :
    InWorkPSPACE ea L = (∃ p : Polynomial ℕ, InStackDSPACE ea (fun n ↦ p.eval n) L) := by rfl
@[simp, grind =] lemma inWorkPSPACE_iff {ea : α → List αΓ} {L : Set α} :
    InWorkPSPACE ea L ↔ ∃ p : Polynomial ℕ, InStackDSPACE ea (fun n ↦ p.eval n) L := Iff.rfl
/-- Nondeterministic polynomial work-space decision class ($\mathrm{NPSPACE}$ on `FinSpaceTM`). -/
def InWorkNPSPACE (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ p : Polynomial ℕ, InStackNSPACE ea (fun n ↦ p.eval n) L
lemma inWorkNPSPACE_def (ea : α → List αΓ) (L : Set α) :
    InWorkNPSPACE ea L = (∃ p : Polynomial ℕ, InStackNSPACE ea (fun n ↦ p.eval n) L) := by rfl
@[simp, grind =] lemma inWorkNPSPACE_iff {ea : α → List αΓ} {L : Set α} :
    InWorkNPSPACE ea L ↔ ∃ p : Polynomial ℕ, InStackNSPACE ea (fun n ↦ p.eval n) L := Iff.rfl
/-- Deterministic exponential work-space decision class ($\mathrm{EXPSPACE}$ on `FinSpaceTM`). -/
def InWorkEXPSPACE (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ p : Polynomial ℕ, InStackDSPACE ea (fun n ↦ 2 ^ (p.eval n)) L
lemma inWorkEXPSPACE_def (ea : α → List αΓ) (L : Set α) :
    InWorkEXPSPACE ea L =
      (∃ p : Polynomial ℕ, InStackDSPACE ea (fun n ↦ 2 ^ (p.eval n)) L) := by rfl
@[simp, grind =] lemma inWorkEXPSPACE_iff {ea : α → List αΓ} {L : Set α} :
    InWorkEXPSPACE ea L ↔ ∃ p : Polynomial ℕ, InStackDSPACE ea (fun n ↦ 2 ^ (p.eval n)) L := Iff.rfl
/-- Nondeterministic exponential work-space decision class ($\mathrm{NEXPSPACE}$). -/
def InNEXPSPACE (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ p : Polynomial ℕ, InStackNSPACE ea (fun n ↦ 2 ^ (p.eval n)) L
lemma inNEXPSPACE_def (ea : α → List αΓ) (L : Set α) :
    InNEXPSPACE ea L = (∃ p : Polynomial ℕ, InStackNSPACE ea (fun n ↦ 2 ^ (p.eval n)) L) := by rfl
@[simp, grind =] lemma inNEXPSPACE_iff {ea : α → List αΓ} {L : Set α} :
    InNEXPSPACE ea L ↔ ∃ p : Polynomial ℕ, InStackNSPACE ea (fun n ↦ 2 ^ (p.eval n)) L := Iff.rfl
/-- Deterministic doubly exponential work-space decision class ($\mathrm{2EXPSPACE}$). -/
def InTwoEXPSPACE (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ p : Polynomial ℕ, InStackDSPACE ea (fun n ↦ 2 ^ (2 ^ (p.eval n))) L
lemma inTwoEXPSPACE_def (ea : α → List αΓ) (L : Set α) : InTwoEXPSPACE ea L =
    (∃ p : Polynomial ℕ, InStackDSPACE ea (fun n ↦ 2 ^ (2 ^ (p.eval n))) L) := by rfl
@[simp, grind =] lemma inTwoEXPSPACE_iff {ea : α → List αΓ} {L : Set α} : InTwoEXPSPACE ea L ↔
    ∃ p : Polynomial ℕ, InStackDSPACE ea (fun n ↦ 2 ^ (2 ^ (p.eval n))) L := Iff.rfl
/-- Nondeterministic doubly exponential work-space decision class ($\mathrm{N2EXPSPACE}$). -/
def InNTwoEXPSPACE (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ p : Polynomial ℕ, InStackNSPACE ea (fun n ↦ 2 ^ (2 ^ (p.eval n))) L
lemma inNTwoEXPSPACE_def (ea : α → List αΓ) (L : Set α) : InNTwoEXPSPACE ea L =
    (∃ p : Polynomial ℕ, InStackNSPACE ea (fun n ↦ 2 ^ (2 ^ (p.eval n))) L) := by rfl
@[simp, grind =] lemma inNTwoEXPSPACE_iff {ea : α → List αΓ} {L : Set α} : InNTwoEXPSPACE ea L ↔
    ∃ p : Polynomial ℕ, InStackNSPACE ea (fun n ↦ 2 ^ (2 ^ (p.eval n))) L := Iff.rfl

/-- Monotone weakening of work-space bounds for `InStackDSPACE`. -/
theorem InStackDSPACE.mono {ea : α → List αΓ} {S₁ S₂ : ℕ → ℕ} {L : Set α}
    (h : InStackDSPACE ea S₁ L) (hS : ∀ n, S₁ n ≤ S₂ n) : InStackDSPACE ea S₂ L :=
  let ⟨M, hdet, hM⟩ := h
  ⟨M, hdet, fun x ↦ ⟨fun hx ↦ ((hM x).1 hx).mono (hS _), fun hx ↦ ((hM x).2 hx).mono (hS _)⟩⟩

/-- Monotone weakening of work-space bounds for `InStackNSPACE`. -/
theorem InStackNSPACE.mono {ea : α → List αΓ} {S₁ S₂ : ℕ → ℕ} {L : Set α}
    (h : InStackNSPACE ea S₁ L) (hS : ∀ n, S₁ n ≤ S₂ n) : InStackNSPACE ea S₂ L :=
  let ⟨M, hresp, hM⟩ := h
  ⟨M, fun x ↦ (hresp x).mono (hS _), fun x ↦
    ⟨fun hx ↦ ((hM x).mp hx).mono (hS _),
     fun ⟨c, hr, ha⟩ ↦ (hM x).mpr ⟨c, ((hresp x).reachesInSpace_iff (hS _) c).mp hr, ha⟩⟩⟩

private def constSpaceTM (αΓ : Type v) (b : Bool) : FinSpaceTM αΓ where
  numStates := 1; numStacks := 0; start := 0; accept _ := b; step _ _ _ := ∅
private lemma constSpaceTM_decides (αΓ : Type v) (b : Bool) (xs : List αΓ) (s : ℕ) :
    (constSpaceTM αΓ b).DecidesInSpace xs s b :=
  ⟨(constSpaceTM αΓ b).initCfg, FinSpaceTM.ReachesInSpace.refl _ _ _ _,
    FinSpaceTM.isTerminal_iff.mpr rfl, rfl⟩

/-- The empty set belongs to `InStackDSPACE ea S` for every space bound `S`. -/
theorem InStackDSPACE.empty (ea : α → List αΓ) (S : ℕ → ℕ) : InStackDSPACE ea S ∅ :=
  ⟨constSpaceTM αΓ false, fun _ _ _ ↦ by simp [constSpaceTM],
    fun _ ↦ ⟨fun h ↦ h.elim, fun _ ↦ constSpaceTM_decides αΓ false _ _⟩⟩
/-- The universal set belongs to `InStackDSPACE ea S` for every space bound `S`. -/
theorem InStackDSPACE.univ (ea : α → List αΓ) (S : ℕ → ℕ) : InStackDSPACE ea S Set.univ :=
  ⟨constSpaceTM αΓ true, fun _ _ _ ↦ by simp [constSpaceTM],
    fun _ ↦ ⟨fun _ ↦ constSpaceTM_decides αΓ true _ _, fun h ↦ (h (Set.mem_univ _)).elim⟩⟩
/-- Closure of `InStackDSPACE ea S` under set complement. -/
theorem InStackDSPACE.compl {ea : α → List αΓ} {S : ℕ → ℕ} {L : Set α}
    (h : InStackDSPACE ea S L) : InStackDSPACE ea S Lᶜ := by
  rcases h with ⟨M, hdet, hM⟩
  refine ⟨M.flipAccept, FinSpaceTM.isDeterministic_flipAccept hdet, fun x ↦ ?_⟩
  simp only [Set.mem_compl_iff, FinSpaceTM.decidesInSpace_flipAccept, Bool.not_true, Bool.not_false]
  exact ⟨fun hx ↦ (hM x).2 hx, fun hx ↦ (hM x).1 (not_not.mp hx)⟩

/-- Every deterministic work-space-$S$ language lies in nondeterministic work-space-$S$. -/
theorem InStackDSPACE.inStackNSPACE {ea : α → List αΓ} {S : ℕ → ℕ} {L : Set α}
    (h : InStackDSPACE ea S L) : InStackNSPACE ea S L := by
  rcases h with ⟨M, hdet, hM⟩; refine ⟨M.toAcceptor, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ L
    · exact (FinSpaceTM.isDeterministic_toAcceptor hdet).respectsSpace_of_haltsInSpace
        ((hM x).1 hx).toAcceptor_haltsInSpace
    · exact (FinSpaceTM.isDeterministic_toAcceptor hdet).respectsSpace_of_haltsInSpace
        ((hM x).2 hx).toAcceptor_haltsInSpace
  · rw [FinSpaceTM.acceptsInSpace_toAcceptor_iff]
    exact ⟨fun hx ↦ (hM x).1 hx, fun hacc ↦ by
      by_contra hnx; exact Bool.noConfusion (hdet.decidesInSpace_unique hacc ((hM x).2 hnx))⟩

private lemma log_add_two_add_one_le (n : ℕ) : Nat.log 2 (n + 2) + 1 ≤ n + 2 :=
  (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_log_le_self 2 (by omega))

/-- The empty set belongs to `InLOGSPACE ea`. -/
theorem InLOGSPACE.empty (ea : α → List αΓ) : InLOGSPACE ea ∅ := ⟨0, InStackDSPACE.empty ea _⟩
/-- The universal set belongs to `InLOGSPACE ea`. -/
theorem InLOGSPACE.univ (ea : α → List αΓ) : InLOGSPACE ea Set.univ := ⟨0, InStackDSPACE.univ ea _⟩
/-- Closure of `InLOGSPACE ea` under set complement. -/
theorem InLOGSPACE.compl {ea : α → List αΓ} {L : Set α} (h : InLOGSPACE ea L) :
    InLOGSPACE ea Lᶜ := let ⟨C, hC⟩ := h; ⟨C, hC.compl⟩
/-- Inclusion $\mathrm{L} \subseteq \mathrm{NL}$. -/
theorem InLOGSPACE.inNL {ea : α → List αΓ} {L : Set α} (h : InLOGSPACE ea L) : InNL ea L :=
  let ⟨C, hC⟩ := h; ⟨C, hC.inStackNSPACE⟩
/-- The empty set belongs to `InNL ea`. -/
theorem InNL.empty (ea : α → List αΓ) : InNL ea ∅ := (InLOGSPACE.empty ea).inNL
/-- The universal set belongs to `InNL ea`. -/
theorem InNL.univ (ea : α → List αΓ) : InNL ea Set.univ := (InLOGSPACE.univ ea).inNL
/-- Inclusion $\mathrm{L} \subseteq \mathrm{PSPACE}$. -/
theorem InLOGSPACE.inWorkPSPACE {ea : α → List αΓ} {L : Set α} (h : InLOGSPACE ea L) :
    InWorkPSPACE ea L :=
  let ⟨C, hC⟩ := h; ⟨Polynomial.C C * (Polynomial.X + Polynomial.C 2), hC.mono fun n ↦ by
    simpa using Nat.mul_le_mul_left C (log_add_two_add_one_le n)⟩
/-- Inclusion $\mathrm{NL} \subseteq \mathrm{NPSPACE}$. -/
theorem InNL.inWorkNPSPACE {ea : α → List αΓ} {L : Set α} (h : InNL ea L) :
    InWorkNPSPACE ea L :=
  let ⟨C, hC⟩ := h; ⟨Polynomial.C C * (Polynomial.X + Polynomial.C 2), hC.mono fun n ↦ by
    simpa using Nat.mul_le_mul_left C (log_add_two_add_one_le n)⟩
/-- Closure of `InWorkPSPACE ea` under set complement. -/
theorem InWorkPSPACE.compl {ea : α → List αΓ} {L : Set α} (h : InWorkPSPACE ea L) :
    InWorkPSPACE ea Lᶜ := let ⟨p, hp⟩ := h; ⟨p, hp.compl⟩
/-- Inclusion $\mathrm{PSPACE} \subseteq \mathrm{NPSPACE}$. -/
theorem InWorkPSPACE.inWorkNPSPACE {ea : α → List αΓ} {L : Set α} (h : InWorkPSPACE ea L) :
    InWorkNPSPACE ea L := let ⟨p, hp⟩ := h; ⟨p, hp.inStackNSPACE⟩
/-- Inclusion $\mathrm{PSPACE} \subseteq \mathrm{EXPSPACE}$. -/
theorem InWorkPSPACE.inWorkEXPSPACE {ea : α → List αΓ} {L : Set α} (h : InWorkPSPACE ea L) :
    InWorkEXPSPACE ea L :=
  let ⟨p, hp⟩ := h; ⟨p, hp.mono fun _ ↦ Nat.le_of_lt Nat.lt_two_pow_self⟩
/-- Inclusion $\mathrm{NPSPACE} \subseteq \mathrm{NEXPSPACE}$. -/
theorem InWorkNPSPACE.inNEXPSPACE {ea : α → List αΓ} {L : Set α} (h : InWorkNPSPACE ea L) :
    InNEXPSPACE ea L := let ⟨p, hp⟩ := h; ⟨p, hp.mono fun _ ↦ Nat.le_of_lt Nat.lt_two_pow_self⟩
/-- The empty set belongs to `InWorkEXPSPACE ea`. -/
theorem InWorkEXPSPACE.empty (ea : α → List αΓ) : InWorkEXPSPACE ea ∅ :=
  ⟨0, InStackDSPACE.empty ea _⟩
/-- The universal set belongs to `InWorkEXPSPACE ea`. -/
theorem InWorkEXPSPACE.univ (ea : α → List αΓ) : InWorkEXPSPACE ea Set.univ :=
  ⟨0, InStackDSPACE.univ ea _⟩
/-- Closure of `InWorkEXPSPACE ea` under set complement. -/
theorem InWorkEXPSPACE.compl {ea : α → List αΓ} {L : Set α} (h : InWorkEXPSPACE ea L) :
    InWorkEXPSPACE ea Lᶜ := let ⟨p, hp⟩ := h; ⟨p, hp.compl⟩
/-- Inclusion $\mathrm{EXPSPACE} \subseteq \mathrm{NEXPSPACE}$. -/
theorem InWorkEXPSPACE.inNEXPSPACE {ea : α → List αΓ} {L : Set α} (h : InWorkEXPSPACE ea L) :
    InNEXPSPACE ea L := let ⟨p, hp⟩ := h; ⟨p, hp.inStackNSPACE⟩
/-- Inclusion $\mathrm{EXPSPACE} \subseteq \mathrm{2EXPSPACE}$. -/
theorem InWorkEXPSPACE.inTwoEXPSPACE {ea : α → List αΓ} {L : Set α} (h : InWorkEXPSPACE ea L) :
    InTwoEXPSPACE ea L :=
  let ⟨p, hp⟩ := h; ⟨p, hp.mono fun _ ↦ Nat.le_of_lt Nat.lt_two_pow_self⟩
/-- Inclusion $\mathrm{NEXPSPACE} \subseteq \mathrm{N2EXPSPACE}$. -/
theorem InNEXPSPACE.inNTwoEXPSPACE {ea : α → List αΓ} {L : Set α} (h : InNEXPSPACE ea L) :
    InNTwoEXPSPACE ea L :=
  let ⟨p, hp⟩ := h; ⟨p, hp.mono fun _ ↦ Nat.le_of_lt Nat.lt_two_pow_self⟩
/-- Closure of `InTwoEXPSPACE ea` under set complement. -/
theorem InTwoEXPSPACE.compl {ea : α → List αΓ} {L : Set α} (h : InTwoEXPSPACE ea L) :
    InTwoEXPSPACE ea Lᶜ := let ⟨p, hp⟩ := h; ⟨p, hp.compl⟩
/-- Inclusion $\mathrm{2EXPSPACE} \subseteq \mathrm{N2EXPSPACE}$. -/
theorem InTwoEXPSPACE.inNTwoEXPSPACE {ea : α → List αΓ} {L : Set α} (h : InTwoEXPSPACE ea L) :
    InNTwoEXPSPACE ea L := let ⟨p, hp⟩ := h; ⟨p, hp.inStackNSPACE⟩

end WorkSpaceClasses

/-! ### 4. Logspace Transducers, Polynomial Output Bounds, Reductions, and Hardness -/

/-- Deterministic read-only-input multi-stack space-bounded transducer from alphabet `αΓ` to `βΓ`
with a write-only append-only output tape. -/
structure FinSpaceTransducer (αΓ : Type u) (βΓ : Type v) : Type (max u v) where
  /-- Number of finite control states. -/ numStates : ℕ
  /-- Number of Boolean work stacks. -/ numStacks : ℕ
  /-- Initial control state. -/ start : Fin numStates
  /-- Deterministic transition function (`none` halts; `some` updates state/head/stacks/output). -/
  step : Fin numStates → Option αΓ → (Fin numStacks → Option Bool) →
    Option (Fin numStates × SpaceDir × (Fin numStacks → SpaceStackOp) × Option βΓ)

namespace FinSpaceTransducer
section TransducerOps
variable {αΓ : Type u} {βΓ : Type v}

/-- Configuration of a read-only-input space transducer `T`. -/
@[ext] structure Cfg (T : FinSpaceTransducer αΓ βΓ) : Type v where
  /-- Current control state. -/ state : Fin T.numStates
  /-- Current read-only input head position (`0`-based; `xs.length` is the right endmarker). -/
  inPos : ℕ
  /-- Contents of the `T.numStacks` Boolean work stacks. -/ stks : Fin T.numStacks → List Bool
  /-- Reversed output stream accumulated on the write-only output tape. -/ outRev : List βΓ

/-- Decidable equality on transducer configurations `T.Cfg`. -/
instance instDecidableEqCfg [DecidableEq βΓ] (T : FinSpaceTransducer αΓ βΓ) :
    DecidableEq T.Cfg := fun c₁ c₂ ↦
  let _ : DecidableEq (Fin T.numStacks → List Bool) := Fintype.decidablePiFintype
  decidable_of_iff
    (c₁.state = c₂.state ∧ c₁.inPos = c₂.inPos ∧ c₁.stks = c₂.stks ∧ c₁.outRev = c₂.outRev)
    ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ Cfg.ext h₁ h₂ h₃ h₄, fun h ↦ by cases h; exact ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Initial configuration of `T`: start state, input head at `0`, empty stacks, empty output. -/
def initCfg (T : FinSpaceTransducer αΓ βΓ) : T.Cfg := ⟨T.start, 0, fun _ ↦ [], []⟩
lemma initCfg_def (T : FinSpaceTransducer αΓ βΓ) :
    T.initCfg = ⟨T.start, 0, fun _ ↦ [], []⟩ := by rfl
@[simp, grind =] lemma initCfg_state (T : FinSpaceTransducer αΓ βΓ) :
    T.initCfg.state = T.start := by rfl
@[simp, grind =] lemma initCfg_inPos (T : FinSpaceTransducer αΓ βΓ) : T.initCfg.inPos = 0 := by rfl
@[simp, grind =] lemma initCfg_stks (T : FinSpaceTransducer αΓ βΓ) (i : Fin T.numStacks) :
    T.initCfg.stks i = [] := by rfl
@[simp, grind =] lemma initCfg_outRev (T : FinSpaceTransducer αΓ βΓ) : T.initCfg.outRev = [] := by
  rfl

/-- Total work space (sum of Boolean stack lengths) used by transducer configuration `c`. -/
def Cfg.workSpace {T : FinSpaceTransducer αΓ βΓ} (c : T.Cfg) : ℕ :=
  ∑ i : Fin T.numStacks, (c.stks i).length
lemma Cfg.workSpace_def {T : FinSpaceTransducer αΓ βΓ} (c : T.Cfg) :
    c.workSpace = ∑ i : Fin T.numStacks, (c.stks i).length := by rfl
@[simp, grind =] lemma Cfg.workSpace_initCfg (T : FinSpaceTransducer αΓ βΓ) :
    T.initCfg.workSpace = 0 := by simp [Cfg.workSpace_def]

/-- Single-step configuration transition function of `T` on read-only input `xs`. -/
def stepCfg (T : FinSpaceTransducer αΓ βΓ) (xs : List αΓ) (c : T.Cfg) : Option T.Cfg :=
  (T.step c.state xs[c.inPos]? (fun i ↦ (c.stks i).head?)).map fun t ↦
    ⟨t.1, FinSpaceTM.movePos xs.length c.inPos t.2.1,
      fun i ↦ FinSpaceTM.applyStackOp (c.stks i) (t.2.2.1 i),
      Option.elim t.2.2.2 c.outRev (· :: c.outRev)⟩
lemma stepCfg_def (T : FinSpaceTransducer αΓ βΓ) (xs : List αΓ) (c : T.Cfg) : T.stepCfg xs c =
    (T.step c.state xs[c.inPos]? (fun i ↦ (c.stks i).head?)).map fun t ↦
      ⟨t.1, FinSpaceTM.movePos xs.length c.inPos t.2.1,
        fun i ↦ FinSpaceTM.applyStackOp (c.stks i) (t.2.2.1 i),
        Option.elim t.2.2.2 c.outRev (· :: c.outRev)⟩ := by rfl
@[simp, grind =] lemma stepCfg_apply (T : FinSpaceTransducer αΓ βΓ) (xs : List αΓ) (c : T.Cfg) :
    T.stepCfg xs c = (T.step c.state xs[c.inPos]? (fun i ↦ (c.stks i).head?)).map fun t ↦
      ⟨t.1, FinSpaceTM.movePos xs.length c.inPos t.2.1,
        fun i ↦ FinSpaceTM.applyStackOp (c.stks i) (t.2.2.1 i),
        Option.elim t.2.2.2 c.outRev (· :: c.outRev)⟩ := by rfl

/-- Forgetful projection of `T` to a `FinSpaceTM αΓ` tracking control state, input head, and
work stacks. -/
def toFinSpaceTM (T : FinSpaceTransducer αΓ βΓ) : FinSpaceTM αΓ where
  numStates := T.numStates; numStacks := T.numStacks; start := T.start; accept _ := true
  step q a h := match T.step q a h with | none => ∅ | some t => {(t.1, t.2.1, t.2.2.1)}
lemma toFinSpaceTM_def (T : FinSpaceTransducer αΓ βΓ) : T.toFinSpaceTM =
    { numStates := T.numStates, numStacks := T.numStacks, start := T.start, accept := fun _ ↦ true,
      step := fun q a h ↦ match T.step q a h with
        | none => ∅ | some t => {(t.1, t.2.1, t.2.2.1)} } := by rfl
@[simp, grind =] lemma toFinSpaceTM_numStates (T : FinSpaceTransducer αΓ βΓ) :
    T.toFinSpaceTM.numStates = T.numStates := by rfl
@[simp, grind =] lemma toFinSpaceTM_numStacks (T : FinSpaceTransducer αΓ βΓ) :
    T.toFinSpaceTM.numStacks = T.numStacks := by rfl

/-- Space-`s`-bounded halting output relation of transducer `T` on input `xs`. -/
def OutputsInSpace (T : FinSpaceTransducer αΓ βΓ) (xs : List αΓ) (ys : List βΓ) (s : ℕ) :
    Prop :=
  ∃ (t : ℕ) (c : T.Cfg), (fun o ↦ o.bind (T.stepCfg xs))^[t] (some T.initCfg) = some c ∧
    T.stepCfg xs c = none ∧ c.outRev.reverse = ys ∧
    ∀ k ≤ t, ∀ c', (fun o ↦ o.bind (T.stepCfg xs))^[k] (some T.initCfg) = some c' →
      c'.workSpace ≤ s
lemma outputsInSpace_def (T : FinSpaceTransducer αΓ βΓ) (xs : List αΓ) (ys : List βΓ) (s : ℕ) :
    T.OutputsInSpace xs ys s = (∃ (t : ℕ) (c : T.Cfg),
      (fun o ↦ o.bind (T.stepCfg xs))^[t] (some T.initCfg) = some c ∧ T.stepCfg xs c = none ∧
      c.outRev.reverse = ys ∧ ∀ k ≤ t, ∀ c',
        (fun o ↦ o.bind (T.stepCfg xs))^[k] (some T.initCfg) = some c' → c'.workSpace ≤ s) := by rfl
@[simp, grind =] lemma outputsInSpace_iff {T : FinSpaceTransducer αΓ βΓ} {xs : List αΓ}
    {ys : List βΓ} {s : ℕ} : T.OutputsInSpace xs ys s ↔ ∃ (t : ℕ) (c : T.Cfg),
      (fun o ↦ o.bind (T.stepCfg xs))^[t] (some T.initCfg) = some c ∧ T.stepCfg xs c = none ∧
      c.outRev.reverse = ys ∧ ∀ k ≤ t, ∀ c',
        (fun o ↦ o.bind (T.stepCfg xs))^[k] (some T.initCfg) = some c' → c'.workSpace ≤ s := Iff.rfl

/-- Monotone weakening of space bounds for `FinSpaceTransducer.OutputsInSpace`. -/
theorem OutputsInSpace.mono {T : FinSpaceTransducer αΓ βΓ} {xs : List αΓ} {ys : List βΓ}
    {s₁ s₂ : ℕ} (h : T.OutputsInSpace xs ys s₁) (hs : s₁ ≤ s₂) : T.OutputsInSpace xs ys s₂ :=
  let ⟨t, c, ht, hterm, hout, hspace⟩ := h
  ⟨t, c, ht, hterm, hout, fun k hk c' hc' ↦ (hspace k hk c' hc').trans hs⟩

private def workCfg {T : FinSpaceTransducer αΓ βΓ} (c : T.Cfg) : T.toFinSpaceTM.Cfg :=
  ⟨c.state, c.inPos, c.stks⟩

private def workStep (T : FinSpaceTransducer αΓ βΓ) (xs : List αΓ) (c : T.toFinSpaceTM.Cfg) :
    Option T.toFinSpaceTM.Cfg :=
  (T.step c.state xs[c.inPos]? (fun i ↦ (c.stks i).head?)).map fun t ↦
    ⟨t.1, FinSpaceTM.movePos xs.length c.inPos t.2.1,
      fun i ↦ FinSpaceTM.applyStackOp (c.stks i) (t.2.2.1 i)⟩

private lemma stepCfg_map_workCfg (T : FinSpaceTransducer αΓ βΓ) (xs : List αΓ) (c : T.Cfg) :
    (T.stepCfg xs c).map workCfg = workStep T xs (workCfg c) := by
  rw [stepCfg_apply]; dsimp only [workStep, workCfg]
  cases T.step c.state xs[c.inPos]? (fun i ↦ (c.stks i).head?) <;> rfl

private lemma iterate_workStep_eq (T : FinSpaceTransducer αΓ βΓ) (xs : List αΓ) {k : ℕ}
    {c : T.Cfg} (hk : (fun o ↦ o.bind (T.stepCfg xs))^[k] (some T.initCfg) = some c) :
    (fun o ↦ o.bind (workStep T xs))^[k] (some T.toFinSpaceTM.initCfg) = some (workCfg c) := by
  have hmap : ∀ (m : ℕ) (o : Option T.Cfg), ((fun u ↦ u.bind (T.stepCfg xs))^[m] o).map workCfg =
      (fun u ↦ u.bind (workStep T xs))^[m] (o.map workCfg) := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro o; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
      cases o with | none => rfl | some c₀ =>
        dsimp only [Option.map_some, Option.bind_some]; rw [stepCfg_map_workCfg]
  have hinit : workCfg T.initCfg = T.toFinSpaceTM.initCfg := rfl
  have h0 := (hmap k (some T.initCfg)).symm.trans (congrArg (Option.map workCfg) hk)
  rw [Option.map_some, hinit] at h0
  exact h0

private lemma iterate_bind_none_gen {γ : Type*} (f : γ → Option γ) :
    ∀ d, (fun o ↦ o.bind f)^[d] none = none
  | 0 => rfl | d + 1 => by rw [Function.iterate_succ_apply]; exact iterate_bind_none_gen f d

private lemma iterate_stepCfg_inv (T : FinSpaceTransducer αΓ βΓ) (xs : List αΓ) :
    ∀ (k : ℕ) (c : T.Cfg), (fun o ↦ o.bind (T.stepCfg xs))^[k] (some T.initCfg) = some c →
      c.inPos ≤ xs.length ∧ c.outRev.length ≤ k
  | 0, c, hc => by obtain rfl := Option.some.inj hc; simp
  | k + 1, c, hc => by
    rw [Function.iterate_succ_apply'] at hc
    rcases hk : (fun o ↦ o.bind (T.stepCfg xs))^[k] (some T.initCfg) with _ | ck
    · rw [hk] at hc; cases hc
    · rw [hk] at hc; obtain ⟨hin, hout⟩ := iterate_stepCfg_inv T xs k ck hk
      dsimp only [Option.bind_some] at hc; rw [stepCfg_apply] at hc
      rcases hs : T.step ck.state xs[ck.inPos]? (fun i ↦ (ck.stks i).head?) with _ | t
      · rw [hs] at hc; cases hc
      · rw [hs] at hc; obtain rfl := Option.some.inj hc
        refine ⟨FinSpaceTM.movePos_le hin t.2.1, ?_⟩
        cases hopt : t.2.2.2 with
        | none => simp only [hopt, Option.elim_none]; exact Nat.le_succ_of_le hout
        | some b => simp only [hopt, Option.elim_some, List.length_cons]; omega

/-- Configuration-counting pigeonhole bound on the halting runtime of a space-`s` transducer. -/
theorem steps_le_bound {T : FinSpaceTransducer αΓ βΓ} {xs : List αΓ} {s t : ℕ} {c : T.Cfg}
    (ht : (fun o ↦ o.bind (T.stepCfg xs))^[t] (some T.initCfg) = some c)
    (hterm : T.stepCfg xs c = none) (hspace : ∀ k ≤ t, ∀ c',
      (fun o ↦ o.bind (T.stepCfg xs))^[k] (some T.initCfg) = some c' → c'.workSpace ≤ s) :
    t + 1 ≤ T.numStates * (xs.length + 1) * (2 ^ (s + 1)) ^ T.numStacks := by
  have his : ∀ k ≤ t, ∃ z, (fun o ↦ o.bind (T.stepCfg xs))^[k] (some T.initCfg) = some z := by
    intro k hk; rcases h : (fun o ↦ o.bind (T.stepCfg xs))^[k] (some T.initCfg) with _ | z
    · exfalso; rw [show t = (t - k) + k by omega, Function.iterate_add_apply, h,
        iterate_bind_none_gen] at ht; cases ht
    · exact ⟨z, h⟩
  let hrun (i : Fin (t + 1)) := his i.1 (Nat.le_of_lt_succ i.2)
  let g : Fin (t + 1) → T.toFinSpaceTM.BoundedCfg xs.length s := fun i ↦
    ⟨workCfg (hrun i).choose, (iterate_stepCfg_inv T xs i.1 _ (hrun i).choose_spec).1,
      hspace i.1 (Nat.le_of_lt_succ i.2) _ (hrun i).choose_spec⟩
  have hginj : Function.Injective g := by
    intro i j hij; by_contra hne
    have hneq : ∀ {a b : Fin (t + 1)}, a.1 < b.1 → g a = g b → False := by
      intro a b hab heq; let d := b.1 - a.1; have hd : 1 ≤ d := by omega
      have ha_w := iterate_workStep_eq T xs (hrun a).choose_spec
      have hb_w : (fun o ↦ o.bind (workStep T xs))^[b.1] (some T.toFinSpaceTM.initCfg) =
          some (g a).cfg := by
        rw [congrArg FinSpaceTM.BoundedCfg.cfg heq]
        exact iterate_workStep_eq T xs (hrun b).choose_spec
      have hcycle : (fun o ↦ o.bind (workStep T xs))^[d] (some (g a).cfg) = some (g a).cfg := by
        rw [show b.1 = d + a.1 by omega, Function.iterate_add_apply, ha_w] at hb_w; exact hb_w
      have hmul : ∀ m, (fun o ↦ o.bind (workStep T xs))^[m * d] (some (g a).cfg) =
          some (g a).cfg := fun m ↦ by
        induction m with | zero => rw [Nat.zero_mul]; rfl | succ m ih =>
          rw [Nat.succ_mul, Function.iterate_add_apply, hcycle, ih]
      have ht1 : (fun o ↦ o.bind (workStep T xs))^[t + 1] (some T.toFinSpaceTM.initCfg) =
          none := by
        rw [Function.iterate_succ_apply', iterate_workStep_eq T xs ht]
        exact (stepCfg_map_workCfg T xs c).symm.trans (congrArg (Option.map workCfg) hterm)
      have hge : t + 1 ≤ (t + 1) * d + a.1 :=
        Nat.le_add_right_of_le (Nat.le_mul_of_pos_right _ hd)
      have hnone : (fun o ↦ o.bind (workStep T xs))^[((t + 1) * d + a.1)]
          (some T.toFinSpaceTM.initCfg) = none := by
        rw [show (t + 1) * d + a.1 = ((t + 1) * d + a.1 - (t + 1)) + (t + 1) by omega,
          Function.iterate_add_apply, ht1, iterate_bind_none_gen]
      rw [Function.iterate_add_apply, ha_w, hmul (t + 1)] at hnone; cases hnone
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hneq hlt hij
    · exact hneq hgt hij.symm
  simpa using (Fintype.card_le_of_injective g hginj).trans
    (FinSpaceTM.card_boundedCfg_le T.toFinSpaceTM xs.length s)

/-- Explicit output-length bound for any space-`s` bounded transducer run. -/
theorem out_length_le_bound {T : FinSpaceTransducer αΓ βΓ} {xs : List αΓ} {ys : List βΓ} {s : ℕ}
    (h : T.OutputsInSpace xs ys s) :
    ys.length ≤ T.numStates * (xs.length + 1) * (2 ^ (s + 1)) ^ T.numStacks := by
  rcases h with ⟨t, c, ht, hterm, rfl, hspace⟩
  exact (by simpa using (iterate_stepCfg_inv T xs t c ht).2 : c.outRev.reverse.length ≤ t).trans
    (Nat.le_of_succ_le (steps_le_bound ht hterm hspace))

end TransducerOps
end FinSpaceTransducer

section TransducerHardness
variable {α : Type u} {β : Type v} {αΓ : Type w} {βΓ : Type z}

/-- Deterministic work-space-$S$ function computability via `FinSpaceTransducer`. -/
def ComputableInWorkSpace (ea : α → List αΓ) (eb : β → List βΓ) (S : ℕ → ℕ) (f : α → β) : Prop :=
  ∃ T : FinSpaceTransducer αΓ βΓ, ∀ x, T.OutputsInSpace (ea x) (eb (f x)) (S (ea x).length)
lemma computableInWorkSpace_def (ea : α → List αΓ) (eb : β → List βΓ) (S : ℕ → ℕ) (f : α → β) :
    ComputableInWorkSpace ea eb S f = (∃ T : FinSpaceTransducer αΓ βΓ,
      ∀ x, T.OutputsInSpace (ea x) (eb (f x)) (S (ea x).length)) := by rfl
@[simp, grind =] lemma computableInWorkSpace_iff {ea : α → List αΓ} {eb : β → List βΓ}
    {S : ℕ → ℕ} {f : α → β} : ComputableInWorkSpace ea eb S f ↔ ∃ T : FinSpaceTransducer αΓ βΓ,
      ∀ x, T.OutputsInSpace (ea x) (eb (f x)) (S (ea x).length) := Iff.rfl
/-- Monotone weakening of space bounds for `ComputableInWorkSpace`. -/
theorem ComputableInWorkSpace.mono {ea : α → List αΓ} {eb : β → List βΓ} {S₁ S₂ : ℕ → ℕ}
    {f : α → β} (h : ComputableInWorkSpace ea eb S₁ f) (hS : ∀ n, S₁ n ≤ S₂ n) :
    ComputableInWorkSpace ea eb S₂ f := let ⟨T, hT⟩ := h; ⟨T, fun x ↦ (hT x).mono (hS _)⟩

/-- Deterministic logarithmic work-space function computability ($\mathrm{FL}$). -/
def ComputableInLogSpace (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) : Prop :=
  ∃ C : ℕ, ComputableInWorkSpace ea eb (fun n ↦ C * (Nat.log 2 (n + 2) + 1)) f
lemma computableInLogSpace_def (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    ComputableInLogSpace ea eb f =
      (∃ C : ℕ, ComputableInWorkSpace ea eb (fun n ↦ C * (Nat.log 2 (n + 2) + 1)) f) := by rfl
@[simp, grind =] lemma computableInLogSpace_iff {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} :
    ComputableInLogSpace ea eb f ↔
      ∃ C : ℕ, ComputableInWorkSpace ea eb (fun n ↦ C * (Nat.log 2 (n + 2) + 1)) f := Iff.rfl

/-- Logspace many-one reducibility ($L_1 \le^L_m L_2$). -/
def LogSpaceManyOneReducible (ea : α → List αΓ) (eb : β → List βΓ) (L₁ : Set α) (L₂ : Set β) :
    Prop := ∃ f : α → β, ComputableInLogSpace ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂
lemma logSpaceManyOneReducible_def (ea : α → List αΓ) (eb : β → List βΓ)
    (L₁ : Set α) (L₂ : Set β) : LogSpaceManyOneReducible ea eb L₁ L₂ =
      (∃ f : α → β, ComputableInLogSpace ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂) := by rfl
@[simp, grind =] lemma logSpaceManyOneReducible_iff {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} : LogSpaceManyOneReducible ea eb L₁ L₂ ↔
      ∃ f : α → β, ComputableInLogSpace ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂ := Iff.rfl

/-- $\mathrm{NL}$-hardness under logspace many-one reductions. -/
def IsNLHard (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ L' : Set α, InNL ea L' → LogSpaceManyOneReducible ea ea L' L
lemma isNLHard_def (ea : α → List αΓ) (L : Set α) :
    IsNLHard ea L = (∀ L' : Set α, InNL ea L' → LogSpaceManyOneReducible ea ea L' L) := by rfl
@[simp, grind =] lemma isNLHard_iff {ea : α → List αΓ} {L : Set α} :
    IsNLHard ea L ↔ ∀ L' : Set α, InNL ea L' → LogSpaceManyOneReducible ea ea L' L := Iff.rfl

/-- $\mathrm{NL}$-completeness under logspace many-one reductions. -/
def IsNLComplete (ea : α → List αΓ) (L : Set α) : Prop := InNL ea L ∧ IsNLHard ea L
lemma isNLComplete_def (ea : α → List αΓ) (L : Set α) :
    IsNLComplete ea L = (InNL ea L ∧ IsNLHard ea L) := by rfl
@[simp, grind =] lemma isNLComplete_iff {ea : α → List αΓ} {L : Set α} :
    IsNLComplete ea L ↔ InNL ea L ∧ IsNLHard ea L := Iff.rfl

/-- $\mathrm{EXPSPACE}$-hardness under logspace many-one reductions. -/
def IsExpSpaceHardLog (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ L' : Set α, InWorkEXPSPACE ea L' → LogSpaceManyOneReducible ea ea L' L
lemma isExpSpaceHardLog_def (ea : α → List αΓ) (L : Set α) : IsExpSpaceHardLog ea L =
    (∀ L' : Set α, InWorkEXPSPACE ea L' → LogSpaceManyOneReducible ea ea L' L) := by rfl
@[simp, grind =] lemma isExpSpaceHardLog_iff {ea : α → List αΓ} {L : Set α} :
    IsExpSpaceHardLog ea L ↔
      ∀ L' : Set α, InWorkEXPSPACE ea L' → LogSpaceManyOneReducible ea ea L' L := Iff.rfl

/-- $\mathrm{EXPSPACE}$-completeness under logspace many-one reductions. -/
def IsExpSpaceCompleteLog (ea : α → List αΓ) (L : Set α) : Prop :=
  InWorkEXPSPACE ea L ∧ IsExpSpaceHardLog ea L
lemma isExpSpaceCompleteLog_def (ea : α → List αΓ) (L : Set α) :
    IsExpSpaceCompleteLog ea L = (InWorkEXPSPACE ea L ∧ IsExpSpaceHardLog ea L) := by rfl
@[simp, grind =] lemma isExpSpaceCompleteLog_iff {ea : α → List αΓ} {L : Set α} :
    IsExpSpaceCompleteLog ea L ↔ InWorkEXPSPACE ea L ∧ IsExpSpaceHardLog ea L := Iff.rfl

end TransducerHardness

section ExpSpacePolyHardness
variable {α αΓ : Type}

/-- $\mathrm{EXPSPACE}$-hardness under polynomial-time many-one reductions. -/
def IsExpSpaceHard (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ L' : Set α, InWorkEXPSPACE ea L' → PolyTimeManyOneReducible ea ea L' L
lemma isExpSpaceHard_def (ea : α → List αΓ) (L : Set α) : IsExpSpaceHard ea L =
    (∀ L' : Set α, InWorkEXPSPACE ea L' → PolyTimeManyOneReducible ea ea L' L) := by rfl
@[simp, grind =] lemma isExpSpaceHard_iff {ea : α → List αΓ} {L : Set α} :
    IsExpSpaceHard ea L ↔
      ∀ L' : Set α, InWorkEXPSPACE ea L' → PolyTimeManyOneReducible ea ea L' L := Iff.rfl

/-- $\mathrm{EXPSPACE}$-completeness under polynomial-time many-one reductions. -/
def IsExpSpaceComplete (ea : α → List αΓ) (L : Set α) : Prop :=
  InWorkEXPSPACE ea L ∧ IsExpSpaceHard ea L
lemma isExpSpaceComplete_def (ea : α → List αΓ) (L : Set α) :
    IsExpSpaceComplete ea L = (InWorkEXPSPACE ea L ∧ IsExpSpaceHard ea L) := by rfl
@[simp, grind =] lemma isExpSpaceComplete_iff {ea : α → List αΓ} {L : Set α} :
    IsExpSpaceComplete ea L ↔ InWorkEXPSPACE ea L ∧ IsExpSpaceHard ea L := Iff.rfl

end ExpSpacePolyHardness

section TransducerTheorems

private def idTransducer (αΓ : Type v) : FinSpaceTransducer αΓ αΓ where
  numStates := 1; numStacks := 0; start := 0
  step _ a _ := a.map fun ch ↦ (0, .right, Fin.elim0, some ch)
private lemma idTransducer_numStacks (αΓ : Type v) : (idTransducer αΓ).numStacks = 0 := by rfl

private lemma idTransducer_outputs {αΓ : Type v} (xs : List αΓ) (s : ℕ) :
    (idTransducer αΓ).OutputsInSpace xs xs s := by
  let T := idTransducer αΓ
  have hstks : ∀ i : Fin T.numStacks, False :=
    fun i ↦ Fin.elim0 (Fin.cast (idTransducer_numStacks αΓ) i)
  have hrun : ∀ (u pref : List αΓ), xs = pref ++ u →
      (fun o ↦ o.bind (T.stepCfg xs))^[u.length]
        (some ⟨T.start, pref.length, fun i ↦ (hstks i).elim, pref.reverse⟩) =
        some ⟨T.start, xs.length, fun i ↦ (hstks i).elim, xs.reverse⟩ := fun u ↦ by
    induction u with
    | nil => intro pref hpref; simp [hpref]
    | cons a u ih =>
      intro pref hpref; rw [List.length_cons, Function.iterate_succ_apply]
      have hget : xs[pref.length]? = some a := by simp [hpref]
      have hmin : min (pref.length + 1) xs.length = pref.length + 1 :=
        Nat.min_eq_left (by rw [hpref]; simp)
      have hst : T.stepCfg xs ⟨T.start, pref.length, fun i ↦ (hstks i).elim, pref.reverse⟩ =
          some ⟨T.start, (pref ++ [a]).length, fun i ↦ (hstks i).elim, (pref ++ [a]).reverse⟩ := by
        simp only [FinSpaceTransducer.stepCfg_apply, T, idTransducer, hget, Option.map_some]
        exact congrArg some (FinSpaceTransducer.Cfg.ext rfl (by simp [hmin])
          (funext fun i ↦ (hstks i).elim) (by simp))
      dsimp only [Option.bind_some]; rw [hst]
      exact ih (pref ++ [a]) (by simpa [List.append_assoc] using hpref)
  have hinit : T.initCfg = ⟨T.start, 0, fun i ↦ (hstks i).elim, []⟩ :=
    FinSpaceTransducer.Cfg.ext rfl rfl (funext fun i ↦ (hstks i).elim) rfl
  refine ⟨xs.length, ⟨T.start, xs.length, fun i ↦ (hstks i).elim, xs.reverse⟩,
    by rw [hinit]; exact hrun xs [] rfl,
    by simp [FinSpaceTransducer.stepCfg_apply, T, idTransducer],
    by simp, fun _ _ c' _ ↦ by
      rw [FinSpaceTransducer.Cfg.workSpace_def, Finset.sum_eq_zero (fun i _ ↦ (hstks i).elim)]
      exact Nat.zero_le _⟩

/-- The identity map is computable in arbitrary work space `S`. -/
theorem computableInWorkSpace_id {α : Type u} {αΓ : Type v} (ea : α → List αΓ) (S : ℕ → ℕ) :
    ComputableInWorkSpace ea ea S id := ⟨idTransducer αΓ, fun x ↦ idTransducer_outputs (ea x) _⟩
/-- The identity map is computable in logarithmic work space. -/
theorem computableInLogSpace_id {α : Type u} {αΓ : Type v} (ea : α → List αΓ) :
    ComputableInLogSpace ea ea id := ⟨0, computableInWorkSpace_id ea _⟩

private def constTransducer (αΓ : Type w) {βΓ : Type z} (ys : List βΓ) :
    FinSpaceTransducer αΓ βΓ where
  numStates := ys.length + 1; numStacks := 0; start := 0
  step q _ _ := Fin.lastCases none (fun i ↦ some (i.succ, .stay, Fin.elim0, some ys[i.1])) q
private lemma constTransducer_numStates (αΓ : Type w) {βΓ : Type z} (ys : List βΓ) :
    (constTransducer αΓ ys).numStates = ys.length + 1 := by rfl
private lemma constTransducer_numStacks (αΓ : Type w) {βΓ : Type z} (ys : List βΓ) :
    (constTransducer αΓ ys).numStacks = 0 := by rfl

private lemma constTransducer_outputs {αΓ : Type w} {βΓ : Type z}
    (xs : List αΓ) (ys : List βΓ) (s : ℕ) : (constTransducer αΓ ys).OutputsInSpace xs ys s := by
  let T := constTransducer αΓ ys
  have hstks : ∀ i : Fin T.numStacks, False :=
    fun i ↦ Fin.elim0 (Fin.cast (constTransducer_numStacks αΓ ys) i)
  let mkQ (k : ℕ) (hk : k < ys.length + 1) : Fin T.numStates :=
    Fin.cast (constTransducer_numStates αΓ ys).symm ⟨k, hk⟩
  have hrun : ∀ (d k : ℕ) (hk : k + d = ys.length),
      (fun o ↦ o.bind (T.stepCfg xs))^[d]
        (some ⟨mkQ k (by omega), 0, fun i ↦ (hstks i).elim, (ys.take k).reverse⟩) =
        some ⟨mkQ ys.length (by omega), 0, fun i ↦ (hstks i).elim, ys.reverse⟩ := fun d ↦ by
    induction d with
    | zero => intro k hk; obtain rfl : k = ys.length := by omega
              simp only [Function.iterate_zero, id_eq, List.take_length]
    | succ d ih =>
      intro k hk; rw [Function.iterate_succ_apply]
      have hst : T.stepCfg xs
          ⟨mkQ k (by omega), 0, fun i ↦ (hstks i).elim, (ys.take k).reverse⟩ =
          some ⟨mkQ (k + 1) (by omega), 0, fun i ↦ (hstks i).elim,
            (ys.take (k + 1)).reverse⟩ := by
        simp only [FinSpaceTransducer.stepCfg_apply, T, constTransducer, mkQ]
        change Option.map _ (Fin.lastCases none _ (Fin.castSucc ⟨k, by omega⟩)) = _
        rw [Fin.lastCases_castSucc, Option.map_some]
        refine congrArg some (FinSpaceTransducer.Cfg.ext (by ext; rfl) rfl
          (funext fun i ↦ (hstks i).elim) ?_)
        rw [List.take_succ_eq_append_getElem (by omega : k < ys.length), List.reverse_append,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]; rfl
      dsimp only [Option.bind_some]; rw [hst]; exact ih (k + 1) (by omega)
  have hinit : T.initCfg = ⟨mkQ 0 (by omega), 0, fun i ↦ (hstks i).elim, []⟩ :=
    FinSpaceTransducer.Cfg.ext (by ext; rfl) rfl (funext fun i ↦ (hstks i).elim) rfl
  refine ⟨ys.length, ⟨mkQ ys.length (by omega), 0, fun i ↦ (hstks i).elim, ys.reverse⟩,
    by rw [hinit]; exact hrun ys.length 0 (by omega), ?_, by simp, fun _ _ _ _ ↦ by
      rw [FinSpaceTransducer.Cfg.workSpace_def, Finset.sum_eq_zero (fun i _ ↦ (hstks i).elim)]
      exact Nat.zero_le _⟩
  simp only [FinSpaceTransducer.stepCfg_apply, T, constTransducer, mkQ]
  change Option.map _ (Fin.lastCases none _ (Fin.last ys.length)) = none
  rw [Fin.lastCases_last]; rfl

/-- Every constant map is computable in logarithmic work space. -/
theorem computableInLogSpace_const {α : Type u} {β : Type v} {αΓ : Type w} {βΓ : Type z}
    (ea : α → List αΓ) (eb : β → List βΓ) (y : β) : ComputableInLogSpace ea eb (fun _ ↦ y) :=
  ⟨0, constTransducer αΓ (eb y), fun x ↦ constTransducer_outputs (ea x) (eb y) _⟩

/-- Every logspace-computable function has polynomial output length. -/
theorem ComputableInLogSpace.exists_poly_output_length {α : Type u} {β : Type v}
    {αΓ : Type w} {βΓ : Type z} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (hf : ComputableInLogSpace ea eb f) :
    ∃ p : Polynomial ℕ, ∀ x, (eb (f x)).length ≤ p.eval (ea x).length := by
  rcases hf with ⟨C, T, hT⟩
  refine ⟨Polynomial.C (T.numStates * 2 ^ ((C + 1) * T.numStacks)) *
    (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 2) ^ (C * T.numStacks),
    fun x ↦ ?_⟩
  let n := (ea x).length
  have hlog : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hpow : 2 ^ (C * (Nat.log 2 (n + 2) + 1) + 1) ≤ (n + 2) ^ C * 2 ^ (C + 1) := by
    rw [mul_add, mul_one, add_assoc, pow_add, mul_comm C, pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlog C)
  have hpowk : (2 ^ (C * (Nat.log 2 (n + 2) + 1) + 1)) ^ T.numStacks ≤
      (n + 2) ^ (C * T.numStacks) * 2 ^ ((C + 1) * T.numStacks) := by
    calc (2 ^ (C * (Nat.log 2 (n + 2) + 1) + 1)) ^ T.numStacks
        ≤ ((n + 2) ^ C * 2 ^ (C + 1)) ^ T.numStacks := Nat.pow_le_pow_left hpow _
      _ = (n + 2) ^ (C * T.numStacks) * 2 ^ ((C + 1) * T.numStacks) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
  calc (eb (f x)).length
      ≤ T.numStates * (n + 1) * (2 ^ (C * (Nat.log 2 (n + 2) + 1) + 1)) ^ T.numStacks :=
        FinSpaceTransducer.out_length_le_bound (hT x)
    _ ≤ T.numStates * (n + 1) * ((n + 2) ^ (C * T.numStacks) * 2 ^ ((C + 1) * T.numStacks)) :=
        Nat.mul_le_mul_left _ hpowk
    _ = _ := by
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_pow, n]; ac_rfl

/-- Reflexivity of logspace many-one reducibility. -/
theorem LogSpaceManyOneReducible.refl {α : Type u} {αΓ : Type v} (ea : α → List αΓ) (L : Set α) :
    LogSpaceManyOneReducible ea ea L L := ⟨id, computableInLogSpace_id ea, fun _ ↦ Iff.rfl⟩

private lemma nonempty_and_ne_univ_of_reduces {α : Type u} [Nonempty α] {L : Set α}
    (huniv : ∃ f : α → α, ∀ x, x ∈ (Set.univ : Set α) ↔ f x ∈ L)
    (hempty : ∃ g : α → α, ∀ x, x ∈ (∅ : Set α) ↔ g x ∈ L) : L.Nonempty ∧ L ≠ Set.univ := by
  obtain ⟨x₀⟩ := ‹Nonempty α›; rcases huniv with ⟨f, hf⟩; rcases hempty with ⟨g, hg⟩
  exact ⟨⟨f x₀, (hf x₀).mp (Set.mem_univ _)⟩, fun huniv ↦ (hg x₀).mpr (huniv ▸ Set.mem_univ _)⟩

/-- Any `IsNLHard` set over a nonempty domain is nonempty and proper. -/
theorem IsNLHard.nonempty_and_ne_univ {α : Type u} {αΓ : Type v} [Nonempty α]
    {ea : α → List αΓ} {L : Set α} (h : IsNLHard ea L) : L.Nonempty ∧ L ≠ Set.univ :=
  let ⟨f, _, hf⟩ := h Set.univ (InNL.univ ea); let ⟨g, _, hg⟩ := h ∅ (InNL.empty ea)
  nonempty_and_ne_univ_of_reduces ⟨f, hf⟩ ⟨g, hg⟩
/-- Upward transfer of `IsExpSpaceHard` along polynomial-time many-one reductions. -/
theorem IsExpSpaceHard.of_manyOneReducible {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : IsExpSpaceHard ea L₁) (hred : PolyTimeManyOneReducible ea ea L₁ L₂) :
    IsExpSpaceHard ea L₂ := fun L' hL' ↦ (h₁ L' hL').trans hred
/-- Upward transfer of `IsExpSpaceComplete` along polynomial-time many-one reductions. -/
theorem IsExpSpaceComplete.of_manyOneReducible {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : IsExpSpaceComplete ea L₁) (h₂ : InWorkEXPSPACE ea L₂)
    (hred : PolyTimeManyOneReducible ea ea L₁ L₂) : IsExpSpaceComplete ea L₂ :=
  ⟨h₂, h₁.2.of_manyOneReducible hred⟩
/-- Any `IsExpSpaceHard` set over a nonempty domain is nonempty and proper. -/
theorem IsExpSpaceHard.nonempty_and_ne_univ {α αΓ : Type} [Nonempty α] {ea : α → List αΓ}
    {L : Set α} (h : IsExpSpaceHard ea L) : L.Nonempty ∧ L ≠ Set.univ :=
  let ⟨f, _, hf⟩ := polyTimeManyOneReducible_iff.mp (h Set.univ (InWorkEXPSPACE.univ ea))
  let ⟨g, _, hg⟩ := polyTimeManyOneReducible_iff.mp (h ∅ (InWorkEXPSPACE.empty ea))
  nonempty_and_ne_univ_of_reduces ⟨f, hf⟩ ⟨g, hg⟩
/-- Any `IsExpSpaceHardLog` set over a nonempty domain is nonempty and proper. -/
theorem IsExpSpaceHardLog.nonempty_and_ne_univ {α : Type u} {αΓ : Type v} [Nonempty α]
    {ea : α → List αΓ} {L : Set α} (h : IsExpSpaceHardLog ea L) : L.Nonempty ∧ L ≠ Set.univ :=
  let ⟨f, _, hf⟩ := h Set.univ (InWorkEXPSPACE.univ ea)
  let ⟨g, _, hg⟩ := h ∅ (InWorkEXPSPACE.empty ea)
  nonempty_and_ne_univ_of_reduces ⟨f, hf⟩ ⟨g, hg⟩

end TransducerTheorems

end Computability
