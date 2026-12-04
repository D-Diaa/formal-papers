module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.WordRAM.Compile

import CslibFrontier.Computability.WordRAM.MapOp
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Enumeration RAMs and Polynomial-Delay Enumeration Complexity

Develops the unit-cost arithmetic random-access machine with block `output` instructions
(`EnumInstr`, `EnumProgram`), timestamped operational semantics (`RunsEnum`, `HaltsEnum`),
structured stepper compilation (`stepperProgram`), even/odd memory subroutine isolation
(`Code.onEvenMem`), and the enumeration complexity classes `EnumP`, `DelayP`, and `IncP` under
standard Lean axioms.

## Main definitions

* `PaperLib.Complexity.EnumInstr`, `PaperLib.Complexity.EnumProgram`: instructions and flat
  programs extending `Cslib.WordRAM` with `output ptr len`.
* `PaperLib.Complexity.readSlice`, `PaperLib.Complexity.stepEnum`, `PaperLib.Complexity.RunsEnum`,
  `PaperLib.Complexity.HaltsEnum`: memory slice readout, single-step semantics, and multi-step runs
  recording `(timestamp, solution)` output events.
* `PaperLib.Complexity.MeetsDelay`, `PaperLib.Complexity.MeetsIncDelay`: worst-case delay (allowing
  polynomial precomputation) and incremental delay predicates on output timestamps.
* `PaperLib.Complexity.stepperProgram`: compiles structured initialization and next-solution
  programs `(initCode, nextCode)` into a complete `EnumProgram`.
* `PaperLib.Complexity.evenView`, `PaperLib.Complexity.Code.onEvenMem`: executes any arithmetic
  `WordRAM.Code` subroutine solely on even memory cells while leaving all odd memory cells intact.
* `PaperLib.Complexity.EnumP`, `PaperLib.Complexity.DelayP`, `PaperLib.Complexity.IncP`,
  `PaperLib.Complexity.SolvesInDelayO`: enumeration complexity classes and asymptotic RAM delay.

## Main results

* `PaperLib.Complexity.RunsEnum.trans`, `PaperLib.Complexity.Exec.runsEnum`: composition of
  enumeration runs and embedding of silent structured `WordRAM` executions.
* `PaperLib.Complexity.haltsEnum_stepperProgram`: general delay certificate for structured
  `(initCode, nextCode)` enumeration steppers.
* `PaperLib.Complexity.ExecWithin.onEvenMem`: bounded-time correctness and odd-memory preservation
  for `Code.onEvenMem`.
* `PaperLib.Complexity.EnumP.finite`: every problem in `EnumP` has finite solution sets.
* `PaperLib.Complexity.DelayP_subset_IncP`: `DelayP encIn encSol ⊆ IncP encIn encSol`.

## References

* D. S. Johnson, M. Yannakakis, and C. H. Papadimitriou, *On generating all maximal independent
  sets*, Information Processing Letters **27**(3) (1988), 119–123,
  `doi:10.1016/0020-0190(88)90065-8`.
* S. A. Cook and R. A. Reckhow, *Time bounded random access machines*, Journal of Computer and
  System Sciences **7**(4) (1973), 354–375, `doi:10.1016/S0022-0000(73)80029-7`.
* Y. Strozecki, *Enumeration complexity and matroid decomposition*, PhD thesis, Université Paris
  Diderot – Paris 7 (2010).

## Tags

enumeration complexity, DelayP, IncP, EnumP, word RAM, polynomial delay
-/

public section

namespace PaperLib.Complexity

open Cslib
open Cslib.WordRAM

/-! ### 1. Enumeration RAM Instructions and Timestamped Runs -/

/-- Instructions of an Enumeration RAM over basis `B` and `r` registers: standard `WordRAM` data
instructions, jumps, branches, halting, plus `output ptr len` emitting `regs len` words starting at
address `regs ptr`. -/
inductive EnumInstr (B : Basis) (r : ℕ) where
  /-- Execute a data instruction and advance `pc` by `1`. -/
  | op (o : Op B r)
  /-- Jump unconditionally to instruction index `t`. -/
  | jump (t : ℕ)
  /-- Jump to `t` if condition `c` holds, and advance `pc` by `1` otherwise. -/
  | branch (c : Cond r) (t : ℕ)
  /-- Emit the memory slice `[mem (regs ptr), …, mem (regs ptr + regs len - 1)]` and advance `pc`
  by `1`. -/
  | output (ptr len : Fin r)
  /-- Halt the enumeration run. -/
  | halt
  deriving DecidableEq

/-- A flat Enumeration RAM program over basis `B` and `r` registers. -/
abbrev EnumProgram (B : Basis) (r : ℕ) := List (EnumInstr B r)

/-- Read `len` consecutive words from `mem` starting at `base`. -/
@[expose]
def readSlice (mem : ℕ → ℕ) (base len : ℕ) : List ℕ :=
  (List.range len).map fun i ↦ mem (base + i)

@[simp]
theorem length_readSlice (mem : ℕ → ℕ) (base len : ℕ) :
    (readSlice mem base len).length = len := by
  simp [readSlice]

theorem getElem_readSlice (mem : ℕ → ℕ) (base len i : ℕ) (hi : i < len) :
    (readSlice mem base len)[i]'(by simp [hi]) = mem (base + i) := by
  simp [readSlice]

/-- Outcome of one step of an `EnumProgram`: continue to a new state (optionally emitting a word
slice), halt, or fault. -/
inductive EnumOutcome (r : ℕ) where
  /-- Continue in state `s`, emitting `some sol` on `output` or `none` on silent steps. -/
  | next (s : State r) (emitted : Option (List ℕ))
  /-- Halt execution. -/
  | halt
  /-- Fault on invalid PC or word overflow. -/
  | fault

/-- Execute one instruction of `p` at word width `w` from state `s`. -/
def stepEnum {B : Basis} {r : ℕ} (w : ℕ) (p : EnumProgram B r) (s : State r) : EnumOutcome r :=
  match p[s.pc]? with
  | none => .fault
  | some (.op o) =>
    match o.eval w s.data with
    | some x => .next ⟨s.pc + 1, x⟩ none
    | none => .fault
  | some (.jump t) => .next ⟨t, s.data⟩ none
  | some (.branch c t) => .next ⟨if c.Holds s.data then t else s.pc + 1, s.data⟩ none
  | some (.output ptr len) =>
    .next ⟨s.pc + 1, s.data⟩ (some (readSlice s.data.mem (s.data.regs ptr) (s.data.regs len)))
  | some .halt => .halt

/-- `RunsEnum w p s t m ev`: running `p` at word width `w` from `s` reaches `t` in `m` steps
without halting or faulting, emitting `(timestamp, slice)` events `ev` (measured in steps from the
start of the run). -/
inductive RunsEnum {B : Basis} {r : ℕ} (w : ℕ) (p : EnumProgram B r) :
    State r → State r → ℕ → List (ℕ × List ℕ) → Prop where
  /-- Zero steps emit nothing. -/
  | refl (s : State r) : RunsEnum w p s s 0 []
  /-- Append one silent step. -/
  | step_silent {s t u : State r} {m : ℕ} {ev : List (ℕ × List ℕ)} :
      RunsEnum w p s t m ev → stepEnum w p t = .next u none →
      RunsEnum w p s u (m + 1) ev
  /-- Append one `output` step at timestamp `m + 1`. -/
  | step_output {s t u : State r} {m : ℕ} {ev : List (ℕ × List ℕ)} {sol : List ℕ} :
      RunsEnum w p s t m ev → stepEnum w p t = .next u (some sol) →
      RunsEnum w p s u (m + 1) (ev ++ [(m + 1, sol)])

/-- Concatenate two `RunsEnum` segments, shifting the timestamps of the second segment by `m₁`. -/
theorem RunsEnum.trans {B : Basis} {r w : ℕ} {p : EnumProgram B r}
    {s t u : State r} {m₁ m₂ : ℕ} {ev₁ ev₂ : List (ℕ × List ℕ)}
    (h₁ : RunsEnum w p s t m₁ ev₁) (h₂ : RunsEnum w p t u m₂ ev₂) :
    RunsEnum w p s u (m₁ + m₂) (ev₁ ++ ev₂.map fun e ↦ (m₁ + e.1, e.2)) := by
  induction h₂ with
  | refl => simpa using h₁
  | step_silent _ hstep ih =>
    simpa [Nat.add_assoc] using RunsEnum.step_silent ih hstep
  | @step_output _ u' m₂' ev₂' sol _ hstep ih =>
    have hstep' := RunsEnum.step_output ih hstep
    simpa [Nat.add_assoc, List.append_assoc] using hstep'

/-- `HaltsEnum w p s totalSteps ev`: running `p` at word width `w` from `s` halts cleanly after
`totalSteps` instructions (counting the final `halt`) having emitted `ev`. -/
@[expose]
def HaltsEnum {B : Basis} {r : ℕ} (w : ℕ) (p : EnumProgram B r) (s : State r)
    (totalSteps : ℕ) (ev : List (ℕ × List ℕ)) : Prop :=
  ∃ t m, RunsEnum w p s t m ev ∧ stepEnum w p t = .halt ∧ totalSteps = m + 1

/-! ### 2. Delay and Incremental-Delay Bounds -/

/-- Worst-case delay specification on strictly increasing output timestamps `ts` and total runtime
`totalSteps`, allowing `pre` instructions of initial setup before the first delay window:
* if `ts = []`, `totalSteps ≤ pre + delay`;
* if `ts = [t₀, …, t_{N-1}]`, then `t₀ ≤ pre + delay`, `t_{i+1} - t_i ≤ delay` for all
  `i + 1 < ts.length`, and `totalSteps - t_{N-1} ≤ delay`. -/
@[expose]
def MeetsDelay (pre delay totalSteps : ℕ) (ts : List ℕ) : Prop :=
  match ts with
  | [] => totalSteps ≤ pre + delay
  | t₀ :: rest =>
    t₀ ≤ pre + delay ∧
      (∀ i (hi : i + 1 < (t₀ :: rest).length),
        (t₀ :: rest)[i + 1] - (t₀ :: rest)[i] ≤ delay) ∧
      totalSteps - (t₀ :: rest).getLast (List.cons_ne_nil _ _) ≤ delay

/-- Monotonicity of `MeetsDelay` in `pre` and `delay`. -/
theorem MeetsDelay.mono {pre pre' delay delay' totalSteps : ℕ} {ts : List ℕ}
    (h : MeetsDelay pre delay totalSteps ts) (hpre : pre ≤ pre') (hdel : delay ≤ delay') :
    MeetsDelay pre' delay' totalSteps ts := by
  cases ts with
  | nil => exact h.trans (Nat.add_le_add hpre hdel)
  | cons t₀ rest =>
    obtain ⟨h₀, hmid, hlast⟩ := h
    exact ⟨h₀.trans (Nat.add_le_add hpre hdel),
      fun i hi ↦ (hmid i hi).trans hdel, hlast.trans hdel⟩

/-- Incremental-delay specification on output timestamps `ts` and total runtime `totalSteps`: after
`k` solutions have already been emitted, the time until the `(k + 1)`-st output (or `halt`) is at
most `incDelay k`. -/
@[expose]
def MeetsIncDelay (incDelay : ℕ → ℕ) (totalSteps : ℕ) (ts : List ℕ) : Prop :=
  match ts with
  | [] => totalSteps ≤ incDelay 0
  | t₀ :: rest =>
    t₀ ≤ incDelay 0 ∧
      (∀ i (hi : i + 1 < (t₀ :: rest).length),
        (t₀ :: rest)[i + 1] - (t₀ :: rest)[i] ≤ incDelay (i + 1)) ∧
      totalSteps - (t₀ :: rest).getLast (List.cons_ne_nil _ _) ≤ incDelay (t₀ :: rest).length

/-- Every run meeting `MeetsDelay pre delay` meets constant incremental delay `pre + delay`. -/
theorem MeetsDelay.meetsIncDelay {pre delay totalSteps : ℕ} {ts : List ℕ}
    (h : MeetsDelay pre delay totalSteps ts) :
    MeetsIncDelay (fun _ ↦ pre + delay) totalSteps ts := by
  cases ts with
  | nil => exact h
  | cons t₀ rest =>
    obtain ⟨h₀, hmid, hlast⟩ := h
    exact ⟨h₀, fun i hi ↦ (hmid i hi).trans (Nat.le_add_left _ _),
      hlast.trans (Nat.le_add_left _ _)⟩

/-! ### 3. Embedding Silent WordRAM Code and Compiling Structured Steppers -/

/-- Lift a standard `Cslib.WordRAM.Instr` into `EnumInstr` (mapping `.rand` to a self-jump unused
by deterministic `Exec` code). -/
def liftInstr {B : Basis} {r : ℕ} : Instr B r → EnumInstr B r
  | .op o => .op o
  | .jump t => .jump t
  | .branch c t => .branch c t
  | .halt _ => .halt
  | .rand _ _ => .jump 0

private def lowerInstr {B : Basis} {r : ℕ} (dflt : Fin r) : EnumInstr B r → Instr B r
  | .op o => .op o
  | .jump t => .jump t
  | .branch c t => .branch c t
  | .output _ _ => .rand dflt dflt
  | .halt => .halt dflt

private theorem assemble_not_mem_halt {B : Basis} {r : ℕ} (c : Code B r) (pc : ℕ) (idx : Fin r) :
    Instr.halt idx ∉ c.assemble pc := by
  induction c generalizing pc with
  | op _ => simp [Code.assemble]
  | seq c₁ c₂ ih₁ ih₂ => simp [Code.assemble, ih₁, ih₂]
  | branch _ pos neg ihp ihn => simp [Code.assemble, ihp, ihn]
  | loop _ body ih => simp [Code.assemble, ih]
  | rand _ _ => simp [Code.assemble]

private theorem lowerInstr_liftInstr_assemble {B : Basis} {r : ℕ} (dflt : Fin r)
    (c : Code B r) (hRand : c.IsRandFree) (pc : ℕ) :
    ((c.assemble pc).map liftInstr).map (lowerInstr dflt) = c.assemble pc := by
  rw [List.map_map]
  have hmem : ∀ i ∈ c.assemble pc, lowerInstr dflt (liftInstr i) = i := by
    intro i hi
    have hrf : i.IsRandFree := (Code.isRandFree_assemble.mpr hRand) i hi
    cases i with
    | op _ | jump _ | branch _ _ => rfl
    | halt idx => exact absurd hi (assemble_not_mem_halt c pc idx)
    | rand _ _ => exact False.elim hrf
  simpa [Function.comp_def] using List.map_congr_left hmem

private theorem runsEnum_of_runs_lower {B : Basis} {r w : ℕ} (dflt : Fin r)
    {p : EnumProgram B r} {s t : State r} {m : ℕ}
    (h : Runs w (p.map (lowerInstr dflt)) s t m) :
    RunsEnum w p s t m [] := by
  induction h with
  | refl => exact .refl _
  | @tail u v k hrun hnext ih =>
    refine .step_silent ih ?_
    unfold Next step at hnext
    rw [List.getElem?_map] at hnext
    cases hp : p[u.pc]? with
    | none => simp [hp] at hnext
    | some ins =>
      rw [hp] at hnext
      cases ins with
      | op o =>
        simp only [Option.map_some, lowerInstr] at hnext
        cases ho : o.eval w u.data with
        | none => simp [ho] at hnext
        | some d' =>
          simp only [ho, Outcome.next.injEq] at hnext
          subst hnext
          simp [stepEnum, hp, ho]
      | jump target =>
        simp only [Option.map_some, lowerInstr, Outcome.next.injEq] at hnext
        subst hnext
        simp [stepEnum, hp]
      | branch cond target =>
        simp only [Option.map_some, lowerInstr, Outcome.next.injEq] at hnext
        subst hnext
        simp [stepEnum, hp]
      | output _ _ => simp [lowerInstr] at hnext
      | halt => simp [lowerInstr] at hnext

/-- A `rand`-free structured `WordRAM.Code` execution inside an `EnumProgram` runs silently in the
exact same number of instructions. -/
theorem Exec.runsEnum {B : Basis} {r w pc m : ℕ} (dflt : Fin r) {c : Code B r}
    (hc : c.IsRandFree) {x y : Data r} (h : Exec w c x y m)
    {pre post : EnumProgram B r} (hpre : pre.length = pc) :
    RunsEnum w (pre ++ (c.assemble pc).map liftInstr ++ post) ⟨pc, x⟩ ⟨pc + c.size, y⟩ m [] := by
  let p := pre ++ (c.assemble pc).map liftInstr ++ post
  have hcont : WordRAM.Program.Contains (p.map (lowerInstr dflt)) pc (c.assemble pc) := by
    refine ⟨pre.map (lowerInstr dflt), post.map (lowerInstr dflt), ?_, by simp [hpre]⟩
    simp [p, List.map_append, lowerInstr_liftInstr_assemble dflt c hc pc]
  exact runsEnum_of_runs_lower dflt (h.runs hcont)

/-- Compile structured `(initCode, nextCode : Code B r)` into a complete `EnumProgram B r`:
1. execute `initCode` (which sets `rCont ≠ 0` and prepares the first slice at `(rPtr, rLen)`, or
   sets `rCont = 0` when the output set is empty, while keeping `regs rZero = 0`);
2. loop: if `regs rCont = regs rZero` then jump to `halt`, else `output rPtr rLen`, run `nextCode`,
   and jump back to the loop test. -/
def stepperProgram {B : Basis} {r : ℕ} (initCode nextCode : Code B r)
    (rZero rCont rPtr rLen : Fin r) : EnumProgram B r :=
  let loopPC := initCode.size
  let haltPC := loopPC + 2 + nextCode.size + 1
  (initCode.assemble 0).map liftInstr ++
    [.branch (.eq rCont rZero) haltPC, .output rPtr rLen] ++
    (nextCode.assemble (loopPC + 2)).map liftInstr ++
    [.jump loopPC, .halt]

private theorem map_shift_zip {α : Type*} (k : ℕ) :
    ∀ (ts : List ℕ) (xs : List α),
      (List.zip ts xs).map (fun e ↦ (k + e.1, e.2)) = List.zip (ts.map (k + ·)) xs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: ts, _ :: xs => by simp [List.zip_cons_cons, map_shift_zip k ts xs]

private theorem stepperLoop_runs {B : Basis} {r w : ℕ}
    (initCode nextCode : Code B r) (hNextRF : nextCode.IsRandFree)
    (rZero rCont rPtr rLen : Fin r) (T_step : ℕ) :
    ∀ (N : ℕ) (ds : ℕ → Data r),
      (∀ i < N, (ds i).regs rZero = 0 ∧ (ds i).regs rCont ≠ 0 ∧
        ExecWithin w nextCode (ds i) (ds (i + 1)) T_step) →
      (ds N).regs rZero = 0 → (ds N).regs rCont = 0 →
      ∃ totalSteps ts, ∃ hlen : ts.length = N,
        HaltsEnum w (stepperProgram initCode nextCode rZero rCont rPtr rLen)
          ⟨initCode.size, ds 0⟩ totalSteps
          (List.zip ts ((List.range N).map fun i ↦
            readSlice (ds i).mem ((ds i).regs rPtr) ((ds i).regs rLen))) ∧
        (N = 0 → totalSteps = 2) ∧
        (∀ hN : 0 < N,
          ts[0]'(by omega) = 2 ∧
          (∀ i (hi : i + 1 < ts.length), ts[i + 1] - ts[i] ≤ T_step + 3) ∧
          totalSteps - ts.getLast (List.ne_nil_of_length_pos (by omega)) ≤ T_step + 3) := by
  let p := stepperProgram initCode nextCode rZero rCont rPtr rLen
  let loopPC := initCode.size
  let haltPC := loopPC + 2 + nextCode.size + 1
  have hp_branch : p[loopPC]? = some (.branch (.eq rCont rZero) haltPC) := by
    simp only [p, stepperProgram, List.append_assoc]
    rw [List.getElem?_append_right (by simp [loopPC])]
    simp [loopPC, haltPC]
  have hp_out : p[loopPC + 1]? = some (.output rPtr rLen) := by
    simp only [p, stepperProgram, List.append_assoc]
    rw [List.getElem?_append_right (by simp [loopPC])]
    have hidx : loopPC + 1 - ((initCode.assemble 0).map liftInstr).length = 1 := by simp [loopPC]
    rw [hidx]
    simp
  have hp_jump : p[loopPC + 2 + nextCode.size]? = some (.jump loopPC) := by
    simp only [p, stepperProgram]
    have hlen1 :
        (((initCode.assemble 0).map liftInstr ++
          ([.branch (.eq rCont rZero) haltPC, .output rPtr rLen] : EnumProgram B r)) ++
          (nextCode.assemble (loopPC + 2)).map liftInstr).length = loopPC + 2 + nextCode.size := by
      simp [loopPC]; omega
    rw [List.getElem?_append_right (by rw [hlen1]), hlen1, Nat.sub_self]
    rfl
  have hp_halt : p[haltPC]? = some .halt := by
    simp only [p, stepperProgram]
    have hlen1 :
        (((initCode.assemble 0).map liftInstr ++
          ([.branch (.eq rCont rZero) haltPC, .output rPtr rLen] : EnumProgram B r)) ++
          (nextCode.assemble (loopPC + 2)).map liftInstr).length = loopPC + 2 + nextCode.size := by
      simp [loopPC]; omega
    rw [List.getElem?_append_right (by dsimp [haltPC]; rw [hlen1]; omega), hlen1]
    have hsub : haltPC - (loopPC + 2 + nextCode.size) = 1 := by dsimp [haltPC]; omega
    rw [hsub]
    rfl
  intro N
  induction N with
  | zero =>
    intro ds _ hz0 hc0
    have hcond : (Cond.eq rCont rZero).Holds (ds 0) := by simp [hz0, hc0]
    have hs1 : stepEnum w p ⟨loopPC, ds 0⟩ = .next ⟨haltPC, ds 0⟩ none := by
      simp [stepEnum, hp_branch, hcond]
    have hs2 : stepEnum w p ⟨haltPC, ds 0⟩ = .halt := by
      simp [stepEnum, hp_halt]
    refine ⟨2, [], rfl, ⟨⟨haltPC, ds 0⟩, 1, .step_silent (.refl _) hs1, hs2, rfl⟩,
      fun _ ↦ rfl, fun hN ↦ absurd hN (Nat.not_lt_zero 0)⟩
  | succ N ih =>
    intro ds hstep hzN hcN
    obtain ⟨hz0, hc0, m₀, hm₀_le, hexec0⟩ := hstep 0 (Nat.zero_lt_succ N)
    have hcond0 : ¬(Cond.eq rCont rZero).Holds (ds 0) := by simp [hz0, hc0]
    have hs_br : stepEnum w p ⟨loopPC, ds 0⟩ = .next ⟨loopPC + 1, ds 0⟩ none := by
      simp [stepEnum, hp_branch, hcond0]
    let sol0 := readSlice (ds 0).mem ((ds 0).regs rPtr) ((ds 0).regs rLen)
    have hs_out : stepEnum w p ⟨loopPC + 1, ds 0⟩ = .next ⟨loopPC + 2, ds 0⟩ (some sol0) := by
      simp [stepEnum, hp_out, sol0]
    have hrun_prefix : RunsEnum w p ⟨loopPC, ds 0⟩ ⟨loopPC + 2, ds 0⟩ 2 [(2, sol0)] :=
      .step_output (.step_silent (.refl _) hs_br) hs_out
    have hrun_next : RunsEnum w p ⟨loopPC + 2, ds 0⟩ ⟨loopPC + 2 + nextCode.size, ds 1⟩ m₀ [] := by
      have hp_eq : p = ((initCode.assemble 0).map liftInstr ++
          [.branch (.eq rCont rZero) haltPC, .output rPtr rLen]) ++
          (nextCode.assemble (loopPC + 2)).map liftInstr ++
          [.jump loopPC, .halt] := rfl
      rw [hp_eq]
      exact Exec.runsEnum rZero hNextRF hexec0 (by simp [loopPC])
    have hs_jmp :
        stepEnum w p ⟨loopPC + 2 + nextCode.size, ds 1⟩ = .next ⟨loopPC, ds 1⟩ none := by
      simp [stepEnum, hp_jump]
    have hrun_iter : RunsEnum w p ⟨loopPC, ds 0⟩ ⟨loopPC, ds 1⟩ (2 + m₀ + 1) [(2, sol0)] :=
      .step_silent (hrun_prefix.trans hrun_next) hs_jmp
    obtain ⟨restSteps, restTs, hlen_rest, ⟨tEnd, mEnd, hrun_rest, hhalt_end, htot_rest⟩,
        hzero_rest, hpos_rest⟩ :=
      ih (fun i ↦ ds (i + 1))
        (fun i hi ↦ hstep (i + 1) (Nat.succ_lt_succ hi)) hzN hcN
    let shiftTs := restTs.map fun τ ↦ 2 + m₀ + 1 + τ
    have hzip_eq :
        [(2, sol0)] ++ (List.zip restTs ((List.range N).map fun i ↦
            readSlice (ds (i + 1)).mem ((ds (i + 1)).regs rPtr) ((ds (i + 1)).regs rLen))).map
          (fun e ↦ (2 + m₀ + 1 + e.1, e.2)) =
        List.zip (2 :: shiftTs) ((List.range (N + 1)).map fun i ↦
          readSlice (ds i).mem ((ds i).regs rPtr) ((ds i).regs rLen)) := by
      rw [map_shift_zip, List.range_succ_eq_map]
      simp [List.zip_cons_cons, sol0, shiftTs, Function.comp_def]
    have hrun_full :
        RunsEnum w p ⟨loopPC, ds 0⟩ tEnd ((2 + m₀ + 1) + mEnd)
          (List.zip (2 :: shiftTs) ((List.range (N + 1)).map fun i ↦
            readSlice (ds i).mem ((ds i).regs rPtr) ((ds i).regs rLen))) := by
      rw [← hzip_eq]
      exact hrun_iter.trans hrun_rest
    refine ⟨(2 + m₀ + 1) + restSteps, 2 :: shiftTs, by simp [shiftTs, hlen_rest],
      ⟨tEnd, (2 + m₀ + 1) + mEnd, hrun_full, hhalt_end, by omega⟩,
      fun h ↦ by simp at h, fun _ ↦ ?_⟩
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        have hNpos : 0 < N := by simp [shiftTs, hlen_rest] at hi; omega
        obtain ⟨ht0, _, _⟩ := hpos_rest hNpos
        have hsh0 : (2 :: shiftTs)[1]'hi = 2 + m₀ + 1 + restTs[0]'(by omega) := by
          simp [shiftTs]
        rw [hsh0, ht0]
        change (2 + m₀ + 1 + 2) - 2 ≤ T_step + 3
        omega
      | succ j =>
        have hNpos : 0 < N := by simp [shiftTs, hlen_rest] at hi; omega
        obtain ⟨_, hmid_r, _⟩ := hpos_rest hNpos
        have hj : j + 1 < restTs.length := by simp [shiftTs] at hi; omega
        have h1 : (2 :: shiftTs)[j + 2]'hi = 2 + m₀ + 1 + restTs[j + 1]'hj := by simp [shiftTs]
        have h2 : (2 :: shiftTs)[j + 1]'(by omega) = 2 + m₀ + 1 + restTs[j]'(by omega) := by
          simp [shiftTs]
        rw [h1, h2]
        have := hmid_r j hj
        omega
    · rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · have hnil : restTs = [] := List.eq_nil_of_length_eq_zero hlen_rest
        have hr2 : restSteps = 2 := hzero_rest rfl
        simp [shiftTs, hnil, hr2]
        omega
      · obtain ⟨_, _, hlast_r⟩ := hpos_rest hNpos
        have hne : shiftTs ≠ [] :=
          List.ne_nil_of_length_pos (by simp [shiftTs, hlen_rest, hNpos])
        have hlast_eq : (2 :: shiftTs).getLast (List.cons_ne_nil _ _) =
            2 + m₀ + 1 + restTs.getLast (List.ne_nil_of_length_pos (by omega)) := by
          rw [List.getLast_cons hne, List.getLast_map]
        rw [hlast_eq]
        omega

/-- **Structured Stepper Theorem**: if `initCode` runs in `≤ T_pre + T_step` steps from initial
data on `input` to `ds 0`, and `nextCode` steps through `ds 0 ↦ ds 1 ↦ … ↦ ds N` in `≤ T_step`
steps per transition until `(ds N).regs rCont = 0`, then `stepperProgram` halts cleanly emitting
the exact slices `ds 0, …, ds (N - 1)` within precomputation `T_pre + 2` and delay `T_step + 3`. -/
theorem haltsEnum_stepperProgram {B : Basis} {r w : ℕ}
    {initCode nextCode : Code B r} (hInitRF : initCode.IsRandFree) (hNextRF : nextCode.IsRandFree)
    (rZero rCont rPtr rLen : Fin r) {input : List ℕ}
    {T_pre T_step N : ℕ} (ds : ℕ → Data r)
    (hInit : ExecWithin w initCode (.init input) (ds 0) (T_pre + T_step))
    (hStep : ∀ i < N, (ds i).regs rZero = 0 ∧ (ds i).regs rCont ≠ 0 ∧
      ExecWithin w nextCode (ds i) (ds (i + 1)) T_step)
    (hzN : (ds N).regs rZero = 0) (hcN : (ds N).regs rCont = 0) :
    ∃ totalSteps ev,
      HaltsEnum w (stepperProgram initCode nextCode rZero rCont rPtr rLen)
        (.init input) totalSteps ev ∧
      ev.map Prod.snd =
        ((List.range N).map fun i ↦ readSlice (ds i).mem ((ds i).regs rPtr) ((ds i).regs rLen)) ∧
      MeetsDelay (T_pre + 2) (T_step + 3) totalSteps (ev.map Prod.fst) := by
  obtain ⟨m_init, hm_init, hexec_init⟩ := hInit
  have hrun_init :
      RunsEnum w (stepperProgram initCode nextCode rZero rCont rPtr rLen)
        (.init input) ⟨initCode.size, ds 0⟩ m_init [] := by
    simpa [stepperProgram, List.append_assoc, State.init] using
      (Exec.runsEnum (pc := 0) rZero hInitRF hexec_init (pre := []) rfl)
  obtain ⟨loopSteps, ts, hlen_ts, ⟨tEnd, mLoop, hrun_loop, hhalt, htot_loop⟩, hN0, hNpos⟩ :=
    stepperLoop_runs initCode nextCode hNextRF rZero rCont rPtr rLen T_step N ds hStep hzN hcN
  let shiftedEv := (List.zip ts ((List.range N).map fun i ↦
    readSlice (ds i).mem ((ds i).regs rPtr) ((ds i).regs rLen))).map
    fun e ↦ (m_init + e.1, e.2)
  have hfull : RunsEnum w (stepperProgram initCode nextCode rZero rCont rPtr rLen)
      (.init input) tEnd (m_init + mLoop) shiftedEv := by
    simpa [shiftedEv] using hrun_init.trans hrun_loop
  have hsnd : shiftedEv.map Prod.snd =
      ((List.range N).map fun i ↦ readSlice (ds i).mem ((ds i).regs rPtr) ((ds i).regs rLen)) := by
    simp only [shiftedEv, List.map_map, Function.comp_def]
    exact List.map_snd_zip (by simp [hlen_ts])
  have hfst : shiftedEv.map Prod.fst = ts.map (m_init + ·) := by
    have h1 : (List.zip ts ((List.range N).map fun i ↦
        readSlice (ds i).mem ((ds i).regs rPtr) ((ds i).regs rLen))).map Prod.fst = ts :=
      List.map_fst_zip (by simp [hlen_ts])
    rw [show shiftedEv.map Prod.fst =
        ((List.zip ts ((List.range N).map fun i ↦
          readSlice (ds i).mem ((ds i).regs rPtr) ((ds i).regs rLen))).map Prod.fst).map
          (m_init + ·) by simp [shiftedEv, List.map_map, Function.comp_def], h1]
  refine ⟨m_init + loopSteps, shiftedEv,
    ⟨tEnd, m_init + mLoop, hfull, hhalt, by omega⟩, hsnd, ?_⟩
  rw [hfst]
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · have hnil : ts = [] := List.eq_nil_of_length_eq_zero hlen_ts
    have hl2 : loopSteps = 2 := hN0 rfl
    simp [hnil, hl2, MeetsDelay]
    omega
  · obtain ⟨ht0, hmid, hlast⟩ := hNpos hpos
    cases hts : ts with
    | nil => simp [hts] at hlen_ts; omega
    | cons τ₀ τs =>
      simp only [List.map_cons, MeetsDelay]
      have hτ0 : τ₀ = 2 := by simpa [hts] using ht0
      refine ⟨by omega, ?_, ?_⟩
      · intro i hi
        have hi' : i + 1 < (τ₀ :: τs).length := by simpa using hi
        have hm := hmid i (by simpa [hts] using hi')
        have hget1 : ((m_init + τ₀) :: List.map (m_init + ·) τs)[i + 1]'hi =
            m_init + (τ₀ :: τs)[i + 1]'hi' := by
          simp
        have hget0 : ((m_init + τ₀) :: List.map (m_init + ·) τs)[i]'(by omega) =
            m_init + (τ₀ :: τs)[i]'
              (by simp only [List.length_cons, List.length_map] at hi ⊢; omega) := by
          cases i with
          | zero => simp
          | succ j => simp
        rw [hget1, hget0]
        simp only [hts] at hm
        omega
      · have hgl : ((m_init + τ₀) :: List.map (m_init + ·) τs).getLast (List.cons_ne_nil _ _) =
            m_init + (τ₀ :: τs).getLast (List.cons_ne_nil _ _) := by
          simpa using List.getLast_map (f := (m_init + ·)) (l := τ₀ :: τs) (List.cons_ne_nil _ _)
        rw [hgl]
        simp only [hts] at hlast
        omega

/-! ### 4. Arithmetic Primitives and Even/Odd Memory Subroutine Isolation -/

/-- Binary operation symbol `+` in `Basis.arithmetic`. -/
@[expose]
def arithAddOp : Basis.arithmetic.Op := ⟨.bin .add, by decide⟩

/-- Binary operation symbol `-` in `Basis.arithmetic`. -/
@[expose]
def arithSubOp : Basis.arithmetic.Op := ⟨.bin .sub, by decide⟩

/-- Binary operation symbol `*` in `Basis.arithmetic`. -/
@[expose]
def arithMulOp : Basis.arithmetic.Op := ⟨.bin .mul, by decide⟩

/-- Binary operation symbol `/` in `Basis.arithmetic`. -/
@[expose]
def arithDivOp : Basis.arithmetic.Op := ⟨.bin .div, by decide⟩

/-- Binary operation symbol `%` in `Basis.arithmetic`. -/
@[expose]
def arithModOp : Basis.arithmetic.Op := ⟨.bin .mod, by decide⟩

/-- `d ← i + j` in `Basis.arithmetic`. -/
abbrev arithAdd {r : ℕ} (d i j : Fin r) : Code .arithmetic r := .op (.alu arithAddOp d ![i, j])

/-- `d ← i - j` in `Basis.arithmetic`. -/
abbrev arithSub {r : ℕ} (d i j : Fin r) : Code .arithmetic r := .op (.alu arithSubOp d ![i, j])

/-- `d ← i * j` in `Basis.arithmetic`. -/
abbrev arithMul {r : ℕ} (d i j : Fin r) : Code .arithmetic r := .op (.alu arithMulOp d ![i, j])

/-- `d ← i / j` in `Basis.arithmetic`. -/
abbrev arithDiv {r : ℕ} (d i j : Fin r) : Code .arithmetic r := .op (.alu arithDivOp d ![i, j])

/-- `d ← i % j` in `Basis.arithmetic`. -/
abbrev arithMod {r : ℕ} (d i j : Fin r) : Code .arithmetic r := .op (.alu arithModOp d ![i, j])

/-- `d ← #v` in `Basis.arithmetic`. -/
abbrev arithConst {r : ℕ} (d : Fin r) (v : ℕ) : Code .arithmetic r := .op (.const d v)

/-- `d ← s` in `Basis.arithmetic`. -/
abbrev arithCopy {r : ℕ} (d s : Fin r) : Code .arithmetic r := .op (.copy d s)

/-- `d ← *a` in `Basis.arithmetic`. -/
abbrev arithLoad {r : ℕ} (d a : Fin r) : Code .arithmetic r := .op (.load d a)

/-- `*a ← s` in `Basis.arithmetic`. -/
abbrev arithStore {r : ℕ} (a s : Fin r) : Code .arithmetic r := .op (.store a s)

/-- No-op `z ← z` in `Basis.arithmetic`. -/
abbrev arithSkip {r : ℕ} (z : Fin r) : Code .arithmetic r := .op (.copy z z)

theorem execWithin_arithSkip {r w : ℕ} (z : Fin r) (x : Data r) :
    ExecWithin w (arithSkip z) x x 1 := by
  have h := ExecWithin.copy (B := .arithmetic) (w := w) (x := x) (d := z) (s := z)
  have hx : x.set z (x.regs z) = x := by ext <;> simp [Data.set]
  rwa [hx] at h

theorem execWithin_arithAdd {r w : ℕ} {d i j : Fin r} {x : Data r}
    (h : Fits w (x.regs i + x.regs j)) :
    ExecWithin w (arithAdd d i j) x (x.set d (x.regs i + x.regs j)) 1 :=
  ExecWithin.alu rfl h

theorem execWithin_arithSub {r w : ℕ} {d i j : Fin r} {x : Data r}
    (h : Fits w (x.regs i - x.regs j)) :
    ExecWithin w (arithSub d i j) x (x.set d (x.regs i - x.regs j)) 1 :=
  ExecWithin.alu rfl h

theorem execWithin_arithMul {r w : ℕ} {d i j : Fin r} {x : Data r}
    (h : Fits w (x.regs i * x.regs j)) :
    ExecWithin w (arithMul d i j) x (x.set d (x.regs i * x.regs j)) 1 :=
  ExecWithin.alu rfl h

theorem execWithin_arithDiv {r w : ℕ} {d i j : Fin r} {x : Data r}
    (h : Fits w (x.regs i / x.regs j)) :
    ExecWithin w (arithDiv d i j) x (x.set d (x.regs i / x.regs j)) 1 :=
  ExecWithin.alu rfl h

theorem execWithin_arithMod {r w : ℕ} {d i j : Fin r} {x : Data r}
    (h : Fits w (x.regs i % x.regs j)) :
    ExecWithin w (arithMod d i j) x (x.set d (x.regs i % x.regs j)) 1 :=
  ExecWithin.alu rfl h

/-- No operation in `Basis.arithmetic` reads the word width `w`. -/
theorem not_readsWidth_arithmetic_op (f : Basis.arithmetic.Op) :
    ¬Basis.arithmetic.ReadsWidth f := by
  rcases f with ⟨f, hf⟩
  simp only [Basis.arithmetic, Basis.restrict] at hf ⊢
  rintro rfl
  simp at hf

/-- Project `Data (r + 1)` onto the first `r` registers and the even memory cells `2 * a`. -/
def evenView {r : ℕ} (x : Data (r + 1)) : Data r where
  regs i := x.regs i.castSucc
  mem a := x.mem (2 * a)

@[simp]
theorem evenView_regs {r : ℕ} (x : Data (r + 1)) (i : Fin r) :
    (evenView x).regs i = x.regs i.castSucc := by
  rfl

@[simp]
theorem evenView_mem {r : ℕ} (x : Data (r + 1)) (a : ℕ) :
    (evenView x).mem a = x.mem (2 * a) := by
  rfl

/-- Relocate a `Basis.arithmetic` data instruction onto registers `0 .. r - 1` and even memory
cells `2 * a`, using `Fin.last r` as scratch for `2 * addr`. -/
def opOnEvenMem {r : ℕ} : Op .arithmetic r → Code .arithmetic (r + 1)
  | .const d v => .op (.const d.castSucc v)
  | .copy d s => .op (.copy d.castSucc s.castSucc)
  | .alu f d args => .op (.alu f d.castSucc (Fin.castSucc ∘ args))
  | .load d a =>
    .seq (arithAdd (Fin.last r) a.castSucc a.castSucc) (.op (.load d.castSucc (Fin.last r)))
  | .store a s =>
    .seq (arithAdd (Fin.last r) a.castSucc a.castSucc) (.op (.store (Fin.last r) s.castSucc))

/-- Relocate a structured `Code .arithmetic r` program onto registers `0 .. r - 1` and even memory
cells `2 * a`, leaving all odd memory cells `2 * k + 1` untouched. -/
def Code.onEvenMem {r : ℕ} : Code .arithmetic r → Code .arithmetic (r + 1)
  | .op o => opOnEvenMem o
  | .seq c₁ c₂ => .seq (onEvenMem c₁) (onEvenMem c₂)
  | .branch c pos neg => .branch (c.rename Fin.castSucc) (onEvenMem pos) (onEvenMem neg)
  | .loop c body => .loop (c.rename Fin.castSucc) (onEvenMem body)
  | .rand dst src => .rand dst.castSucc src.castSucc

@[simp]
theorem Code.isRandFree_onEvenMem {r : ℕ} {c : Code .arithmetic r} (hc : c.IsRandFree) :
    (Code.onEvenMem c).IsRandFree := by
  induction c with
  | op o => cases o <;> simp [Code.onEvenMem, opOnEvenMem, Code.IsRandFree]
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | branch _ _ _ ihp ihn => exact ⟨ihp hc.1, ihn hc.2⟩
  | loop _ _ ih => exact ih hc
  | rand _ _ => exact False.elim hc

private theorem exec_onEvenMem_aux {r w_sub w : ℕ} (hw : w_sub + 1 ≤ w)
    {c : Code .arithmetic r} {u y : Data r} {m : ℕ}
    (h : Exec w_sub c u y m) (hb : u.Bounded w_sub) :
    ∀ x : Data (r + 1), evenView x = u →
      ∃ x' : Data (r + 1),
        ExecWithin w (Code.onEvenMem c) x x' (2 * m) ∧
        evenView x' = y ∧
        (∀ k, x'.mem (2 * k + 1) = x.mem (2 * k + 1)) ∧
        (∀ a, 2 ^ w_sub ≤ a → y.mem a = u.mem a) := by
  induction h with
  | @op o u₁ u₂ ho =>
    intro x hview
    have hsub_le : w_sub ≤ w := by omega
    cases o with
    | const d v =>
      obtain ⟨hfit, rfl⟩ := Data.put_eq_some.mp ho
      refine ⟨x.set d.castSucc v, (ExecWithin.const (hfit.mono hsub_le)).mono (by omega),
        ?_, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
      ext i
      · simp only [evenView, Data.set_regs, Function.update_apply, Fin.castSucc_inj]
        rw [← hview]; rfl
      · rw [← hview]; rfl
    | copy d s =>
      cases ho
      refine ⟨x.set d.castSucc (x.regs s.castSucc), ExecWithin.copy.mono (by omega),
        ?_, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
      ext i
      · simp only [evenView, Data.set_regs, Function.update_apply, Fin.castSucc_inj]
        rw [← hview]; rfl
      · rw [← hview]; rfl
    | alu f d args =>
      obtain ⟨v, hinterp, hfit, rfl⟩ := Op.eval_alu_eq_some.mp ho
      have hinterp_w : Basis.arithmetic.interp w f (x.regs ∘ Fin.castSucc ∘ args) = some v := by
        have hregs : (x.regs ∘ Fin.castSucc ∘ args) = (u₁.regs ∘ args) := by
          funext j; rw [← hview]; rfl
        rw [hregs]
        exact Basis.arithmetic.interp_mono_of_not_readsWidth f
          (not_readsWidth_arithmetic_op f) hsub_le hinterp hfit
      refine ⟨x.set d.castSucc v,
        (ExecWithin.alu hinterp_w (hfit.mono hsub_le)).mono (by omega),
        ?_, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
      ext i
      · simp only [evenView, Data.set_regs, Function.update_apply, Fin.castSucc_inj]
        rw [← hview]; rfl
      · rw [← hview]; rfl
    | load d a =>
      cases ho
      have ha_lt : u₁.regs a < 2 ^ w_sub := hb.1 a
      have h2a_fit : Fits w (x.regs a.castSucc + x.regs a.castSucc) := by
        have hxa : x.regs a.castSucc = u₁.regs a := by rw [← hview]; rfl
        rw [hxa, fits_iff]
        have hpow : 2 ^ (w_sub + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
        rw [Nat.pow_succ] at hpow
        omega
      let x₁ := x.set (Fin.last r) (x.regs a.castSucc + x.regs a.castSucc)
      let x₂ := x₁.set d.castSucc (x₁.mem (x₁.regs (Fin.last r)))
      have he : ExecWithin w (Code.onEvenMem (.op (.load d a))) x x₂ 2 :=
        (execWithin_arithAdd h2a_fit).seq ExecWithin.load
      refine ⟨x₂, he, ?_, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
      ext i
      · simp only [x₂, x₁, evenView, Data.set_regs, Data.set_mem, Function.update_self]
        by_cases hid : i = d
        · subst hid
          have hxa : x.regs a.castSucc = u₁.regs a := by rw [← hview]; rfl
          have hmem : x.mem (2 * u₁.regs a) = u₁.mem (u₁.regs a) := by rw [← hview]; rfl
          simp [hxa, ← two_mul, hmem]
        · have hne1 : i.castSucc ≠ d.castSucc := Fin.castSucc_inj.not.mpr hid
          simp [Function.update_of_ne hne1, Function.update_of_ne hid, ← hview, evenView]
      · rw [← hview]; rfl
    | store a s =>
      cases ho
      have ha_lt : u₁.regs a < 2 ^ w_sub := hb.1 a
      have hxa : x.regs a.castSucc = u₁.regs a := by rw [← hview]; rfl
      have hxs : x.regs s.castSucc = u₁.regs s := by rw [← hview]; rfl
      have h2a_fit : Fits w (x.regs a.castSucc + x.regs a.castSucc) := by
        rw [hxa, fits_iff]
        have hpow : 2 ^ (w_sub + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
        rw [Nat.pow_succ] at hpow
        omega
      let x₁ := x.set (Fin.last r) (x.regs a.castSucc + x.regs a.castSucc)
      let x₂ := x₁.write (x₁.regs (Fin.last r)) (x₁.regs s.castSucc)
      have he : ExecWithin w (Code.onEvenMem (.op (.store a s))) x x₂ 2 :=
        (execWithin_arithAdd h2a_fit).seq ExecWithin.store
      refine ⟨x₂, he, ?_, ?_, ?_⟩
      · ext i
        · simp [x₂, x₁, evenView, ← hview]
        · simp only [x₂, x₁, evenView, Data.write_mem, Data.set_mem, Data.set_regs,
            Function.update_self, Function.update_of_ne (Fin.castSucc_ne_last s), hxa, hxs,
            ← two_mul]
          by_cases hi : i = u₁.regs a
          · subst hi; simp
          · have hne2 : 2 * i ≠ 2 * u₁.regs a := by omega
            rw [Function.update_of_ne hne2]
            have hmem_i : x.mem (2 * i) = u₁.mem i := by rw [← hview]; rfl
            rw [hmem_i, Function.update_of_ne hi]
      · intro k
        simp only [x₂, x₁, Data.write_mem, Data.set_mem, Data.set_regs, Function.update_self, hxa,
          ← two_mul]
        rw [Function.update_of_ne (by omega)]
      · intro addr haddr
        rw [Data.write_mem, Function.update_of_ne (by omega)]
  | seq h₁ h₂ ih₁ ih₂ =>
    intro x hview
    obtain ⟨x₁, he₁, hv₁, hodd₁, hhi₁⟩ := ih₁ hb x hview
    obtain ⟨x₂, he₂, hv₂, hodd₂, hhi₂⟩ := ih₂ (h₁.bounded hb) x₁ hv₁
    refine ⟨x₂, (he₁.seq he₂).mono (by omega), hv₂,
      fun k ↦ (hodd₂ k).trans (hodd₁ k),
      fun a ha ↦ (hhi₂ a ha).trans (hhi₁ a ha)⟩
  | @branch_pos cond pos neg u₁ u₂ n hcond hp ih =>
    intro x hview
    have hcond' : (cond.rename Fin.castSucc).Holds x := by
      rw [Cond.holds_rename]
      have hcomap : x.comap Fin.castSucc = ⟨u₁.regs, x.mem⟩ := by
        ext i <;> [exact congrFun (congrArg Data.regs hview) i; rfl]
      cases cond <;> simpa [Cond.Holds, hcomap] using hcond
    obtain ⟨x', he', hv', hodd', hhi'⟩ := ih hb x hview
    exact ⟨x', (ExecWithin.branch_pos hcond' he').mono (by omega), hv', hodd', hhi'⟩
  | @branch_neg cond pos neg u₁ u₂ n hcond hn ih =>
    intro x hview
    have hcond' : ¬(cond.rename Fin.castSucc).Holds x := by
      rw [Cond.holds_rename]
      have hcomap : x.comap Fin.castSucc = ⟨u₁.regs, x.mem⟩ := by
        ext i <;> [exact congrFun (congrArg Data.regs hview) i; rfl]
      cases cond <;> simpa [Cond.Holds, hcomap] using hcond
    obtain ⟨x', he', hv', hodd', hhi'⟩ := ih hb x hview
    exact ⟨x', (ExecWithin.branch_neg hcond' he').mono (by omega), hv', hodd', hhi'⟩
  | @loop_exit cond body u₁ hcond =>
    intro x hview
    have hcond' : ¬(cond.rename Fin.castSucc).Holds x := by
      rw [Cond.holds_rename]
      have hcomap : x.comap Fin.castSucc = ⟨u₁.regs, x.mem⟩ := by
        ext i <;> [exact congrFun (congrArg Data.regs hview) i; rfl]
      cases cond <;> simpa [Cond.Holds, hcomap] using hcond
    exact ⟨x, (ExecWithin.loop_exit hcond').mono (by omega), hview,
      fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  | @loop_iter cond body u₁ u₂ u₃ m₁ m₂ hcond hbody _ ihb ihl =>
    intro x hview
    have hcond' : (cond.rename Fin.castSucc).Holds x := by
      rw [Cond.holds_rename]
      have hcomap : x.comap Fin.castSucc = ⟨u₁.regs, x.mem⟩ := by
        ext i <;> [exact congrFun (congrArg Data.regs hview) i; rfl]
      cases cond <;> simpa [Cond.Holds, hcomap] using hcond
    obtain ⟨x₁, he₁, hv₁, hodd₁, hhi₁⟩ := ihb hb x hview
    obtain ⟨x₂, he₂, hv₂, hodd₂, hhi₂⟩ := ihl (hbody.bounded hb) x₁ hv₁
    refine ⟨x₂, (ExecWithin.loop_iter hcond' he₁ he₂).mono (by omega), hv₂,
      fun k ↦ (hodd₂ k).trans (hodd₁ k),
      fun a ha ↦ (hhi₂ a ha).trans (hhi₁ a ha)⟩

/-- **Subroutine Isolation on Even Memory**: if `c : Code .arithmetic r` executes at width `w_sub`
within `T` instructions from bounded data `evenView x`, and `w_sub + 1 ≤ w`, then `c.onEvenMem`
executes at width `w` within `2 * T` instructions, leaves every odd memory cell `2 * k + 1`
unchanged, and writes no even cell `2 * a` with `a ≥ 2 ^ w_sub`. -/
theorem ExecWithin.onEvenMem {r w_sub w T : ℕ} (hw : w_sub + 1 ≤ w)
    {c : Code .arithmetic r} {x : Data (r + 1)} {y : Data r}
    (h : ExecWithin w_sub c (evenView x) y T) (hb : (evenView x).Bounded w_sub) :
    ∃ x' : Data (r + 1),
      ExecWithin w (Code.onEvenMem c) x x' (2 * T) ∧
      evenView x' = y ∧
      (∀ k, x'.mem (2 * k + 1) = x.mem (2 * k + 1)) ∧
      (∀ a, 2 ^ w_sub ≤ a → x'.mem (2 * a) = x.mem (2 * a)) := by
  obtain ⟨m, hm, hexec⟩ := h
  obtain ⟨x', he', hv', hodd', hhi'⟩ := exec_onEvenMem_aux hw hexec hb x rfl
  refine ⟨x', he'.mono (by omega), hv', hodd', fun a ha ↦ ?_⟩
  have h1 : x'.mem (2 * a) = y.mem a := congrFun (congrArg Data.mem hv') a
  rw [h1, hhi' a ha]
  rfl

/-! ### 5. Complexity Classes `EnumP`, `DelayP`, and `IncP` -/

/-- Embed any binary encoding `enc : γ ↪ List Bool` as a word-list encoding `γ ↪ List ℕ` via
`Bool.toNat`. -/
def bitWords {γ : Type*} (enc : γ ↪ List Bool) : γ ↪ List ℕ where
  toFun x := (enc x).map Bool.toNat
  inj' x y h := enc.injective <| List.map_injective_iff.mpr
    (fun b₁ b₂ hb ↦ by cases b₁ <;> cases b₂ <;> simp at hb <;> rfl) h

@[simp]
theorem bitWords_apply {γ : Type*} (enc : γ ↪ List Bool) (x : γ) :
    bitWords enc x = (enc x).map Bool.toNat := by
  rfl

/-- Any bit-word list `l.map Bool.toNat` fits word width `w` once `l.length + 2 ≤ w`. -/
theorem inputFits_map_toNat {w : ℕ} (l : List Bool) (hw : l.length + 2 ≤ w) :
    InputFits w (l.map Bool.toNat) := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [fits_iff, List.length_map]
    exact lt_of_le_of_lt (by omega) (@Nat.lt_two_pow_self w)
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    rw [fits_iff]
    have hb : b.toNat ≤ 1 := Bool.toNat_le b
    have h2 : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Machine-level worst-case delay contract for an `EnumProgram Basis.arithmetic r`. -/
@[expose]
def EnumProgram.EnumeratesWithDelay {α β : Type*} {r : ℕ}
    (p : EnumProgram Basis.arithmetic r) (encode : α → List ℕ) (solWords : β ↪ List ℕ)
    (A : α → Set β) (pre delay width : α → ℕ) : Prop :=
  ∀ a w, width a ≤ w → InputFits w (encode a) →
    ∃ totalSteps ev,
      HaltsEnum w p (.init (encode a)) totalSteps ev ∧
      (ev.map Prod.snd).Nodup ∧
      (∀ l, l ∈ ev.map Prod.snd ↔ ∃ y ∈ A a, solWords y = l) ∧
      MeetsDelay (pre a) (delay a) totalSteps (ev.map Prod.fst)

/-- Machine-level incremental-delay contract for an `EnumProgram Basis.arithmetic r`. -/
@[expose]
def EnumProgram.EnumeratesWithIncDelay {α β : Type*} {r : ℕ}
    (p : EnumProgram Basis.arithmetic r) (encode : α → List ℕ) (solWords : β ↪ List ℕ)
    (A : α → Set β) (incDelay : α → ℕ → ℕ) (width : α → ℕ) : Prop :=
  ∀ a w, width a ≤ w → InputFits w (encode a) →
    ∃ totalSteps ev,
      HaltsEnum w p (.init (encode a)) totalSteps ev ∧
      (ev.map Prod.snd).Nodup ∧
      (∀ l, l ∈ ev.map Prod.snd ↔ ∃ y ∈ A a, solWords y = l) ∧
      MeetsIncDelay (incDelay a) totalSteps (ev.map Prod.fst)

/-- Asymptotic big-O delay `O(delayBound a)` (after `O(preBound a)` precomputation) on an
arithmetic Enumeration RAM over a word encoding `encode` and solution encoding `solWords`. -/
@[expose]
def SolvesInDelayO {α β : Type*} (encode : α → List ℕ) (solWords : β ↪ List ℕ)
    (A : α → Set β) (preBound delayBound width : α → ℕ) : Prop :=
  ∃ (r : ℕ) (p : EnumProgram Basis.arithmetic r) (C : ℕ), 0 < C ∧
    p.EnumeratesWithDelay encode solWords A
      (fun a ↦ C * (preBound a + 1)) (fun a ↦ C * (delayBound a + 1)) width

/-- **The class `EnumP`**: enumeration problems `A : α → Set β` whose solutions have length
polynomially bounded in the encoded input length and whose membership relation `(a, y) ↦ y ∈ A a`
belongs to `Cslib.Complexity.P`. -/
@[expose]
def EnumP {α β : Type*} (encIn : α ↪ List Bool) (encSol : β ↪ List Bool) :
    Set (α → Set β) :=
  {A | (∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
        ∀ a y, y ∈ A a → (encSol y).length ≤ p (encIn a).length) ∧
      {xy : α × β | xy.2 ∈ A xy.1} ∈
        Cslib.Complexity.P (Turing.MultiTapeTM.encPair encIn encSol)}

/-- Every problem in `EnumP` has finite solution sets `A a` for every instance `a`. -/
theorem EnumP.finite {α β : Type*} {encIn : α ↪ List Bool} {encSol : β ↪ List Bool}
    {A : α → Set β} (hA : A ∈ EnumP encIn encSol) (a : α) : (A a).Finite := by
  obtain ⟨⟨p, _, hp⟩, _⟩ := hA
  let B := p (encIn a).length
  let S : Set (Σ k : Fin (B + 1), Fin k.1 → Bool) := Set.univ
  have hS : S.Finite := Set.toFinite S
  let decode : (Σ k : Fin (B + 1), Fin k.1 → Bool) → List Bool := fun ⟨_, f⟩ ↦ List.ofFn f
  refine (hS.image decode).preimage encSol.injective.injOn |>.subset fun y hy ↦ ?_
  have hlen : (encSol y).length < B + 1 := Nat.lt_succ_of_le (hp a y hy)
  refine ⟨⟨⟨(encSol y).length, hlen⟩, fun i ↦ (encSol y)[i.1]'i.2⟩, Set.mem_univ _, ?_⟩
  simp [decode]

/-- **The class `DelayP`**: enumeration problems solvable without redundancy on an arithmetic
Enumeration RAM with polynomial precomputation, polynomial worst-case delay between consecutive
solutions, and polynomial word width in the encoded input length. -/
@[expose]
def DelayP {α β : Type*} (encIn : α ↪ List Bool) (encSol : β ↪ List Bool) :
    Set (α → Set β) :=
  {A | ∃ (r : ℕ) (p : EnumProgram Basis.arithmetic r) (P_pre P_del W : ℕ → ℕ),
    PolynomiallyBounded P_pre ∧ PolynomiallyBounded P_del ∧ PolynomiallyBounded W ∧
    p.EnumeratesWithDelay (bitWords encIn) (bitWords encSol) A
      (fun a ↦ P_pre (encIn a).length) (fun a ↦ P_del (encIn a).length)
      (fun a ↦ W (encIn a).length)}

/-- **The class `IncP`**: enumeration problems solvable without redundancy on an arithmetic
Enumeration RAM whose delay after `k` emitted solutions is bounded by a polynomial in
`|encIn a| + k`. -/
@[expose]
def IncP {α β : Type*} (encIn : α ↪ List Bool) (encSol : β ↪ List Bool) :
    Set (α → Set β) :=
  {A | ∃ (r : ℕ) (p : EnumProgram Basis.arithmetic r) (P_inc W : ℕ → ℕ),
    PolynomiallyBounded P_inc ∧ PolynomiallyBounded W ∧
    p.EnumeratesWithIncDelay (bitWords encIn) (bitWords encSol) A
      (fun a k ↦ P_inc ((encIn a).length + k)) (fun a ↦ W (encIn a).length)}

/-- **Inclusion `DelayP ⊆ IncP`**: every polynomial-delay enumeration problem is also in
incremental polynomial time. -/
theorem DelayP_subset_IncP {α β : Type*} (encIn : α ↪ List Bool) (encSol : β ↪ List Bool) :
    DelayP encIn encSol ⊆ IncP encIn encSol := by
  rintro A ⟨r, p, P_pre, P_del, W, hPre, hDel, hW, hp⟩
  obtain ⟨c₁, d₁, hc₁⟩ := polynomiallyBounded_iff_le.mp hPre
  obtain ⟨c₂, d₂, hc₂⟩ := polynomiallyBounded_iff_le.mp hDel
  let P_inc : ℕ → ℕ := fun m ↦ (c₁ + c₂) * (m + 1) ^ (d₁ + d₂)
  have hP_inc : PolynomiallyBounded P_inc :=
    polynomiallyBounded_iff_le.mpr ⟨c₁ + c₂, d₁ + d₂, fun _ ↦ le_rfl⟩
  refine ⟨r, p, P_inc, W, hP_inc, hW, fun a w hw hfit ↦ ?_⟩
  obtain ⟨totalSteps, ev, hhalts, hnodup, hmem, hdelay⟩ := hp a w hw hfit
  refine ⟨totalSteps, ev, hhalts, hnodup, hmem, ?_⟩
  have hinc0 := hdelay.meetsIncDelay
  have hbound : ∀ k, P_pre (encIn a).length + P_del (encIn a).length ≤
      P_inc ((encIn a).length + k) := by
    intro k
    have hbase : (encIn a).length + 1 ≤ (encIn a).length + k + 1 := by omega
    have hp1 : P_pre (encIn a).length ≤ c₁ * ((encIn a).length + k + 1) ^ (d₁ + d₂) :=
      (hc₁ _).trans <| Nat.mul_le_mul_left c₁ <|
        (Nat.pow_le_pow_left hbase d₁).trans
          (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d₁ d₂))
    have hp2 : P_del (encIn a).length ≤ c₂ * ((encIn a).length + k + 1) ^ (d₁ + d₂) :=
      (hc₂ _).trans <| Nat.mul_le_mul_left c₂ <|
        (Nat.pow_le_pow_left hbase d₂).trans
          (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d₂ d₁))
    dsimp [P_inc]
    rw [Nat.add_mul]
    exact Nat.add_le_add hp1 hp2
  cases hts : ev.map Prod.fst with
  | nil =>
    rw [hts] at hinc0
    exact le_trans hinc0 (hbound 0)
  | cons t₀ rest =>
    rw [hts] at hinc0
    obtain ⟨h0, hmid, hlast⟩ := hinc0
    exact ⟨h0.trans (hbound 0),
      fun i hi ↦ (hmid i hi).trans (hbound (i + 1)),
      hlast.trans (hbound (t₀ :: rest).length)⟩

-- Private non-vacuity check: empty enumeration problem belongs to both `DelayP` and `EnumP`.
private theorem empty_mem_DelayP_and_EnumP :
    (fun _ : List Bool ↦ (∅ : Set (List Bool))) ∈
      DelayP Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits ∩
      EnumP Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  constructor
  · refine ⟨1, [.halt], fun _ ↦ 1, fun _ ↦ 1, fun n ↦ n + 2,
      .const 1, .const 1, (PolynomiallyBounded.id).add (.const 2), ?_⟩
    intro a w _ _
    refine ⟨1, [], ⟨.init _, 0, .refl _, rfl, rfl⟩, List.nodup_nil, ?_, by simp [MeetsDelay]⟩
    simp
  · refine ⟨⟨fun _ ↦ 0, .const 0, fun _ _ h ↦ False.elim h⟩, ?_⟩
    exact Cslib.Complexity.empty_mem_P

end PaperLib.Complexity
