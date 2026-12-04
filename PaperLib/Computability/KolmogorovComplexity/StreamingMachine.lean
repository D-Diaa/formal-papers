/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.RegisterMachine
public import PaperLib.Computability.KolmogorovComplexity.Invariance

import PaperLib.Computability.KolmogorovComplexity.PrefixMachine
import Mathlib.Tactic.FinCases

/-!
# Deterministic Streaming Register Machines and Universal Prefix-Free Simulation

This module develops deterministic $r$-register streaming Minsky machines extending standard
register machines with a one-way binary output tape (`emit`), least-significant-bit-first sentinel
coding between `List Bool` and positive natural numbers, and an explicit universal prefix-free
streaming machine simulating `Computability.univPrefixMachine`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Computability.StreamingInstr`, `Computability.StreamingProgram`,
  `Computability.StreamingConfig`, `Computability.StreamingInstr.mapStates`,
  `Computability.StreamingInstr.mapRegs`, `Computability.StreamingInstr.ofRegisterInstr`:
  streaming instructions (`inc`, `jzdec`, `emit`), state/register relabelings, register-machine
  instruction lifting, programs, and configurations.
* `Computability.StreamingProgram.step`, `Computability.StreamingProgram.stepOrStay`,
  `Computability.StreamingProgram.run`, `Computability.StreamingProgram.Outputs`,
  `Computability.StreamingProgram.OutputsWithin`,
  `Computability.StreamingProgram.ofRegisterMachine`, `Computability.StreamingProgram.seq`:
  deterministic transition semantics, totalized runs, stream output predicates, silent
  register-machine embedding, and sequential composition.
* `Computability.encodeBitsLSB`, `Computability.decodeBitsLSB`: least-significant-bit-first
  sentinel bijection between `List Bool` and positive natural numbers.
* `Computability.emitLSBProg`, `Computability.univStageEval`, `Computability.mUniv`,
  `Computability.rUniv`, `Computability.univProg`, `Computability.univStreamingMachine`,
  `Computability.emitTrueFalseProg`: explicit $10$-state LSB emitter subroutine, primitive-recursive
  stage evaluator, universal prefix-free streaming machine, and concrete $2$-state streaming
  program.

## Main results

* `Computability.StreamingProgram.step_eq_none_iff`, `Computability.StreamingProgram.run_eq_of_le`,
  `Computability.StreamingProgram.run_append_bits`,
  `Computability.StreamingProgram.outputs_unique`,
  `Computability.StreamingProgram.outputsWithin_mono`,
  `Computability.StreamingProgram.outputs_iff_exists_outputsWithin`: halting absorbing behavior,
  output-prefix invariance, determinism, and bounded-step equivalence.
* `Computability.StreamingProgram.run_ofRegisterMachine`,
  `Computability.StreamingProgram.run_seq_left_of_ne_last`,
  `Computability.StreamingProgram.run_seq_right`,
  `Computability.StreamingProgram.run_seq_of_runs`: faithful register-machine simulation and
  sequential composition semantics.
* `Computability.decodeBitsLSB_encodeBitsLSB`, `Computability.encodeBitsLSB_decodeBitsLSB`,
  `Computability.primrec_encodeBitsLSB`, `Computability.primrec_decodeBitsLSB`: inverse laws and
  primitive recursiveness of sentinel LSB coding.
* `Computability.emitLSBProg_halts`, `Computability.univProg_outputs_iff`,
  `Computability.exists_stage_bound_univProg`, `Computability.emitTrueFalseProg_outputs`,
  `Computability.emitTrueFalseProg_outputsWithin`, `Computability.emitTrueFalseProg_outputs_iff`,
  `Computability.exists_univProg_outputs`: correctness of `emitLSBProg`, universal prefix-free
  simulation of `Computability.univPrefixMachine`, linear stage-bound simulation, and concrete
  surjectivity witnesses.

## References

* P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural Numbers*,
  Elsevier Science Publishing Co., Inc., 1989, ISBN 9780444872951, Zbl 0661.03029.
* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Perspectives in Mathematical Logic,
  Springer-Verlag, Berlin, 1987, `doi:10.1007/978-3-662-02460-7`, ISBN 3-540-15299-7,
  MR882921.
* M. Li and P. M. B. Vitányi, *An Introduction to Kolmogorov Complexity and Its Applications*,
  4th ed., Springer, Cham, 2019, ISBN 978-3-030-11297-4, Zbl 1423.68005.
* G. J. Chaitin, *Algorithmic Information Theory*, Cambridge University Press, 1987,
  `doi:10.1017/cbo9780511608858`.

## Tags

streaming register machine, Minsky machine, Kolmogorov complexity, prefix-free machine,
universal machine
-/

public section

namespace Computability

open Encodable Denumerable

/-! ### Streaming instructions, programs, and configurations -/

/-- Instruction of a deterministic streaming register machine with `m` non-halting states
`0, ..., m - 1`, halting state `Fin.last m`, `r` natural-number registers, and binary stream. -/
inductive StreamingInstr (m r : ℕ) where
  | inc (reg : Fin r) (next : Fin (m + 1))
  | jzdec (reg : Fin r) (zeroNext posNext : Fin (m + 1))
  | emit (bit : Bool) (next : Fin (m + 1))
  deriving DecidableEq

/-- Relabel target states of a streaming instruction via `φ : Fin (m₁ + 1) → Fin (m₂ + 1)`. -/
@[expose] def StreamingInstr.mapStates {m₁ m₂ r : ℕ} (φ : Fin (m₁ + 1) → Fin (m₂ + 1)) :
    StreamingInstr m₁ r → StreamingInstr m₂ r
  | .inc j q' => .inc j (φ q') | .jzdec j q₀ q₁ => .jzdec j (φ q₀) (φ q₁)
  | .emit b q' => .emit b (φ q')

/-- Relabel registers of a streaming instruction via `ρ : Fin r₁ → Fin r₂`. -/
@[expose] def StreamingInstr.mapRegs {m r₁ r₂ : ℕ} (ρ : Fin r₁ → Fin r₂) :
    StreamingInstr m r₁ → StreamingInstr m r₂
  | .inc j q' => .inc (ρ j) q' | .jzdec j q₀ q₁ => .jzdec (ρ j) q₀ q₁
  | .emit b q' => .emit b q'

/-- Lift a standard register-machine instruction into `StreamingInstr` without emitting. -/
@[expose] def StreamingInstr.ofRegisterInstr {m r : ℕ} :
    RegisterMachine.Instr m r → StreamingInstr m r
  | .inc j q' => .inc j q' | .jzdec j q₀ q₁ => .jzdec j q₀ q₁

@[simp, grind =] theorem StreamingInstr.mapStates_inc {m₁ m₂ r : ℕ}
    (φ : Fin (m₁ + 1) → Fin (m₂ + 1)) (j : Fin r) (q' : Fin (m₁ + 1)) :
    (StreamingInstr.inc j q').mapStates φ = .inc j (φ q') := rfl
@[simp, grind =] theorem StreamingInstr.mapStates_jzdec {m₁ m₂ r : ℕ}
    (φ : Fin (m₁ + 1) → Fin (m₂ + 1)) (j : Fin r) (q₀ q₁ : Fin (m₁ + 1)) :
    (StreamingInstr.jzdec j q₀ q₁).mapStates φ = .jzdec j (φ q₀) (φ q₁) := rfl
@[simp, grind =] theorem StreamingInstr.mapStates_emit {m₁ m₂ r : ℕ}
    (φ : Fin (m₁ + 1) → Fin (m₂ + 1)) (b : Bool) (q' : Fin (m₁ + 1)) :
    (StreamingInstr.emit (r := r) b q').mapStates φ = .emit b (φ q') := rfl
@[simp, grind =] theorem StreamingInstr.mapRegs_inc {m r₁ r₂ : ℕ} (ρ : Fin r₁ → Fin r₂)
    (j : Fin r₁) (q' : Fin (m + 1)) : (StreamingInstr.inc j q').mapRegs ρ = .inc (ρ j) q' := rfl
@[simp, grind =] theorem StreamingInstr.mapRegs_jzdec {m r₁ r₂ : ℕ} (ρ : Fin r₁ → Fin r₂)
    (j : Fin r₁) (q₀ q₁ : Fin (m + 1)) :
    (StreamingInstr.jzdec j q₀ q₁).mapRegs ρ = .jzdec (ρ j) q₀ q₁ := rfl
@[simp, grind =] theorem StreamingInstr.mapRegs_emit {m r₁ r₂ : ℕ} (ρ : Fin r₁ → Fin r₂)
    (b : Bool) (q' : Fin (m + 1)) : (StreamingInstr.emit b q').mapRegs ρ = .emit b q' := rfl
@[simp, grind =] theorem StreamingInstr.ofRegisterInstr_inc {m r : ℕ} (j : Fin r)
    (q' : Fin (m + 1)) :
    StreamingInstr.ofRegisterInstr (RegisterMachine.Instr.inc j q') = .inc j q' := rfl
@[simp, grind =] theorem StreamingInstr.ofRegisterInstr_jzdec {m r : ℕ} (j : Fin r)
    (q₀ q₁ : Fin (m + 1)) :
    StreamingInstr.ofRegisterInstr (RegisterMachine.Instr.jzdec j q₀ q₁) = .jzdec j q₀ q₁ := rfl

/-- Deterministic streaming register machine program on `m` states and `r` registers. -/
abbrev StreamingProgram (m r : ℕ) := Fin m → StreamingInstr m r
/-- Streaming machine configuration `(state, registers, emittedBits)`. -/
abbrev StreamingConfig (m r : ℕ) := Fin (m + 1) × (Fin r → ℕ) × List Bool

namespace StreamingProgram

/-! ### Transition semantics, determinism, and stream outputs -/

/-- Single deterministic transition of `M` on configuration `c`; returns `none` at `Fin.last m`.
-/
@[expose] def step {m r : ℕ} (M : StreamingProgram m r) :
    StreamingConfig m r → Option (StreamingConfig m r)
  | (q, reg, bits) => Fin.lastCases none (fun i ↦ match M i with
    | .inc j q' => some (q', Function.update reg j (reg j + 1), bits)
    | .jzdec j q₀ q₁ => match reg j with
      | 0 => some (q₀, reg, bits) | k + 1 => some (q₁, Function.update reg j k, bits)
    | .emit b q' => some (q', reg, bits ++ [b])) q

/-- Unfolding equation for `Computability.StreamingProgram.step`. -/
theorem step_def {m r : ℕ} (M : StreamingProgram m r) (c : StreamingConfig m r) :
    M.step c = Fin.lastCases none (fun i ↦ match M i with
      | .inc j q' => some (q', Function.update c.2.1 j (c.2.1 j + 1), c.2.2)
      | .jzdec j q₀ q₁ => match c.2.1 j with
        | 0 => some (q₀, c.2.1, c.2.2) | k + 1 => some (q₁, Function.update c.2.1 j k, c.2.2)
      | .emit b q' => some (q', c.2.1, c.2.2 ++ [b])) c.1 := rfl

@[simp, grind =] theorem step_last {m r : ℕ} (M : StreamingProgram m r) (reg : Fin r → ℕ)
    (bits : List Bool) : M.step (Fin.last m, reg, bits) = none := by simp [step]

/-- Single-step transition of `M` when control state `i.castSucc` executes an `.inc`
instruction. -/
theorem step_castSucc_inc {m r : ℕ} (M : StreamingProgram m r) {i : Fin m} {j : Fin r}
    {q' : Fin (m + 1)} (hM : M i = .inc j q') (reg : Fin r → ℕ) (bits : List Bool) :
    M.step (i.castSucc, reg, bits) =
      some (q', Function.update reg j (reg j + 1), bits) := by simp [step, hM]

/-- Single-step transition of `M` when control state `i.castSucc` executes `.jzdec` on a zero
register. -/
theorem step_castSucc_jzdec_zero {m r : ℕ} (M : StreamingProgram m r) {i : Fin m} {j : Fin r}
    {q₀ q₁ : Fin (m + 1)} (hM : M i = .jzdec j q₀ q₁) {reg : Fin r → ℕ} (hj : reg j = 0)
    (bits : List Bool) :
    M.step (i.castSucc, reg, bits) = some (q₀, reg, bits) := by simp [step, hM, hj]

/-- Single-step transition of `M` when control state `i.castSucc` executes `.jzdec` on a nonzero
register `k + 1`. -/
theorem step_castSucc_jzdec_pos {m r : ℕ} (M : StreamingProgram m r) {i : Fin m} {j : Fin r}
    {q₀ q₁ : Fin (m + 1)} (hM : M i = .jzdec j q₀ q₁) {reg : Fin r → ℕ} {k : ℕ}
    (hj : reg j = k + 1) (bits : List Bool) :
    M.step (i.castSucc, reg, bits) = some (q₁, Function.update reg j k, bits) := by
  simp [step, hM, hj]

/-- Single-step transition of `M` when control state `i.castSucc` executes an `.emit`
instruction. -/
theorem step_castSucc_emit {m r : ℕ} (M : StreamingProgram m r) {i : Fin m} {b : Bool}
    {q' : Fin (m + 1)} (hM : M i = .emit b q') (reg : Fin r → ℕ) (bits : List Bool) :
    M.step (i.castSucc, reg, bits) = some (q', reg, bits ++ [b]) := by simp [step, hM]

/-- A configuration has no outgoing transition under `M.step` iff its control state is
`Fin.last m`. -/
@[simp, grind =] theorem step_eq_none_iff {m r : ℕ} (M : StreamingProgram m r)
    (c : StreamingConfig m r) : M.step c = none ↔ c.1 = Fin.last m := by
  rcases c with ⟨q, reg, bits⟩
  refine Fin.lastCases (by simp) (fun i ↦ ?_) q
  cases hM : M i with
  | inc j q' => rw [step_castSucc_inc M hM]; simp [Fin.castSucc_ne_last]
  | jzdec j q₀ q₁ =>
    cases hj : reg j with
    | zero => rw [step_castSucc_jzdec_zero M hM hj]; simp [Fin.castSucc_ne_last]
    | succ k => rw [step_castSucc_jzdec_pos M hM hj]; simp [Fin.castSucc_ne_last]
  | emit b q' => rw [step_castSucc_emit M hM]; simp [Fin.castSucc_ne_last]

/-- Totalized single-step transition fixing configurations at `Fin.last m`. -/
@[expose] def stepOrStay {m r : ℕ} (M : StreamingProgram m r) (c : StreamingConfig m r) :
    StreamingConfig m r := (M.step c).getD c

/-- Unfolding equation for `Computability.StreamingProgram.stepOrStay`. -/
theorem stepOrStay_def {m r : ℕ} (M : StreamingProgram m r) (c : StreamingConfig m r) :
    M.stepOrStay c = (M.step c).getD c := rfl

@[simp, grind =] theorem stepOrStay_last {m r : ℕ} (M : StreamingProgram m r) (reg : Fin r → ℕ)
    (bits : List Bool) : M.stepOrStay (Fin.last m, reg, bits) = (Fin.last m, reg, bits) := by
  simp [stepOrStay]

/-- Totalized transition agrees with `M.step` whenever `M.step` succeeds. -/
theorem stepOrStay_of_step {m r : ℕ} {M : StreamingProgram m r} {c c' : StreamingConfig m r}
    (h : M.step c = some c') : M.stepOrStay c = c' := by simp [stepOrStay, h]

/-- Iterate `M.stepOrStay` for `k` steps starting from configuration `c`. -/
@[expose] def run {m r : ℕ} (M : StreamingProgram m r) (k : ℕ) (c : StreamingConfig m r) :
    StreamingConfig m r := (M.stepOrStay)^[k] c

/-- Unfolding equation for `Computability.StreamingProgram.run`. -/
theorem run_def {m r : ℕ} (M : StreamingProgram m r) (k : ℕ) (c : StreamingConfig m r) :
    M.run k c = (M.stepOrStay)^[k] c := rfl

@[simp, grind =] theorem run_zero {m r : ℕ} (M : StreamingProgram m r)
    (c : StreamingConfig m r) : M.run 0 c = c := rfl

@[simp, grind =] theorem run_succ {m r : ℕ} (M : StreamingProgram m r) (k : ℕ)
    (c : StreamingConfig m r) :
    M.run (k + 1) c = M.run k (M.stepOrStay c) := Function.iterate_succ_apply M.stepOrStay k c

/-- Step-on-the-outside recurrence `M.run (k + 1) c = M.stepOrStay (M.run k c)`. -/
theorem run_succ' {m r : ℕ} (M : StreamingProgram m r) (k : ℕ) (c : StreamingConfig m r) :
    M.run (k + 1) c = M.stepOrStay (M.run k c) := Function.iterate_succ_apply' M.stepOrStay k c

/-- Semigroup law for multi-step streaming runs: `k₁ + k₂` steps split into `k₁` then `k₂`. -/
theorem run_add {m r : ℕ} (M : StreamingProgram m r) (k₁ k₂ : ℕ) (c : StreamingConfig m r) :
    M.run (k₁ + k₂) c = M.run k₂ (M.run k₁ c) := by
  rw [run, Nat.add_comm, Function.iterate_add_apply]
  rfl

@[simp, grind =] theorem run_last {m r : ℕ} (M : StreamingProgram m r) (k : ℕ) (reg : Fin r → ℕ)
    (bits : List Bool) : M.run k (Fin.last m, reg, bits) = (Fin.last m, reg, bits) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run_succ, stepOrStay_last, ih]

private theorem run_step_add {m r : ℕ} {M : StreamingProgram m r}
    {c c₁ c₂ : StreamingConfig m r} {k : ℕ} (hs : M.step c = some c₁) (hr : M.run k c₁ = c₂) :
    M.run (k + 1) c = c₂ := by rw [run_succ, stepOrStay_of_step hs, hr]

/-- Once `M.run` reaches `Fin.last m`, the configuration stays fixed for all later step counts.
-/
theorem run_eq_of_le {m r : ℕ} {M : StreamingProgram m r} {k k' : ℕ} {c : StreamingConfig m r}
    (hk : (M.run k c).1 = Fin.last m) (hle : k ≤ k') : M.run k' c = M.run k c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rcases hrun : M.run k c with ⟨q, reg, bits⟩
  have hq : q = Fin.last m := by simpa [hrun] using hk
  subst hq
  rw [run_add, hrun, run_last]

/-- Stream prefix invariance: prepending `bits` to the initial output stream prepends `bits` to
the output stream after `k` steps while leaving control state and registers unchanged. -/
theorem run_append_bits {m r : ℕ} (M : StreamingProgram m r) (k : ℕ) (q : Fin (m + 1))
    (reg : Fin r → ℕ) (bits : List Bool) : M.run k (q, reg, bits) =
      ((M.run k (q, reg, [])).1, (M.run k (q, reg, [])).2.1,
        bits ++ (M.run k (q, reg, [])).2.2) := by
  induction k generalizing q reg bits with
  | zero => simp
  | succ k ih =>
    refine Fin.lastCases (by simp) (fun i ↦ ?_) q
    cases hM : M i with
    | inc j q' =>
      simp only [run_succ, stepOrStay_of_step (step_castSucc_inc M hM reg bits),
        stepOrStay_of_step (step_castSucc_inc M hM reg [])]
      exact ih q' _ bits
    | jzdec j q₀ q₁ =>
      cases hj : reg j with
      | zero =>
        simp only [run_succ, stepOrStay_of_step (step_castSucc_jzdec_zero M hM hj bits),
          stepOrStay_of_step (step_castSucc_jzdec_zero M hM hj [])]
        exact ih q₀ reg bits
      | succ d =>
        simp only [run_succ, stepOrStay_of_step (step_castSucc_jzdec_pos M hM hj bits),
          stepOrStay_of_step (step_castSucc_jzdec_pos M hM hj [])]
        exact ih q₁ _ bits
    | emit b q' =>
      simp only [run_succ, stepOrStay_of_step (step_castSucc_emit M hM reg bits),
        stepOrStay_of_step (step_castSucc_emit M hM reg []), List.nil_append]
      rw [ih q' reg (bits ++ [b]), ih q' reg [b], List.append_assoc]

/-- Streaming program `M` outputs `s : List Bool` from initial registers `initReg`. -/
@[expose] def Outputs {m r : ℕ} (M : StreamingProgram m r) (initReg : Fin r → ℕ)
    (s : List Bool) : Prop :=
  ∃ k, (M.run k (0, initReg, [])).1 = Fin.last m ∧ (M.run k (0, initReg, [])).2.2 = s

/-- Unfolding equation for `Computability.StreamingProgram.Outputs`. -/
theorem outputs_def {m r : ℕ} (M : StreamingProgram m r) (initReg : Fin r → ℕ) (s : List Bool) :
    M.Outputs initReg s = (∃ k, (M.run k (0, initReg, [])).1 = Fin.last m ∧
      (M.run k (0, initReg, [])).2.2 = s) := rfl

/-- Characterization of `Computability.StreamingProgram.Outputs`. -/
@[grind =] theorem outputs_iff {m r : ℕ} (M : StreamingProgram m r) (initReg : Fin r → ℕ)
    (s : List Bool) : M.Outputs initReg s ↔ ∃ k, (M.run k (0, initReg, [])).1 = Fin.last m ∧
      (M.run k (0, initReg, [])).2.2 = s := Iff.rfl

/-- Determinism of `Computability.StreamingProgram.Outputs`. -/
theorem outputs_unique {m r : ℕ} {M : StreamingProgram m r} {initReg : Fin r → ℕ}
    {s₁ s₂ : List Bool} (h₁ : M.Outputs initReg s₁) (h₂ : M.Outputs initReg s₂) : s₁ = s₂ := by
  rcases h₁ with ⟨k₁, hq₁, hs₁⟩
  rcases h₂ with ⟨k₂, hq₂, hs₂⟩
  rcases le_total k₁ k₂ with hle | hle
  · rw [← hs₁, ← hs₂, run_eq_of_le hq₁ hle]
  · rw [← hs₁, ← hs₂, run_eq_of_le hq₂ hle]

/-- Streaming program `M` outputs `s` within `T` steps from `initReg`. -/
@[expose] def OutputsWithin {m r : ℕ} (M : StreamingProgram m r) (initReg : Fin r → ℕ)
    (T : ℕ) (s : List Bool) : Prop :=
  ∃ k ≤ T, (M.run k (0, initReg, [])).1 = Fin.last m ∧ (M.run k (0, initReg, [])).2.2 = s

/-- Unfolding equation for `Computability.StreamingProgram.OutputsWithin`. -/
theorem outputsWithin_def {m r : ℕ} (M : StreamingProgram m r) (initReg : Fin r → ℕ) (T : ℕ)
    (s : List Bool) : M.OutputsWithin initReg T s = (∃ k ≤ T,
      (M.run k (0, initReg, [])).1 = Fin.last m ∧ (M.run k (0, initReg, [])).2.2 = s) := rfl

/-- Characterization of `Computability.StreamingProgram.OutputsWithin`. -/
@[grind =] theorem outputsWithin_iff {m r : ℕ} (M : StreamingProgram m r) (initReg : Fin r → ℕ)
    (T : ℕ) (s : List Bool) : M.OutputsWithin initReg T s ↔ ∃ k ≤ T,
      (M.run k (0, initReg, [])).1 = Fin.last m ∧ (M.run k (0, initReg, [])).2.2 = s := Iff.rfl

/-- Step-bounded output `OutputsWithin` is monotone in the step budget `T`. -/
theorem outputsWithin_mono {m r : ℕ} {M : StreamingProgram m r} {initReg : Fin r → ℕ}
    {T₁ T₂ : ℕ} {s : List Bool} (hT : T₁ ≤ T₂) (h : M.OutputsWithin initReg T₁ s) :
    M.OutputsWithin initReg T₂ s := let ⟨k, hk, hq, hs⟩ := h; ⟨k, hk.trans hT, hq, hs⟩

/-- Drop the step bound from `M.OutputsWithin initReg T s` to obtain `M.Outputs initReg s`. -/
theorem OutputsWithin.outputs {m r : ℕ} {M : StreamingProgram m r} {initReg : Fin r → ℕ}
    {T : ℕ} {s : List Bool} (h : M.OutputsWithin initReg T s) : M.Outputs initReg s :=
  let ⟨k, _, hq, hs⟩ := h; ⟨k, hq, hs⟩

/-- Equivalence between unbounded output `M.Outputs` and existence of a step bound. -/
theorem outputs_iff_exists_outputsWithin {m r : ℕ} (M : StreamingProgram m r)
    (initReg : Fin r → ℕ) (s : List Bool) :
    M.Outputs initReg s ↔ ∃ T, M.OutputsWithin initReg T s :=
  ⟨fun ⟨k, hq, hs⟩ ↦ ⟨k, k, le_rfl, hq, hs⟩, fun ⟨_, h⟩ ↦ h.outputs⟩

/-! ### Register-machine embedding and sequential composition -/

/-- Embed `M : RegisterMachine.Program m r` into `StreamingProgram m r` without emitting. -/
@[expose] def ofRegisterMachine {m r : ℕ} (M : RegisterMachine.Program m r) :
    StreamingProgram m r := fun i ↦ StreamingInstr.ofRegisterInstr (M i)
@[simp, grind =] theorem ofRegisterMachine_apply {m r : ℕ} (M : RegisterMachine.Program m r)
    (i : Fin m) : ofRegisterMachine M i = StreamingInstr.ofRegisterInstr (M i) := rfl

/-- Running `ofRegisterMachine M` simulates `M.run` step-for-step while preserving `bits`. -/
theorem run_ofRegisterMachine {m r : ℕ} (M : RegisterMachine.Program m r) (k : ℕ)
    (q : Fin (m + 1)) (reg : Fin r → ℕ) (bits : List Bool) :
    (ofRegisterMachine M).run k (q, reg, bits) =
      ((M.run k (q, reg)).1, (M.run k (q, reg)).2, bits) := by
  induction k generalizing q reg with
  | zero => simp
  | succ k ih =>
    refine Fin.lastCases (by simp [ih]) (fun i ↦ ?_) q; cases hM : M i with
    | inc j q' =>
      simp only [run_succ, stepOrStay_of_step (step_castSucc_inc _
        (by simp [ofRegisterMachine, hM] : ofRegisterMachine M i = .inc j q') reg bits),
        RegisterMachine.Program.run_succ, RegisterMachine.Program.stepOrStay_of_step
          (RegisterMachine.Program.step_castSucc_inc M hM reg)]; exact ih q' _
    | jzdec j q₀ q₁ =>
      have hS : ofRegisterMachine M i = .jzdec j q₀ q₁ := by simp [ofRegisterMachine, hM]
      cases hj : reg j with
      | zero =>
        simp only [run_succ, stepOrStay_of_step (step_castSucc_jzdec_zero _ hS hj bits),
          RegisterMachine.Program.run_succ, RegisterMachine.Program.stepOrStay_of_step
            (RegisterMachine.Program.step_castSucc_jzdec_zero M hM hj)]; exact ih q₀ reg
      | succ d =>
        simp only [run_succ, stepOrStay_of_step (step_castSucc_jzdec_pos _ hS hj bits),
          RegisterMachine.Program.run_succ, RegisterMachine.Program.stepOrStay_of_step
            (RegisterMachine.Program.step_castSucc_jzdec_pos M hM hj)]; exact ih q₁ _

private theorem step_of_embed {m₁ m₂ r : ℕ} {M₁ : StreamingProgram m₁ r}
    {M₂ : StreamingProgram m₂ r} (φ : Fin (m₁ + 1) → Fin (m₂ + 1)) (ψ : Fin m₁ → Fin m₂)
    (hφ : ∀ i : Fin m₁, φ i.castSucc = (ψ i).castSucc)
    (hM : ∀ i : Fin m₁, M₂ (ψ i) = (M₁ i).mapStates φ)
    {q q' : Fin (m₁ + 1)} {reg reg' : Fin r → ℕ} {bits bits' : List Bool}
    (h : M₁.step (q, reg, bits) = some (q', reg', bits')) :
    M₂.step (φ q, reg, bits) = some (φ q', reg', bits') := by
  refine Fin.lastCases (fun h ↦ by simp at h) (fun i h ↦ ?_) q h; rw [hφ i]
  cases hMi : M₁ i with
  | inc j q₁ =>
    simp only [step_castSucc_inc M₁ hMi, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; exact step_castSucc_inc M₂ (by rw [hM i, hMi]; rfl) reg bits
  | jzdec j q₀ q₁ => cases hj : reg j with
    | zero =>
      simp only [step_castSucc_jzdec_zero M₁ hMi hj, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact step_castSucc_jzdec_zero M₂ (q₁ := φ q₁) (by rw [hM i, hMi]; rfl) hj bits
    | succ d =>
      simp only [step_castSucc_jzdec_pos M₁ hMi hj, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact step_castSucc_jzdec_pos M₂ (q₀ := φ q₀) (by rw [hM i, hMi]; rfl) hj bits
  | emit b q₁ =>
    simp only [step_castSucc_emit M₁ hMi, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; exact step_castSucc_emit M₂ (by rw [hM i, hMi]; rfl) reg bits

private theorem run_of_embed {m₁ m₂ r : ℕ} {M₁ : StreamingProgram m₁ r}
    {M₂ : StreamingProgram m₂ r} (φ : Fin (m₁ + 1) → Fin (m₂ + 1)) (ψ : Fin m₁ → Fin m₂)
    (hφ : ∀ i : Fin m₁, φ i.castSucc = (ψ i).castSucc)
    (hM : ∀ i : Fin m₁, M₂ (ψ i) = (M₁ i).mapStates φ)
    {k : ℕ} {q : Fin (m₁ + 1)} {reg : Fin r → ℕ} {bits : List Bool}
    (hne : ∀ t < k, (M₁.run t (q, reg, bits)).1 ≠ Fin.last m₁) :
    M₂.run k (φ q, reg, bits) =
      (φ (M₁.run k (q, reg, bits)).1, (M₁.run k (q, reg, bits)).2) := by
  induction k generalizing q reg bits with
  | zero => rfl
  | succ k ih =>
    have hsne : M₁.step (q, reg, bits) ≠ none := by
      rw [ne_eq, step_eq_none_iff]; exact hne 0 (Nat.zero_lt_succ k)
    obtain ⟨⟨q₁, reg₁, bits₁⟩, hs⟩ := Option.ne_none_iff_exists'.1 hsne
    rw [run_succ, stepOrStay_of_step (step_of_embed φ ψ hφ hM hs), run_succ, stepOrStay_of_step hs]
    exact ih fun t ht ↦ by
      have h := hne (t + 1) (Nat.succ_lt_succ ht); rwa [run_succ, stepOrStay_of_step hs] at h

/-- Sequential composition `M₁.seq M₂`: executes `M₁`, redirects `Fin.last m₁` to state `0` of
`M₂`, and halts at `Fin.last (m₁ + m₂)`. -/
@[expose] def seq {m₁ m₂ r : ℕ} (M₁ : StreamingProgram m₁ r) (M₂ : StreamingProgram m₂ r) :
    StreamingProgram (m₁ + m₂) r :=
  Fin.addCases (fun i ↦ (M₁ i).mapStates (RegisterMachine.Program.castLeft m₂))
    (fun i ↦ (M₂ i).mapStates (Fin.natAdd m₁))

/-- Left-half embedding of `M₁` inside `M₁.seq M₂` before `M₁` reaches its halting state
`Fin.last m₁`. -/
theorem run_seq_left_of_ne_last {m₁ m₂ r : ℕ} (M₁ : StreamingProgram m₁ r)
    (M₂ : StreamingProgram m₂ r) {k : ℕ} {q : Fin (m₁ + 1)} {reg : Fin r → ℕ} {bits : List Bool}
    (hne : ∀ t < k, (M₁.run t (q, reg, bits)).1 ≠ Fin.last m₁) :
    (M₁.seq M₂).run k (RegisterMachine.Program.castLeft m₂ q, reg, bits) =
      (RegisterMachine.Program.castLeft m₂ (M₁.run k (q, reg, bits)).1,
        (M₁.run k (q, reg, bits)).2) :=
  run_of_embed (RegisterMachine.Program.castLeft m₂) (Fin.castAdd m₂)
    (RegisterMachine.Program.castLeft_castSucc m₂) (fun i ↦ by simp [seq]) hne

/-- Right-half embedding of `M₂` inside `M₁.seq M₂` after control enters `Fin.natAdd m₁ q`. -/
theorem run_seq_right {m₁ m₂ r : ℕ} (M₁ : StreamingProgram m₁ r) (M₂ : StreamingProgram m₂ r)
    (k : ℕ) (q : Fin (m₂ + 1)) (reg : Fin r → ℕ) (bits : List Bool) :
    (M₁.seq M₂).run k (Fin.natAdd m₁ q, reg, bits) =
      (Fin.natAdd m₁ (M₂.run k (q, reg, bits)).1, (M₂.run k (q, reg, bits)).2) := by
  induction k generalizing q reg bits with
  | zero => rfl
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) q
    · have hlast : Fin.natAdd m₁ (Fin.last m₂) = Fin.last (m₁ + m₂) := Fin.ext rfl
      rw [hlast, run_last, run_last, hlast]
    · have hsne : M₂.step (i.castSucc, reg, bits) ≠ none := by
        rw [ne_eq, step_eq_none_iff]
        exact Fin.castSucc_ne_last i
      obtain ⟨⟨q₁, reg₁, bits₁⟩, hs⟩ := Option.ne_none_iff_exists'.1 hsne
      have hs' := step_of_embed (M₁ := M₂) (M₂ := M₁.seq M₂) (Fin.natAdd m₁)
        (Fin.natAdd m₁) (fun _ ↦ Fin.ext rfl) (fun j ↦ by simp [seq]) hs
      rw [run_succ, stepOrStay_of_step hs', run_succ, stepOrStay_of_step hs]
      exact ih q₁ reg₁ bits₁

/-- Composing a halting run of `M₁` with a run of `M₂` yields a run of `M₁.seq M₂` within
`k₁ + k₂` steps. -/
theorem run_seq_of_runs {m₁ m₂ r : ℕ} {M₁ : StreamingProgram m₁ r}
    {M₂ : StreamingProgram m₂ r} {k₁ k₂ : ℕ} {reg₀ reg₁ reg₂ : Fin r → ℕ}
    {bits₀ bits₁ bits₂ : List Bool} {q₂ : Fin (m₂ + 1)}
    (h₁ : M₁.run k₁ (0, reg₀, bits₀) = (Fin.last m₁, reg₁, bits₁))
    (h₂ : M₂.run k₂ (0, reg₁, bits₁) = (q₂, reg₂, bits₂)) :
    ∃ k ≤ k₁ + k₂, (M₁.seq M₂).run k (0, reg₀, bits₀) =
      (Fin.natAdd m₁ q₂, reg₂, bits₂) := by
  classical
  have hex : ∃ t, (M₁.run t (0, reg₀, bits₀)).1 = Fin.last m₁ := ⟨k₁, congrArg Prod.fst h₁⟩
  let t₁ := Nat.find hex
  have ht₁_le : t₁ ≤ k₁ := Nat.find_min' hex (congrArg Prod.fst h₁)
  have ht₁_eq : M₁.run t₁ (0, reg₀, bits₀) = (Fin.last m₁, reg₁, bits₁) :=
    (run_eq_of_le (Nat.find_spec hex) ht₁_le).symm.trans h₁
  have hL : (M₁.seq M₂).run t₁ (0, reg₀, bits₀) =
      (Fin.natAdd m₁ (0 : Fin (m₂ + 1)), reg₁, bits₁) := by
    rw [← RegisterMachine.Program.castLeft_zero m₁ m₂,
      run_seq_left_of_ne_last M₁ M₂ (fun t ht ↦ Nat.find_min hex ht), ht₁_eq,
      RegisterMachine.Program.castLeft_last]
  refine ⟨t₁ + k₂, Nat.add_le_add_right ht₁_le k₂, ?_⟩
  rw [run_add, hL, run_seq_right, h₂]

end StreamingProgram

/-! ### Sentinel LSB-first binary list coding -/

/-- Least-significant-bit-first encoding of `List Bool` into positive natural numbers (`n ≥ 1`),
mapping `[] ↦ 1` and `b :: bs ↦ cond b 1 0 + 2 * encodeBitsLSB bs`. -/
@[expose] def encodeBitsLSB : List Bool → ℕ
  | [] => 1
  | b :: bs => cond b 1 0 + 2 * encodeBitsLSB bs

@[simp, grind =] theorem encodeBitsLSB_nil : encodeBitsLSB [] = 1 := rfl

@[simp, grind =] theorem encodeBitsLSB_cons (b : Bool) (bs : List Bool) :
    encodeBitsLSB (b :: bs) = cond b 1 0 + 2 * encodeBitsLSB bs := rfl

/-- Every sentinel LSB-first codeword `encodeBitsLSB s` is at least `1`. -/
theorem one_le_encodeBitsLSB (s : List Bool) : 1 ≤ encodeBitsLSB s := by
  induction s with
  | nil => simp
  | cons b _ ih =>
    cases b
    · simp; omega
    · simp

/-- Every sentinel LSB-first codeword `encodeBitsLSB s` is nonzero. -/
theorem encodeBitsLSB_ne_zero (s : List Bool) : encodeBitsLSB s ≠ 0 :=
  Nat.one_le_iff_ne_zero.mp (one_le_encodeBitsLSB s)

/-- Inverse LSB-first decoding `ℕ → List Bool` stripping the leading sentinel `1` bit. -/
@[expose] def decodeBitsLSB (n : ℕ) : List Bool :=
  if n ≤ 1 then [] else decide (n % 2 = 1) :: decodeBitsLSB (n / 2)

@[simp, grind =] theorem decodeBitsLSB_zero : decodeBitsLSB 0 = [] := by simp [decodeBitsLSB]

@[simp, grind =] theorem decodeBitsLSB_one : decodeBitsLSB 1 = [] := by simp [decodeBitsLSB]

/-- One-step unfolding of `decodeBitsLSB n` when `2 ≤ n`. -/
theorem decodeBitsLSB_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    decodeBitsLSB n = decide (n % 2 = 1) :: decodeBitsLSB (n / 2) := by
  rw [decodeBitsLSB, ite_eq_right (fun h ↦ by omega)]

/-- `decodeBitsLSB` is a left inverse to `encodeBitsLSB` on all `s : List Bool`. -/
@[simp, grind =] theorem decodeBitsLSB_encodeBitsLSB (s : List Bool) :
    decodeBitsLSB (encodeBitsLSB s) = s := by
  induction s with
  | nil => simp
  | cons b bs ih =>
    have hbs := one_le_encodeBitsLSB bs
    have htwo : 2 ≤ encodeBitsLSB (b :: bs) := by
      cases b
      · simp; omega
      · simp; omega
    have hmod : decide ((encodeBitsLSB (b :: bs)) % 2 = 1) = b := by cases b <;> simp
    have hdiv : (encodeBitsLSB (b :: bs)) / 2 = encodeBitsLSB bs := by
      cases b
      · simp
      · simp; omega
    rw [decodeBitsLSB_of_two_le htwo, hmod, hdiv, ih]

/-- `encodeBitsLSB` is a left inverse to `decodeBitsLSB` on all `n ≥ 1`. -/
theorem encodeBitsLSB_decodeBitsLSB {n : ℕ} (hn : 1 ≤ n) :
    encodeBitsLSB (decodeBitsLSB n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_trichotomy n 1 with h0 | rfl | h2
    · omega
    · simp
    · rw [decodeBitsLSB_of_two_le h2, encodeBitsLSB_cons, ih (n / 2) (by omega) (by omega)]
      cases hmod : decide (n % 2 = 1) <;> simp at hmod ⊢ <;> omega

/-- `Computability.encodeBitsLSB` is injective on `List Bool`. -/
theorem encodeBitsLSB_injective : Function.Injective encodeBitsLSB :=
  fun _ _ h ↦ by simpa using congrArg decodeBitsLSB h

@[simp, grind =] theorem encodeBitsLSB_inj {s₁ s₂ : List Bool} :
    encodeBitsLSB s₁ = encodeBitsLSB s₂ ↔ s₁ = s₂ := encodeBitsLSB_injective.eq_iff

/-- `Computability.encodeBitsLSB` is primitive recursive. -/
theorem primrec_encodeBitsLSB : Primrec encodeBitsLSB := by
  have hfold : ∀ s : List Bool, encodeBitsLSB s = s.foldr (fun b acc ↦ cond b 1 0 + 2 * acc) 1 :=
    fun s ↦ by induction s with | nil => rfl | cons b bs ih => simp [ih]
  refine Primrec.of_eq ?_ (fun s ↦ (hfold s).symm)
  exact Primrec.list_foldr Primrec.id (Primrec.const 1)
    (Primrec.nat_add.comp (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.const 1)
      (Primrec.const 0)) (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.snd.comp Primrec.snd))).to₂

private def decodeBitsStep (st : ℕ × List Bool) : ℕ × List Bool :=
  if st.1 ≤ 1 then st else (st.1 / 2, decide (st.1 % 2 = 1) :: st.2)

private theorem primrec_decodeBitsStep : Primrec decodeBitsStep :=
  Primrec.ite (Primrec.nat_le.comp Primrec.fst (Primrec.const 1)) Primrec.id
    ((Primrec.nat_div.comp Primrec.fst (Primrec.const 2)).pair (Primrec.list_cons.comp
      ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
        (Primrec.const 1)).decide) Primrec.snd))

private theorem iterate_decodeBitsStep : ∀ (m k : ℕ) (acc : List Bool), m ≤ k →
    decodeBitsStep^[k] (m, acc) = (if m = 0 then 0 else 1, (decodeBitsLSB m).reverse ++ acc) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k acc hmk; by_cases hm1 : m ≤ 1
    · have hfix : ∀ t : ℕ, decodeBitsStep^[t] (m, acc) = (m, acc) := fun t ↦ by
        induction t with | zero => rfl | succ t iht =>
          rw [Function.iterate_succ_apply, show decodeBitsStep (m, acc) = (m, acc) from by
            simp [decodeBitsStep, hm1], iht]
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp [hfix]
      · obtain rfl : m = 1 := by omega
        simp [hfix]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hstep : decodeBitsStep (m, acc) = (m / 2, decide (m % 2 = 1) :: acc) := by
        simp [decodeBitsStep, hm1]
      rw [Function.iterate_succ_apply, hstep, ih (m / 2) (by omega) k' _ (by omega)]
      have hm0 : m ≠ 0 := by omega
      have hm2 : m / 2 ≠ 0 := by omega
      simp [hm0, hm2, decodeBitsLSB_of_two_le (by omega : 2 ≤ m)]

/-- `Computability.decodeBitsLSB` is primitive recursive. -/
theorem primrec_decodeBitsLSB : Primrec decodeBitsLSB := by
  have h : Primrec (fun n : ℕ ↦ ((decodeBitsStep^[n] (n, [])).2).reverse) :=
    Primrec.list_reverse.comp (Primrec.snd.comp (Primrec.nat_iterate Primrec.id
      (Primrec.id.pair (Primrec.const [])) (primrec_decodeBitsStep.comp Primrec.snd).to₂))
  refine h.of_eq fun n ↦ ?_; rw [iterate_decodeBitsStep n n [] le_rfl]; simp

/-! ### Universal prefix-free streaming machine -/

/-- 10-state streaming subroutine decoding `m = encodeBitsLSB s` in `regA` (with scratch `regB = 0`)
and emitting `s` in LSB-first order before halting. -/
@[expose] def emitLSBProg {r : ℕ} (regA regB : Fin r) : StreamingProgram 10 r :=
  ![.jzdec regA (Fin.last 10) 1, .jzdec regA (Fin.last 10) 2, .inc regB 3,
    .jzdec regA 6 4, .jzdec regA 7 5, .inc regB 3,
    .emit false 8, .emit true 8, .jzdec regB 0 9, .inc regA 8]

private theorem cfg_reg_ext {m r : ℕ} {q : Fin (m + 1)} {reg₁ reg₂ : Fin r → ℕ}
    {bits : List Bool} (h : ∀ j, reg₁ j = reg₂ j) : (q, reg₁, bits) = (q, reg₂, bits) := by
  rw [funext h]

private theorem emitLSBProg_halve {r : ℕ} (regA regB : Fin r) (hne : regA ≠ regB) (r0 : Bool) :
    ∀ (q b : ℕ) (reg : Fin r → ℕ) (bits : List Bool),
      reg regA = 2 * q + cond r0 1 0 → reg regB = b →
      ∃ k : ℕ, (emitLSBProg regA regB).run k (3, reg, bits) =
        (cond r0 7 6, Function.update (Function.update reg regA 0) regB (b + q), bits) := by
  let P := emitLSBProg regA regB
  intro q; induction q with
  | zero =>
    intro b reg bits ha hb; cases r0
    · have ha0 : reg regA = 0 := by simpa using ha
      refine ⟨1, StreamingProgram.run_step_add
        (P.step_castSucc_jzdec_zero (i := 3) (q₀ := 6) (q₁ := 4) rfl ha0 bits) ?_⟩
      rw [StreamingProgram.run_zero]; apply cfg_reg_ext; intro j
      rcases eq_or_ne j regB with rfl | hjB <;>
        [simp [hb]; (rcases eq_or_ne j regA with rfl | hjA <;> [simp [ha0, hjB]; simp [hjB, hjA]])]
    · have ha1 : reg regA = 1 := by simpa using ha
      refine ⟨2, StreamingProgram.run_step_add
        (P.step_castSucc_jzdec_pos (i := 3) (q₀ := 6) (q₁ := 4) rfl ha1 bits)
        (StreamingProgram.run_step_add (P.step_castSucc_jzdec_zero (i := 4) (q₀ := 7) (q₁ := 5)
          rfl (Function.update_self regA 0 reg) bits) ?_)⟩
      rw [StreamingProgram.run_zero]; apply cfg_reg_ext; intro j
      rcases eq_or_ne j regB with rfl | hjB <;> [simp [hb, hne.symm];
        (rcases eq_or_ne j regA with rfl | hjA <;> [simp [hjB]; simp [hjB, hjA]])]
  | succ q ih =>
    intro b reg bits ha hb
    let reg₁ := Function.update reg regA (2 * q + cond r0 1 0 + 1)
    let reg₂ := Function.update reg₁ regA (2 * q + cond r0 1 0)
    let reg₃ := Function.update reg₂ regB (reg₂ regB + 1)
    obtain ⟨k, hk⟩ := ih (b + 1) reg₃ bits (by simp [reg₃, reg₂, Function.update_of_ne hne])
      (by simp [reg₃, reg₂, reg₁, Function.update_of_ne hne.symm, hb])
    refine ⟨k + 3, StreamingProgram.run_step_add (P.step_castSucc_jzdec_pos (i := 3) (q₀ := 6)
      (q₁ := 4) rfl (by omega : reg regA = (2 * q + cond r0 1 0 + 1) + 1) bits)
      (StreamingProgram.run_step_add (P.step_castSucc_jzdec_pos (i := 4) (q₀ := 7) (q₁ := 5) rfl
        (Function.update_self regA _ reg : reg₁ regA = (2 * q + cond r0 1 0) + 1) bits)
        (StreamingProgram.run_step_add
          (P.step_castSucc_inc (i := 5) (j := regB) (q' := 3) rfl reg₂ bits) ?_))⟩
    rw [hk]; apply cfg_reg_ext; intro j
    rcases eq_or_ne j regB with rfl | hjB <;> [simp [Nat.add_assoc, Nat.add_comm 1 q];
      (rcases eq_or_ne j regA with rfl | hjA <;> [simp [hjB]; simp [reg₃, reg₂, reg₁, hjB, hjA]])]

private theorem emitLSBProg_moveBack {r : ℕ} (regA regB : Fin r) (hne : regA ≠ regB) :
    ∀ (b : ℕ) (reg : Fin r → ℕ) (bits : List Bool), reg regB = b →
      ∃ k : ℕ, (emitLSBProg regA regB).run k (8, reg, bits) =
        (0, Function.update (Function.update reg regA (reg regA + b)) regB 0, bits) := by
  let P := emitLSBProg regA regB
  intro b; induction b with
  | zero =>
    intro reg bits hb
    refine ⟨1, StreamingProgram.run_step_add
      (P.step_castSucc_jzdec_zero (i := 8) (q₀ := 0) (q₁ := 9) rfl hb bits) ?_⟩
    rw [StreamingProgram.run_zero]; apply cfg_reg_ext; intro j
    rcases eq_or_ne j regB with rfl | hjB <;> [simp [hb]; simp [hjB]]
  | succ b ih =>
    intro reg bits hb
    let reg₁ := Function.update reg regB b; let reg₂ := Function.update reg₁ regA (reg₁ regA + 1)
    obtain ⟨k, hk⟩ := ih reg₂ bits (by simp [reg₂, reg₁, Function.update_of_ne hne.symm])
    refine ⟨k + 2, StreamingProgram.run_step_add
      (P.step_castSucc_jzdec_pos (i := 8) (q₀ := 0) (q₁ := 9) rfl hb bits)
      (StreamingProgram.run_step_add
        (P.step_castSucc_inc (i := 9) (j := regA) (q' := 8) rfl reg₁ bits) ?_)⟩
    rw [hk]; apply cfg_reg_ext; intro j
    rcases eq_or_ne j regB with rfl | hjB <;> [simp; (rcases eq_or_ne j regA with rfl | hjA <;>
      [simp [reg₂, reg₁, Function.update_of_ne hne, Nat.add_assoc, Nat.add_comm 1 b];
       simp [reg₂, reg₁, hjB, hjA]])]

private theorem emitLSBProg_round {r : ℕ} (regA regB : Fin r) (hne : regA ≠ regB)
    (b : Bool) (q : ℕ) (reg : Fin r → ℕ) (bits : List Bool)
    (ha : reg regA = cond b 1 0 + 2 * (q + 1)) (hb : reg regB = 0) :
    ∃ k : ℕ, (emitLSBProg regA regB).run k (0, reg, bits) =
      (0, Function.update (Function.update reg regA (q + 1)) regB 0, bits ++ [b]) := by
  let P := emitLSBProg regA regB; let reg₁ := Function.update reg regA (cond b 1 0 + 2 * q + 1)
  let reg₂ := Function.update reg₁ regA (2 * q + cond b 1 0)
  let reg₃ := Function.update reg₂ regB (reg₂ regB + 1)
  obtain ⟨k₁, hk₁⟩ := emitLSBProg_halve regA regB hne b q 1 reg₃ bits (by simp [reg₃, reg₂,
    Function.update_of_ne hne]) (by simp [reg₃, reg₂, reg₁, Function.update_of_ne hne.symm, hb])
  let reg₄ := Function.update (Function.update reg₃ regA 0) regB (1 + q)
  have hsEmit : P.step (cond b 7 6, reg₄, bits) = some (8, reg₄, bits ++ [b]) := by
    cases b <;> [exact P.step_castSucc_emit (i := 6) rfl reg₄ bits;
      exact P.step_castSucc_emit (i := 7) rfl reg₄ bits]
  obtain ⟨k₂, hk₂⟩ := emitLSBProg_moveBack regA regB hne (1 + q) reg₄ (bits ++ [b])
    (Function.update_self _ _ _); refine ⟨(k₁ + 3) + (k₂ + 1), ?_⟩
  have hprefix : P.run (k₁ + 3) (0, reg, bits) = (cond b 7 6, reg₄, bits) :=
    StreamingProgram.run_step_add (P.step_castSucc_jzdec_pos (i := 0) (q₀ := Fin.last 10)
      (q₁ := 1) rfl (by cases b <;> omega : reg regA = (cond b 1 0 + 2 * q + 1) + 1) bits)
      (StreamingProgram.run_step_add (P.step_castSucc_jzdec_pos (i := 1) (q₀ := Fin.last 10)
        (q₁ := 2) rfl (by simp [reg₁]; cases b <;> omega :
          reg₁ regA = (2 * q + cond b 1 0) + 1) bits)
        (StreamingProgram.run_step_add
          (P.step_castSucc_inc (i := 2) (j := regB) (q' := 3) rfl reg₂ bits) hk₁))
  rw [StreamingProgram.run_add, hprefix, StreamingProgram.run_step_add hsEmit hk₂]
  apply cfg_reg_ext; intro j
  rcases eq_or_ne j regB with rfl | hjB <;> [simp; (rcases eq_or_ne j regA with rfl | hjA <;>
    [simp [reg₄, Function.update_of_ne hne, Nat.add_comm 1 q];
     simp [reg₄, reg₃, reg₂, reg₁, hjB, hjA]])]

/-- Running `emitLSBProg regA regB` from `(0, reg, bits)` when `reg regA = encodeBitsLSB s` and
`reg regB = 0` halts at `Fin.last 10` with accumulated stream `bits ++ s`. -/
theorem emitLSBProg_halts {r : ℕ} (regA regB : Fin r) (hne : regA ≠ regB) :
    ∀ (s : List Bool) (reg : Fin r → ℕ) (bits : List Bool),
      reg regA = encodeBitsLSB s → reg regB = 0 →
      ∃ k : ℕ, ∃ reg' : Fin r → ℕ,
        (emitLSBProg regA regB).run k (0, reg, bits) = (Fin.last 10, reg', bits ++ s) := by
  let P := emitLSBProg regA regB; intro s; induction s with
  | nil =>
    intro reg bits ha _
    refine ⟨2, Function.update reg regA 0, StreamingProgram.run_step_add
      (P.step_castSucc_jzdec_pos (i := 0) (q₀ := Fin.last 10) (q₁ := 1) rfl
        (by simpa using ha : reg regA = 0 + 1) bits)
      (StreamingProgram.run_step_add (P.step_castSucc_jzdec_zero (i := 1) (q₀ := Fin.last 10)
        (q₁ := 2) rfl (Function.update_self regA 0 reg) bits)
        (by rw [StreamingProgram.run_zero, List.append_nil]))⟩
  | cons b bs ih =>
    intro reg bits ha hb
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (encodeBitsLSB_ne_zero bs)
    obtain ⟨k₁, hk₁⟩ := emitLSBProg_round regA regB hne b q reg bits
      (by simpa [encodeBitsLSB_cons, hq] using ha) hb
    let reg₁ := Function.update (Function.update reg regA (q + 1)) regB 0
    obtain ⟨k₂, reg', hk₂⟩ := ih reg₁ (bits ++ [b])
      (by simp [reg₁, Function.update_of_ne hne, hq]) (Function.update_self _ _ _)
    exact ⟨k₁ + k₂, reg', by
      rw [StreamingProgram.run_add, hk₁, hk₂, List.append_assoc, List.singleton_append]⟩

/-- Primitive-recursive stage evaluator for `fun p : List Bool ↦ univPrefixMachine p []`. -/
noncomputable def univStageEval (n t : ℕ) : ℕ :=
  ((evalPrefixStage univPrefixCode (decodeBitsLSB n) [] t).map encodeBitsLSB).getD 0

/-- `Computability.univStageEval` is primitive recursive in both arguments `(n, t)`. -/
theorem primrec₂_univStageEval : Primrec₂ univStageEval := by
  have heval : Primrec (fun nt : ℕ × ℕ ↦
      evalPrefixStage univPrefixCode (decodeBitsLSB nt.1) [] nt.2) :=
    primrec_evalPrefixStage.comp <| ((Primrec.const univPrefixCode).pair
      ((primrec_decodeBitsLSB.comp Primrec.fst).pair (Primrec.const []))).pair Primrec.snd
  exact Primrec.option_getD.comp
    (Primrec.option_map heval (primrec_encodeBitsLSB.comp Primrec.snd).to₂) (Primrec.const 0)

/-- Stage evaluator characterization: `univStageEval (encodeBitsLSB p) t = encodeBitsLSB s` iff
`evalPrefixStage univPrefixCode p [] t = some s`. -/
theorem univStageEval_eq_encodeBitsLSB_iff (p : List Bool) (t : ℕ) (s : List Bool) :
    univStageEval (encodeBitsLSB p) t = encodeBitsLSB s ↔
      evalPrefixStage univPrefixCode p [] t = some s := by
  simp only [univStageEval, decodeBitsLSB_encodeBitsLSB]
  cases hst : evalPrefixStage univPrefixCode p [] t with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    exact ⟨fun h ↦ absurd h.symm (encodeBitsLSB_ne_zero s), fun h ↦ by cases h⟩
  | some s' => simp only [Option.map_some, Option.getD_some, Option.some.injEq, encodeBitsLSB_inj]

/-- Prefix-free universal machine evaluation `univPrefixMachine p [] = Part.some s` in terms of
`Computability.univStageEval`. -/
theorem univPrefixMachine_eq_some_iff_exists_univStageEval (p s : List Bool) :
    univPrefixMachine p [] = Part.some s ↔
      ∃ t : ℕ, univStageEval (encodeBitsLSB p) t = encodeBitsLSB s := by
  rw [Part.eq_some_iff, ← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff]
  simp only [Option.mem_def, univStageEval_eq_encodeBitsLSB_iff]

private theorem exists_rm_univStageEval :
    ∃ (mf sf : ℕ) (Mf : RegisterMachine.Program mf (2 + sf + 1)),
      Mf.Computes (fun v : List.Vector ℕ 2 ↦ univStageEval v.head v.tail.head) :=
  RegisterMachine.exists_computes_of_primrec' (Nat.Primrec'.prim_iff₂.2 primrec₂_univStageEval)

private noncomputable def mfUniv : ℕ := Classical.choose exists_rm_univStageEval

private noncomputable def sfUniv : ℕ :=
  Classical.choose (Classical.choose_spec exists_rm_univStageEval)

private noncomputable def rmUniv : RegisterMachine.Program mfUniv (2 + sfUniv + 1) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec exists_rm_univStageEval))

private theorem rmUniv_computes :
    rmUniv.Computes (fun v : List.Vector ℕ 2 ↦ univStageEval v.head v.tail.head) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec exists_rm_univStageEval))

/-- Number of non-halting states of `Computability.univProg`. -/
noncomputable def mUniv : ℕ := mfUniv + 3 + 10

/-- Number of auxiliary registers of `Computability.univProg` beyond register `0`. -/
noncomputable def rUniv : ℕ := 2 + sfUniv + 1

private noncomputable def regStage : Fin (rUniv + 1) := ⟨1, by rw [rUniv]; omega⟩

private noncomputable def regOut : Fin (rUniv + 1) := ⟨2, by rw [rUniv]; omega⟩

private noncomputable def regScratch : Fin (rUniv + 1) := ⟨2 + sfUniv + 1, by rw [rUniv]; omega⟩

private theorem regOut_ne_regScratch : regOut ≠ regScratch :=
  Fin.ne_of_val_ne (by simp [regOut, regScratch]; omega)

private noncomputable def embedReg : Fin (2 + sfUniv + 1) → Fin (rUniv + 1) :=
  fun i ↦ ⟨i.1, by rw [rUniv]; omega⟩

private theorem embedReg_injective : Function.Injective embedReg :=
  fun _ _ h ↦ Fin.ext (by simpa [embedReg] using congrArg Fin.val h)

private noncomputable def searchPrefixProg : StreamingProgram (mfUniv + 3) (rUniv + 1) :=
  Fin.addCases (fun i ↦ (StreamingProgram.ofRegisterMachine
    (rmUniv.mapRegs embedReg) i).mapStates (RegisterMachine.Program.castLeft 3))
    fun j : Fin 3 ↦ match j with
      | ⟨0, _⟩ => .jzdec regOut ⟨mfUniv + 1, by omega⟩ ⟨mfUniv + 2, by omega⟩
      | ⟨1, _⟩ => .inc regStage 0 | ⟨2, _⟩ => .inc regOut (Fin.last (mfUniv + 3))

/-- Explicit universal prefix-free streaming machine program simulating `univPrefixMachine`. -/
noncomputable def univProg : StreamingProgram mUniv (rUniv + 1) :=
  searchPrefixProg.seq (emitLSBProg regOut regScratch)

/-- Universal prefix-free streaming machine `Σ m r : ℕ, StreamingProgram m r` simulating
`Computability.univPrefixMachine`. -/
noncomputable def univStreamingMachine : Σ m r : ℕ, StreamingProgram m r :=
  ⟨mUniv, rUniv + 1, univProg⟩

private noncomputable def searchCfg (n t : ℕ) : Fin (rUniv + 1) → ℕ :=
  fun j ↦ if j.1 = 0 then n else if j.1 = 1 then t else 0

private theorem searchCfg_zero_eq_cons (n : ℕ) :
    searchCfg n 0 = Fin.cons n (fun _ : Fin rUniv ↦ 0) := by
  ext j
  refine Fin.cases (by simp [searchCfg]) (fun i ↦ ?_) j
  by_cases hi : i.1 = 0 <;> simp [searchCfg, hi]

private theorem searchPrefixProg_q0 :
    searchPrefixProg (Fin.natAdd mfUniv ⟨0, by omega⟩) =
      .jzdec regOut ⟨mfUniv + 1, by omega⟩ ⟨mfUniv + 2, by omega⟩ := by
  rw [searchPrefixProg, Fin.addCases_right]

private theorem searchPrefixProg_q1 :
    searchPrefixProg (Fin.natAdd mfUniv ⟨1, by omega⟩) = .inc regStage 0 := by
  rw [searchPrefixProg, Fin.addCases_right]

private theorem searchPrefixProg_q2 :
    searchPrefixProg (Fin.natAdd mfUniv ⟨2, by omega⟩) =
      .inc regOut (Fin.last (mfUniv + 3)) := by rw [searchPrefixProg, Fin.addCases_right]

private theorem searchPrefixProg_run_rm (n t : ℕ) :
    ∃ k : ℕ, searchPrefixProg.run k (0, searchCfg n t, []) =
      ((Fin.natAdd mfUniv ⟨0, by omega⟩).castSucc,
        Function.update (searchCfg n t) regOut (univStageEval n t), []) ∧
      ∀ j ≤ k, (searchPrefixProg.run j (0, searchCfg n t, [])).1 ≠ Fin.last (mfUniv + 3) := by
  -- Step 1: Run the embedded register machine for `univStageEval n t` to completion.
  have hterm : (rmUniv.mapRegs embedReg).Terminates (searchCfg n t)
      (Function.update (searchCfg n t) regOut (univStageEval n t)) := by
    simpa [regOut, embedReg] using rmUniv_computes.terminates_mapRegs embedReg_injective
      (v := n ::ᵥ t ::ᵥ List.Vector.nil) (reg := searchCfg n t)
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i hi ↦ by
        have h0 : i.1 ≠ 0 := by omega
        have h1 : i.1 ≠ 1 := by omega
        simp [searchCfg, embedReg, h0, h1])
  obtain ⟨k, hk, hne⟩ := hterm.exists_minimal
  -- Step 2: Lift the minimal register-machine run into `searchPrefixProg`.
  let S := StreamingProgram.ofRegisterMachine (rmUniv.mapRegs embedReg)
  have hsn : ∀ j < k, (S.run j (0, searchCfg n t, [])).1 ≠ Fin.last mfUniv :=
    fun j hj ↦ by rw [StreamingProgram.run_ofRegisterMachine]; exact hne j hj
  have hL : ∀ j ≤ k, (∀ u < j, (S.run u (0, searchCfg n t, [])).1 ≠ Fin.last mfUniv) →
      searchPrefixProg.run j (0, searchCfg n t, []) =
        (RegisterMachine.Program.castLeft 3 (S.run j (0, searchCfg n t, [])).1,
          (S.run j (0, searchCfg n t, [])).2) := fun j _ hj ↦ by
    have hrunj := StreamingProgram.run_of_embed (M₁ := S) (M₂ := searchPrefixProg)
      (RegisterMachine.Program.castLeft 3) (Fin.castAdd 3)
      (RegisterMachine.Program.castLeft_castSucc 3) (fun i ↦ by simp [searchPrefixProg, S]) hj
    rwa [RegisterMachine.Program.castLeft_zero] at hrunj
  have hrun := hL k le_rfl hsn
  rw [StreamingProgram.run_ofRegisterMachine, hk, RegisterMachine.Program.castLeft_last] at hrun
  refine ⟨k, hrun, fun j hj ↦ ?_⟩
  rcases eq_or_lt_of_le hj with rfl | hjlt
  · rw [hrun]
    exact Fin.ne_of_val_ne (by simp)
  · rw [hL j hj (fun u hu ↦ hsn u (hu.trans hjlt))]
    obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr (hsn j hjlt)
    rw [← hi, RegisterMachine.Program.castLeft_castSucc]
    exact Fin.castSucc_ne_last _

private theorem searchPrefixProg_step_zero (n t : ℕ) (h0 : univStageEval n t = 0) :
    ∃ k ≥ 1, searchPrefixProg.run k (0, searchCfg n t, []) = (0, searchCfg n (t + 1), []) ∧
      ∀ j < k, (searchPrefixProg.run j (0, searchCfg n t, [])).1 ≠ Fin.last (mfUniv + 3) := by
  obtain ⟨k, hrun, hne⟩ := searchPrefixProg_run_rm n t
  have hout0 : Function.update (searchCfg n t) regOut (univStageEval n t) = searchCfg n t := by
    rw [h0, Function.update_eq_self_iff]
    simp [searchCfg, regOut]
  rw [hout0] at hrun
  have hs0 := StreamingProgram.step_castSucc_jzdec_zero searchPrefixProg searchPrefixProg_q0
    (by simp [searchCfg, regOut] : searchCfg n t regOut = 0) []
  have hupd : Function.update (searchCfg n t) regStage (searchCfg n t regStage + 1) =
      searchCfg n (t + 1) := by
    ext j
    by_cases hj : j = regStage
    · subst hj
      simp [searchCfg, regStage]
    · have hj1 : j.1 ≠ 1 := fun h ↦ hj (Fin.ext (by simp [regStage, h]))
      simp [Function.update_of_ne hj, searchCfg, hj1]
  refine ⟨k + 2, by omega, ?_, fun j hj ↦ ?_⟩
  · rw [StreamingProgram.run_add, hrun]
    exact StreamingProgram.run_step_add hs0 (StreamingProgram.run_step_add
      (StreamingProgram.step_castSucc_inc searchPrefixProg searchPrefixProg_q1 (searchCfg n t) [])
      (by rw [StreamingProgram.run_zero, hupd]))
  · by_cases hj1 : j ≤ k
    · exact hne j hj1
    · obtain rfl : j = k + 1 := by omega
      rw [StreamingProgram.run_add, hrun,
        StreamingProgram.run_step_add hs0 (StreamingProgram.run_zero _ _), ne_eq, Fin.ext_iff]
      simp

private theorem searchPrefixProg_halts_pos (n t : ℕ) (hpos : univStageEval n t ≠ 0) :
    ∃ k : ℕ, let outCfg := Function.update (searchCfg n t) regOut (univStageEval n t)
      searchPrefixProg.run k (0, searchCfg n t, []) = (Fin.last (mfUniv + 3), outCfg, []) := by
  obtain ⟨k, hrun, _⟩ := searchPrefixProg_run_rm n t
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  let outCfg := Function.update (searchCfg n t) regOut (univStageEval n t)
  let midCfg := Function.update outCfg regOut d
  have hrestore : Function.update midCfg regOut (midCfg regOut + 1) = outCfg := by
    ext j
    by_cases hj : j = regOut <;> simp [midCfg, outCfg, hd, hj]
  refine ⟨k + 2, ?_⟩
  rw [StreamingProgram.run_add, hrun]
  exact StreamingProgram.run_step_add (StreamingProgram.step_castSucc_jzdec_pos searchPrefixProg
    searchPrefixProg_q0 (by simp [outCfg, hd] : outCfg regOut = d + 1) [])
    (StreamingProgram.run_step_add (StreamingProgram.step_castSucc_inc searchPrefixProg
      searchPrefixProg_q2 midCfg []) (by rw [StreamingProgram.run_zero, hrestore]))

private theorem searchPrefixProg_reach_of_forall_zero (n m : ℕ)
    (hz : ∀ v < m, univStageEval n v = 0) :
    ∃ T ≥ m, searchPrefixProg.run T (0, searchCfg n 0, []) = (0, searchCfg n m, []) ∧
      ∀ j < T, (searchPrefixProg.run j (0, searchCfg n 0, [])).1 ≠ Fin.last (mfUniv + 3) := by
  induction m with
  | zero => exact ⟨0, le_rfl, rfl, fun j hj ↦ by omega⟩
  | succ m ih =>
    obtain ⟨T, hTm, hrunT, hneT⟩ := ih fun v hvm ↦ hz v (Nat.lt_succ_of_lt hvm)
    obtain ⟨dt, hdt, hrun_dt, hne_dt⟩ :=
      searchPrefixProg_step_zero n m (hz m (Nat.lt_succ_self m))
    refine ⟨T + dt, by omega, by rw [StreamingProgram.run_add, hrunT, hrun_dt], fun j hj ↦ ?_⟩
    by_cases hjT : j < T
    · exact hneT j hjT
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hjT)
      rw [StreamingProgram.run_add, hrunT]
      exact hne_dt r (by omega)

private theorem univProg_outputs_of_stage (p s : List Bool) (t : ℕ)
    (ht₀ : univStageEval (encodeBitsLSB p) t = encodeBitsLSB s) :
    univProg.Outputs (Fin.cons (encodeBitsLSB p) (fun _ ↦ 0)) s := by
  classical
  -- Step 1: Locate the least halting stage `u` and run `searchPrefixProg` to halt state.
  rw [← searchCfg_zero_eq_cons (encodeBitsLSB p)]
  have hex : ∃ u, univStageEval (encodeBitsLSB p) u ≠ 0 := ⟨t, ht₀ ▸ encodeBitsLSB_ne_zero s⟩
  let u := Nat.find hex
  have hu_pos : univStageEval (encodeBitsLSB p) u ≠ 0 := Nat.find_spec hex
  obtain ⟨T, _, hrunT, _⟩ := searchPrefixProg_reach_of_forall_zero (encodeBitsLSB p) u
    fun v hvu ↦ by by_contra hne0; exact Nat.find_min hex hvu hne0
  obtain ⟨k₁, hk₁⟩ := searchPrefixProg_halts_pos (encodeBitsLSB p) u hu_pos
  let outCfg := Function.update (searchCfg (encodeBitsLSB p) u)
    regOut (univStageEval (encodeBitsLSB p) u)
  have hsearch : searchPrefixProg.run (T + k₁) (0, searchCfg (encodeBitsLSB p) 0, []) =
      (Fin.last (mfUniv + 3), outCfg, []) := by rw [StreamingProgram.run_add, hrunT, hk₁]
  -- Step 2: Identify the stage-`u` output `s'` with `s` by `univPrefixMachine` determinism.
  obtain ⟨s', hs'⟩ : ∃ s' : List Bool, univStageEval (encodeBitsLSB p) u = encodeBitsLSB s' := by
    cases hst : evalPrefixStage univPrefixCode p [] u with
    | none => exact absurd (by simp [univStageEval, hst]) hu_pos
    | some s' => exact ⟨s', (univStageEval_eq_encodeBitsLSB_iff p u s').mpr hst⟩
  have hs_eq : s' = s := Part.mem_unique (o := univPrefixMachine p [])
    (by rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff]
        exact ⟨u, Option.mem_def.mpr ((univStageEval_eq_encodeBitsLSB_iff p u s').mp hs')⟩)
    (by rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff]
        exact ⟨t, Option.mem_def.mpr ((univStageEval_eq_encodeBitsLSB_iff p t s).mp ht₀)⟩)
  subst hs_eq
  -- Step 3: Decode `encodeBitsLSB s'` via `emitLSBProg` and compose via `StreamingProgram.seq`.
  have hscr : outCfg regScratch = 0 := by
    dsimp only [outCfg]
    rw [Function.update_of_ne regOut_ne_regScratch.symm]
    simp [searchCfg, regScratch]
  obtain ⟨k₂, _, hk₂⟩ := emitLSBProg_halts regOut regScratch regOut_ne_regScratch
    s' outCfg [] (by simp [outCfg, hs']) hscr
  rw [List.nil_append] at hk₂
  obtain ⟨k, _, hk⟩ := StreamingProgram.run_seq_of_runs hsearch hk₂
  refine ⟨k, ?_, ?_⟩
  · change ((searchPrefixProg.seq (emitLSBProg regOut regScratch)).run k
      (0, searchCfg (encodeBitsLSB p) 0, [])).1 = Fin.last (mfUniv + 3 + 10)
    rw [hk]
    exact Fin.ext rfl
  · change ((searchPrefixProg.seq (emitLSBProg regOut regScratch)).run k
      (0, searchCfg (encodeBitsLSB p) 0, [])).2.2 = s'
    rw [hk]

/-- Universal prefix-free simulation theorem: `univProg` started on `encodeBitsLSB p` in
register `0` (and `0` elsewhere) halts and outputs `s` if and only if
`univPrefixMachine p [] = Part.some s`. -/
theorem univProg_outputs_iff (p s : List Bool) :
    univProg.Outputs (Fin.cons (encodeBitsLSB p) (fun _ ↦ 0)) s ↔
      univPrefixMachine p [] = Part.some s := by
  rw [univPrefixMachine_eq_some_iff_exists_univStageEval]
  refine ⟨fun hout ↦ ?_, fun ⟨t, ht⟩ ↦ univProg_outputs_of_stage p s t ht⟩
  -- Step 1: Assume no stage halts; then `univStageEval (encodeBitsLSB p) t = 0` for all `t`.
  by_contra hno
  have hall0 : ∀ t : ℕ, univStageEval (encodeBitsLSB p) t = 0 := fun t ↦ by
    by_contra hne0
    cases hst : evalPrefixStage univPrefixCode p [] t with
    | none => exact hne0 (by simp [univStageEval, hst])
    | some s' =>
      obtain ⟨t', ht'⟩ : ∃ t', univStageEval (encodeBitsLSB p) t' = encodeBitsLSB s' :=
        ⟨t, (univStageEval_eq_encodeBitsLSB_iff p t s').mpr hst⟩
      exact hno ⟨t', (univProg.outputs_unique hout (univProg_outputs_of_stage p s' t' ht')) ▸ ht'⟩
  -- Step 2: Then `searchPrefixProg` never reaches `Fin.last (mfUniv + 3)`, contradicting `hout`.
  rcases hout with ⟨k, hk, _⟩
  rw [← searchCfg_zero_eq_cons (encodeBitsLSB p)] at hk
  obtain ⟨T, hTk, _, hneT⟩ := searchPrefixProg_reach_of_forall_zero (encodeBitsLSB p) (k + 2)
    fun u _ ↦ hall0 u
  have hL := StreamingProgram.run_seq_left_of_ne_last searchPrefixProg
    (emitLSBProg regOut regScratch)
    (fun j hj ↦ hneT j (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hj) hTk))
  rw [RegisterMachine.Program.castLeft_zero] at hL
  have hrun_le := StreamingProgram.run_eq_of_le hk (by omega : k ≤ k + 1)
  change (searchPrefixProg.seq (emitLSBProg regOut regScratch)).run (k + 1)
    (0, searchCfg (encodeBitsLSB p) 0, []) = _ at hrun_le
  rw [hL] at hrun_le
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr
    (hneT (k + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self (k + 1)) hTk))
  rw [← hi, RegisterMachine.Program.castLeft_castSucc] at hrun_le
  have hval := congrArg (fun c ↦ c.1.1) hrun_le
  simp only [Fin.val_castSucc] at hval
  have hm : (Fin.last mUniv : ℕ) = mfUniv + 3 + 10 := by simp [mUniv]
  have : i.1 < mfUniv + 3 := i.2
  omega

/-- Linear stage-bound simulation for `Computability.univProg`. -/
theorem exists_stage_bound_univProg :
    ∃ ρ ρ₀ : ℕ, 0 < ρ ∧ ∀ p s : List Bool,
      univPrefixMachine p [] = Part.some s →
        ∃ k, univProg.OutputsWithin (Fin.cons (encodeBitsLSB p) (fun _ ↦ 0))
          (ρ * (k + 1) + ρ₀) s := by
  refine ⟨1, 0, Nat.one_pos, fun p s hs ↦ ?_⟩
  obtain ⟨k, hq, hbits⟩ := (univProg_outputs_iff p s).mpr hs
  exact ⟨k, k, by omega, hq, hbits⟩

/-! ### Concrete non-vacuity and universality witnesses -/

/-- Explicit 2-state, 0-register streaming machine emitting `[true, false]` and halting. -/
@[expose] def emitTrueFalseProg : StreamingProgram 2 0 := ![.emit true 1, .emit false (Fin.last 2)]

private theorem emitTrueFalseProg_run_two :
    emitTrueFalseProg.run 2 (0, Fin.elim0, []) = (Fin.last 2, Fin.elim0, [true, false]) :=
  StreamingProgram.run_step_add
    (emitTrueFalseProg.step_castSucc_emit (i := 0) (b := true) (q' := 1) rfl Fin.elim0 [])
    (StreamingProgram.run_step_add (emitTrueFalseProg.step_castSucc_emit (i := 1) (b := false)
      (q' := Fin.last 2) rfl Fin.elim0 [true]) (StreamingProgram.run_zero _ _))

/-- `emitTrueFalseProg` halts from empty registers and outputs `[true, false]`. -/
theorem emitTrueFalseProg_outputs : emitTrueFalseProg.Outputs Fin.elim0 [true, false] :=
  ⟨2, by rw [emitTrueFalseProg_run_two]; exact ⟨rfl, rfl⟩⟩

/-- `emitTrueFalseProg` outputs `[true, false]` within `2` steps. -/
theorem emitTrueFalseProg_outputsWithin :
    emitTrueFalseProg.OutputsWithin Fin.elim0 2 [true, false] :=
  ⟨2, le_rfl, by rw [emitTrueFalseProg_run_two]; exact ⟨rfl, rfl⟩⟩

/-- Exact output characterization of `emitTrueFalseProg`. -/
theorem emitTrueFalseProg_outputs_iff (s : List Bool) :
    emitTrueFalseProg.Outputs Fin.elim0 s ↔ s = [true, false] :=
  ⟨fun h ↦ emitTrueFalseProg.outputs_unique h emitTrueFalseProg_outputs,
   fun h ↦ h ▸ emitTrueFalseProg_outputs⟩

/-- Non-vacuity and surjectivity of `Computability.univProg`. -/
theorem exists_univProg_outputs (s : List Bool) :
    ∃ p : List Bool, univProg.Outputs (Fin.cons (encodeBitsLSB p) (fun _ ↦ 0)) s := by
  obtain ⟨p, hp⟩ := exists_univPrefixMachine_eq s []
  exact ⟨p, (univProg_outputs_iff p s).mpr (Part.eq_some_iff.mpr hp)⟩

end Computability
