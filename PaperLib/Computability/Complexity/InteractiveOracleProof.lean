/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Cslib.Computability.Circuit.Boolean.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.InformationTheory.Coding.RelaxedLocalDecoder

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic RAM Programs, Interactive Oracle Proofs, and Interactive Local Decoders

Under standard Lean axioms, this module develops the computational and interactive-proof foundations
for sublinear-verifier Interactive Oracle Proofs (IOPs), Interactive Local Decoders (ILDs), and
Encoded-Witness IOPs (EW-IOPs):

1. **First-order algebraic RAM (`PaperLib.Complexity.AlgProg`)**: a closure-free two-sorted
   register/random-access machine over an algebraic carrier `F` with separate natural-number index
   registers and `F`-valued registers, read-only random-access input tapes `ro0`, `ro1`, `roIdx`
   (modeling preprocessed state, online input, coins, and oracle replies without copying `ro0`),
   working memory, output buffers, conditionals, and bounded loops. We prove that the number of
   emitted field elements never exceeds the dynamic step count
   (`PaperLib.Complexity.AlgProg.size_outVals_run_le`) and that out-of-bounds zero-padding of `ro0`
   leaves execution strictly invariant (`PaperLib.Complexity.AlgProg.run_congr_ro0`).
2. **Causal multi-round relativizing IOPs (`PaperLib.Complexity.IOPTree`)**: interaction trees
   parameterized by round count `r` and proof-string lengths `proofLen : Fin r → ℕ`, enforcing
   round causality (`a.1.val ≤ curRound`) at the type level while tracking parallel proof-query
   batches, total proof-symbol queries, and external oracle queries along each execution path.
3. **Interactive local decoders, encoded-witness IOPs, and pigeonhole query lower bound**:
   `PaperLib.Complexity.AlgInteractiveLocalDecoder` and
   `PaperLib.Complexity.AlgEncodedWitnessIOP` couple causal IOP execution to explicit `AlgProg`
   time-complexity realizations. We construct `0`-axiom positive inhabitants, prove `0`-axiom
   value-coupling sharpness bounds, and establish the unconditional information-theoretic lower
   bound `PaperLib.Complexity.message_len_le_queries_of_perfectCompleteness`: over any finite
   nontrivial alphabet `Alph`, any perfectly complete interactive local decoder on
   `List.finRange k` must make at least `k` proof-symbol queries (`k ≤ q`).

## Main definitions

* `PaperLib.Complexity.AlgState`, `PaperLib.Complexity.AlgProg`: state and first-order syntax of
  two-sorted algebraic RAM programs over `F`.
* `PaperLib.Complexity.CausalIOPProver`, `PaperLib.Complexity.IOPTree`: causal multi-round IOP
  provers and verifier interaction trees with parallel proof-query batches and external oracle
  calls.
* `PaperLib.Complexity.AlgInteractiveLocalDecoder`: interactive local decoder coupled to explicit
  preprocessing, online-verifier, and prover `AlgProg` implementations.
* `PaperLib.Complexity.AlgEncodedWitnessIOP`: preprocessing encoded-witness IOP coupled to explicit
  preprocessing, online-verifier, and prover `AlgProg` implementations.

## Main results

* `PaperLib.Complexity.AlgProg.size_outVals_run_le`,
  `PaperLib.Complexity.AlgProg.steps_seq`,
  `PaperLib.Complexity.AlgProg.steps_repeatN_le`,
  `PaperLib.Complexity.AlgProg.run_congr_ro0`: output-size, step-count, and zero-padding invariance
  lemmas for `AlgProg`.
* `PaperLib.Complexity.message_len_le_queries_of_perfectCompleteness`: unconditional pigeonhole
  lower bound `k ≤ q` on total proof-symbol queries for perfectly complete interactive local
  decoding of all `k` message coordinates over a finite nontrivial alphabet.
* `PaperLib.Complexity.AlgInteractiveLocalDecoder.pullbackPad`,
  `PaperLib.Complexity.AlgInteractiveLocalDecoder.exists_systematic_id`,
  `PaperLib.Complexity.AlgInteractiveLocalDecoder.not_exists_onlineBound_le_length`: zero-padded
  pullback, positive inhabitant, and negative sharpness theorem for `AlgInteractiveLocalDecoder`.
* `PaperLib.Complexity.AlgEncodedWitnessIOP.not_exists_onlineBound_zero`,
  `PaperLib.Complexity.AlgEncodedWitnessIOP.not_exists_proverBound_lt_codeLen`: negative sharpness
  theorems for `AlgEncodedWitnessIOP`.

## References

* E. Ben-Sasson, A. Chiesa, and N. Spooner, *Interactive oracle proofs*, Proceedings of the 14th
  International Conference on Theory of Cryptography (TCC 2016-B), Part II, LNCS **9986**, Springer,
  31–60, `doi:10.1007/978-3-662-53644-5_2`.
* O. Reingold, G. N. Rothblum, and R. D. Rothblum, *Constant-round interactive proofs for
  delegating computation*, Proceedings of the 48th Annual ACM Symposium on Theory of Computing
  (STOC 2016), 49–62, `doi:10.1145/2897518.2897652`.

## Tags

interactive oracle proofs, algebraic RAM, local decoding, holographic proofs, query complexity
-/

public section

open PaperLib.Coding

namespace PaperLib.Complexity

universe u v w

/-! ### 1. First-Order Two-Sorted Algebraic RAM (`AlgProg`) -/

/-- Execution state of an algebraic RAM over `F`, with natural-number index registers, `F`-valued
registers, random-access working memory, and output buffers. -/
@[ext]
structure AlgState (F : Type u) where
  /-- Natural-number index register file. -/
  idxRegs : ℕ → ℕ
  /-- Field/ring value register file. -/
  valRegs : ℕ → F
  /-- Mutable random-access working memory over `F`. -/
  work : ℕ → F
  /-- Emitted `F`-elements (e.g., preprocessed state, prover codeword, or decision/decoded list). -/
  outVals : Array F
  /-- Emitted natural-number indices. -/
  outIdxs : Array ℕ

namespace AlgState

/-- Initial empty algebraic RAM state with all registers and memory cells zeroed. -/
@[expose]
def empty (F : Type u) [Zero F] : AlgState F where
  idxRegs := fun _ ↦ 0
  valRegs := fun _ ↦ 0
  work := fun _ ↦ 0
  outVals := #[]
  outIdxs := #[]

@[simp]
theorem empty_idxRegs (F : Type u) [Zero F] : (empty F).idxRegs = fun _ ↦ 0 := rfl

@[simp]
theorem empty_valRegs (F : Type u) [Zero F] : (empty F).valRegs = fun _ ↦ 0 := rfl

@[simp]
theorem empty_work (F : Type u) [Zero F] : (empty F).work = fun _ ↦ 0 := rfl

@[simp]
theorem empty_outVals (F : Type u) [Zero F] : (empty F).outVals = #[] := rfl

@[simp]
theorem empty_outIdxs (F : Type u) [Zero F] : (empty F).outIdxs = #[] := rfl

end AlgState

/-- First-order instruction and control-flow AST for a two-sorted algebraic RAM over `F`. Contains
no host-language closures; read-only arrays `ro0`, `ro1`, and `roIdx` are accessed in `O(1)` steps
per read without copying. -/
inductive AlgProg (F : Type u) : Type u where
  /-- No-op (`0` steps). -/
  | skip : AlgProg F
  /-- Sequential composition. -/
  | seq (p q : AlgProg F) : AlgProg F
  /-- Load constant natural number into index register `dst`. -/
  | idxConst (dst val : ℕ) : AlgProg F
  /-- Add two index registers. -/
  | idxAdd (dst a b : ℕ) : AlgProg F
  /-- Truncated subtraction of two index registers. -/
  | idxSub (dst a b : ℕ) : AlgProg F
  /-- Multiply two index registers. -/
  | idxMul (dst a b : ℕ) : AlgProg F
  /-- Natural division of two index registers. -/
  | idxDiv (dst a b : ℕ) : AlgProg F
  /-- Natural remainder of two index registers. -/
  | idxMod (dst a b : ℕ) : AlgProg F
  /-- Random-access read from index input array `roIdx` at address `idxRegs[addrReg]`. -/
  | readInIdx (dst addrReg : ℕ) : AlgProg F
  /-- Load field constant `c` into value register `dst`. -/
  | fldConst (dst : ℕ) (c : F) : AlgProg F
  /-- Add two value registers in `F`. -/
  | fldAdd (dst a b : ℕ) : AlgProg F
  /-- Subtract two value registers in `F`. -/
  | fldSub (dst a b : ℕ) : AlgProg F
  /-- Multiply two value registers in `F`. -/
  | fldMul (dst a b : ℕ) : AlgProg F
  /-- Invert value register in `F`. -/
  | fldInv (dst a : ℕ) : AlgProg F
  /-- Random-access read from first `F`-input array `ro0` (e.g., preprocessed verifier state). -/
  | readIn0 (dst addrReg : ℕ) : AlgProg F
  /-- Random-access read from second `F`-input array `ro1` (e.g., online input, coins, replies). -/
  | readIn1 (dst addrReg : ℕ) : AlgProg F
  /-- Read from working memory at `idxRegs[addrReg]`. -/
  | readWork (dst addrReg : ℕ) : AlgProg F
  /-- Write `valRegs[src]` to working memory at `idxRegs[addrReg]`. -/
  | writeWork (addrReg src : ℕ) : AlgProg F
  /-- Append `valRegs[src]` to `outVals`. -/
  | emitVal (src : ℕ) : AlgProg F
  /-- Append `idxRegs[src]` to `outIdxs`. -/
  | emitIdx (src : ℕ) : AlgProg F
  /-- Conditional branch on equality of two `F`-registers. -/
  | ifEqFld (a b : ℕ) (thenBr elseBr : AlgProg F) : AlgProg F
  /-- Conditional branch on strict inequality of two index registers. -/
  | ifLtIdx (a b : ℕ) (thenBr elseBr : AlgProg F) : AlgProg F
  /-- Bounded loop executing `body` for `i = 0, ..., count - 1` with `idxRegs[iterReg] := i`. -/
  | repeatN (count iterReg : ℕ) (body : AlgProg F) : AlgProg F

namespace AlgProg

/-- Execute `execBody` `rem` times starting at loop index `cur`, setting `idxRegs[iterReg]` before
each iteration and accumulating total step count. -/
@[expose]
def runLoop {F : Type u} (execBody : AlgState F → AlgState F × ℕ) (iterReg : ℕ) :
    ℕ → ℕ → AlgState F → AlgState F × ℕ
  | 0, _, st => (st, 0)
  | rem + 1, cur, st =>
    let st' := { st with idxRegs := Function.update st.idxRegs iterReg cur }
    let (stMid, s1) := execBody st'
    let (stFin, s2) := runLoop execBody iterReg rem (cur + 1) stMid
    (stFin, s1 + s2)

@[simp]
theorem runLoop_zero {F : Type u} (execBody : AlgState F → AlgState F × ℕ) (iterReg cur : ℕ)
    (st : AlgState F) :
    runLoop execBody iterReg 0 cur st = (st, 0) := rfl

@[simp]
theorem runLoop_succ {F : Type u} (execBody : AlgState F → AlgState F × ℕ)
    (iterReg rem cur : ℕ) (st : AlgState F) :
    runLoop execBody iterReg (rem + 1) cur st =
      let st' := { st with idxRegs := Function.update st.idxRegs iterReg cur }
      let (stMid, s1) := execBody st'
      let (stFin, s2) := runLoop execBody iterReg rem (cur + 1) stMid
      (stFin, s1 + s2) := rfl

private lemma runLoop_congr {F : Type u} {f g : AlgState F → AlgState F × ℕ}
    (hfg : ∀ s, f s = g s) (iterReg : ℕ) :
    ∀ (rem cur : ℕ) (st : AlgState F),
      runLoop f iterReg rem cur st = runLoop g iterReg rem cur st
  | 0, _, _ => rfl
  | rem + 1, cur, st => by
    simp only [runLoop, hfg]
    rw [runLoop_congr hfg iterReg rem (cur + 1)]

private lemma size_outVals_runLoop_le {F : Type u} (execBody : AlgState F → AlgState F × ℕ)
    (hbody : ∀ s, (execBody s).1.outVals.size ≤ s.outVals.size + (execBody s).2)
    (iterReg : ℕ) :
    ∀ (rem cur : ℕ) (st : AlgState F),
      (runLoop execBody iterReg rem cur st).1.outVals.size ≤
        st.outVals.size + (runLoop execBody iterReg rem cur st).2
  | 0, _, st => by simp [runLoop]
  | rem + 1, cur, st => by
    simp only [runLoop]
    let st' : AlgState F := { st with idxRegs := Function.update st.idxRegs iterReg cur }
    have h0 : st'.outVals.size = st.outVals.size := rfl
    have h1 := hbody st'
    rw [h0] at h1
    have h2 := size_outVals_runLoop_le execBody hbody iterReg rem (cur + 1) (execBody st').1
    change (runLoop execBody iterReg rem (cur + 1) (execBody st').1).1.outVals.size ≤
      st.outVals.size + ((execBody st').2 +
        (runLoop execBody iterReg rem (cur + 1) (execBody st').1).2)
    omega

private lemma steps_runLoop_le {F : Type u} (execBody : AlgState F → AlgState F × ℕ) {B : ℕ}
    (hB : ∀ s, (execBody s).2 ≤ B) (iterReg : ℕ) :
    ∀ (rem cur : ℕ) (st : AlgState F), (runLoop execBody iterReg rem cur st).2 ≤ rem * B
  | 0, _, _ => by simp [runLoop]
  | rem + 1, cur, st => by
    simp only [runLoop]
    have h1 := hB { st with idxRegs := Function.update st.idxRegs iterReg cur }
    have h2 := steps_runLoop_le execBody hB iterReg rem (cur + 1)
      (execBody { st with idxRegs := Function.update st.idxRegs iterReg cur }).1
    calc (execBody _).2 + (runLoop execBody iterReg rem (cur + 1) _).2
        ≤ B + rem * B := Nat.add_le_add h1 h2
      _ = (rem + 1) * B := by ring

section Exec

variable {F : Type u} [CommRing F] [Inv F] [DecidableEq F]

/-- Operational big-step evaluator returning `(finalState, dynamicStepCount)`. -/
@[expose]
def exec (ro0 ro1 : Array F) (roIdx : Array ℕ) : AlgProg F → AlgState F → AlgState F × ℕ
  | .skip, st => (st, 0)
  | .seq p q, st =>
    let (st1, s1) := p.exec ro0 ro1 roIdx st
    let (st2, s2) := q.exec ro0 ro1 roIdx st1
    (st2, s1 + s2)
  | .idxConst dst val, st =>
    ({ st with idxRegs := Function.update st.idxRegs dst val }, 1)
  | .idxAdd dst a b, st =>
    ({ st with idxRegs := Function.update st.idxRegs dst (st.idxRegs a + st.idxRegs b) }, 1)
  | .idxSub dst a b, st =>
    ({ st with idxRegs := Function.update st.idxRegs dst (st.idxRegs a - st.idxRegs b) }, 1)
  | .idxMul dst a b, st =>
    ({ st with idxRegs := Function.update st.idxRegs dst (st.idxRegs a * st.idxRegs b) }, 1)
  | .idxDiv dst a b, st =>
    ({ st with idxRegs := Function.update st.idxRegs dst (st.idxRegs a / st.idxRegs b) }, 1)
  | .idxMod dst a b, st =>
    ({ st with idxRegs := Function.update st.idxRegs dst (st.idxRegs a % st.idxRegs b) }, 1)
  | .readInIdx dst addr, st =>
    let v := (roIdx[st.idxRegs addr]?).getD 0
    ({ st with idxRegs := Function.update st.idxRegs dst v }, 1)
  | .fldConst dst c, st =>
    ({ st with valRegs := Function.update st.valRegs dst c }, 1)
  | .fldAdd dst a b, st =>
    ({ st with valRegs := Function.update st.valRegs dst (st.valRegs a + st.valRegs b) }, 1)
  | .fldSub dst a b, st =>
    ({ st with valRegs := Function.update st.valRegs dst (st.valRegs a - st.valRegs b) }, 1)
  | .fldMul dst a b, st =>
    ({ st with valRegs := Function.update st.valRegs dst (st.valRegs a * st.valRegs b) }, 1)
  | .fldInv dst a, st =>
    ({ st with valRegs := Function.update st.valRegs dst (st.valRegs a)⁻¹ }, 1)
  | .readIn0 dst addr, st =>
    let v := (ro0[st.idxRegs addr]?).getD 0
    ({ st with valRegs := Function.update st.valRegs dst v }, 1)
  | .readIn1 dst addr, st =>
    let v := (ro1[st.idxRegs addr]?).getD 0
    ({ st with valRegs := Function.update st.valRegs dst v }, 1)
  | .readWork dst addr, st =>
    ({ st with valRegs := Function.update st.valRegs dst (st.work (st.idxRegs addr)) }, 1)
  | .writeWork addr src, st =>
    ({ st with work := Function.update st.work (st.idxRegs addr) (st.valRegs src) }, 1)
  | .emitVal src, st =>
    ({ st with outVals := st.outVals.push (st.valRegs src) }, 1)
  | .emitIdx src, st =>
    ({ st with outIdxs := st.outIdxs.push (st.idxRegs src) }, 1)
  | .ifEqFld a b t e, st =>
    let (st', s) := if st.valRegs a = st.valRegs b then t.exec ro0 ro1 roIdx st
      else e.exec ro0 ro1 roIdx st
    (st', s + 1)
  | .ifLtIdx a b t e, st =>
    let (st', s) := if st.idxRegs a < st.idxRegs b then t.exec ro0 ro1 roIdx st
      else e.exec ro0 ro1 roIdx st
    (st', s + 1)
  | .repeatN count iterReg body, st =>
    let (st', s) := runLoop (body.exec ro0 ro1 roIdx) iterReg count 0 st
    (st', s + 1)

/-- Run an `AlgProg` from `AlgState.empty`. -/
@[expose]
def run (p : AlgProg F) (ro0 ro1 : Array F) (roIdx : Array ℕ) : AlgState F × ℕ :=
  p.exec ro0 ro1 roIdx (AlgState.empty F)

@[simp]
theorem exec_skip (ro0 ro1 : Array F) (roIdx : Array ℕ) (st : AlgState F) :
    (AlgProg.skip : AlgProg F).exec ro0 ro1 roIdx st = (st, 0) := rfl

@[simp]
theorem exec_seq (p q : AlgProg F) (ro0 ro1 : Array F) (roIdx : Array ℕ) (st : AlgState F) :
    (p.seq q).exec ro0 ro1 roIdx st =
      let (st1, s1) := p.exec ro0 ro1 roIdx st
      let (st2, s2) := q.exec ro0 ro1 roIdx st1
      (st2, s1 + s2) := rfl

@[simp]
theorem exec_idxConst (dst val : ℕ) (ro0 ro1 : Array F) (roIdx : Array ℕ) (st : AlgState F) :
    (AlgProg.idxConst dst val : AlgProg F).exec ro0 ro1 roIdx st =
      ({ st with idxRegs := Function.update st.idxRegs dst val }, 1) := rfl

@[simp]
theorem exec_fldConst (dst : ℕ) (c : F) (ro0 ro1 : Array F) (roIdx : Array ℕ) (st : AlgState F) :
    (AlgProg.fldConst dst c).exec ro0 ro1 roIdx st =
      ({ st with valRegs := Function.update st.valRegs dst c }, 1) := rfl

@[simp]
theorem exec_readIn0 (dst addr : ℕ) (ro0 ro1 : Array F) (roIdx : Array ℕ) (st : AlgState F) :
    (AlgProg.readIn0 dst addr : AlgProg F).exec ro0 ro1 roIdx st =
      ({ st with valRegs := Function.update st.valRegs dst ((ro0[st.idxRegs addr]?).getD 0) }, 1) :=
  rfl

@[simp]
theorem exec_readIn1 (dst addr : ℕ) (ro0 ro1 : Array F) (roIdx : Array ℕ) (st : AlgState F) :
    (AlgProg.readIn1 dst addr : AlgProg F).exec ro0 ro1 roIdx st =
      ({ st with valRegs := Function.update st.valRegs dst ((ro1[st.idxRegs addr]?).getD 0) }, 1) :=
  rfl

@[simp]
theorem exec_emitVal (src : ℕ) (ro0 ro1 : Array F) (roIdx : Array ℕ) (st : AlgState F) :
    (AlgProg.emitVal src : AlgProg F).exec ro0 ro1 roIdx st =
      ({ st with outVals := st.outVals.push (st.valRegs src) }, 1) := rfl

@[simp]
theorem exec_ifEqFld (a b : ℕ) (t e : AlgProg F) (ro0 ro1 : Array F) (roIdx : Array ℕ)
    (st : AlgState F) :
    (AlgProg.ifEqFld a b t e).exec ro0 ro1 roIdx st =
      let (st', s) := if st.valRegs a = st.valRegs b then t.exec ro0 ro1 roIdx st
        else e.exec ro0 ro1 roIdx st
      (st', s + 1) := rfl

@[simp]
theorem exec_repeatN (count iterReg : ℕ) (body : AlgProg F) (ro0 ro1 : Array F) (roIdx : Array ℕ)
    (st : AlgState F) :
    (AlgProg.repeatN count iterReg body).exec ro0 ro1 roIdx st =
      let (st', s) := runLoop (body.exec ro0 ro1 roIdx) iterReg count 0 st
      (st', s + 1) := rfl

@[simp]
theorem run_skip (ro0 ro1 : Array F) (roIdx : Array ℕ) :
    (AlgProg.skip : AlgProg F).run ro0 ro1 roIdx = (AlgState.empty F, 0) := rfl

@[simp]
theorem run_seq (p q : AlgProg F) (ro0 ro1 : Array F) (roIdx : Array ℕ) :
    (p.seq q).run ro0 ro1 roIdx =
      let (st1, s1) := p.run ro0 ro1 roIdx
      let (st2, s2) := q.exec ro0 ro1 roIdx st1
      (st2, s1 + s2) := rfl

@[simp]
theorem run_idxConst (dst val : ℕ) (ro0 ro1 : Array F) (roIdx : Array ℕ) :
    (AlgProg.idxConst dst val : AlgProg F).run ro0 ro1 roIdx =
      ({ (AlgState.empty F) with idxRegs := Function.update (fun _ ↦ 0) dst val }, 1) := rfl

@[simp]
theorem run_fldConst (dst : ℕ) (c : F) (ro0 ro1 : Array F) (roIdx : Array ℕ) :
    (AlgProg.fldConst dst c).run ro0 ro1 roIdx =
      ({ (AlgState.empty F) with valRegs := Function.update (fun _ ↦ 0) dst c }, 1) := rfl

@[simp]
theorem run_repeatN (count iterReg : ℕ) (body : AlgProg F) (ro0 ro1 : Array F)
    (roIdx : Array ℕ) :
    (AlgProg.repeatN count iterReg body).run ro0 ro1 roIdx =
      let (st', s) := runLoop (body.exec ro0 ro1 roIdx) iterReg count 0 (AlgState.empty F)
      (st', s + 1) := rfl

/-- Step count of sequential composition adds the step counts of the stages. -/
theorem steps_seq (p q : AlgProg F) (ro0 ro1 : Array F) (roIdx : Array ℕ) (st : AlgState F) :
    ((p.seq q).exec ro0 ro1 roIdx st).2 =
      (p.exec ro0 ro1 roIdx st).2 + (q.exec ro0 ro1 roIdx (p.exec ro0 ro1 roIdx st).1).2 :=
  rfl

/-- `exec` depends on `ro0` only through `(ro0[i]?).getD 0`; in particular, trailing zeros in `ro0`
do not change execution or step counts. -/
theorem exec_congr_ro0 {ro0a ro0b : Array F}
    (hro0 : ∀ i : ℕ, (ro0a[i]?).getD 0 = (ro0b[i]?).getD 0)
    (ro1 : Array F) (roIdx : Array ℕ) :
    ∀ (p : AlgProg F) (st : AlgState F), p.exec ro0a ro1 roIdx st = p.exec ro0b ro1 roIdx st
  | .skip, _ | .idxConst _ _, _ | .idxAdd _ _ _, _ | .idxSub _ _ _, _
  | .idxMul _ _ _, _ | .idxDiv _ _ _, _ | .idxMod _ _ _, _ | .readInIdx _ _, _
  | .fldConst _ _, _ | .fldAdd _ _ _, _ | .fldSub _ _ _, _ | .fldMul _ _ _, _
  | .fldInv _ _, _ | .readIn1 _ _, _ | .readWork _ _, _ | .writeWork _ _, _
  | .emitVal _, _ | .emitIdx _, _ => rfl
  | .readIn0 dst addr, st => by simp [exec, hro0]
  | .seq p q, st => by
    simp only [exec, exec_congr_ro0 hro0 ro1 roIdx p st]
    rw [exec_congr_ro0 hro0 ro1 roIdx q]
  | .ifEqFld _ _ t e, st => by
    simp only [exec]
    split_ifs <;> simp [exec_congr_ro0 hro0 ro1 roIdx]
  | .ifLtIdx _ _ t e, st => by
    simp only [exec]
    split_ifs <;> simp [exec_congr_ro0 hro0 ro1 roIdx]
  | .repeatN count iterReg body, st => by
    simp only [exec]
    rw [runLoop_congr (exec_congr_ro0 hro0 ro1 roIdx body)]

/-- Zero-padding `ro0` leaves `AlgProg.run` invariant. -/
theorem run_congr_ro0 {ro0a ro0b : Array F}
    (hro0 : ∀ i : ℕ, (ro0a[i]?).getD 0 = (ro0b[i]?).getD 0)
    (p : AlgProg F) (ro1 : Array F) (roIdx : Array ℕ) :
    p.run ro0a ro1 roIdx = p.run ro0b ro1 roIdx :=
  exec_congr_ro0 hro0 ro1 roIdx p (AlgState.empty F)

/-- Every emitted `F`-element costs at least one dynamic step:
`(p.exec ro0 ro1 roIdx st).1.outVals.size ≤ st.outVals.size + (p.exec ro0 ro1 roIdx st).2`. -/
theorem size_outVals_exec_le (ro0 ro1 : Array F) (roIdx : Array ℕ) :
    ∀ (p : AlgProg F) (st : AlgState F),
      (p.exec ro0 ro1 roIdx st).1.outVals.size ≤
        st.outVals.size + (p.exec ro0 ro1 roIdx st).2
  | .skip, st => by simp [exec]
  | .seq p q, st => by
    simp only [exec]
    have hp := size_outVals_exec_le ro0 ro1 roIdx p st
    have hq := size_outVals_exec_le ro0 ro1 roIdx q (p.exec ro0 ro1 roIdx st).1
    omega
  | .idxConst _ _, st | .idxAdd _ _ _, st | .idxSub _ _ _, st | .idxMul _ _ _, st
  | .idxDiv _ _ _, st | .idxMod _ _ _, st | .readInIdx _ _, st | .fldConst _ _, st
  | .fldAdd _ _ _, st | .fldSub _ _ _, st | .fldMul _ _ _, st | .fldInv _ _, st
  | .readIn0 _ _, st | .readIn1 _ _, st | .readWork _ _, st | .writeWork _ _, st
  | .emitIdx _, st => by simp [exec]
  | .emitVal _, st => by simp [exec]
  | .ifEqFld _ _ t e, st => by
    simp only [exec]
    split_ifs
    · have ht := size_outVals_exec_le ro0 ro1 roIdx t st; omega
    · have he := size_outVals_exec_le ro0 ro1 roIdx e st; omega
  | .ifLtIdx _ _ t e, st => by
    simp only [exec]
    split_ifs
    · have ht := size_outVals_exec_le ro0 ro1 roIdx t st; omega
    · have he := size_outVals_exec_le ro0 ro1 roIdx e st; omega
  | .repeatN count iterReg body, st => by
    simp only [exec]
    have hl := size_outVals_runLoop_le (body.exec ro0 ro1 roIdx)
      (size_outVals_exec_le ro0 ro1 roIdx body) iterReg count 0 st
    omega

/-- **Output-size bound**: running `p` from `AlgState.empty` emits at most `(p.run ...).2` field
elements. In particular, preprocessing step count automatically bounds `|st_V|`. -/
theorem size_outVals_run_le (p : AlgProg F) (ro0 ro1 : Array F) (roIdx : Array ℕ) :
    (p.run ro0 ro1 roIdx).1.outVals.size ≤ (p.run ro0 ro1 roIdx).2 := by
  simpa [run, AlgState.empty] using size_outVals_exec_le ro0 ro1 roIdx p (AlgState.empty F)

/-- If every execution of `body` takes at most `B` steps, `repeatN count iterReg body` takes at
most `count * B + 1` steps. -/
theorem steps_repeatN_le (ro0 ro1 : Array F) (roIdx : Array ℕ) (count iterReg : ℕ)
    (body : AlgProg F) {B : ℕ} (hB : ∀ s, (body.exec ro0 ro1 roIdx s).2 ≤ B)
    (st : AlgState F) :
    ((AlgProg.repeatN count iterReg body).exec ro0 ro1 roIdx st).2 ≤ count * B + 1 := by
  simp only [exec]
  exact Nat.add_le_add_right (steps_runLoop_le (body.exec ro0 ro1 roIdx) hB iterReg count 0 st) 1

end Exec

end AlgProg

/-! ### 2. Multi-Round Relativizing Interactive Oracle Proofs (`IOPTree`) -/

/-- A causal `r`-round IOP prover: round `j : Fin r` commits to a proof string of length
`proofLen j` as a deterministic function of the `j.val` verifier messages sent prior to round `j`
(in particular, round `0` precedes all verifier messages). -/
abbrev CausalIOPProver (r : ℕ) (proofLen : Fin r → ℕ) (Msg Alph : Type u) : Type u :=
  (j : Fin r) → (Fin j.val → Msg) → Fin (proofLen j) → Alph

/-- Interaction tree of an `r`-round relativizing IOP verifier starting at round index `curRound`
(`0 ≤ curRound`). Round causality `a.1.val ≤ curRound` ensures that proof queries access only
already-committed proof strings without junk values. -/
inductive IOPTree (r : ℕ) (proofLen : Fin r → ℕ) (Msg Alph : Type u) (OracleQ OracleA : Type w)
    (Out : Type v) : ℕ → Type (max u v w) where
  /-- Terminate and output `val`. -/
  | ret {curRound : ℕ} (val : Out) :
      IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound
  /-- Send verifier message `msg` to advance from round `curRound` to `curRound + 1`
  (requiring `curRound + 1 < r`). -/
  | sendMsg {curRound : ℕ} (hlt : curRound + 1 < r) (msg : Msg)
      (next : IOPTree r proofLen Msg Alph OracleQ OracleA Out (curRound + 1)) :
      IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound
  /-- Issue a parallel batch of proof-symbol queries to already-committed proof strings
  (`∀ a ∈ addrs, a.1.val ≤ curRound`). -/
  | queryProofBatch {curRound : ℕ}
      (addrs : List (Σ j : Fin r, Fin (proofLen j)))
      (hcausal : ∀ a ∈ addrs, a.1.val ≤ curRound)
      (next : (Fin addrs.length → Alph) →
        IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound) :
      IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound
  /-- Issue a query to the external oracle `O : OracleQ → OracleA`. -/
  | queryOracle {curRound : ℕ} (q : OracleQ)
      (next : OracleA → IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound) :
      IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound

namespace IOPTree

section Eval

variable {r : ℕ} {proofLen : Fin r →
  ℕ} {Msg Alph : Type u} {OracleQ OracleA : Type w} {Out : Type v}

/-- Read a batch of committed proof addresses against causal prover `P` and message history
`msgs`. -/
@[expose]
def readBatch {curRound : ℕ} (P : CausalIOPProver r proofLen Msg Alph)
    (msgs : Fin curRound → Msg) (addrs : List (Σ j : Fin r, Fin (proofLen j)))
    (hcausal : ∀ a ∈ addrs, a.1.val ≤ curRound) : Fin addrs.length → Alph :=
  fun k ↦
    let a := addrs[k.val]
    have hj : a.1.val ≤ curRound := hcausal a (List.getElem_mem _)
    P a.1 (fun t ↦ msgs ⟨t.val, lt_of_lt_of_le t.isLt hj⟩) a.2

/-- Evaluate `readBatch` at batch index `k` when `addrs[k.val] = a`. -/
theorem readBatch_eq_of_getElem {curRound : ℕ} (P : CausalIOPProver r proofLen Msg Alph)
    (msgs : Fin curRound → Msg) {addrs : List (Σ j : Fin r, Fin (proofLen j))}
    (hcausal : ∀ a ∈ addrs, a.1.val ≤ curRound) (k : Fin addrs.length)
    {a : Σ j : Fin r, Fin (proofLen j)} (ha : addrs[k.val] = a) (hle : a.1.val ≤ curRound) :
    readBatch P msgs addrs hcausal k =
      P a.1 (fun t ↦ msgs ⟨t.val, lt_of_lt_of_le t.isLt hle⟩) a.2 := by
  have h0 : (addrs[k.val]).1.val ≤ curRound := hcausal addrs[k.val] (List.getElem_mem _)
  change P (addrs[k.val]).1 (fun t ↦ msgs ⟨t.val, lt_of_lt_of_le t.isLt h0⟩) (addrs[k.val]).2 = _
  revert h0
  rw [ha]
  intro _
  rfl

/-- Evaluate an `IOPTree` against external oracle `O`, causal prover `P`, and prior verifier
messages `msgs : Fin curRound → Msg`. -/
@[expose]
def eval (O : OracleQ → OracleA) (P : CausalIOPProver r proofLen Msg Alph) :
    {curRound : ℕ} → (msgs : Fin curRound → Msg) →
      IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound → Out
  | _, _, .ret val => val
  | _, msgs, .sendMsg _ msg next => next.eval O P (Fin.snoc msgs msg)
  | _, msgs, .queryProofBatch addrs hcausal next =>
    (next (readBatch P msgs addrs hcausal)).eval O P msgs
  | _, msgs, .queryOracle q next => (next (O q)).eval O P msgs

@[simp]
theorem eval_ret (O : OracleQ → OracleA) (P : CausalIOPProver r proofLen Msg Alph)
    {curRound : ℕ} (msgs : Fin curRound → Msg) (val : Out) :
    (IOPTree.ret val).eval O P msgs = val := rfl

@[simp]
theorem eval_sendMsg (O : OracleQ → OracleA) (P : CausalIOPProver r proofLen Msg Alph)
    {curRound : ℕ} (msgs : Fin curRound → Msg) (hlt : curRound + 1 < r) (msg : Msg)
    (next : IOPTree r proofLen Msg Alph OracleQ OracleA Out (curRound + 1)) :
    (IOPTree.sendMsg hlt msg next).eval O P msgs = next.eval O P (Fin.snoc msgs msg) := rfl

@[simp]
theorem eval_queryProofBatch (O : OracleQ → OracleA) (P : CausalIOPProver r proofLen Msg Alph)
    {curRound : ℕ} (msgs : Fin curRound → Msg) (addrs : List (Σ j : Fin r, Fin (proofLen j)))
    (hcausal : ∀ a ∈ addrs, a.1.val ≤ curRound)
    (next : (Fin addrs.length → Alph) → IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound) :
    (IOPTree.queryProofBatch addrs hcausal next).eval O P msgs =
      (next (readBatch P msgs addrs hcausal)).eval O P msgs := rfl

@[simp]
theorem eval_queryOracle (O : OracleQ → OracleA) (P : CausalIOPProver r proofLen Msg Alph)
    {curRound : ℕ} (msgs : Fin curRound → Msg) (q : OracleQ)
    (next : OracleA → IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound) :
    (IOPTree.queryOracle q next).eval O P msgs = (next (O q)).eval O P msgs := rfl

/-- Number of parallel proof-query batches executed along the realized interaction path. -/
@[expose]
def batchesMade (O : OracleQ → OracleA) (P : CausalIOPProver r proofLen Msg Alph) :
    {curRound : ℕ} → (msgs : Fin curRound → Msg) →
      IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound → ℕ
  | _, _, .ret _ => 0
  | _, msgs, .sendMsg _ msg next => next.batchesMade O P (Fin.snoc msgs msg)
  | _, msgs, .queryProofBatch addrs hcausal next =>
    (next (readBatch P msgs addrs hcausal)).batchesMade O P msgs + 1
  | _, msgs, .queryOracle q next => (next (O q)).batchesMade O P msgs

@[simp]
theorem batchesMade_ret (O : OracleQ → OracleA) (P : CausalIOPProver r proofLen Msg Alph)
    {curRound : ℕ} (msgs : Fin curRound → Msg) (val : Out) :
    (IOPTree.ret val).batchesMade O P msgs = 0 := rfl

@[simp]
theorem batchesMade_sendMsg (O : OracleQ → OracleA) (P : CausalIOPProver r proofLen Msg Alph)
    {curRound : ℕ} (msgs : Fin curRound → Msg) (hlt : curRound + 1 < r) (msg : Msg)
    (next : IOPTree r proofLen Msg Alph OracleQ OracleA Out (curRound + 1)) :
    (IOPTree.sendMsg hlt msg next).batchesMade O P msgs =
      next.batchesMade O P (Fin.snoc msgs msg) := rfl

@[simp]
theorem batchesMade_queryProofBatch (O : OracleQ → OracleA)
    (P : CausalIOPProver r proofLen Msg Alph) {curRound : ℕ} (msgs : Fin curRound → Msg)
    (addrs : List (Σ j : Fin r, Fin (proofLen j))) (hcausal : ∀ a ∈ addrs, a.1.val ≤ curRound)
    (next : (Fin addrs.length → Alph) → IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound) :
    (IOPTree.queryProofBatch addrs hcausal next).batchesMade O P msgs =
      (next (readBatch P msgs addrs hcausal)).batchesMade O P msgs + 1 := rfl

@[simp]
theorem batchesMade_queryOracle (O : OracleQ → OracleA) (P : CausalIOPProver r proofLen Msg Alph)
    {curRound : ℕ} (msgs : Fin curRound → Msg) (q : OracleQ)
    (next : OracleA → IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound) :
    (IOPTree.queryOracle q next).batchesMade O P msgs = (next (O q)).batchesMade O P msgs := rfl

/-- Total number of individual proof symbols queried along the realized interaction path. -/
@[expose]
def proofQueriesMade (O : OracleQ → OracleA) (P : CausalIOPProver r proofLen Msg Alph) :
    {curRound : ℕ} → (msgs : Fin curRound → Msg) →
      IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound → ℕ
  | _, _, .ret _ => 0
  | _, msgs, .sendMsg _ msg next => next.proofQueriesMade O P (Fin.snoc msgs msg)
  | _, msgs, .queryProofBatch addrs hcausal next =>
    addrs.length + (next (readBatch P msgs addrs hcausal)).proofQueriesMade O P msgs
  | _, msgs, .queryOracle q next => (next (O q)).proofQueriesMade O P msgs

@[simp]
theorem proofQueriesMade_ret (O : OracleQ → OracleA) (P : CausalIOPProver r proofLen Msg Alph)
    {curRound : ℕ} (msgs : Fin curRound → Msg) (val : Out) :
    (IOPTree.ret val).proofQueriesMade O P msgs = 0 := rfl

@[simp]
theorem proofQueriesMade_sendMsg (O : OracleQ → OracleA) (P : CausalIOPProver r proofLen Msg Alph)
    {curRound : ℕ} (msgs : Fin curRound → Msg) (hlt : curRound + 1 < r) (msg : Msg)
    (next : IOPTree r proofLen Msg Alph OracleQ OracleA Out (curRound + 1)) :
    (IOPTree.sendMsg hlt msg next).proofQueriesMade O P msgs =
      next.proofQueriesMade O P (Fin.snoc msgs msg) := rfl

@[simp]
theorem proofQueriesMade_queryProofBatch (O : OracleQ → OracleA)
    (P : CausalIOPProver r proofLen Msg Alph) {curRound : ℕ} (msgs : Fin curRound → Msg)
    (addrs : List (Σ j : Fin r, Fin (proofLen j))) (hcausal : ∀ a ∈ addrs, a.1.val ≤ curRound)
    (next : (Fin addrs.length → Alph) → IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound) :
    (IOPTree.queryProofBatch addrs hcausal next).proofQueriesMade O P msgs =
      addrs.length + (next (readBatch P msgs addrs hcausal)).proofQueriesMade O P msgs := rfl

@[simp]
theorem proofQueriesMade_queryOracle (O : OracleQ → OracleA)
    (P : CausalIOPProver r proofLen Msg Alph) {curRound : ℕ} (msgs : Fin curRound → Msg)
    (q : OracleQ)
    (next : OracleA → IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound) :
    (IOPTree.queryOracle q next).proofQueriesMade O P msgs =
      (next (O q)).proofQueriesMade O P msgs := rfl

/-- Number of external oracle queries executed along the realized interaction path. -/
@[expose]
def oracleQueriesMade (O : OracleQ → OracleA) (P : CausalIOPProver r proofLen Msg Alph) :
    {curRound : ℕ} → (msgs : Fin curRound → Msg) →
      IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound → ℕ
  | _, _, .ret _ => 0
  | _, msgs, .sendMsg _ msg next => next.oracleQueriesMade O P (Fin.snoc msgs msg)
  | _, msgs, .queryProofBatch addrs hcausal next =>
    (next (readBatch P msgs addrs hcausal)).oracleQueriesMade O P msgs
  | _, msgs, .queryOracle q next => (next (O q)).oracleQueriesMade O P msgs + 1

@[simp]
theorem oracleQueriesMade_ret (O : OracleQ → OracleA) (P : CausalIOPProver r proofLen Msg Alph)
    {curRound : ℕ} (msgs : Fin curRound → Msg) (val : Out) :
    (IOPTree.ret val).oracleQueriesMade O P msgs = 0 := rfl

@[simp]
theorem oracleQueriesMade_sendMsg (O : OracleQ → OracleA) (P : CausalIOPProver r proofLen Msg Alph)
    {curRound : ℕ} (msgs : Fin curRound → Msg) (hlt : curRound + 1 < r) (msg : Msg)
    (next : IOPTree r proofLen Msg Alph OracleQ OracleA Out (curRound + 1)) :
    (IOPTree.sendMsg hlt msg next).oracleQueriesMade O P msgs =
      next.oracleQueriesMade O P (Fin.snoc msgs msg) := rfl

@[simp]
theorem oracleQueriesMade_queryProofBatch (O : OracleQ → OracleA)
    (P : CausalIOPProver r proofLen Msg Alph) {curRound : ℕ} (msgs : Fin curRound → Msg)
    (addrs : List (Σ j : Fin r, Fin (proofLen j))) (hcausal : ∀ a ∈ addrs, a.1.val ≤ curRound)
    (next : (Fin addrs.length → Alph) → IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound) :
    (IOPTree.queryProofBatch addrs hcausal next).oracleQueriesMade O P msgs =
      (next (readBatch P msgs addrs hcausal)).oracleQueriesMade O P msgs := rfl

@[simp]
theorem oracleQueriesMade_queryOracle (O : OracleQ → OracleA)
    (P : CausalIOPProver r proofLen Msg Alph) {curRound : ℕ} (msgs : Fin curRound → Msg)
    (q : OracleQ)
    (next : OracleA → IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound) :
    (IOPTree.queryOracle q next).oracleQueriesMade O P msgs =
      (next (O q)).oracleQueriesMade O P msgs + 1 := rfl

/-- Total message cost sent by the verifier along the realized interaction path under per-message
cost `msgCost : Msg → ℕ`. -/
@[expose]
def verMsgCostMade (msgCost : Msg → ℕ) (O : OracleQ → OracleA)
    (P : CausalIOPProver r proofLen Msg Alph) :
    {curRound : ℕ} → (msgs : Fin curRound → Msg) →
      IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound → ℕ
  | _, _, .ret _ => 0
  | _, msgs, .sendMsg _ msg next =>
    msgCost msg + next.verMsgCostMade msgCost O P (Fin.snoc msgs msg)
  | _, msgs, .queryProofBatch addrs hcausal next =>
    (next (readBatch P msgs addrs hcausal)).verMsgCostMade msgCost O P msgs
  | _, msgs, .queryOracle q next => (next (O q)).verMsgCostMade msgCost O P msgs

@[simp]
theorem verMsgCostMade_ret (msgCost : Msg → ℕ) (O : OracleQ → OracleA)
    (P : CausalIOPProver r proofLen Msg Alph) {curRound : ℕ} (msgs : Fin curRound → Msg)
    (val : Out) :
    (IOPTree.ret val).verMsgCostMade msgCost O P msgs = 0 := rfl

@[simp]
theorem verMsgCostMade_sendMsg (msgCost : Msg → ℕ) (O : OracleQ → OracleA)
    (P : CausalIOPProver r proofLen Msg Alph) {curRound : ℕ} (msgs : Fin curRound → Msg)
    (hlt : curRound + 1 < r) (msg : Msg)
    (next : IOPTree r proofLen Msg Alph OracleQ OracleA Out (curRound + 1)) :
    (IOPTree.sendMsg hlt msg next).verMsgCostMade msgCost O P msgs =
      msgCost msg + next.verMsgCostMade msgCost O P (Fin.snoc msgs msg) := rfl

@[simp]
theorem verMsgCostMade_queryProofBatch (msgCost : Msg → ℕ) (O : OracleQ → OracleA)
    (P : CausalIOPProver r proofLen Msg Alph) {curRound : ℕ} (msgs : Fin curRound → Msg)
    (addrs : List (Σ j : Fin r, Fin (proofLen j))) (hcausal : ∀ a ∈ addrs, a.1.val ≤ curRound)
    (next : (Fin addrs.length → Alph) → IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound) :
    (IOPTree.queryProofBatch addrs hcausal next).verMsgCostMade msgCost O P msgs =
      (next (readBatch P msgs addrs hcausal)).verMsgCostMade msgCost O P msgs := rfl

@[simp]
theorem verMsgCostMade_queryOracle (msgCost : Msg → ℕ) (O : OracleQ → OracleA)
    (P : CausalIOPProver r proofLen Msg Alph) {curRound : ℕ} (msgs : Fin curRound → Msg)
    (q : OracleQ)
    (next : OracleA → IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound) :
    (IOPTree.queryOracle q next).verMsgCostMade msgCost O P msgs =
      (next (O q)).verMsgCostMade msgCost O P msgs := rfl

/-- Map a function over the output of an `IOPTree`. -/
@[expose]
def mapOut {Out' : Type v} (f : Out → Out') :
    {curRound : ℕ} → IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound →
      IOPTree r proofLen Msg Alph OracleQ OracleA Out' curRound
  | _, .ret v => .ret (f v)
  | _, .sendMsg hlt m nxt => .sendMsg hlt m (nxt.mapOut f)
  | _, .queryProofBatch addrs hc nxt => .queryProofBatch addrs hc fun ans ↦ (nxt ans).mapOut f
  | _, .queryOracle q nxt => .queryOracle q fun a ↦ (nxt a).mapOut f

@[simp]
theorem eval_mapOut {Out' : Type v} (f : Out → Out') (O : OracleQ → OracleA)
    (P : CausalIOPProver r proofLen Msg Alph) :
    ∀ {curRound : ℕ} (msgs : Fin curRound → Msg)
      (t : IOPTree r proofLen Msg Alph OracleQ OracleA Out curRound),
      (t.mapOut f).eval O P msgs = f (t.eval O P msgs)
  | _, _, .ret _ => rfl
  | _, msgs, .sendMsg _ m nxt => eval_mapOut f O P (Fin.snoc msgs m) nxt
  | _, msgs, .queryProofBatch addrs hc nxt =>
    eval_mapOut f O P msgs (nxt (readBatch P msgs addrs hc))
  | _, msgs, .queryOracle q nxt => eval_mapOut f O P msgs (nxt (O q))

end Eval

end IOPTree

/-! ### 3. Interactive Local Decoders and Pigeonhole Query Lower Bound -/

/-- Combine an initial oracle string `π : Fin ℓ₀ → Alph` (at round `0`) with an `r`-round auxiliary
causal prover `P_aux` (at rounds `1, ..., r`). -/
@[expose]
def withOracleString {r ℓ₀ : ℕ} {auxLen : Fin r → ℕ} {Msg Alph : Type u}
    (π : Fin ℓ₀ → Alph)
    (P_aux : (j : Fin r) → (Fin (j.val + 1) → Msg) → Fin (auxLen j) → Alph) :
    CausalIOPProver (r + 1) (Fin.cons ℓ₀ auxLen) Msg Alph :=
  Fin.cases (fun _ ↦ π) P_aux

@[simp]
theorem withOracleString_zero {r ℓ₀ : ℕ} {auxLen : Fin r → ℕ} {Msg Alph : Type u}
    (π : Fin ℓ₀ → Alph)
    (P_aux : (j : Fin r) → (Fin (j.val + 1) → Msg) → Fin (auxLen j) → Alph)
    (msgs : Fin 0 → Msg) :
    withOracleString π P_aux 0 msgs = π := rfl

@[simp]
theorem withOracleString_succ {r ℓ₀ : ℕ} {auxLen : Fin r → ℕ} {Msg Alph : Type u}
    (π : Fin ℓ₀ → Alph)
    (P_aux : (j : Fin r) → (Fin (j.val + 1) → Msg) → Fin (auxLen j) → Alph)
    (j : Fin r) (msgs : Fin (j.val + 1) → Msg) :
    withOracleString π P_aux j.succ msgs = P_aux j msgs := rfl

private def readSymbolTape {r : ℕ} {proofLen : Fin r → ℕ} {Msg Alph : Type u} {Out : Type v}
    (x₀ : Alph) (P : CausalIOPProver r proofLen Msg Alph) :
    {curRound : ℕ} → (msgs : Fin curRound → Msg) →
      IOPTree r proofLen Msg Alph Unit Unit Out curRound → (q : ℕ) → Fin q → Alph
  | _, _, .ret _, _, _ => x₀
  | _, msgs, .sendMsg _ msg nxt, q, idx => readSymbolTape x₀ P (Fin.snoc msgs msg) nxt q idx
  | _, msgs, .queryProofBatch addrs hc nxt, q, idx =>
    let ans := IOPTree.readBatch P msgs addrs hc
    if h : idx.val < addrs.length then
      ans ⟨idx.val, h⟩
    else
      readSymbolTape x₀ P msgs (nxt ans) (q - addrs.length)
        ⟨idx.val - addrs.length, by omega⟩
  | _, msgs, .queryOracle _ nxt, q, idx => readSymbolTape x₀ P msgs (nxt PUnit.unit) q idx

private lemma eval_eq_of_readSymbolTape_eq {r : ℕ} {proofLen : Fin r → ℕ} {Msg Alph : Type u}
    {Out : Type v} (x₀ : Alph) (P₁ P₂ : CausalIOPProver r proofLen Msg Alph) :
    ∀ {curRound : ℕ} (msgs : Fin curRound → Msg)
      (t : IOPTree r proofLen Msg Alph Unit Unit Out curRound) (q : ℕ),
      t.proofQueriesMade (fun _ ↦ PUnit.unit) P₁ msgs ≤ q →
      readSymbolTape x₀ P₁ msgs t q = readSymbolTape x₀ P₂ msgs t q →
      t.eval (fun _ ↦ PUnit.unit) P₁ msgs = t.eval (fun _ ↦ PUnit.unit) P₂ msgs
  | _, _, .ret _, _, _, _ => rfl
  | _, msgs, .sendMsg _ msg nxt, q, hq, hEq =>
    eval_eq_of_readSymbolTape_eq x₀ P₁ P₂ (Fin.snoc msgs msg) nxt q hq hEq
  | _, msgs, .queryProofBatch addrs hc nxt, q, hq, hEq => by
    simp only [IOPTree.proofQueriesMade] at hq
    have hans : IOPTree.readBatch P₁ msgs addrs hc = IOPTree.readBatch P₂ msgs addrs hc := by
      funext i
      have hi_q : i.val < q := lt_of_lt_of_le i.isLt (by omega)
      have hval := congrFun hEq ⟨i.val, hi_q⟩
      simpa only [readSymbolTape, i.isLt, ↓reduceDIte] using hval
    simp only [IOPTree.eval]
    rw [← hans]
    refine eval_eq_of_readSymbolTape_eq x₀ P₁ P₂ msgs
      (nxt (IOPTree.readBatch P₁ msgs addrs hc)) (q - addrs.length) (by omega) ?_
    funext j
    have hj_q : addrs.length + j.val < q := by omega
    have hnot : ¬ addrs.length + j.val < addrs.length := by omega
    have hval := congrFun hEq ⟨addrs.length + j.val, hj_q⟩
    simp only [readSymbolTape, hnot, ↓reduceDIte, ← hans] at hval
    have hsub : addrs.length + j.val - addrs.length = j.val := by omega
    simpa [hsub] using hval
  | _, msgs, .queryOracle _ nxt, q, hq, hEq =>
    eval_eq_of_readSymbolTape_eq x₀ P₁ P₂ msgs (nxt PUnit.unit) q hq hEq

/-- **Information-theoretic pigeonhole lower bound for interactive local decoders**: over any finite
nontrivial alphabet `Alph`, if a decoder distribution `treeDist` achieves perfect completeness on
`I = List.finRange k` (recovering `some (restrictPositions w (List.finRange k))` with probability
`1` for every message `w : Fin k → Alph`) while making at most `q` total proof-symbol queries on
every codeword `Enc w`, then `k ≤ q`. In particular, no perfectly complete interactive local decoder
can achieve universal query bound `O(log k)` independent of `|I|`. -/
theorem message_len_le_queries_of_perfectCompleteness {r k ℓ₀ q : ℕ} {auxLen : Fin r → ℕ}
    {Msg Alph : Type u} [Finite Alph] [Nontrivial Alph]
    (Enc : (Fin k → Alph) → (Fin ℓ₀ → Alph))
    (treeDist : PMF (IOPTree (r + 1) (Fin.cons ℓ₀ auxLen) Msg Alph Unit Unit
      (Option (List Alph)) 0))
    (honestAux : (w : Fin k → Alph) →
      (j : Fin r) → (Fin (j.val + 1) → Msg) → Fin (auxLen j) → Alph)
    (hcomp : ∀ w : Fin k → Alph,
      (treeDist.map fun t ↦
        IOPTree.eval (fun _ ↦ PUnit.unit) (withOracleString (Enc w) (honestAux w)) Fin.elim0 t)
          (some (restrictPositions w (List.finRange k))) = 1)
    (hq : ∀ t ∈ treeDist.support, ∀ w : Fin k → Alph,
      IOPTree.proofQueriesMade (fun _ ↦ PUnit.unit) (withOracleString (Enc w) (honestAux w))
        Fin.elim0 t ≤ q) :
    k ≤ q := by
  cases nonempty_fintype Alph
  obtain ⟨t₀, ht₀⟩ := treeDist.support_nonempty
  obtain ⟨x₀, _⟩ := exists_pair_ne Alph
  have ht₀_eval : ∀ w : Fin k → Alph,
      IOPTree.eval (fun _ ↦ PUnit.unit) (withOracleString (Enc w) (honestAux w)) Fin.elim0 t₀ =
        some (restrictPositions w (List.finRange k)) := by
    intro w
    have h1 := (PMF.apply_eq_one_iff _ _).mp (hcomp w)
    have hmem : IOPTree.eval (fun _ ↦ PUnit.unit)
        (withOracleString (Enc w) (honestAux w)) Fin.elim0 t₀ ∈
        (treeDist.map fun t ↦
          IOPTree.eval (fun _ ↦ PUnit.unit)
            (withOracleString (Enc w) (honestAux w)) Fin.elim0 t).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨t₀, ht₀, rfl⟩
    rw [h1] at hmem
    exact Set.mem_singleton_iff.mp hmem
  let tapeOf : (Fin k → Alph) → (Fin q → Alph) := fun w ↦
    readSymbolTape x₀ (withOracleString (Enc w) (honestAux w)) Fin.elim0 t₀ q
  have hinj : Function.Injective tapeOf := by
    intro w₁ w₂ hEq
    have hev := eval_eq_of_readSymbolTape_eq x₀
      (withOracleString (Enc w₁) (honestAux w₁))
      (withOracleString (Enc w₂) (honestAux w₂))
      Fin.elim0 t₀ q (hq t₀ ht₀ w₁) hEq
    rw [ht₀_eval w₁, ht₀_eval w₂, Option.some.injEq] at hev
    funext i
    have hi : ((List.finRange k).map w₁)[i.val]?.getD x₀ =
        ((List.finRange k).map w₂)[i.val]?.getD x₀ :=
      congrArg (fun L ↦ L[i.val]?.getD x₀) hev
    simpa [List.getElem?_eq_getElem, i.isLt] using hi
  have hcard := Fintype.card_le_of_injective tapeOf hinj
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  by_contra hlt
  push Not at hlt
  exact Nat.not_lt.mpr hcard (Nat.pow_lt_pow_right Fintype.one_lt_card hlt)

/-! ### 4. Algebraic-Time Coupled Interactive Local Decoders and Encoded-Witness IOPs -/

/-- Encode an `Option (List F)` outcome as a non-empty array of field elements: `#[0]` for `none`,
and `#[1] ++ vals.toArray` for `some vals`. -/
@[expose]
def encodeDecodedOption {F : Type u} [Zero F] [One F] : Option (List F) → Array F
  | none => #[0]
  | some vals => #[1] ++ vals.toArray

theorem encodeDecodedOption_none {F : Type u} [Zero F] [One F] :
    encodeDecodedOption (none : Option (List F)) = #[0] := rfl

theorem encodeDecodedOption_some {F : Type u} [Zero F] [One F] (vals : List F) :
    encodeDecodedOption (some vals) = #[1] ++ vals.toArray := rfl

@[simp]
theorem size_encodeDecodedOption_none {F : Type u} [Zero F] [One F] :
    (encodeDecodedOption (none : Option (List F))).size = 1 := rfl

@[simp]
theorem size_encodeDecodedOption_some {F : Type u} [Zero F] [One F] (vals : List F) :
    (encodeDecodedOption (some vals)).size = 1 + vals.length := by
  simp [encodeDecodedOption]
  omega

/-- **Algebraic-time coupled interactive local decoder** for an encoding
`Enc : (Fin k → F) → (Fin ℓ₀ → F)`, bundling the causal IOP protocol `(decoder, honestProver)` with
explicit first-order `AlgProg F` implementations of preprocessing, online verification (with random
access to the preprocessed code string), and honest proving. -/
@[ext]
structure AlgInteractiveLocalDecoder (F : Type u) [CommRing F] [Inv F] [DecidableEq F]
    {k ℓ₀ : ℕ} (_Enc : (Fin k → F) → (Fin ℓ₀ → F)) where
  /-- Number of auxiliary prover proof-string rounds. -/
  auxRounds : ℕ
  /-- Lengths of the prover's auxiliary proof strings. -/
  auxLen : Fin auxRounds → ℕ
  /-- Randomized decoder interaction tree on position list `I`. -/
  decoder : (I : List (Fin k)) →
    PMF (IOPTree (auxRounds + 1) (Fin.cons ℓ₀ auxLen) (List F) F Unit Unit
      (Option (List F)) 0)
  /-- Honest prover's causal auxiliary proof strings on `(w, I)`. -/
  honestProver : (w : Fin k → F) → (I : List (Fin k)) →
    (j : Fin auxRounds) → (Fin (j.val + 1) → List F) → Fin (auxLen j) → F
  /-- Code-preprocessing algebraic RAM program (depends only on the code, independent of `w, I`). -/
  preProg : AlgProg F
  /-- Online decoder algebraic RAM program on position list `I`. -/
  onlineProg : (I : List (Fin k)) → AlgProg F
  /-- Honest prover algebraic RAM program on position list `I`. -/
  proverProg : (I : List (Fin k)) → AlgProg F
  /-- Upper bound `onlineBound |I|` on dynamic online verifier steps. -/
  onlineBound : ℕ → ℕ
  /-- Exact functional coupling between `onlineProg I` (with random access to `preProg`'s output
  `ro0`) and the realized decoder output `encodeDecodedOption (t.eval ...)`. -/
  online_coupled : ∀ (I : List (Fin k)) (π : Fin ℓ₀ → F)
      (P_aux : (j : Fin auxRounds) → (Fin (j.val + 1) → List F) → Fin (auxLen j) → F)
      (t : IOPTree (auxRounds + 1) (Fin.cons ℓ₀ auxLen) (List F) F Unit Unit
        (Option (List F)) 0),
      t ∈ (decoder I).support →
      ∃ (ro1 : Array F) (roIdx : Array ℕ),
        let stCode := (preProg.run #[] #[] #[]).1.outVals
        let res := (onlineProg I).run stCode ro1 roIdx
        res.1.outVals =
          encodeDecodedOption (IOPTree.eval (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
            Fin.elim0 t) ∧
        res.2 ≤ onlineBound I.length
  /-- Upper bound `proverBound |I|` on the honest prover's algebraic RAM steps, coupled to emitting
  all `∑ j, auxLen j` auxiliary proof elements. -/
  proverBound : ℕ → ℕ
  /-- Exact coupling between `proverProg I` and the honest prover's auxiliary proof strings. -/
  prover_coupled : ∀ (w : Fin k → F) (I : List (Fin k)) (msgs : Fin auxRounds → List F),
      ∃ (ro1 : Array F) (roIdx : Array ℕ),
        let res := (proverProg I).run (Array.ofFn w) ro1 roIdx
        res.1.outVals.size = (∑ j : Fin auxRounds, auxLen j) ∧
        (∀ (j : Fin auxRounds) (pos : Fin (auxLen j)),
          ∃ idx : ℕ,
            res.1.outVals[idx]? =
              some (honestProver w I j (fun t ↦
                if ht : t.val < auxRounds then msgs ⟨t.val, ht⟩ else []) pos)) ∧
        res.2 ≤ proverBound I.length

namespace AlgInteractiveLocalDecoder

section Basic

variable {F : Type u} [CommRing F] [Inv F] [DecidableEq F] {k ℓ₀ : ℕ}
  {Enc : (Fin k → F) → (Fin ℓ₀ → F)}

/-- Output distribution of `D` on position list `I`, oracle string `π`, and auxiliary prover
`P_aux`. -/
@[expose]
noncomputable def runDist (D : AlgInteractiveLocalDecoder F Enc) (I : List (Fin k))
    (π : Fin ℓ₀ → F)
    (P_aux : (j : Fin D.auxRounds) → (Fin (j.val + 1) → List F) → Fin (D.auxLen j) → F) :
    PMF (Option (List F)) :=
  (D.decoder I).map fun t ↦
    IOPTree.eval (fun _ ↦ PUnit.unit) (withOracleString π P_aux) Fin.elim0 t

/-- Explicit map characterization of `AlgInteractiveLocalDecoder.runDist`. -/
theorem runDist_eq (D : AlgInteractiveLocalDecoder F Enc) (I : List (Fin k))
    (π : Fin ℓ₀ → F)
    (P_aux : (j : Fin D.auxRounds) → (Fin (j.val + 1) → List F) → Fin (D.auxLen j) → F) :
    D.runDist I π P_aux =
      (D.decoder I).map fun t ↦
        IOPTree.eval (fun _ ↦ PUnit.unit) (withOracleString π P_aux) Fin.elim0 t := rfl

/-- Functoriality of `PMF.map` applied to `AlgInteractiveLocalDecoder.runDist`. -/
theorem map_runDist {α : Type*} (D : AlgInteractiveLocalDecoder F Enc) (I : List (Fin k))
    (π : Fin ℓ₀ → F)
    (P_aux : (j : Fin D.auxRounds) → (Fin (j.val + 1) → List F) → Fin (D.auxLen j) → F)
    (f : Option (List F) → α) :
    (D.runDist I π P_aux).map f =
      (D.decoder I).map fun t ↦
        f (IOPTree.eval (fun _ ↦ PUnit.unit) (withOracleString π P_aux) Fin.elim0 t) :=
  PMF.map_comp _ _ _

/-- Perfect completeness of an `AlgInteractiveLocalDecoder`. -/
@[expose]
def PerfectCompleteness (D : AlgInteractiveLocalDecoder F Enc) : Prop :=
  ∀ (w : Fin k → F) (I : List (Fin k)),
    D.runDist I (Enc w) (D.honestProver w I) (some (restrictPositions w I)) = 1

/-- Decoding-error bound `εDec : ℕ → ℝ` at proximity parameter `δ`. -/
@[expose]
def HasDecodingErrorAt (D : AlgInteractiveLocalDecoder F Enc) (δ : ℝ) (εDec : ℕ → ℝ) : Prop :=
  ∀ (I : List (Fin k)) (w : Fin k → F) (π : Fin ℓ₀ → F)
    (P_aux : (j : Fin D.auxRounds) → (Fin (j.val + 1) → List F) → Fin (D.auxLen j) → F),
    finRelHammingDist π (Enc w) ≤ δ →
    (D.runDist I π P_aux).toOuterMeasure
      {out | out ≠ some (restrictPositions w I) ∧ out ≠ none} ≤
        ENNReal.ofReal (εDec I.length)

omit [Inv F] [DecidableEq F] in
private lemma getD_ofFn_zeroPadLinear {k' : ℕ} (hk : k' ≤ k) (w : Fin k' → F) (i : ℕ) :
    ((Array.ofFn w)[i]?).getD 0 =
      ((Array.ofFn (LinearEncodableCode.zeroPadLinear F hk w))[i]?).getD 0 := by
  by_cases hi1 : i < k'
  · have hi2 : i < k := lt_of_lt_of_le hi1 hk
    simp only [Array.getElem?_ofFn, hi1, hi2, ↓reduceDIte, Option.getD_some]
    exact (LinearEncodableCode.zeroPadLinear_apply_of_lt hk w ⟨i, hi2⟩ hi1).symm
  · by_cases hi2 : i < k
    · simp only [Array.getElem?_ofFn, hi1, hi2, ↓reduceDIte, Option.getD_none, Option.getD_some]
      exact (LinearEncodableCode.zeroPadLinear_apply_of_ge hk w ⟨i, hi2⟩ hi1).symm
    · simp [hi1, hi2]

/-- Pull back an `AlgInteractiveLocalDecoder` along a zero-padded restriction `k' ≤ k`
(`Enc' = Enc ∘ LinearEncodableCode.zeroPadLinear F hk`) with zero step overhead. -/
@[expose]
def pullbackPad {k' : ℕ} (hk : k' ≤ k) (D : AlgInteractiveLocalDecoder F Enc) :
    AlgInteractiveLocalDecoder F (Enc ∘ LinearEncodableCode.zeroPadLinear F hk) where
  auxRounds := D.auxRounds
  auxLen := D.auxLen
  decoder I := D.decoder (I.map (Fin.castLE hk))
  honestProver w I :=
    D.honestProver (LinearEncodableCode.zeroPadLinear F hk w) (I.map (Fin.castLE hk))
  preProg := D.preProg
  onlineProg I := D.onlineProg (I.map (Fin.castLE hk))
  proverProg I := D.proverProg (I.map (Fin.castLE hk))
  onlineBound := D.onlineBound
  online_coupled I π P_aux t ht := by
    obtain ⟨ro1, roIdx, hout, hstep⟩ := D.online_coupled (I.map (Fin.castLE hk)) π P_aux t ht
    refine ⟨ro1, roIdx, hout, ?_⟩
    simpa using hstep
  proverBound := D.proverBound
  prover_coupled w I msgs := by
    obtain ⟨ro1, roIdx, hsize, hvals, hstep⟩ :=
      D.prover_coupled (LinearEncodableCode.zeroPadLinear F hk w) (I.map (Fin.castLE hk)) msgs
    have hrun := AlgProg.run_congr_ro0 (getD_ofFn_zeroPadLinear hk w)
      (D.proverProg (I.map (Fin.castLE hk))) ro1 roIdx
    refine ⟨ro1, roIdx, ?_, ?_, ?_⟩
    · rw [hrun]; exact hsize
    · intro j pos
      obtain ⟨idx, hval⟩ := hvals j pos
      exact ⟨idx, by simpa [hrun] using hval⟩
    · rw [hrun]; simpa using hstep

omit [Inv F] [DecidableEq F] in
private lemma restrictPositions_zeroPadLinear {k' : ℕ} (hk : k' ≤ k) (w : Fin k' → F)
    (I : List (Fin k')) :
    restrictPositions (LinearEncodableCode.zeroPadLinear F hk w) (I.map (Fin.castLE hk)) =
      restrictPositions w I := by
  rw [restrictPositions_map]
  congr 1
  funext i
  exact LinearEncodableCode.zeroPadLinear_castLE hk w i

/-- `pullbackPad` preserves `PerfectCompleteness`. -/
theorem perfectCompleteness_pullbackPad {k' : ℕ} (hk : k' ≤ k)
    {D : AlgInteractiveLocalDecoder F Enc} (hD : D.PerfectCompleteness) :
    (D.pullbackPad hk).PerfectCompleteness := by
  intro w I
  simpa only [pullbackPad, runDist, Function.comp_apply, restrictPositions_zeroPadLinear] using
    hD (LinearEncodableCode.zeroPadLinear F hk w) (I.map (Fin.castLE hk))

/-- `pullbackPad` preserves `HasDecodingErrorAt`. -/
theorem hasDecodingErrorAt_pullbackPad {k' : ℕ} (hk : k' ≤ k)
    {D : AlgInteractiveLocalDecoder F Enc} {δ : ℝ} {εDec : ℕ → ℝ}
    (hD : D.HasDecodingErrorAt δ εDec) :
    (D.pullbackPad hk).HasDecodingErrorAt δ εDec := by
  intro I w π P_aux hdist
  have h := hD (I.map (Fin.castLE hk)) (LinearEncodableCode.zeroPadLinear F hk w) π P_aux hdist
  simpa only [pullbackPad, runDist, List.length_map, restrictPositions_zeroPadLinear] using h

private def emitFromRo1Prog (n : ℕ) : AlgProg F :=
  (AlgProg.fldConst 0 1).seq
    ((AlgProg.emitVal 0).seq
      (AlgProg.repeatN n 0 ((AlgProg.readIn1 1 0).seq (AlgProg.emitVal 1))))

private lemma runLoop_emitFromRo1 (vals : List F) :
    ∀ (rem cur : ℕ) (st : AlgState F),
      cur + rem = vals.length →
      (AlgProg.runLoop (((AlgProg.readIn1 1 0).seq (AlgProg.emitVal 1)).exec #[] vals.toArray #[])
          0 rem cur st) =
        ({ st with
            idxRegs := if rem = 0 then st.idxRegs
              else Function.update st.idxRegs 0 (vals.length - 1)
            valRegs := if rem = 0 then st.valRegs
              else Function.update st.valRegs 1 ((vals.toArray[vals.length - 1]?).getD 0)
            outVals := st.outVals ++ (vals.drop cur).toArray }, 2 * rem)
  | 0, cur, st, hlen => by
    have hdrop : vals.drop cur = [] := List.drop_eq_nil_of_le (by omega)
    simp [AlgProg.runLoop, hdrop]
  | rem + 1, cur, st, hlen => by
    let stepFn := ((AlgProg.readIn1 1 0).seq (AlgProg.emitVal 1)).exec #[] vals.toArray #[]
    change (let st' := { st with idxRegs := Function.update st.idxRegs 0 cur }
      let (stMid, s1) := stepFn st'
      let (stFin, s2) := AlgProg.runLoop stepFn 0 rem (cur + 1) stMid
      (stFin, s1 + s2)) = _
    have hcur_lt : cur < vals.length := by omega
    have hmid : stepFn { st with idxRegs := Function.update st.idxRegs 0 cur } =
        ({ st with
            idxRegs := Function.update st.idxRegs 0 cur
            valRegs := Function.update st.valRegs 1 vals[cur]
            outVals := st.outVals.push vals[cur] }, 2) := by
      simp [stepFn, AlgProg.exec, Function.update_self, hcur_lt]
    dsimp only
    rw [hmid]
    have ih := runLoop_emitFromRo1 vals rem (cur + 1)
      { st with
        idxRegs := Function.update st.idxRegs 0 cur
        valRegs := Function.update st.valRegs 1 vals[cur]
        outVals := st.outVals.push vals[cur] } (by omega)
    change (let (stFin, s2) := AlgProg.runLoop stepFn 0 rem (cur + 1) _
      (stFin, 2 + s2)) = _
    rw [ih]
    ext1
    · ext1
      · by_cases hr : rem = 0
        · subst hr
          have hlast : cur = vals.length - 1 := by omega
          simp [hlast]
        · simp [hr, Function.update_idem]
      · by_cases hr : rem = 0
        · subst hr
          have hlast : cur = vals.length - 1 := by omega
          subst hlast
          have hlt' : vals.length - 1 < vals.length := by omega
          simp [hlt']
        · simp [hr, Function.update_idem]
      · rfl
      · have hcons : vals.drop cur = vals[cur] :: vals.drop (cur + 1) :=
          List.drop_eq_getElem_cons hcur_lt
        rw [← Array.toList_inj]
        simp only [Array.toList_append, Array.toList_push, hcons, List.append_assoc,
          List.singleton_append]
      · rfl
    · dsimp only; omega

end Basic

/-- **Positive `0`-axiom inhabitant**: the identity linear encoding admits a `0`-round systematic
`AlgInteractiveLocalDecoder` with perfect completeness, `0` preprocessing steps, `0` prover steps,
and `2 * |I| + 3` online verifier steps. -/
theorem exists_systematic_id (F : Type u) [CommRing F] [Inv F] [DecidableEq F] (k : ℕ) :
    ∃ D : AlgInteractiveLocalDecoder F (LinearEncodableCode.id F k).encode,
      D.PerfectCompleteness ∧
      D.auxRounds = 0 ∧
      (∀ n : ℕ, D.proverBound n = 0) ∧
      (∀ n : ℕ, D.onlineBound n = 2 * n + 3) := by
  let emptyLen : Fin 0 → ℕ := Fin.elim0
  let lenVec : Fin 1 → ℕ := Fin.cons k emptyLen
  let toQuery (i : Fin k) : (j : Fin 1) × Fin (lenVec j) := ⟨0, i⟩
  let mkTree (I : List (Fin k)) :
      IOPTree 1 lenVec (List F) F Unit Unit (Option (List F)) 0 :=
    IOPTree.queryProofBatch (I.map toQuery) (by simp) fun ans ↦
      IOPTree.ret (some (List.ofFn ans))
  refine ⟨
    { auxRounds := 0
      auxLen := emptyLen
      decoder := fun I ↦ PMF.pure (mkTree I)
      honestProver := fun _ _ j ↦ j.elim0
      preProg := .skip
      onlineProg := fun I ↦ emitFromRo1Prog (F := F) I.length
      proverProg := fun _ ↦ .skip
      onlineBound := fun n ↦ 2 * n + 3
      online_coupled := fun I π P_aux t ht ↦ by
        have ht_eq : t = mkTree I := (PMF.mem_support_pure_iff _ _).mp ht
        subst ht_eq
        let vals : List F := List.ofFn
          (IOPTree.readBatch (withOracleString π P_aux) Fin.elim0 (I.map toQuery) (by simp))
        have hvlen : vals.length = I.length := by
          dsimp [vals]
          rw [List.length_ofFn, List.length_map]
        let stepFn := ((AlgProg.readIn1 1 0).seq (AlgProg.emitVal 1)).exec #[] vals.toArray #[]
        let stInit : AlgState F :=
          { (AlgState.empty F) with
            valRegs := Function.update (fun _ ↦ 0) 0 1
            outVals := #[1] }
        let loopRes := AlgProg.runLoop stepFn 0 I.length 0 stInit
        have hskip : (AlgProg.skip.run (#[] : Array F) #[] #[]).1.outVals = #[] := rfl
        have hrun_eq : (emitFromRo1Prog (F := F) I.length).run #[] vals.toArray #[] =
            (loopRes.1, 1 + (1 + (loopRes.2 + 1))) := rfl
        have hloop : loopRes = AlgProg.runLoop stepFn 0 vals.length 0 stInit := by
          dsimp [loopRes]; rw [hvlen]
        refine ⟨vals.toArray, #[], ?_, ?_⟩
        · rw [hskip, hrun_eq, hloop, runLoop_emitFromRo1 vals vals.length 0 stInit (by omega)]
          simp [encodeDecodedOption, mkTree, IOPTree.eval, vals, stInit]
        · rw [hskip, hrun_eq, hloop, runLoop_emitFromRo1 vals vals.length 0 stInit (by omega),
          hvlen]
          dsimp only
          omega
      proverBound := fun _ ↦ 0
      prover_coupled := fun _ _ _ ↦ ⟨#[], #[], by simp [AlgProg.run, AlgProg.exec, AlgState.empty],
        fun j ↦ j.elim0, by simp [AlgProg.run, AlgProg.exec]⟩ },
    ?_, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  intro w I
  simp only [runDist, PMF.pure_map, PMF.pure_apply]
  have hid : (LinearEncodableCode.id F k).encode w = w := rfl
  rw [hid]
  have hev : (mkTree I).eval (fun _ ↦ PUnit.unit) (withOracleString w fun j ↦ j.elim0) Fin.elim0 =
      some (restrictPositions w I) := by
    simp only [mkTree, IOPTree.eval, Option.some.injEq]
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_map, length_restrictPositions])
      fun idx h1 h2 ↦ ?_
    have hidx : idx < I.length := by simpa using h2
    have hq_eval : ∀ (a : (j : Fin 1) × Fin (lenVec j)) (ms : Fin a.1.val → List F),
        a = toQuery (I[idx]'hidx) →
        withOracleString w (fun j ↦ j.elim0) a.1 ms a.2 = w (I[idx]'hidx) := by
      rintro _ _ rfl
      rfl
    simp only [List.getElem_ofFn, IOPTree.readBatch, getElem_restrictPositions]
    exact hq_eval _ _ (List.getElem_map _)
  simp [hev]

/-- **Negative sharpness theorem (online value coupling)**: no perfectly complete
`AlgInteractiveLocalDecoder` can satisfy `D.onlineBound I.length ≤ I.length`, since emitting the
validity tag plus `I.length` decoded field elements requires at least `I.length + 1` steps. -/
theorem not_exists_onlineBound_le_length {F : Type u} [CommRing F] [Inv F] [DecidableEq F]
    {k ℓ₀ : ℕ} {Enc : (Fin k → F) → (Fin ℓ₀ → F)} (I : List (Fin k)) :
    ¬ ∃ D : AlgInteractiveLocalDecoder F Enc,
        D.PerfectCompleteness ∧ D.onlineBound I.length ≤ I.length := by
  rintro ⟨D, hcomp, hbound⟩
  obtain ⟨t₀, ht₀⟩ := (D.decoder I).support_nonempty
  have h1 := (PMF.apply_eq_one_iff _ _).mp (hcomp 0 I)
  have hmem : IOPTree.eval (fun _ ↦ PUnit.unit)
      (withOracleString (Enc 0) (D.honestProver 0 I)) Fin.elim0 t₀ ∈
      (D.runDist I (Enc 0) (D.honestProver 0 I)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨t₀, ht₀, rfl⟩
  rw [h1] at hmem
  have hev : IOPTree.eval (fun _ ↦ PUnit.unit)
      (withOracleString (Enc 0) (D.honestProver 0 I)) Fin.elim0 t₀ =
      some (restrictPositions (0 : Fin k → F) I) :=
    Set.mem_singleton_iff.mp hmem
  obtain ⟨ro1, roIdx, hout, hstep⟩ :=
    D.online_coupled I (Enc 0) (D.honestProver 0 I) t₀ ht₀
  have hsize := AlgProg.size_outVals_run_le (D.onlineProg I)
    (D.preProg.run #[] #[] #[]).1.outVals ro1 roIdx
  rw [hout, hev, size_encodeDecodedOption_some, length_restrictPositions] at hsize
  omega

end AlgInteractiveLocalDecoder

/-! ### 5. Algebraic-Time Coupled Preprocessing Encoded-Witness IOPs -/

/-- **Algebraic-time coupled preprocessing encoded-witness IOP** for a binary relation
`R : Inst → Wit → Prop` with witness embedding `encWit : Wit → Fin k → F` and codeword map
`Enc : (Fin k → F) → (Fin ℓ₀ → F)`. -/
@[ext]
structure AlgEncodedWitnessIOP (F : Type u) [CommRing F] [Inv F] [DecidableEq F]
    {Inst : Type v} {Wit : Type w} (R : Inst → Wit → Prop) {k ℓ₀ : ℕ}
    (encWit : Wit → Fin k → F) (Enc : (Fin k → F) → (Fin ℓ₀ → F))
    (encPre encPost : Inst → Array F) where
  /-- Number of auxiliary prover strings after the round-`0` encoded witness `π_0`. -/
  auxRounds : Inst → ℕ
  /-- Lengths of auxiliary prover strings on instance `x`. -/
  auxLen : (x : Inst) → Fin (auxRounds x) → ℕ
  /-- Randomized IOP verifier tree on instance `x`. -/
  verifier : (x : Inst) →
    PMF (IOPTree (auxRounds x + 1) (Fin.cons ℓ₀ (auxLen x)) (List F) F Unit Unit Bool 0)
  /-- Honest causal IOP prover on `(x, w)`. -/
  honestProver : (x : Inst) → (w : Wit) →
    CausalIOPProver (auxRounds x + 1) (Fin.cons ℓ₀ (auxLen x)) (List F) F
  /-- Honest round-`0` proof string on every valid pair `R x w` equals `Enc (encWit w)`. -/
  honest_first_msg : ∀ (x : Inst) (w : Wit), R x w →
    honestProver x w 0 Fin.elim0 = Enc (encWit w)
  /-- Verifier preprocessing algebraic RAM program on instance `x`. -/
  preProg : Inst → AlgProg F
  /-- Online verifier algebraic RAM program on instance `x`. -/
  onlineProg : Inst → AlgProg F
  /-- Honest prover algebraic RAM program on instance `x`. -/
  proverProg : Inst → AlgProg F
  /-- Preprocessing dynamic step bound on `x`. -/
  preBound : Inst → ℕ
  /-- Preprocessing step bound coupling. -/
  pre_coupled : ∀ x : Inst, ((preProg x).run (encPre x) #[] #[]).2 ≤ preBound x
  /-- Online dynamic step bound on `x`. -/
  onlineBound : Inst → ℕ
  /-- Online verifier functional and step-count coupling (with random access to `stPre`). -/
  online_coupled : ∀ (x : Inst)
      (P : CausalIOPProver (auxRounds x + 1) (Fin.cons ℓ₀ (auxLen x)) (List F) F)
      (t : IOPTree (auxRounds x + 1) (Fin.cons ℓ₀ (auxLen x)) (List F) F Unit Unit Bool 0),
      t ∈ (verifier x).support →
      ∃ (ro1 : Array F) (roIdx : Array ℕ),
        let stPre := ((preProg x).run (encPre x) #[] #[]).1.outVals
        let res := (onlineProg x).run stPre (encPost x ++ ro1) roIdx
        res.1.outVals =
          #[if IOPTree.eval (fun _ ↦ PUnit.unit) P Fin.elim0 t then (1 : F) else 0] ∧
        res.2 ≤ onlineBound x
  /-- Honest prover dynamic step bound on `x`. -/
  proverBound : Inst → ℕ
  /-- Honest prover functional and step-count coupling (emitting `Enc (encWit w)` followed by all
  auxiliary proof strings). -/
  prover_coupled : ∀ (x : Inst) (w : Wit), R x w →
      ∀ _msgs : Fin (auxRounds x) → List F,
        ∃ (ro1 : Array F) (roIdx : Array ℕ),
          let res := (proverProg x).run
            (encPre x ++ encPost x ++ Array.ofFn (encWit w)) ro1 roIdx
          res.1.outVals.size = ℓ₀ + (∑ j : Fin (auxRounds x), auxLen x j) ∧
          (∀ pos : Fin ℓ₀, ∃ idx : ℕ,
            res.1.outVals[idx]? = some (Enc (encWit w) pos)) ∧
          res.2 ≤ proverBound x

namespace AlgEncodedWitnessIOP

variable {F : Type u} [CommRing F] [Inv F] [DecidableEq F] {Inst : Type v} {Wit : Type w}
  {R : Inst → Wit → Prop} {k ℓ₀ : ℕ} {encWit : Wit → Fin k → F}
  {Enc : (Fin k → F) → (Fin ℓ₀ → F)} {encPre encPost : Inst → Array F}

/-- Set of encodings of valid witnesses for instance `x`: `{Enc (encWit w) | R x w}`. -/
@[expose]
def validCodewords (R : Inst → Wit → Prop) (encWit : Wit → Fin k → F)
    (Enc : (Fin k → F) → (Fin ℓ₀ → F)) (x : Inst) : Set (Fin ℓ₀ → F) :=
  {c | ∃ w : Wit, R x w ∧ Enc (encWit w) = c}

/-- Acceptance distribution of `E` on instance `x` against causal prover `P`. -/
@[expose]
noncomputable def runDist (E : AlgEncodedWitnessIOP F R encWit Enc encPre encPost) (x : Inst)
    (P : CausalIOPProver (E.auxRounds x + 1) (Fin.cons ℓ₀ (E.auxLen x)) (List F) F) :
    PMF Bool :=
  (E.verifier x).map fun t ↦ IOPTree.eval (fun _ ↦ PUnit.unit) P Fin.elim0 t

/-- Explicit map characterization of `AlgEncodedWitnessIOP.runDist`. -/
theorem runDist_eq (E : AlgEncodedWitnessIOP F R encWit Enc encPre encPost) (x : Inst)
    (P : CausalIOPProver (E.auxRounds x + 1) (Fin.cons ℓ₀ (E.auxLen x)) (List F) F) :
    E.runDist x P =
      (E.verifier x).map fun t ↦ IOPTree.eval (fun _ ↦ PUnit.unit) P Fin.elim0 t := rfl

/-- When `E.verifier x = PMF.pure t`, `E.runDist x P` is the point mass at `t.eval ...`. -/
theorem runDist_of_verifier_eq_pure (E : AlgEncodedWitnessIOP F R encWit Enc encPre encPost)
    (x : Inst)
    (P : CausalIOPProver (E.auxRounds x + 1) (Fin.cons ℓ₀ (E.auxLen x)) (List F) F)
    {t : IOPTree (E.auxRounds x + 1) (Fin.cons ℓ₀ (E.auxLen x)) (List F) F Unit Unit Bool 0}
    (ht : E.verifier x = PMF.pure t) :
    E.runDist x P = PMF.pure (IOPTree.eval (fun _ ↦ PUnit.unit) P Fin.elim0 t) := by
  simp [runDist, ht, PMF.pure_map]

/-- Acceptance probability `E.runDist x P true` expanded as a `tsum` over `E.verifier x`. -/
theorem runDist_true_eq_tsum (E : AlgEncodedWitnessIOP F R encWit Enc encPre encPost)
    (x : Inst)
    (P : CausalIOPProver (E.auxRounds x + 1) (Fin.cons ℓ₀ (E.auxLen x)) (List F) F) :
    E.runDist x P true =
      ∑' t, (E.verifier x) t *
        (if true = IOPTree.eval (fun _ ↦ PUnit.unit) P Fin.elim0 t then 1 else 0) := by
  rw [runDist, PMF.map_apply]
  refine tsum_congr fun t ↦ ?_
  split_ifs <;> simp

/-- Perfect completeness of an `AlgEncodedWitnessIOP`. -/
@[expose]
def PerfectCompleteness (E : AlgEncodedWitnessIOP F R encWit Enc encPre encPost) : Prop :=
  ∀ (x : Inst) (w : Wit), R x w → E.runDist x (E.honestProver x w) true = 1

/-- Encoded-witness soundness error `εSound` at proximity parameter `δ`: whenever the cheating
prover's round-`0` message `P 0 Fin.elim0` is strictly more than `δ`-far from
`validCodewords R encWit Enc x`, the verifier accepts with probability at most `εSound`. -/
@[expose]
def HasSoundnessAt (E : AlgEncodedWitnessIOP F R encWit Enc encPre encPost)
    (δ εSound : ℝ) : Prop :=
  ∀ (x : Inst)
    (P : CausalIOPProver (E.auxRounds x + 1) (Fin.cons ℓ₀ (E.auxLen x)) (List F) F),
    δ < relHammingDistSet (P 0 Fin.elim0) (validCodewords R encWit Enc x) →
    E.runDist x P true ≤ ENNReal.ofReal εSound

/-- **Negative sharpness theorem (online decision step lower bound)**: no `AlgEncodedWitnessIOP`
can have `onlineBound x = 0`, because emitting the `1`-element acceptance decision requires at least
`1` step. -/
theorem not_exists_onlineBound_zero (x : Inst) :
    ¬ ∃ E : AlgEncodedWitnessIOP F R encWit Enc encPre encPost, E.onlineBound x = 0 := by
  rintro ⟨E, h0⟩
  obtain ⟨t₀, ht₀⟩ := (E.verifier x).support_nonempty
  let P₀ : CausalIOPProver (E.auxRounds x + 1) (Fin.cons ℓ₀ (E.auxLen x)) (List F) F :=
    fun _ _ _ ↦ 0
  obtain ⟨ro1, roIdx, hout, hstep⟩ := E.online_coupled x P₀ t₀ ht₀
  have hsize := AlgProg.size_outVals_run_le (E.onlineProg x)
    ((E.preProg x).run (encPre x) #[] #[]).1.outVals (encPost x ++ ro1) roIdx
  have h1 : #[if IOPTree.eval (fun _ ↦ PUnit.unit) P₀ Fin.elim0 t₀ then (1 : F) else 0].size = 1 :=
    rfl
  rw [hout, h1] at hsize
  omega

/-- **Negative sharpness theorem (honest prover codeword-emission lower bound)**: on any satisfiable
pair `R x w`, no `AlgEncodedWitnessIOP` can have `proverBound x < ℓ₀`. -/
theorem not_exists_proverBound_lt_codeLen {x : Inst} {w : Wit} (hxw : R x w) :
    ¬ ∃ E : AlgEncodedWitnessIOP F R encWit Enc encPre encPost, E.proverBound x < ℓ₀ := by
  rintro ⟨E, hlt⟩
  obtain ⟨ro1, roIdx, hsize, -, hstep⟩ := E.prover_coupled x w hxw fun _ ↦ []
  have hle := AlgProg.size_outVals_run_le (E.proverProg x)
    (encPre x ++ encPost x ++ Array.ofFn (encWit w)) ro1 roIdx
  rw [hsize] at hle
  omega

end AlgEncodedWitnessIOP

end PaperLib.Complexity
