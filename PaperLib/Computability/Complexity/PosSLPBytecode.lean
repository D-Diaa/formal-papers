/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import PaperLib.Computability.Complexity.PosSLP

import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Three-Bit Bytecode Compilation for PosSLP Queries

This module defines a deterministic polynomial-time compiler (`compilePosSLP`) translating encoded
constant-free integer straight-line programs (`encIntSLP`) into a 3-bit-opcode bytecode stream for
a two-register real tape machine (`ValState`, `execOp`, `execCode`). Every valid encoded program
`P` compiles to a bytecode stream whose length is divisible by `3`, whose execution succeeds without
error, restores the value-tape head to its starting offset, and loads `intSLPVal P : ℝ` into
register `A`. Invalid encodings compile to the empty stream, leaving `0` in register `A`.

## Main definitions

* `PaperLib.Computability.compilePosSLP`: deterministic compiler from bitstrings to 3-bit-opcode
  evaluation bytecode.
* `PaperLib.Computability.ValState`: tape-and-two-register state for evaluating constant-free
  arithmetic bytecode over `ℝ`.
* `PaperLib.Computability.execOp`, `PaperLib.Computability.execCode`: single-instruction and
  full-stream bytecode semantics.

## Main results

* `PaperLib.Computability.computableInPolyTime_compilePosSLP`: `compilePosSLP` is computable in
  deterministic polynomial time.
* `PaperLib.Computability.execCode_compilePosSLP`: executing `compilePosSLP q` from any initial
  tape and head offset succeeds, restores the head offset, and leaves a real number `r` in register
  `A` with `0 < r ↔ q ∈ encIntSLP '' PosSLP`.

## References

* E. Allender, P. Bürgisser, J. Kjeldgaard-Pedersen, and P. B. Miltersen (2009), *On the complexity
  of numerical analysis*, SIAM Journal on Computing 38(5):1987–2006, Proposition 1.1,
  `doi:10.1137/070697926`.
-/

public section

namespace PaperLib.Computability

open Cslib Cslib.Circuits Cslib.Complexity
open Turing Turing.MultiTapeTM

/-! ### Three-bit bytecode compiler for `PosSLP` queries -/

private def rep3 (b₀ b₁ b₂ : Bool) (n : ℕ) : List Bool :=
  (List.replicate n true).foldl (fun acc _ ↦ acc ++ [b₀, b₁, b₂]) []

private lemma rep3_zero (b₀ b₁ b₂ : Bool) : rep3 b₀ b₁ b₂ 0 = [] := rfl

private lemma rep3_succ (b₀ b₁ b₂ : Bool) (n : ℕ) :
    rep3 b₀ b₁ b₂ (n + 1) = rep3 b₀ b₁ b₂ n ++ [b₀, b₁, b₂] := by
  unfold rep3
  rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma length_rep3 (b₀ b₁ b₂ : Bool) (n : ℕ) : (rep3 b₀ b₁ b₂ n).length = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep3_succ, List.length_append, ih]; simp; omega

private lemma computableInPolyTime_rep3 (b₀ b₁ b₂ : Bool) :
    ComputableInPolyTime (rep3 b₀ b₁ b₂) encUnary encBits := by
  open ComputableInPolyTime in
  have hlist : ComputableInPolyTime (fun n : ℕ ↦ List.replicate n true) encUnary encBits :=
    of_eq fun _ ↦ rfl
  have hstep : ComputableInPolyTime (fun q : (Option Bool × List Bool) × Bool ↦
      q.1.2 ++ [b₀, b₁, b₂])
      (encPair (encPair (encOption encBool) encBits) encBool) encBits :=
    bitsAppend (fst (encPair (encOption encBool) encBits) encBool).snd' (const [b₀, b₁, b₂])
  exact foldlWith_of_bounded_growth (encA := encBool) (encL := encBits) (encB := encBits)
    (step := fun (_ : Option Bool) (acc : List Bool) (_ : Bool) ↦ acc ++ [b₀, b₁, b₂])
    (const none) hlist (const []) hstep (growth := fun _ ↦ 3) (.const 3)
    fun _ acc _ _ ↦ by simp

private def opBits : ConstFreeOp → List Bool
  | .one => [true, false, false]
  | .add => [true, false, true]
  | .sub => [true, true, false]
  | .mul => [true, true, true]

private def compileGate (bound : ℕ) (gi : (ConstFreeOp × List ℕ) × ℕ) : List Bool :=
  let i := gi.2
  let g := gi.1
  if g.1 = .one then
    rep3 false false false i ++ [true, false, false] ++ rep3 false false true i
  else
    let u := min (g.2.getD 0 0) bound
    let v := min (g.2.getD 1 0) bound
    rep3 false false false u ++ [false, true, false] ++ rep3 false false true u ++
    rep3 false false false v ++ [false, true, true] ++ rep3 false false true v ++
    rep3 false false false i ++ opBits g.1 ++ rep3 false false true i

/-- Compile a query bitstring `q` into a 3-bit-opcode bytecode stream evaluating the encoded
constant-free integer straight-line program (or `[]` if `q` is not a valid encoding). -/
def compilePosSLP (q : List Bool) : List Bool :=
  let P := intSLPDecoder.decode q
  if decide (encIntSLP P = q) then
    let gs := P.code.1
    let outW := min (P.code.2.getD 0 0) gs.length
    let body := (gs.zipIdx).foldl (fun acc gi ↦ acc ++ compileGate gs.length gi) []
    body ++ rep3 false false false outW ++ [false, true, false] ++ rep3 false false true outW
  else []

private lemma length_compileGate_le (bound : ℕ) (gi : (ConstFreeOp × List ℕ) × ℕ)
    (hi : gi.2 ≤ bound) :
    (compileGate bound gi).length ≤ 18 * bound + 9 := by
  unfold compileGate
  dsimp only
  split_ifs
  · simp only [List.length_append, length_rep3, List.length_cons, List.length_nil]
    omega
  · have hu : min (gi.1.2.getD 0 0) bound ≤ bound := Nat.min_le_right _ _
    have hv : min (gi.1.2.getD 1 0) bound ≤ bound := Nat.min_le_right _ _
    have hop : (opBits gi.1.1).length = 3 := by cases gi.1.1 <;> rfl
    simp only [List.length_append, length_rep3, List.length_cons, List.length_nil, hop]
    omega

/-- `compilePosSLP` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_compilePosSLP :
    ComputableInPolyTime compilePosSLP encBits encBits := by
  open ComputableInPolyTime in
  have hP : ComputableInPolyTime intSLPDecoder.decode encBits encIntSLP :=
    intSLPDecoder.computableInPolyTime
  have hvalid : ComputableInPolyTime
      (fun q : List Bool ↦ decide (encIntSLP (intSLPDecoder.decode q) = q)) encBits encBool :=
    (encoding_comp hP).decide_eq' id'
  have hcode : ComputableInPolyTime (fun q : List Bool ↦ (intSLPDecoder.decode q).code)
      encBits (Circuit.encCode encConstFreeOp) :=
    (of_eq (encIn := encIntSLP) (encOut := Circuit.encCode encConstFreeOp) fun _ ↦ rfl).comp hP
  have hgs := hcode.fst'
  have houts := hcode.snd'
  have hlenU : ComputableInPolyTime (fun q : List Bool ↦ (intSLPDecoder.decode q).code.1.length)
      encBits encUnary :=
    (length_list (Circuit.encGate encConstFreeOp)).comp hgs
  have hlenB : ComputableInPolyTime (fun q : List Bool ↦ (intSLPDecoder.decode q).code.1.length)
      encBits encNat :=
    unary_to_binary.comp hlenU
  have hzip := (zipIdx (Circuit.encGate encConstFreeOp)).comp hgs
  let encGI := encPair (Circuit.encGate encConstFreeOp) encUnary
  have hgate : ComputableInPolyTime
      (fun p : ℕ × ((ConstFreeOp × List ℕ) × ℕ) ↦ compileGate p.1 p.2)
      (encPair encUnary encGI) encBits := by
    let encIn := encPair encUnary encGI
    have hbdU := fst encUnary encGI
    have hbdB := unary_to_binary.comp hbdU
    have hgi := snd encUnary encGI
    have hg := hgi.fst'
    have hi := hgi.snd'
    have hop := hg.fst'
    have hargs := hg.snd'
    have hminU (k : ℕ) : ComputableInPolyTime
        (fun p : ℕ × ((ConstFreeOp × List ℕ) × ℕ) ↦ min (p.2.1.2.getD k 0) p.1) encIn encUnary := by
      have ha := listGetD_binary (encA := encNat) 0 hargs (const k)
      have hmb := (binary_lt' ha hbdB).ite' ha hbdB
      have heq : ∀ p : ℕ × ((ConstFreeOp × List ℕ) × ℕ),
          (if decide (p.2.1.2.getD k 0 < ((fun n ↦ n) ∘ fun p : ℕ × ((ConstFreeOp × List ℕ) × ℕ) ↦
            p.1) p) = true then p.2.1.2.getD k 0
          else ((fun n ↦ n) ∘ fun p : ℕ × ((ConstFreeOp × List ℕ) × ℕ) ↦ p.1) p) =
            min (p.2.1.2.getD k 0) p.1 := fun p ↦ by
        simp only [decide_eq_true_eq, Function.comp_apply, Nat.min_def]
        split_ifs <;> omega
      exact (binary_to_unary_bounded hmb hbdU (fun p ↦ by
        rw [heq]; exact Nat.min_le_right _ _)).of_enc_eq fun p ↦ congrArg encUnary (heq p).symm
    have hu := hminU 0
    have hv := hminU 1
    have hR := computableInPolyTime_rep3 false false false
    have hL := computableInPolyTime_rep3 false false true
    have hopB : ComputableInPolyTime (fun p : ℕ × ((ConstFreeOp × List ℕ) × ℕ) ↦ opBits p.2.1.1)
        encIn encBits := (of_finite opBits).comp hop
    have honeB := bitsAppend (bitsAppend (hR.comp hi) (const [true, false, false])) (hL.comp hi)
    have hotherB :=
      bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend
        (bitsAppend (bitsAppend (hR.comp hu) (const [false, true, false])) (hL.comp hu))
        (hR.comp hv)) (const [false, true, true])) (hL.comp hv))
        (hR.comp hi)) hopB) (hL.comp hi)
    have hisOne : ComputableInPolyTime
        (fun p : ℕ × ((ConstFreeOp × List ℕ) × ℕ) ↦ decide (p.2.1.1 = .one)) encIn encBool :=
      (of_finite (encOut := encBool) fun op : ConstFreeOp ↦ decide (op = .one)).comp hop
    refine (hisOne.ite' honeB hotherB).of_enc_eq fun p ↦ congrArg encBits ?_
    unfold compileGate
    by_cases h : p.2.1.1 = .one <;> simp [h]
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ((ConstFreeOp × List ℕ) × ℕ) ↦ q.1.2 ++ compileGate q.1.1 q.2)
      (encPair (encPair encUnary encBits) encGI) encBits := by
    let encL := encPair encUnary encBits
    exact bitsAppend (fst encL encGI).snd'
      (hgate.comp ((fst encL encGI).fst'.prod (snd encL encGI)))
  have hbody : ComputableInPolyTime
      (fun q : List Bool ↦
        ((intSLPDecoder.decode q).code.1.zipIdx).foldl
          (fun acc gi ↦ acc ++ compileGate (intSLPDecoder.decode q).code.1.length gi) [])
      encBits encBits := by
    have hbd_poly : PolyBounded (fun q : List Bool ↦ (encBits q).length)
        (fun q : List Bool ↦ 18 * (intSLPDecoder.decode q).code.1.length + 9) :=
      ((PolyBounded.const 18).mul (by simpa [encUnary_apply] using hlenU.polyBounded_length)).add
        (.const 9)
    refine foldlWith_of_bounded_growth (encA := encGI) (encL := encList encGI) (encB := encBits)
      (step := fun (bd : ℕ) (acc : List Bool) (gi : (ConstFreeOp × List ℕ) × ℕ) ↦
        acc ++ compileGate bd gi)
      hlenU hzip (const []) hstep
      (growth := fun q ↦ 18 * (intSLPDecoder.decode q).code.1.length + 9) hbd_poly ?_
    intro q acc gi hgi
    have hi_le : gi.2 ≤ (intSLPDecoder.decode q).code.1.length := by
      have hmem := List.mem_iff_getElem.mp hgi
      obtain ⟨idx, hidx, rfl⟩ := hmem
      simp only [List.length_zipIdx] at hidx
      simp only [List.getElem_zipIdx]; omega
    have hlen_g := length_compileGate_le (intSLPDecoder.decode q).code.1.length gi hi_le
    simp only [encBits_apply, List.length_append]
    omega
  have houtW : ComputableInPolyTime
      (fun q : List Bool ↦ min ((intSLPDecoder.decode q).code.2.getD 0 0)
        (intSLPDecoder.decode q).code.1.length) encBits encUnary := by
    have ho := listGetD_binary (encA := encNat) 0 houts (const 0)
    have hmb := (binary_lt' ho hlenB).ite' ho hlenB
    have heq : ∀ q : List Bool,
        (if decide ((intSLPDecoder.decode q).code.2.getD 0 0 <
            (intSLPDecoder.decode q).code.1.length) = true then
          (intSLPDecoder.decode q).code.2.getD 0 0 else (intSLPDecoder.decode q).code.1.length) =
          min ((intSLPDecoder.decode q).code.2.getD 0 0) (intSLPDecoder.decode q).code.1.length :=
      fun q ↦ by
        simp only [decide_eq_true_eq, Nat.min_def]
        split_ifs <;> omega
    exact (binary_to_unary_bounded hmb hlenU (fun q ↦ by
      simpa only [Function.comp_apply] using (heq q).trans_le (Nat.min_le_right _ _))).of_enc_eq
        fun q ↦ congrArg encUnary (by simpa only [Function.comp_apply] using (heq q).symm)
  have hR := computableInPolyTime_rep3 false false false
  have hL := computableInPolyTime_rep3 false false true
  have htail := bitsAppend (bitsAppend (bitsAppend hbody (hR.comp houtW))
    (const [false, true, false])) (hL.comp houtW)
  refine (hvalid.ite' htail (const [])).of_enc_eq fun q ↦ congrArg encBits ?_
  unfold compilePosSLP
  rfl

/-! ### Functional semantics of the 3-bit bytecode interpreter -/

/-- State of the two-register real-valued tape interpreter executing 3-bit bytecode. -/
@[ext]
structure ValState where
  /-- Current contents of the real-valued work tape. -/
  tape : ℤ → Option ℝ
  /-- Current head position on the real-valued work tape. -/
  head : ℤ
  /-- Register `A` holding an optional real value. -/
  regA : Option ℝ
  /-- Register `B` holding an optional real value. -/
  regB : Option ℝ

/-- Execute a single 3-bit instruction `(b₀, b₁, b₂)` on `ValState`, returning `(nextState, ok)`. -/
noncomputable def execOp (b₀ b₁ b₂ : Bool) (vs : ValState) : ValState × Bool :=
  match b₀, b₁, b₂ with
  | false, false, false => ({ vs with head := vs.head + 1 }, true)
  | false, false, true => ({ vs with head := vs.head - 1 }, true)
  | false, true, false => ({ vs with regA := vs.tape vs.head }, true)
  | false, true, true => ({ vs with regB := vs.tape vs.head }, true)
  | true, false, false => ({ vs with tape := Function.update vs.tape vs.head (some 1) }, true)
  | true, false, true =>
    match vs.regA, vs.regB with
    | some a, some b => ({ vs with tape := Function.update vs.tape vs.head (some (a + b)) }, true)
    | _, _ => (vs, false)
  | true, true, false =>
    match vs.regA, vs.regB with
    | some a, some b => ({ vs with tape := Function.update vs.tape vs.head (some (a - b)) }, true)
    | _, _ => (vs, false)
  | true, true, true =>
    match vs.regA, vs.regB with
    | some a, some b => ({ vs with tape := Function.update vs.tape vs.head (some (a * b)) }, true)
    | _, _ => (vs, false)

/-- Execute a stream of 3-bit bytecode instructions sequentially from `vs`. -/
noncomputable def execCode : List Bool → ValState → ValState × Bool
  | b₀ :: b₁ :: b₂ :: rest, vs =>
    let r := execOp b₀ b₁ b₂ vs
    if r.2 then execCode rest r.1 else (r.1, false)
  | _, vs => (vs, true)

/-- Executing the empty bytecode stream leaves `vs` unchanged and succeeds. -/
@[simp]
theorem execCode_nil (vs : ValState) : execCode [] vs = (vs, true) := by
  unfold execCode; rfl

/-- Executing a 3-bit prefix followed by `rest` runs `execOp`, then `execCode rest` on success. -/
theorem execCode_cons3 (b₀ b₁ b₂ : Bool) (rest : List Bool) (vs : ValState) :
    execCode (b₀ :: b₁ :: b₂ :: rest) vs =
      let r := execOp b₀ b₁ b₂ vs
      if r.2 then execCode rest r.1 else (r.1, false) := by
  simp only [execCode]

/-- Semantic equations for all eight 3-bit opcodes of `execOp`. -/
theorem execOp_fff (vs : ValState) :
    execOp false false false vs = ({ vs with head := vs.head + 1 }, true) := by
  unfold execOp; rfl

/-- `execOp` for opcode `(0, 0, 1)` decrements the tape head. -/
theorem execOp_fft (vs : ValState) :
    execOp false false true vs = ({ vs with head := vs.head - 1 }, true) := by
  unfold execOp; rfl

/-- `execOp` for opcode `(0, 1, 0)` loads the current tape cell into `regA`. -/
theorem execOp_ftf (vs : ValState) :
    execOp false true false vs = ({ vs with regA := vs.tape vs.head }, true) := by
  unfold execOp; rfl

/-- `execOp` for opcode `(0, 1, 1)` loads the current tape cell into `regB`. -/
theorem execOp_ftt (vs : ValState) :
    execOp false true true vs = ({ vs with regB := vs.tape vs.head }, true) := by
  unfold execOp; rfl

/-- `execOp` for opcode `(1, 0, 0)` writes `1` to the current tape cell. -/
theorem execOp_tff (vs : ValState) :
    execOp true false false vs =
      ({ vs with tape := Function.update vs.tape vs.head (some 1) }, true) := by
  unfold execOp; rfl

/-- `execOp` for opcode `(1, 0, 1)` writes `regA + regB` to the current tape cell. -/
theorem execOp_tft (vs : ValState) :
    execOp true false true vs =
      match vs.regA, vs.regB with
      | some a, some b => ({ vs with tape := Function.update vs.tape vs.head (some (a + b)) }, true)
      | _, _ => (vs, false) := by
  unfold execOp; rfl

/-- `execOp` for opcode `(1, 1, 0)` writes `regA - regB` to the current tape cell. -/
theorem execOp_ttf (vs : ValState) :
    execOp true true false vs =
      match vs.regA, vs.regB with
      | some a, some b => ({ vs with tape := Function.update vs.tape vs.head (some (a - b)) }, true)
      | _, _ => (vs, false) := by
  unfold execOp; rfl

/-- `execOp` for opcode `(1, 1, 1)` writes `regA * regB` to the current tape cell. -/
theorem execOp_ttt (vs : ValState) :
    execOp true true true vs =
      match vs.regA, vs.regB with
      | some a, some b => ({ vs with tape := Function.update vs.tape vs.head (some (a * b)) }, true)
      | _, _ => (vs, false) := by
  unfold execOp; rfl

private lemma execCode_append {c₁ c₂ : List Bool} (hdvd : 3 ∣ c₁.length) (vs : ValState) :
    execCode (c₁ ++ c₂) vs =
      let r := execCode c₁ vs
      if r.2 then execCode c₂ r.1 else (r.1, false) := by
  match c₁ with
  | [] => simp [execCode]
  | [_] => simp at hdvd
  | [_, _] => simp at hdvd
  | b₀ :: b₁ :: b₂ :: rest =>
    have hrest : 3 ∣ rest.length := by
      simp only [List.length_cons] at hdvd; omega
    simp only [List.cons_append, execCode_cons3]
    rcases execOp b₀ b₁ b₂ vs with ⟨vs', _ | _⟩
    · rfl
    · exact execCode_append hrest vs'

private lemma execCode_rep3_R (n : ℕ) (vs : ValState) :
    execCode (rep3 false false false n) vs = ({ vs with head := vs.head + n }, true) := by
  induction n with
  | zero => simp [rep3_zero]
  | succ n ih =>
    rw [rep3_succ, execCode_append (by rw [length_rep3]; exact dvd_mul_right 3 n), ih]
    simp [execCode, execOp, add_assoc]

private lemma execCode_rep3_L (n : ℕ) (vs : ValState) :
    execCode (rep3 false false true n) vs = ({ vs with head := vs.head - n }, true) := by
  induction n with
  | zero => simp [rep3_zero]
  | succ n ih =>
    rw [rep3_succ, execCode_append (by rw [length_rep3]; exact dvd_mul_right 3 n), ih]
    simp only [↓reduceIte, execCode, execOp, Nat.cast_add, Nat.cast_one]
    congr 1; ext <;> [rfl; (dsimp only; ring); rfl; rfl]

private lemma dvd_length_compileGate (bound : ℕ) (gi : (ConstFreeOp × List ℕ) × ℕ) :
    3 ∣ (compileGate bound gi).length := by
  unfold compileGate
  dsimp only
  split_ifs
  · simp only [List.length_append, length_rep3, List.length_cons, List.length_nil]
    omega
  · have hop : (opBits gi.1.1).length = 3 := by cases gi.1.1 <;> rfl
    simp only [List.length_append, length_rep3, List.length_cons, List.length_nil, hop]
    omega

/-- Executing `compilePosSLP q` from any initial real work tape and head offset `h0` always
succeeds, restores `head = h0`, has length divisible by `3`, and loads a real number `r` into
`regA` satisfying `0 < r ↔ q ∈ encIntSLP '' PosSLP`. -/
theorem execCode_compilePosSLP (q : List Bool) (tape0 : ℤ → Option ℝ) (h0 : ℤ) :
    let res := execCode (compilePosSLP q) ⟨tape0, h0, some 0, some 0⟩
    res.2 = true ∧ res.1.head = h0 ∧ 3 ∣ (compilePosSLP q).length ∧
      ∃ r : ℝ, res.1.regA = some r ∧ (0 < r ↔ q ∈ encIntSLP '' PosSLP) := by
  set P := intSLPDecoder.decode q
  by_cases hvalid : encIntSLP P = q
  · have hcode_valid := (Circuit.isSome_ofCode_iff (σ := constFreeSignature) (n := 0) (m := 1)
      (code := P.code)).mp (by simp)
    set gs := P.code.1
    set outW := P.code.2.getD 0 0
    have hout_lt : outW < gs.length := by
      have hlen2 : P.code.2.length = 1 := hcode_valid.2.1
      have hmem : outW ∈ P.code.2 := by
        dsimp only [outW]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have := hcode_valid.2.2 outW hmem
      omega
    have hmin_out : min outW gs.length = outW := Nat.min_eq_left hout_lt.le
    have hbody_exec : ∀ (m : ℕ) (hm : m ≤ gs.length),
        let body := ((gs.take m).zipIdx).foldl (fun acc gi ↦ acc ++ compileGate gs.length gi) []
        let res := execCode body ⟨tape0, h0, some 0, some 0⟩
        3 ∣ body.length ∧ res.2 = true ∧ res.1.head = h0 ∧
          ∀ j < m, res.1.tape (h0 + j) =
            some (((Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
              (gs.take m)).getD j 0 : ℤ) : ℝ) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨by simp, rfl, rfl, fun _ hj ↦ by omega⟩
      | succ m ih =>
        intro hm
        have hm' : m < gs.length := by omega
        obtain ⟨hdvd_m, hok_m, hhd_m, htape_m⟩ := ih hm'.le
        set body_m := ((gs.take m).zipIdx).foldl (fun acc gi ↦ acc ++ compileGate gs.length gi) []
        have htake_eq : gs.take (m + 1) = gs.take m ++ [gs[m]] :=
          List.take_succ_eq_append_getElem hm'
        have hzip_eq : (gs.take (m + 1)).zipIdx = (gs.take m).zipIdx ++ [(gs[m], m)] := by
          rw [htake_eq, List.zipIdx_append, List.length_take_of_le hm'.le]
          simp
        have hbody_eq : ((gs.take (m + 1)).zipIdx).foldl
            (fun acc gi ↦ acc ++ compileGate gs.length gi) [] =
            body_m ++ compileGate gs.length (gs[m], m) := by
          rw [hzip_eq, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hdvd_g := dvd_length_compileGate gs.length (gs[m], m)
        have hvalid_m := hcode_valid.1.getElem m hm'
        have hev_succ : Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
            (gs.take (m + 1)) =
            Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 [] (gs.take m) ++
              [constFreeInterpretation ℤ gs[m].1 fun a ↦
                gs[m].2[a.val]?.elim 0
                  ((Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                    (gs.take m)).getD · 0)] := by
          rw [htake_eq, Cslib.Circuits.evalCode_append_singleton]
        have hlen_ev : (Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
            (gs.take m)).length = m := by simp [List.length_take_of_le hm'.le]
        dsimp only
        rw [hbody_eq, execCode_append hdvd_m]
        set vs_m := (execCode body_m ⟨tape0, h0, some 0, some 0⟩).1
        simp only [hok_m, ↓reduceIte]
        have hstep_g :
            let res := execCode (compileGate gs.length (gs[m], m)) vs_m
            res.2 = true ∧ res.1.head = h0 ∧
            ∀ j < m + 1, res.1.tape (h0 + j) =
              some (((Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                (gs.take (m + 1))).getD j 0 : ℤ) : ℝ) := by
          have hget_lt (u : ℕ) (hu : u < m) : vs_m.tape (h0 + u) =
              some (((Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                (gs.take m)).getD u 0 : ℤ) : ℝ) := htape_m u hu
          have hupd (v : ℤ) (op : ConstFreeOp) (args : List ℕ) (hgm : gs[m] = (op, args))
              (hv : v = constFreeInterpretation ℤ op fun a ↦
                args[a.val]?.elim 0
                  ((Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                    (gs.take m)).getD · 0)) :
              ∀ j < m + 1, Function.update vs_m.tape (h0 + m) (some (v : ℝ)) (h0 + j) =
                some (((Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                  (gs.take (m + 1))).getD j 0 : ℤ) : ℝ) := by
            intro j hj
            rw [hev_succ]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · rw [Function.update_of_ne (by omega), htape_m j hlt,
                List.getD_append _ _ _ _ (by omega)]
            · rw [Function.update_self, List.getD_append_right _ _ _ _ (by omega), hlen_ev,
                Nat.sub_self, List.getD_cons_zero, hgm, hv]
          unfold compileGate
          rcases hgm : gs[m] with ⟨op, args⟩
          dsimp only
          cases op with
          | one =>
            simp only [↓reduceIte]
            have h3_one : 3 ∣ (rep3 false false false m ++ [true, false, false]).length := by
              simp only [List.length_append, length_rep3, List.length_cons, List.length_nil]
              omega
            rw [execCode_append h3_one,
              execCode_append (by rw [length_rep3]; exact dvd_mul_right 3 m),
              execCode_rep3_R]
            simp only [↓reduceIte, execCode, execOp, hhd_m]
            rw [execCode_rep3_L]
            refine ⟨rfl, by ring, ?_⟩
            simpa using hupd 1 .one args hgm rfl
          | add | sub | mul =>
            have har : args.length = 2 := by rw [hgm] at hvalid_m; exact hvalid_m.1
            have hu_lt : args.getD 0 0 < m := by
              have hmem : args.getD 0 0 ∈ args := by
                rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
              rw [hgm] at hvalid_m
              have := hvalid_m.2 _ hmem; omega
            have hv_lt : args.getD 1 0 < m := by
              have hmem : args.getD 1 0 ∈ args := by
                rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
              rw [hgm] at hvalid_m
              have := hvalid_m.2 _ hmem; omega
            set u := args.getD 0 0
            set v := args.getD 1 0
            have hmin_u : min u gs.length = u := Nat.min_eq_left (by omega)
            have hmin_v : min v gs.length = v := Nat.min_eq_left (by omega)
            have hargs0 : args[0]? = some u := by
              dsimp only [u]; rw [List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem]
            have hargs1 : args[1]? = some v := by
              dsimp only [v]; rw [List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem]
            simp only [reduceCtorEq, ↓reduceIte, hmin_u, hmin_v]
            have h3_1 : 3 ∣ (rep3 false false false u).length := by
              rw [length_rep3]; exact dvd_mul_right 3 u
            have h3_2 : 3 ∣ (rep3 false false true u).length := by
              rw [length_rep3]; exact dvd_mul_right 3 u
            have h3_3 : 3 ∣ (rep3 false false false v).length := by
              rw [length_rep3]; exact dvd_mul_right 3 v
            have h3_4 : 3 ∣ (rep3 false false true v).length := by
              rw [length_rep3]; exact dvd_mul_right 3 v
            have h3_5 : 3 ∣ (rep3 false false false m).length := by
              rw [length_rep3]; exact dvd_mul_right 3 m
            simp only [List.append_assoc]
            rw [execCode_append h3_1, execCode_rep3_R]
            simp only [↓reduceIte, List.cons_append, List.nil_append, execCode, execOp, hhd_m,
              hget_lt u hu_lt]
            rw [execCode_append h3_2, execCode_rep3_L]
            simp only [↓reduceIte, add_sub_cancel_right]
            rw [execCode_append h3_3, execCode_rep3_R]
            simp only [↓reduceIte, execCode, execOp, hget_lt v hv_lt]
            rw [execCode_append h3_4, execCode_rep3_L]
            simp only [↓reduceIte, add_sub_cancel_right]
            rw [execCode_append h3_5, execCode_rep3_R]
            simp only [↓reduceIte]
            first
            | (simp only [opBits, List.cons_append, List.nil_append, execCode, execOp, ↓reduceIte]
               rw [execCode_rep3_L]
               refine ⟨rfl, by ring, ?_⟩
               have hv_eq : (((Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                   (gs.take m)).getD u 0 : ℤ) : ℝ) +
                   (((Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                   (gs.take m)).getD v 0 : ℤ) : ℝ) =
                   ((((Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                   (gs.take m)).getD u 0 +
                   (Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                   (gs.take m)).getD v 0 : ℤ)) : ℝ) := by push_cast; ring
               rw [hv_eq]
               exact hupd _ .add args hgm (by
                 simp only [constFreeInterpretation_add, hargs0, hargs1]; rfl))
            | (simp only [opBits, List.cons_append, List.nil_append, execCode, execOp, ↓reduceIte]
               rw [execCode_rep3_L]
               refine ⟨rfl, by ring, ?_⟩
               have hv_eq : (((Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                   (gs.take m)).getD u 0 : ℤ) : ℝ) -
                   (((Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                   (gs.take m)).getD v 0 : ℤ) : ℝ) =
                   ((((Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                   (gs.take m)).getD u 0 -
                   (Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                   (gs.take m)).getD v 0 : ℤ)) : ℝ) := by push_cast; ring
               rw [hv_eq]
               exact hupd _ .sub args hgm (by
                 simp only [constFreeInterpretation_sub, hargs0, hargs1]; rfl))
            | (simp only [opBits, List.cons_append, List.nil_append, execCode, execOp, ↓reduceIte]
               rw [execCode_rep3_L]
               refine ⟨rfl, by ring, ?_⟩
               have hv_eq : (((Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                   (gs.take m)).getD u 0 : ℤ) : ℝ) *
                   (((Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                   (gs.take m)).getD v 0 : ℤ) : ℝ) =
                   ((((Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                   (gs.take m)).getD u 0 *
                   (Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 []
                   (gs.take m)).getD v 0 : ℤ)) : ℝ) := by push_cast; ring
               rw [hv_eq]
               exact hupd _ .mul args hgm (by
                 simp only [constFreeInterpretation_mul, hargs0, hargs1]; rfl))
        exact ⟨by rw [List.length_append]; exact dvd_add hdvd_m hdvd_g, hstep_g⟩
    obtain ⟨hdvd_b, hok_b, hhd_b, htape_b⟩ := hbody_exec gs.length le_rfl
    rw [List.take_length] at hdvd_b hok_b hhd_b htape_b
    have hcomp_eq : compilePosSLP q =
        ((gs.zipIdx).foldl (fun acc gi ↦ acc ++ compileGate gs.length gi) []) ++
        (rep3 false false false outW ++ [false, true, false] ++ rep3 false false true outW) := by
      unfold compilePosSLP
      dsimp only
      have hvalid' : encIntSLP (intSLPDecoder.decode q) = q := hvalid
      have hmin' : min ((intSLPDecoder.decode q).code.2.getD 0 0)
          (intSLPDecoder.decode q).code.1.length = outW := hmin_out
      simp only [hvalid', decide_true, ↓reduceIte, hmin', List.append_assoc]
      rfl
    dsimp only
    rw [hcomp_eq, execCode_append hdvd_b]
    simp only [hok_b, ↓reduceIte]
    have h3_outR : 3 ∣ (rep3 false false false outW).length := by
      rw [length_rep3]; exact dvd_mul_right 3 outW
    simp only [List.append_assoc]
    rw [execCode_append h3_outR, execCode_rep3_R]
    simp only [↓reduceIte, List.cons_append, List.nil_append, execCode, execOp, hhd_b,
      htape_b outW hout_lt]
    rw [execCode_rep3_L]
    have hval_eq : (Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 [] gs).getD outW 0 =
        intSLPVal P := by
      have hout_p : outW = (P.outputs 0).toNat := by
        simp [outW, Circuit.code, List.getD_eq_getElem?_getD]
      change _ = P.eval (constFreeInterpretation ℤ) Fin.elim0 0
      rw [Circuit.eval_eq_getD P (constFreeInterpretation ℤ) 0 Fin.elim0 0, hout_p]; rfl
    refine ⟨rfl, by ring, ?_, ((intSLPVal P : ℤ) : ℝ), by rw [hval_eq], ?_⟩
    · simp only [List.length_append, length_rep3, List.length_cons]
      obtain ⟨r, hr⟩ := hdvd_b; omega
    · rw [← hvalid]
      have hmem_iff : encIntSLP P ∈ encIntSLP '' PosSLP ↔ P ∈ PosSLP :=
        ⟨fun ⟨Q, hQ, hEQ⟩ ↦ encIntSLP.injective hEQ ▸ hQ, fun h ↦ ⟨P, h, rfl⟩⟩
      rw [hmem_iff, mem_PosSLP_iff]
      exact_mod_cast Iff.rfl
  · have hcomp_nil : compilePosSLP q = [] := by
      unfold compilePosSLP
      dsimp only
      change (if decide (encIntSLP P = q) then _ else _) = []
      simp [hvalid]
    dsimp only
    rw [hcomp_nil]
    refine ⟨rfl, rfl, by simp, 0, rfl, ?_⟩
    have hnot : q ∉ encIntSLP '' PosSLP := by
      rintro ⟨Q, _, rfl⟩
      exact hvalid (by simp [P, intSLPDecoder.decode_enc])
    simp [hnot]

end PaperLib.Computability
