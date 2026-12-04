module

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Circuit.Encoding.Check
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Data.List.GetD

/-!
# Bit-Length Tractability and Bounded Evaluation of Integer Arithmetic Circuits

This module develops bit-length tractability for integer arithmetic circuits over
`Cslib.Circuits.arithSignature ℤ` (`Cslib.Circuits.Circuit (arithSignature ℤ) n m`):

- **Bit-length and tractability**: `intBitLen z = z.natAbs.size`, Boolean-input evaluation via
  `boolValuation`, wire count `Circuit.nodeCount c = n + c.size`, bit-length boundedness
  `Circuit.IsBitBounded c B`, and tractability `Circuit.IsTractable c := c.IsBitBounded
  c.nodeCount`.
- **Padding and iterated-squaring separation**: appending dummy `.const 0` gates via
  `Circuit.padZeros` preserves all outputs while raising `nodeCount`, turning any bit-bounded
  circuit into a tractable one (`exists_tractable_pad_of_isBitBounded`). Conversely, the linear-size
  iterated-squaring family `iteratedSquaringCircuit k` produces outputs of bit-length $2^k + 1$,
  showing that tractability is not automatic from circuit size.
- **Bounded polynomial-time evaluation**: `evalArithCodeBounded B x gates` evaluates an encoded
  integer arithmetic gate list while enforcing that every intermediate gate output has binary
  magnitude length at most `B`. It runs in polynomial time in the unary bound `B`, the encoded
  input list, and the encoded gate list (`computableInPolyTime_evalArithCodeBounded`), and agrees
  with exact `evalCode` whenever every intermediate wire satisfies the bound.
- **Boolean-to-arithmetic simulation**: `ofBooleanCircuit` compiles any De Morgan circuit over
  `Cslib.Circuits.Boolean.signature` into an integer arithmetic circuit of linear size with
  bit-length bounded by `2` on Boolean inputs, with a polynomial-time code compiler
  (`computableInPolyTime_ofBooleanCode`).

## Main definitions

- `PaperLib.Computability.Circuit.Arithmetic.intBitLen`,
  `PaperLib.Computability.Circuit.Arithmetic.boolToInt`,
  `PaperLib.Computability.Circuit.Arithmetic.boolValuation`: integer bit-length and Boolean input
  embedding.
- `PaperLib.Computability.Circuit.Arithmetic.encIntArithOp`,
  `PaperLib.Computability.Circuit.Arithmetic.encIntArithGate`,
  `PaperLib.Computability.Circuit.Arithmetic.encIntArithCode`,
  `PaperLib.Computability.Circuit.Arithmetic.encIntArithCircuit`: binary encodings of integer
  arithmetic circuits built on `Cslib.Circuits.Circuit.encCircuit`.
- `PaperLib.Computability.Circuit.Arithmetic.nodeCount`,
  `PaperLib.Computability.Circuit.Arithmetic.IsBitBounded`,
  `PaperLib.Computability.Circuit.Arithmetic.IsTractable`: node count, bit-length bounds, and
  circuit tractability.
- `PaperLib.Computability.Circuit.Arithmetic.padZeros`: zero-gate padding.
- `PaperLib.Computability.Circuit.Arithmetic.iteratedSquaringCircuit`: linear-size circuit
  computing $2^{2^k}$ on input `true`.
- `PaperLib.Computability.Circuit.Arithmetic.evalArithCodeBounded`,
  `PaperLib.Computability.Circuit.Arithmetic.evalArithOutputsBounded`: bounded-bit-length
  evaluator for integer arithmetic circuit codes.
- `PaperLib.Computability.Circuit.Arithmetic.ofBooleanCircuit`,
  `PaperLib.Computability.Circuit.Arithmetic.ofBooleanCode`: Boolean-to-arithmetic circuit
  simulation.

## Main results

- `PaperLib.Computability.Circuit.Arithmetic.exists_tractable_pad_of_isBitBounded`: every
  bit-bounded integer arithmetic circuit pads to a tractable circuit with identical evaluation.
- `PaperLib.Computability.Circuit.Arithmetic.eval_iteratedSquaringCircuit_true`:
  `iteratedSquaringCircuit k` has size `k + 2` and outputs $2^{2^k}$ (bit-length $2^k + 1$).
- `PaperLib.Computability.Circuit.Arithmetic.evalArithCodeBounded_eq_evalCode_of_bound`,
  `PaperLib.Computability.Circuit.Arithmetic.computableInPolyTime_evalArithCodeBounded`,
  `PaperLib.Computability.Circuit.Arithmetic.computableInPolyTime_evalArithOutputsBounded`:
  exactness and polynomial-time complexity of bounded integer arithmetic circuit evaluation.
- `PaperLib.Computability.Circuit.Arithmetic.eval_ofBooleanCircuit`,
  `PaperLib.Computability.Circuit.Arithmetic.isBitBounded_ofBooleanCircuit`,
  `PaperLib.Computability.Circuit.Arithmetic.computableInPolyTime_ofBooleanCode`: semantic
  faithfulness, bit-length bound `2`, and polynomial-time compilation of Boolean circuits.

## References

- P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*, Springer, 1997,
  Chapter 4.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, Section 6.1.
- A. Allender, P. Bürgisser, J. Kjeldgaard-Pedersen, and P. B. Miltersen, "On the complexity of
  numerical analysis", *SIAM Journal on Computing* 38(5):1987–2006, 2009.
-/

public section

namespace PaperLib.Computability.Circuit.Arithmetic

open Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Bit-Length, Boolean Valuation, and Circuit Encodings -/

/-- Binary bit-length of an integer: the number of binary digits of its magnitude `z.natAbs`,
so `intBitLen 0 = 0` and `(encIntBin z).length = intBitLen z + 1`. -/
@[expose] def intBitLen (z : ℤ) : ℕ := z.natAbs.size

/-- Embed a Boolean into `{0, 1} ⊆ ℤ`. -/
@[expose] def boolToInt (b : Bool) : ℤ := if b then 1 else 0

/-- Embed a Boolean input vector into `{0, 1}^n ⊆ ℤ^n`. -/
@[expose] def boolValuation {n : ℕ} (x : Fin n → Bool) : Fin n → ℤ :=
  fun i => boolToInt (x i)

@[simp] theorem intBitLen_zero : intBitLen 0 = 0 := rfl

@[simp] theorem intBitLen_one : intBitLen 1 = 1 := rfl

@[simp] theorem intBitLen_neg (z : ℤ) : intBitLen (-z) = intBitLen z := by
  simp [intBitLen]

theorem intBitLen_eq_size (z : ℤ) : intBitLen z = z.natAbs.size := rfl

theorem intBitLen_le_iff {z : ℤ} {B : ℕ} : intBitLen z ≤ B ↔ z.natAbs < 2 ^ B :=
  Nat.size_le

theorem natAbs_lt_two_pow_intBitLen (z : ℤ) : z.natAbs < 2 ^ intBitLen z :=
  Nat.lt_size_self z.natAbs

@[simp] theorem intBitLen_natCast (n : ℕ) : intBitLen (n : ℤ) = n.size := by
  rw [intBitLen_eq_size, Int.natAbs_natCast]

theorem length_encIntBin_eq_intBitLen (z : ℤ) : (encIntBin z).length = intBitLen z + 1 :=
  length_encIntBin z

@[simp] theorem boolToInt_false : boolToInt false = 0 := rfl

@[simp] theorem boolToInt_true : boolToInt true = 1 := rfl

theorem boolToInt_eq_ite (b : Bool) : boolToInt b = if b then 1 else 0 := rfl

theorem boolToInt_nonneg (b : Bool) : 0 ≤ boolToInt b := by
  cases b <;> decide

theorem boolToInt_le_one (b : Bool) : boolToInt b ≤ 1 := by
  cases b <;> decide

@[simp] theorem boolToInt_not (b : Bool) : boolToInt (!b) = 1 - boolToInt b := by
  cases b <;> decide

@[simp] theorem boolToInt_and (a b : Bool) :
    boolToInt (a && b) = boolToInt a * boolToInt b := by
  cases a <;> cases b <;> decide

theorem boolToInt_or (a b : Bool) :
    boolToInt (a || b) = boolToInt a + boolToInt b - boolToInt a * boolToInt b := by
  cases a <;> cases b <;> decide

theorem boolValuation_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    boolValuation x i = boolToInt (x i) := rfl

theorem intBitLen_boolToInt_le_one (b : Bool) : intBitLen (boolToInt b) ≤ 1 := by
  cases b <;> decide

/-- Binary encoding of integer arithmetic operations (`ArithOp ℤ`). -/
abbrev encIntArithOp : ArithOp ℤ ↪ List Bool :=
  ArithOp.encoding encIntBin

/-- Binary encoding of integer arithmetic gates. -/
abbrev encIntArithGate : (ArithOp ℤ × List ℕ) ↪ List Bool :=
  Cslib.Circuits.Circuit.encGate encIntArithOp

/-- Binary encoding of raw integer arithmetic circuit codes. -/
abbrev encIntArithCode : (List (ArithOp ℤ × List ℕ) × List ℕ) ↪ List Bool :=
  Cslib.Circuits.Circuit.encCode encIntArithOp

/-- Binary encoding of integer arithmetic circuits with `m` outputs. -/
abbrev encIntArithCircuit (m : ℕ) : (Σ n, Circuit (arithSignature ℤ) n m) ↪ List Bool :=
  Cslib.Circuits.Circuit.encCircuit encIntArithOp m

/-- Binary arity of an integer arithmetic operation is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_arithOp_arity :
    ComputableInPolyTime (arithSignature ℤ).Arity encIntArithOp encNat := by
  have hsum : ComputableInPolyTime
      (Sum.elim (fun _ : Bool => (2 : ℕ)) (fun _ : ℤ => (0 : ℕ)))
      (encSum encBool encIntBin) encNat :=
    sumElim (const 2) (const 0)
  have hconv : ComputableInPolyTime (ArithOp.equivSum (F := ℤ)) encIntArithOp
      (encSum encBool encIntBin) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine (hsum.comp hconv).of_enc_eq fun op => ?_
  cases op <;> rfl

/-- Deciding well-formedness of an integer arithmetic gate list is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_codeCheck_arith {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {gates : γ → List (ArithOp ℤ × List ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hgates : ComputableInPolyTime gates encIn (encList encIntArithGate)) :
    ComputableInPolyTime (fun a => codeCheck (arithSignature ℤ) (n a) (gates a)) encIn encBool :=
  Cslib.Circuits.computableInPolyTime_codeCheck computableInPolyTime_arithOp_arity hn hgates

/-! ### 2. Node Count, Bit-Length Bounds, Tractability, and Padding -/

/-- Total number of nodes (inputs plus gates) in a circuit. -/
@[expose] def nodeCount {σ : Signature} {n m : ℕ} (c : Circuit σ n m) : ℕ :=
  n + c.size

theorem nodeCount_eq_add_size {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    nodeCount c = n + c.size := rfl

/-- An integer arithmetic circuit is `B`-bit-bounded when every wire (input or gate) evaluates on
every Boolean input vector to an integer of binary magnitude length at most `B`. -/
@[expose] def IsBitBounded {n m : ℕ} (c : Circuit (arithSignature ℤ) n m) (B : ℕ) : Prop :=
  ∀ (x : Fin n → Bool) (w : Wire n c.size),
    intBitLen (c.program.trace (arithInterpretation ℤ) (boolValuation x) w) ≤ B

/-- An integer arithmetic circuit is tractable when every wire output on every Boolean input has
bit-length at most the circuit's node count `n + c.size`. -/
@[expose] def IsTractable {n m : ℕ} (c : Circuit (arithSignature ℤ) n m) : Prop :=
  IsBitBounded c (nodeCount c)

theorem isTractable_iff {n m : ℕ} {c : Circuit (arithSignature ℤ) n m} :
    IsTractable c ↔ IsBitBounded c (nodeCount c) := Iff.rfl

theorem IsBitBounded.mono {n m : ℕ} {c : Circuit (arithSignature ℤ) n m} {B₁ B₂ : ℕ}
    (h : IsBitBounded c B₁) (hle : B₁ ≤ B₂) : IsBitBounded c B₂ :=
  fun x w => (h x w).trans hle

theorem IsBitBounded.eval_le {n m : ℕ} {c : Circuit (arithSignature ℤ) n m} {B : ℕ}
    (h : IsBitBounded c B) (x : Fin n → Bool) (j : Fin m) :
    intBitLen (c.eval (arithInterpretation ℤ) (boolValuation x) j) ≤ B :=
  h x (c.outputs j)

theorem IsTractable.eval_le {n m : ℕ} {c : Circuit (arithSignature ℤ) n m}
    (h : IsTractable c) (x : Fin n → Bool) (j : Fin m) :
    intBitLen (c.eval (arithInterpretation ℤ) (boolValuation x) j) ≤ nodeCount c :=
  IsBitBounded.eval_le h x j

/-- Append one dummy `.const 0` gate to a program, preserving all existing wire values. -/
@[expose] def appendZeroProgram {n k : ℕ} (p : Program (arithSignature ℤ) n k) :
    Program (arithSignature ℤ) n (k + 1) :=
  p.gate ⟨.const 0, Fin.elim0⟩

theorem trace_appendZeroProgram_castSucc {n k : ℕ} (p : Program (arithSignature ℤ) n k)
    (x : Fin n → ℤ) (w : Wire n k) :
    (appendZeroProgram p).trace (arithInterpretation ℤ) x w.castSucc =
      p.trace (arithInterpretation ℤ) x w := by
  simp [appendZeroProgram]

theorem trace_appendZeroProgram_last {n k : ℕ} (p : Program (arithSignature ℤ) n k)
    (x : Fin n → ℤ) :
    (appendZeroProgram p).trace (arithInterpretation ℤ) x (Wire.gate (Fin.last k)) = 0 := by
  simp [appendZeroProgram, Line.eval, arithInterpretation]

theorem code_appendZeroProgram {n k : ℕ} (p : Program (arithSignature ℤ) n k) :
    (appendZeroProgram p).code = p.code ++ [(ArithOp.const 0, [])] := rfl

/-- Append `d` dummy `.const 0` gates to an integer arithmetic circuit. -/
@[expose] def padZeros {n m : ℕ} (c : Circuit (arithSignature ℤ) n m) :
    ℕ → Circuit (arithSignature ℤ) n m
  | 0 => c
  | d + 1 =>
      let c' := padZeros c d
      ⟨appendZeroProgram c'.program, Wire.castSucc ∘ c'.outputs⟩

theorem padZeros_zero {n m : ℕ} (c : Circuit (arithSignature ℤ) n m) :
    padZeros c 0 = c := rfl

theorem padZeros_succ {n m : ℕ} (c : Circuit (arithSignature ℤ) n m) (d : ℕ) :
    padZeros c (d + 1) =
      ⟨appendZeroProgram (padZeros c d).program, Wire.castSucc ∘ (padZeros c d).outputs⟩ := rfl

@[simp] theorem size_padZeros {n m : ℕ} (c : Circuit (arithSignature ℤ) n m) (d : ℕ) :
    (padZeros c d).size = c.size + d := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [padZeros, appendZeroProgram]
      omega

@[simp] theorem nodeCount_padZeros {n m : ℕ} (c : Circuit (arithSignature ℤ) n m) (d : ℕ) :
    nodeCount (padZeros c d) = nodeCount c + d := by
  simp only [nodeCount, size_padZeros]
  omega

@[simp] theorem eval_padZeros {n m : ℕ} (c : Circuit (arithSignature ℤ) n m) (d : ℕ)
    (x : Fin n → ℤ) :
    (padZeros c d).eval (arithInterpretation ℤ) x = c.eval (arithInterpretation ℤ) x := by
  induction d with
  | zero => rfl
  | succ d ih =>
      ext j
      change (appendZeroProgram (padZeros c d).program).trace (arithInterpretation ℤ) x
        (Wire.castSucc ((padZeros c d).outputs j)) = _
      rw [trace_appendZeroProgram_castSucc]
      exact congrFun ih j

theorem isBitBounded_padZeros {n m : ℕ} {c : Circuit (arithSignature ℤ) n m} {B : ℕ}
    (h : IsBitBounded c B) (d : ℕ) : IsBitBounded (padZeros c d) B := by
  induction d with
  | zero => exact h
  | succ d ih =>
      intro x w
      cases w with
      | input i =>
          simpa [padZeros, appendZeroProgram] using ih x (Wire.input i)
      | gate j =>
          refine Fin.lastCases ?_ ?_ j
          · change intBitLen ((appendZeroProgram (padZeros c d).program).trace
              (arithInterpretation ℤ) (boolValuation x) (Wire.gate (Fin.last _))) ≤ B
            rw [trace_appendZeroProgram_last]
            simp
          · intro j₀
            simpa [padZeros, appendZeroProgram] using ih x (Wire.gate j₀)

/-- Every `B`-bit-bounded integer arithmetic circuit can be padded with dummy zero gates to a
tractable circuit computing the exact same function. -/
theorem exists_tractable_pad_of_isBitBounded {n m : ℕ} {c : Circuit (arithSignature ℤ) n m}
    {B : ℕ} (h : IsBitBounded c B) :
    ∃ c' : Circuit (arithSignature ℤ) n m,
      IsTractable c' ∧
      c'.eval (arithInterpretation ℤ) = c.eval (arithInterpretation ℤ) ∧
      nodeCount c' = max (nodeCount c) B := by
  refine ⟨padZeros c (B - nodeCount c), ?_, ?_, ?_⟩
  · refine (isBitBounded_padZeros h (B - nodeCount c)).mono ?_
    rw [nodeCount_padZeros]
    omega
  · funext x
    exact eval_padZeros c (B - nodeCount c) x
  · rw [nodeCount_padZeros]
    omega

/-! ### 3. Iterated-Squaring Separation -/

private def iteratedSquaringProgram : (k : ℕ) → Program (arithSignature ℤ) 1 (k + 2)
  | 0 =>
      let p₀ : Program (arithSignature ℤ) 1 1 :=
        Program.empty.gate ⟨.const 1, Fin.elim0⟩
      p₀.gate ⟨.add, ![Wire.input 0, Wire.gate 0]⟩
  | k + 1 =>
      let p := iteratedSquaringProgram k
      let lastWire : Wire 1 (k + 2) := Wire.gate (Fin.last (k + 1))
      p.gate ⟨.mul, ![lastWire, lastWire]⟩

private theorem trace_iteratedSquaringProgram (k : ℕ) (x : Fin 1 → ℤ) :
    (iteratedSquaringProgram k).trace (arithInterpretation ℤ) x
      (Wire.gate (Fin.last (k + 1))) = (x 0 + 1) ^ (2 ^ k) := by
  induction k with
  | zero =>
      change ((Program.empty.gate ⟨ArithOp.const 1, Fin.elim0⟩).gate
        ⟨ArithOp.add, ![Wire.input 0, Wire.gate 0]⟩).eval (arithInterpretation ℤ) x (Fin.last 1) = _
      rw [Program.eval_gate_last]
      simp only [Line.eval, arithInterpretation, arithInterpretationWith, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim]
      rw [show (0 : Fin 1) = Fin.last 0 from rfl, Program.eval_gate_last]
      simp [Line.eval, arithInterpretationWith]
  | succ k ih =>
      have hgate :
          (iteratedSquaringProgram (k + 1)).trace (arithInterpretation ℤ) x
            (Wire.gate (Fin.last (k + 1 + 1))) =
          (iteratedSquaringProgram k).trace (arithInterpretation ℤ) x
              (Wire.gate (Fin.last (k + 1))) *
            (iteratedSquaringProgram k).trace (arithInterpretation ℤ) x
              (Wire.gate (Fin.last (k + 1))) := by
        simp [iteratedSquaringProgram, Line.eval, arithInterpretation]
      rw [hgate, ih, ← sq, ← pow_mul, pow_succ]

/-- Linear-size (`k + 2` gates) integer arithmetic circuit computing `x ↦ (x + 1)^(2^k)`, which
outputs `2^(2^k)` on Boolean input `true`. -/
def iteratedSquaringCircuit (k : ℕ) : Circuit (arithSignature ℤ) 1 1 :=
  ⟨iteratedSquaringProgram k, fun _ => Wire.gate (Fin.last (k + 1))⟩

@[simp] theorem size_iteratedSquaringCircuit (k : ℕ) :
    (iteratedSquaringCircuit k).size = k + 2 := by
  simp [iteratedSquaringCircuit]

theorem eval_iteratedSquaringCircuit (k : ℕ) (x : Fin 1 → ℤ) :
    (iteratedSquaringCircuit k).eval (arithInterpretation ℤ) x 0 = (x 0 + 1) ^ (2 ^ k) :=
  trace_iteratedSquaringProgram k x

theorem eval_iteratedSquaringCircuit_true (k : ℕ) :
    (iteratedSquaringCircuit k).eval (arithInterpretation ℤ)
      (boolValuation (fun _ => true)) 0 = (2 : ℤ) ^ (2 ^ k) := by
  have hv : boolValuation (fun _ : Fin 1 => true) = fun _ => (1 : ℤ) := rfl
  rw [hv, eval_iteratedSquaringCircuit]
  norm_num

theorem intBitLen_eval_iteratedSquaringCircuit_true (k : ℕ) :
    intBitLen ((iteratedSquaringCircuit k).eval (arithInterpretation ℤ)
      (boolValuation (fun _ => true)) 0) = 2 ^ k + 1 := by
  rw [eval_iteratedSquaringCircuit_true, intBitLen]
  have hnat : ((2 : ℤ) ^ (2 ^ k)).natAbs = 2 ^ (2 ^ k) := by
    norm_cast
  rw [hnat, Nat.size_pow]

theorem not_isTractable_iteratedSquaringCircuit {k : ℕ} (hk : 4 ≤ k) :
    ¬ IsTractable (iteratedSquaringCircuit k) := by
  intro h
  have hle := h.eval_le (fun _ => true) 0
  rw [intBitLen_eval_iteratedSquaringCircuit_true, nodeCount, size_iteratedSquaringCircuit] at hle
  have hpow : k + 3 < 2 ^ k + 1 := by
    clear h hle
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        linarith
  omega

/-! ### 4. Bounded-Bit-Length Polynomial-Time Evaluation -/

/-- Evaluate a single integer arithmetic gate given the values computed so far. -/
@[expose] def evalArithGateValue (vals : List ℤ) (gate : ArithOp ℤ × List ℕ) : ℤ :=
  arithInterpretation ℤ gate.1 fun a => gate.2[a.val]?.elim 0 (vals.getD · 0)

theorem evalArithGateValue_eq_evalCodeStep (vals : List ℤ) (gate : ArithOp ℤ × List ℕ) :
    evalCodeStep (arithInterpretation ℤ) 0 (vals, gate) =
      vals ++ [evalArithGateValue vals gate] := rfl

/-- One step of bounded-bit-length integer arithmetic evaluation. The Boolean flag stays `true`
iff every gate output computed so far has `intBitLen ≤ B`; once overflow occurs, the list stops
growing and the flag remains `false`. -/
@[expose] def evalArithCodeBoundedStep (B : ℕ) (acc : List ℤ × Bool)
    (gate : ArithOp ℤ × List ℕ) : List ℤ × Bool :=
  if acc.2 then
    let v := evalArithGateValue acc.1 gate
    if decide (intBitLen v ≤ B) then (acc.1 ++ [v], true) else (acc.1, false)
  else
    acc

theorem evalArithCodeBoundedStep_false (B : ℕ) (vals : List ℤ) (gate : ArithOp ℤ × List ℕ) :
    evalArithCodeBoundedStep B (vals, false) gate = (vals, false) := rfl

theorem evalArithCodeBoundedStep_true (B : ℕ) (vals : List ℤ) (gate : ArithOp ℤ × List ℕ) :
    evalArithCodeBoundedStep B (vals, true) gate =
      let v := evalArithGateValue vals gate
      if decide (intBitLen v ≤ B) then (vals ++ [v], true) else (vals, false) := rfl

/-- Bounded-bit-length evaluation of an integer arithmetic gate list. -/
@[expose] def evalArithCodeBounded (B : ℕ) (x : List ℤ)
    (gates : List (ArithOp ℤ × List ℕ)) : List ℤ × Bool :=
  gates.foldl (evalArithCodeBoundedStep B) (x, true)

/-- Bounded-bit-length evaluation of all output wires listed in a raw integer arithmetic circuit
code, returning `(outputValues, ok)`. -/
@[expose] def evalArithOutputsBounded (B : ℕ) (x : List ℤ)
    (code : List (ArithOp ℤ × List ℕ) × List ℕ) : List ℤ × Bool :=
  let res := evalArithCodeBounded B x code.1
  (code.2.map fun o => res.1.getD o 0, res.2)

@[simp] theorem evalArithCodeBounded_nil (B : ℕ) (x : List ℤ) :
    evalArithCodeBounded B x [] = (x, true) := rfl

theorem evalArithCodeBounded_append_singleton (B : ℕ) (x : List ℤ)
    (gates : List (ArithOp ℤ × List ℕ)) (g : ArithOp ℤ × List ℕ) :
    evalArithCodeBounded B x (gates ++ [g]) =
      evalArithCodeBoundedStep B (evalArithCodeBounded B x gates) g := by
  simp [evalArithCodeBounded, List.foldl_append]

theorem evalArithCodeBounded_snd_false_of_false (B : ℕ) (acc : List ℤ)
    (gates : List (ArithOp ℤ × List ℕ)) :
    gates.foldl (evalArithCodeBoundedStep B) (acc, false) = (acc, false) := by
  induction gates with
  | nil => rfl
  | cons g gs ih => simp [List.foldl_cons, evalArithCodeBoundedStep, ih]

/-- Whenever `evalArithCodeBounded` succeeds (`snd = true`), its trace equals exact `evalCode`. -/
theorem evalArithCodeBounded_fst_eq_evalCode_of_snd {B : ℕ} {x : List ℤ}
    {gates : List (ArithOp ℤ × List ℕ)} (h : (evalArithCodeBounded B x gates).2 = true) :
    (evalArithCodeBounded B x gates).1 = evalCode (arithInterpretation ℤ) 0 x gates := by
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gates g ih =>
      rw [evalArithCodeBounded_append_singleton] at h ⊢
      rw [evalCode_append_singleton]
      rcases hprev : evalArithCodeBounded B x gates with ⟨vals, ok⟩
      rw [hprev] at h
      cases ok
      · simp [evalArithCodeBoundedStep] at h
      · simp only [evalArithCodeBoundedStep, ↓reduceIte] at h ⊢
        split_ifs at h with hle
        have hvals : vals = evalCode (arithInterpretation ℤ) 0 x gates := by
          have := ih (by rw [hprev])
          rwa [hprev] at this
        simp only [hle, ↓reduceIte]
        rw [hvals]
        rfl

/-- If every entry of `evalCode` has bit-length at most `B`, then `evalArithCodeBounded` succeeds
and returns `(evalCode ..., true)`. -/
theorem evalArithCodeBounded_eq_evalCode_of_bound {B : ℕ} {x : List ℤ}
    {gates : List (ArithOp ℤ × List ℕ)}
    (h : ∀ v ∈ evalCode (arithInterpretation ℤ) 0 x gates, intBitLen v ≤ B) :
    evalArithCodeBounded B x gates = (evalCode (arithInterpretation ℤ) 0 x gates, true) := by
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gates g ih =>
      rw [evalCode_append_singleton] at h ⊢
      have hpre : ∀ v ∈ evalCode (arithInterpretation ℤ) 0 x gates, intBitLen v ≤ B :=
        fun v hv => h v (List.mem_append_left _ hv)
      have hlast : intBitLen (evalArithGateValue (evalCode (arithInterpretation ℤ) 0 x gates) g) ≤
          B := h _ (List.mem_append_right _ (List.mem_singleton_self _))
      rw [evalArithCodeBounded_append_singleton, ih hpre]
      simp only [evalArithCodeBoundedStep, ↓reduceIte, decide_eq_true hlast]
      rfl

/-- On a `B`-bit-bounded typed circuit and Boolean input `x`, `evalArithCodeBounded` succeeds and
reproduces the exact trace. -/
theorem evalArithCodeBounded_of_isBitBounded {n m B : ℕ}
    {c : Circuit (arithSignature ℤ) n m} (hc : IsBitBounded c B) (x : Fin n → Bool) :
    evalArithCodeBounded B (List.ofFn (boolValuation x)) c.code.1 =
      (evalCode (arithInterpretation ℤ) 0 (List.ofFn (boolValuation x)) c.code.1, true) := by
  apply evalArithCodeBounded_eq_evalCode_of_bound
  intro v hv
  have hcode := c.program.evalCode_code (arithInterpretation ℤ) 0 (boolValuation x)
  rw [show c.code.1 = c.program.code from rfl, hcode] at hv
  rcases List.mem_append.mp hv with hv | hv
  · rcases List.mem_ofFn.mp hv with ⟨i, rfl⟩
    exact hc x (Wire.input i)
  · rcases List.mem_ofFn.mp hv with ⟨j, rfl⟩
    exact hc x (Wire.gate j)

/-- On a `B`-bit-bounded typed circuit and Boolean input `x`, `evalArithOutputsBounded` succeeds
and returns `List.ofFn (c.eval (arithInterpretation ℤ) (boolValuation x))`. -/
theorem evalArithOutputsBounded_of_isBitBounded {n m B : ℕ}
    {c : Circuit (arithSignature ℤ) n m} (hc : IsBitBounded c B) (x : Fin n → Bool) :
    evalArithOutputsBounded B (List.ofFn (boolValuation x)) c.code =
      (List.ofFn (c.eval (arithInterpretation ℤ) (boolValuation x)), true) := by
  unfold evalArithOutputsBounded
  rw [evalArithCodeBounded_of_isBitBounded hc x]
  simp only [Prod.mk.injEq, and_true]
  refine List.ext_getElem (by simp [Circuit.code]) fun i hi _ => ?_
  have hi' : i < m := by simpa [Circuit.code] using hi
  simp only [Circuit.code, List.getElem_map, List.getElem_ofFn]
  exact (c.eval_eq_getD (arithInterpretation ℤ) 0 (boolValuation x) ⟨i, hi'⟩).symm

private theorem length_encList_intBin_evalArithCodeBounded_le (B : ℕ) (x : List ℤ)
    (gates : List (ArithOp ℤ × List ℕ)) :
    (encList encIntBin (evalArithCodeBounded B x gates).1).length ≤
      (encList encIntBin x).length + gates.length * (2 * B + 3) := by
  induction gates using List.reverseRecOn with
  | nil => simp [evalArithCodeBounded]
  | append_singleton gates g ih =>
      rw [evalArithCodeBounded_append_singleton, List.length_append, List.length_singleton]
      rcases hprev : evalArithCodeBounded B x gates with ⟨vals, ok⟩
      rw [hprev] at ih; dsimp only at ih
      cases ok
      · simp only [evalArithCodeBoundedStep, Bool.false_eq_true, ↓reduceIte]
        refine ih.trans ?_; rw [Nat.add_mul]; omega
      · simp only [evalArithCodeBoundedStep, ↓reduceIte]
        split_ifs with hle
        · rw [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
            length_frame, length_encIntBin_eq_intBitLen]
          have hstep : 2 * (intBitLen (evalArithGateValue vals g) + 1) + 1 ≤ 2 * B + 3 := by
            have := of_decide_eq_true hle
            omega
          rw [Nat.add_mul, Nat.one_mul]
          omega
        · refine ih.trans ?_; rw [Nat.add_mul]; omega

private theorem computableInPolyTime_evalArithGateValue :
    ComputableInPolyTime (fun p : List ℤ × (ArithOp ℤ × List ℕ) => evalArithGateValue p.1 p.2)
      (encPair (encList encIntBin) encIntArithGate) encIntBin := by
  have harg0 : ComputableInPolyTime (fun p : List ℤ × (ArithOp ℤ × List ℕ) =>
      p.2.2[0]?.elim (0 : ℤ) (p.1.getD · 0))
      (encPair (encList encIntBin) encIntArithGate) encIntBin :=
    optionElimWithInput (getElem? (snd _ _).snd' (const 0)) (const 0)
      (listGetD_binary 0 (fst _ _).fst' (snd _ _))
  have harg1 : ComputableInPolyTime (fun p : List ℤ × (ArithOp ℤ × List ℕ) =>
      p.2.2[1]?.elim (0 : ℤ) (p.1.getD · 0))
      (encPair (encList encIntBin) encIntArithGate) encIntBin :=
    optionElimWithInput (getElem? (snd _ _).snd' (const 1)) (const 0)
      (listGetD_binary 0 (fst _ _).fst' (snd _ _))
  have htag : ComputableInPolyTime
      (fun p : List ℤ × (ArithOp ℤ × List ℕ) => ArithOp.equivSum p.2.1)
      (encPair (encList encIntBin) encIntArithGate) (encSum encBool encIntBin) :=
    (ComputableInPolyTime.of_eq (encIn := encIntArithOp)
      (encOut := encSum encBool encIntBin) fun _ => rfl).comp (snd _ _).fst'
  have hleft : ComputableInPolyTime
      (fun p : (List ℤ × (ArithOp ℤ × List ℕ)) × Bool =>
        if p.2 then
          p.1.2.2[0]?.elim (0 : ℤ) (p.1.1.getD · 0) * p.1.2.2[1]?.elim 0 (p.1.1.getD · 0)
        else
          p.1.2.2[0]?.elim 0 (p.1.1.getD · 0) + p.1.2.2[1]?.elim 0 (p.1.1.getD · 0))
      (encPair (encPair (encList encIntBin) encIntArithGate) encBool) encIntBin := by
    have ha0 := harg0.comp (fst (encPair (encList encIntBin) encIntArithGate) encBool)
    have ha1 := harg1.comp (fst (encPair (encList encIntBin) encIntArithGate) encBool)
    exact (snd (encPair (encList encIntBin) encIntArithGate) encBool).ite'
      (intBin_mul' ha0 ha1) (intBin_add' ha0 ha1)
  have hright : ComputableInPolyTime
      (fun p : (List ℤ × (ArithOp ℤ × List ℕ)) × ℤ => p.2)
      (encPair (encPair (encList encIntBin) encIntArithGate) encIntBin) encIntBin :=
    snd (encPair (encList encIntBin) encIntArithGate) encIntBin
  have helim := sumElimWithInput
    (left := fun (a : List ℤ × (ArithOp ℤ × List ℕ)) (b : Bool) =>
      if b then a.2.2[0]?.elim (0 : ℤ) (a.1.getD · 0) * a.2.2[1]?.elim 0 (a.1.getD · 0)
      else a.2.2[0]?.elim 0 (a.1.getD · 0) + a.2.2[1]?.elim 0 (a.1.getD · 0))
    (right := fun (_ : List ℤ × (ArithOp ℤ × List ℕ)) (c : ℤ) => c) htag hleft hright
  refine helim.of_enc_eq fun ⟨vals, op, args⟩ => ?_
  cases op with
  | add => rfl
  | mul => rfl
  | const c => rfl

/-- Evaluating an integer arithmetic gate list with a unary bit-length bound `B` runs in
polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_evalArithCodeBounded {γ : Type} {encIn : γ ↪ List Bool}
    {B : γ → ℕ} {x : γ → List ℤ} {gates : γ → List (ArithOp ℤ × List ℕ)}
    (hB : ComputableInPolyTime B encIn encUnary)
    (hx : ComputableInPolyTime x encIn (encList encIntBin))
    (hgates : ComputableInPolyTime gates encIn (encList encIntArithGate)) :
    ComputableInPolyTime (fun a => evalArithCodeBounded (B a) (x a) (gates a))
      encIn (encPair (encList encIntBin) encBool) := by
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × (List ℤ × Bool)) × (ArithOp ℤ × List ℕ) =>
        evalArithCodeBoundedStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encPair (encList encIntBin) encBool)) encIntArithGate)
      (encPair (encList encIntBin) encBool) := by
    have hparB : ComputableInPolyTime
        (fun p : (ℕ × (List ℤ × Bool)) × (ArithOp ℤ × List ℕ) => p.1.1)
        (encPair (encPair encUnary (encPair (encList encIntBin) encBool)) encIntArithGate)
        encUnary := (fst _ _).fst'
    have hvals : ComputableInPolyTime
        (fun p : (ℕ × (List ℤ × Bool)) × (ArithOp ℤ × List ℕ) => p.1.2.1)
        (encPair (encPair encUnary (encPair (encList encIntBin) encBool)) encIntArithGate)
        (encList encIntBin) := (fst _ _).snd'.fst'
    have hok : ComputableInPolyTime
        (fun p : (ℕ × (List ℤ × Bool)) × (ArithOp ℤ × List ℕ) => p.1.2.2)
        (encPair (encPair encUnary (encPair (encList encIntBin) encBool)) encIntArithGate)
        encBool := (fst _ _).snd'.snd'
    have hgate : ComputableInPolyTime
        (fun p : (ℕ × (List ℤ × Bool)) × (ArithOp ℤ × List ℕ) => p.2)
        (encPair (encPair encUnary (encPair (encList encIntBin) encBool)) encIntArithGate)
        encIntArithGate := snd _ _
    have hval : ComputableInPolyTime
        (fun p : (ℕ × (List ℤ × Bool)) × (ArithOp ℤ × List ℕ) =>
          evalArithGateValue p.1.2.1 p.2)
        (encPair (encPair encUnary (encPair (encList encIntBin) encBool)) encIntArithGate)
        encIntBin := computableInPolyTime_evalArithGateValue.comp (hvals.prod hgate)
    have hlen : ComputableInPolyTime
        (fun p : (ℕ × (List ℤ × Bool)) × (ArithOp ℤ × List ℕ) =>
          intBitLen (evalArithGateValue p.1.2.1 p.2))
        (encPair (encPair encUnary (encPair (encList encIntBin) encBool)) encIntArithGate)
        encUnary := by
      have hmag : ComputableInPolyTime
          (fun p : (ℕ × (List ℤ × Bool)) × (ArithOp ℤ × List ℕ) =>
            (evalArithGateValue p.1.2.1 p.2).natAbs)
          (encPair (encPair encUnary (encPair (encList encIntBin) encBool)) encIntArithGate)
          encNat := intBin_natAbs.comp hval
      have hbits : ComputableInPolyTime
          (fun p : (ℕ × (List ℤ × Bool)) × (ArithOp ℤ × List ℕ) =>
            (evalArithGateValue p.1.2.1 p.2).natAbs.bits.length)
          (encPair (encPair encUnary (encPair (encList encIntBin) encBool)) encIntArithGate)
          encUnary :=
        length_bits.comp ((ComputableInPolyTime.of_eq (encIn := encNat)
          (encOut := encBits) fun _ => rfl).comp hmag)
      refine hbits.of_enc_eq fun p => ?_
      simp [intBitLen, Nat.size_eq_bits_len]
    have hcmp : ComputableInPolyTime
        (fun p : (ℕ × (List ℤ × Bool)) × (ArithOp ℤ × List ℕ) =>
          decide (intBitLen (evalArithGateValue p.1.2.1 p.2) ≤ p.1.1))
        (encPair (encPair encUnary (encPair (encList encIntBin) encBool)) encIntArithGate)
        encBool := unary_le' hlen hparB
    have happ : ComputableInPolyTime
        (fun p : (ℕ × (List ℤ × Bool)) × (ArithOp ℤ × List ℕ) =>
          (p.1.2.1 ++ [evalArithGateValue p.1.2.1 p.2], true))
        (encPair (encPair encUnary (encPair (encList encIntBin) encBool)) encIntArithGate)
        (encPair (encList encIntBin) encBool) :=
      (listAppend' hvals (cons' hval (const []))).prod (const true)
    have hfail : ComputableInPolyTime
        (fun p : (ℕ × (List ℤ × Bool)) × (ArithOp ℤ × List ℕ) => (p.1.2.1, false))
        (encPair (encPair encUnary (encPair (encList encIntBin) encBool)) encIntArithGate)
        (encPair (encList encIntBin) encBool) := hvals.prod (const false)
    exact hok.ite' (hcmp.ite' happ hfail) (fst _ _).snd'
  have hbound : ComputableInPolyTime
      (fun a => 2 * ((encList encIntBin (x a)).length + (gates a).length * (2 * B a + 3)) + 2)
      encIn encUnary := by
    have hxl : ComputableInPolyTime (fun a => (encList encIntBin (x a)).length) encIn encUnary :=
      length_bits.comp ((ComputableInPolyTime.of_eq (encIn := encList encIntBin)
        (encOut := encBits) fun _ => rfl).comp hx)
    have hgl : ComputableInPolyTime (fun a => (gates a).length) encIn encUnary :=
      (ComputableInPolyTime.length encIntArithGate).comp hgates
    fun_prop
  refine ComputableInPolyTime.foldlWith hB hgates (hx.prod (const true)) hstep
    (B := fun a =>
      2 * ((encList encIntBin (x a)).length + (gates a).length * (2 * B a + 3)) + 2)
    hbound.polyBounded fun a i hi => ?_
  have htake := length_encList_intBin_evalArithCodeBounded_le (B a) (x a) ((gates a).take i)
  have hlen_take : ((gates a).take i).length ≤ (gates a).length := by
    rw [List.length_take]; exact Nat.min_le_right _ _
  have hmul : ((gates a).take i).length * (2 * B a + 3) ≤ (gates a).length * (2 * B a + 3) :=
    Nat.mul_le_mul_right _ hlen_take
  simp only [length_encPair, encBool_apply, List.length_singleton]
  change 2 * (encList encIntBin (evalArithCodeBounded (B a) (x a) ((gates a).take i)).1).length +
    1 + 1 ≤ _
  omega

/-- Evaluating all listed outputs of an integer arithmetic circuit code under a unary bit-length
bound `B` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_evalArithOutputsBounded {γ : Type} {encIn : γ ↪ List Bool}
    {B : γ → ℕ} {x : γ → List ℤ} {code : γ → List (ArithOp ℤ × List ℕ) × List ℕ}
    (hB : ComputableInPolyTime B encIn encUnary)
    (hx : ComputableInPolyTime x encIn (encList encIntBin))
    (hcode : ComputableInPolyTime code encIn encIntArithCode) :
    ComputableInPolyTime (fun a => evalArithOutputsBounded (B a) (x a) (code a))
      encIn (encPair (encList encIntBin) encBool) := by
  have hev := computableInPolyTime_evalArithCodeBounded hB hx hcode.fst'
  have houts : ComputableInPolyTime
      (fun a => (code a).2.map fun o => (evalArithCodeBounded (B a) (x a) (code a).1).1.getD o 0)
      encIn (encList encIntBin) :=
    mapWithInput hcode.snd' (listGetD_binary 0 (hev.fst'.comp (fst _ _)) (snd _ _))
  exact houts.prod hev.snd'

/-! ### 5. Boolean-to-Arithmetic Circuit Simulation -/

/-- Compile one De Morgan gate over `Boolean.signature` (at wire `k`, after two preamble constants
`1` at wire `n` and `-1` at wire `n + 1`) into a 4-gate integer arithmetic block:
- `.const b`: `boolToInt b`, followed by three dummy `0`s;
- `.not [a]`: `(-1) * a`, `1 + ((-1) * a)`, `0`, `0`;
- `.and [a, b]`: `a * b`, `0`, `0`, `0`;
- `.or [a, b]`: `a + b`, `a * b`, `(-1) * (a * b)`, `(a + b) + (-1) * (a * b)`.
Wire `i < n` maps to `i`; original gate `j` maps to output wire `n + 2 + 4 * j + offset`
where `offset` is `0` for `const`/`and`, `1` for `not`, and `3` for `or` (actually using a uniform
output wire `n + 2 + 4 * j + 3` for EVERY gate simplifies indexing!). -/
@[expose] def translateBoolWire (n : ℕ) (w : ℕ) : ℕ :=
  if w < n then w else n + 2 + 4 * (w - n) + 3

/-- Four-gate integer arithmetic block implementing one De Morgan gate so that its value sits at
the last gate (`offset 3`) of the 4-gate block, preserving `{0, 1}` semantics with all
intermediate values bounded by `intBitLen ≤ 2`. -/
@[expose] def translateBoolGate (n k : ℕ) (g : Boolean.Op × List ℕ) :
    List (ArithOp ℤ × List ℕ) :=
  let base := n + 2 + 4 * k
  let a := translateBoolWire n (g.2.getD 0 0)
  let b := translateBoolWire n (g.2.getD 1 0)
  match g.1 with
  | .const false => [(.const 0, []), (.const 0, []), (.const 0, []), (.const 0, [])]
  | .const true => [(.const 0, []), (.const 0, []), (.const 0, []), (.const 1, [])]
  | .not => [(.const 0, []), (.const 0, []), (.mul, [n + 1, a]), (.add, [n, base + 2])]
  | .and => [(.const 0, []), (.const 0, []), (.const 0, []), (.mul, [a, b])]
  | .or => [(.add, [a, b]), (.mul, [a, b]), (.mul, [n + 1, base + 1]), (.add, [base, base + 2])]

/-- Compile a De Morgan circuit code `(gates, outputs)` on `n` inputs into an integer arithmetic
circuit code on `n` inputs. -/
@[expose] def ofBooleanCode (n : ℕ) (code : List (Boolean.Op × List ℕ) × List ℕ) :
    List (ArithOp ℤ × List ℕ) × List ℕ :=
  ([(.const 1, []), (.const (-1), [])] ++
      (code.1.zipIdx.flatMap fun p => translateBoolGate n p.2 p.1),
    code.2.map (translateBoolWire n))

private theorem isCodeFrom_translateBoolGate (n k : ℕ) (g : Boolean.Op × List ℕ)
    (hg : g.2.length = Boolean.signature.Arity g.1 ∧ ∀ i ∈ g.2, i < n + k) :
    Program.IsCodeFrom (arithSignature ℤ) n (2 + 4 * k) (translateBoolGate n k g) := by
  have harg : ∀ idx < g.2.length, translateBoolWire n (g.2.getD idx 0) < n + (2 + 4 * k) := by
    intro idx hidx
    have hlt := hg.2 (g.2.getD idx 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx)
    unfold translateBoolWire
    split_ifs <;> omega
  rcases g with ⟨op, args⟩
  cases op with
  | const b =>
      cases b <;> simp [translateBoolGate, Program.IsCodeFrom, arithSignature, ArithOp.arity]
  | not =>
      have ha : translateBoolWire n (args.getD 0 0) < n + (2 + 4 * k) :=
        harg 0 (by rw [hg.1]; change 0 < 1; decide)
      simp only [translateBoolGate, Program.IsCodeFrom, arithSignature, ArithOp.arity,
        List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, false_implies, forall_const, true_and, and_true]
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  | and =>
      have ha : translateBoolWire n (args.getD 0 0) < n + (2 + 4 * k) :=
        harg 0 (by rw [hg.1]; change 0 < 2; decide)
      have hb : translateBoolWire n (args.getD 1 0) < n + (2 + 4 * k) :=
        harg 1 (by rw [hg.1]; change 1 < 2; decide)
      simp only [translateBoolGate, Program.IsCodeFrom, arithSignature, ArithOp.arity,
        List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, false_implies, forall_const, true_and, and_true]
      exact ⟨by omega, by omega⟩
  | or =>
      have ha : translateBoolWire n (args.getD 0 0) < n + (2 + 4 * k) :=
        harg 0 (by rw [hg.1]; change 0 < 2; decide)
      have hb : translateBoolWire n (args.getD 1 0) < n + (2 + 4 * k) :=
        harg 1 (by rw [hg.1]; change 1 < 2; decide)
      simp only [translateBoolGate, Program.IsCodeFrom, arithSignature, ArithOp.arity,
        List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, true_and, and_true]
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩

private theorem length_translateBoolGate (n k : ℕ) (g : Boolean.Op × List ℕ) :
    (translateBoolGate n k g).length = 4 := by
  rcases g with ⟨op, _⟩
  cases op with
  | const b => cases b <;> rfl
  | not => rfl
  | and => rfl
  | or => rfl

private theorem isCodeFrom_flatMap_translateBoolGate (n : ℕ) :
    ∀ (k : ℕ) (gates : List (Boolean.Op × List ℕ)),
      Program.IsCodeFrom Boolean.signature n k gates →
      Program.IsCodeFrom (arithSignature ℤ) n (2 + 4 * k)
        ((gates.zipIdx k).flatMap fun p => translateBoolGate n p.2 p.1)
  | _, [], _ => trivial
  | k, g :: gates, ⟨hg, hrest⟩ => by
      rw [List.zipIdx_cons, List.flatMap_cons, Program.isCodeFrom_append,
        length_translateBoolGate]
      refine ⟨isCodeFrom_translateBoolGate n k g hg, ?_⟩
      simpa [show 2 + 4 * k + 4 = 2 + 4 * (k + 1) by omega] using
        isCodeFrom_flatMap_translateBoolGate n (k + 1) gates hrest

/-- The compiled arithmetic code of any well-formed De Morgan circuit decodes to a well-formed
integer arithmetic circuit. -/
theorem isSome_ofCode_ofBooleanCode {n m : ℕ} (c : Circuit Boolean.signature n m) :
    (Circuit.ofCode (σ := arithSignature ℤ) n m (ofBooleanCode n c.code)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  have hcode : Program.IsCodeFrom Boolean.signature n 0 c.code.1 ∧ c.code.2.length = m ∧
      ∀ i ∈ c.code.2, i < n + c.code.1.length :=
    Circuit.isSome_ofCode_iff.mp (by simp)
  have hlen : ((c.code.1.zipIdx 0).flatMap fun p => translateBoolGate n p.2 p.1).length =
      4 * c.code.1.length := by
    have haux : ∀ (k : ℕ) (gs : List (Boolean.Op × List ℕ)),
        ((gs.zipIdx k).flatMap fun p => translateBoolGate n p.2 p.1).length = 4 * gs.length := by
      intro k gs
      induction gs generalizing k with
      | nil => simp
      | cons g gs ih =>
          rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, length_translateBoolGate,
            ih (k + 1), List.length_cons]
          omega
    exact haux 0 c.code.1
  refine ⟨?_, by simp [ofBooleanCode, hcode.2.1], ?_⟩
  · rw [ofBooleanCode, Program.isCodeFrom_append]
    refine ⟨by simp [Program.IsCodeFrom, ArithOp.arity], ?_⟩
    simpa using isCodeFrom_flatMap_translateBoolGate n 0 c.code.1 hcode.1
  · intro i hi
    simp only [ofBooleanCode, List.mem_map] at hi
    rcases hi with ⟨w, hw, rfl⟩
    have hwlt := hcode.2.2 w hw
    simp only [ofBooleanCode, List.length_append, List.length_cons, List.length_nil, hlen,
      translateBoolWire]
    split_ifs <;> omega

/-- Compile a typed De Morgan circuit into a typed integer arithmetic circuit. -/
def ofBooleanCircuit {n m : ℕ} (c : Circuit Boolean.signature n m) :
    Circuit (arithSignature ℤ) n m :=
  (Circuit.ofCode n m (ofBooleanCode n c.code)).get (isSome_ofCode_ofBooleanCode c)

theorem code_ofBooleanCircuit {n m : ℕ} (c : Circuit Boolean.signature n m) :
    (ofBooleanCircuit c).code = ofBooleanCode n c.code :=
  Circuit.code_of_ofCode_eq_some (Option.get_mem (isSome_ofCode_ofBooleanCode c))

theorem size_ofBooleanCircuit {n m : ℕ} (c : Circuit Boolean.signature n m) :
    (ofBooleanCircuit c).size = 2 + 4 * c.size := by
  have h := congrArg (fun p => p.1.length) (code_ofBooleanCircuit c)
  rw [Circuit.length_code_fst] at h
  have hlen : ∀ (k : ℕ) (gs : List (Boolean.Op × List ℕ)),
      ((gs.zipIdx k).flatMap fun p => translateBoolGate n p.2 p.1).length = 4 * gs.length := by
    intro k gs
    induction gs generalizing k with
    | nil => simp
    | cons g gs ih =>
        rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, length_translateBoolGate,
          ih (k + 1), List.length_cons]
        omega
  simp only [ofBooleanCode, List.length_append, List.length_cons, List.length_nil, hlen] at h
  rw [Circuit.length_code_fst] at h
  omega

private theorem evalCode_ofBooleanCode_aux {n : ℕ} (x : Fin n → Bool) :
    ∀ (gs : List (Boolean.Op × List ℕ)),
      Program.IsCodeFrom Boolean.signature n 0 gs →
      let bvals := evalCode Boolean.interpretation false (List.ofFn x) gs
      let avals := evalCode (arithInterpretation ℤ) 0 (List.ofFn (boolValuation x))
        ([(.const 1, []), (.const (-1), [])] ++
          (gs.zipIdx.flatMap fun p => translateBoolGate n p.2 p.1))
      avals.getD n 0 = 1 ∧ avals.getD (n + 1) 0 = -1 ∧
      (∀ i < n + gs.length,
        avals.getD (translateBoolWire n i) 0 = boolToInt (bvals.getD i false)) ∧
      (∀ v ∈ avals, intBitLen v ≤ 2) := by
  intro gs hgs
  induction gs using List.reverseRecOn with
  | nil =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [evalCode, evalCodeStep, arithInterpretation]
      · simp [evalCode, evalCodeStep, arithInterpretation]
      · intro i hi
        have hlt : i < n := by simpa using hi
        simp only [evalCode, evalCodeStep, List.zipIdx_nil, List.flatMap_nil, List.append_nil,
          List.foldl_cons, List.foldl_nil, translateBoolWire, hlt, ↓reduceIte, List.append_assoc]
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hlt] : i < (List.ofFn (boolValuation x)).length),
          hlt, boolValuation]
      · intro v hv
        simp only [evalCode, evalCodeStep, List.zipIdx_nil, List.flatMap_nil, List.append_nil,
          List.foldl_cons, List.foldl_nil, List.mem_append, List.mem_singleton,
          arithInterpretation] at hv
        rcases hv with (hv | rfl) | rfl
        · rcases List.mem_ofFn.mp hv with ⟨i, rfl⟩
          exact (intBitLen_boolToInt_le_one (x i)).trans (by decide)
        · change intBitLen 1 ≤ 2; decide
        · change intBitLen (-1) ≤ 2; decide
  | append_singleton gs g ih =>
      rw [Program.isCodeFrom_append] at hgs
      obtain ⟨h1, hm1, hwire, hbit⟩ := ih hgs.1
      set k := gs.length
      set base := n + 2 + 4 * k
      have hzip : ((gs ++ [g]).zipIdx 0) = gs.zipIdx 0 ++ [(g, k)] := by
        rw [List.zipIdx_append]; simp [k]
      set pref := ([(.const 1, []), (.const (-1), [])] ++
        (gs.zipIdx.flatMap fun p => translateBoolGate n p.2 p.1))
      have hpref_len : pref.length = 2 + 4 * k := by
        have haux : ∀ (j : ℕ) (l : List (Boolean.Op × List ℕ)),
            ((l.zipIdx j).flatMap fun p => translateBoolGate n p.2 p.1).length = 4 * l.length := by
          intro j l
          induction l generalizing j with
          | nil => simp
          | cons u us ihu =>
              rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, length_translateBoolGate,
                ihu (j + 1), List.length_cons]
              omega
        simp only [pref, List.length_append, List.length_cons, List.length_nil, haux, k]
      set avals0 := evalCode (arithInterpretation ℤ) 0 (List.ofFn (boolValuation x)) pref
      have hav0_len : avals0.length = base := by
        simp [avals0, hpref_len, base]; omega
      have heq_code :
          ([(.const 1, []), (.const (-1), [])] ++
            ((gs ++ [g]).zipIdx.flatMap fun p => translateBoolGate n p.2 p.1)) =
            pref ++ translateBoolGate n k g := by
        rw [hzip, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      dsimp only
      rw [heq_code, evalCode_append (arithInterpretation ℤ) 0 _ pref (translateBoolGate n k g)]
      set avals := evalCode (arithInterpretation ℤ) 0 avals0 (translateBoolGate n k g)
      have hkeep : ∀ j < base, avals.getD j 0 = avals0.getD j 0 := fun j hj =>
        getD_evalCode_of_lt _ _ _ _ (by rw [hav0_len]; exact hj)
      have h1' : avals.getD n 0 = 1 := by rw [hkeep n (by omega)]; exact h1
      have hm1' : avals.getD (n + 1) 0 = -1 := by rw [hkeep (n + 1) (by omega)]; exact hm1
      have ha_lt : ∀ idx < g.2.length, g.2.getD idx 0 < n + k := fun idx hidx => by
        have hmem : g.2.getD idx 0 ∈ g.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
          exact List.getElem_mem hidx
        simpa using hgs.2.1.2 _ hmem
      have htr_lt : ∀ i < n + k, translateBoolWire n i < base := by
        intro i hi; unfold translateBoolWire; split_ifs <;> omega
      have harg_val : ∀ idx < g.2.length,
          avals0.getD (translateBoolWire n (g.2.getD idx 0)) 0 =
            boolToInt ((evalCode Boolean.interpretation false (List.ofFn x) gs).getD
              (g.2.getD idx 0) false) := fun idx hidx => hwire _ (ha_lt idx hidx)
      have hb_len : (evalCode Boolean.interpretation false (List.ofFn x) gs).length = n + k := by
        simp [k]
      have hstep4 (g0 g1 g2 g3 : ArithOp ℤ × List ℕ) :
          evalCode (arithInterpretation ℤ) 0 avals0 [g0, g1, g2, g3] =
            let v0 := evalArithGateValue avals0 g0
            let v1 := evalArithGateValue (avals0 ++ [v0]) g1
            let v2 := evalArithGateValue (avals0 ++ [v0, v1]) g2
            let v3 := evalArithGateValue (avals0 ++ [v0, v1, v2]) g3
            avals0 ++ [v0, v1, v2, v3] := by
        simp [evalCode, evalCodeStep, evalArithGateValue]
      have hgetL : ∀ (l : List ℤ) (j : ℕ), j < base → (avals0 ++ l).getD j 0 = avals0.getD j 0 :=
        fun l j hj => by
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hav0_len.symm ▸ hj)]
      have hgetR : ∀ (l : List ℤ) (d : ℕ), (avals0 ++ l).getD (base + d) 0 = l.getD d 0 :=
        fun l d => by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [hav0_len]; omega), hav0_len, Nat.add_sub_cancel_left]
      have hblock :
          avals.getD (base + 3) 0 =
            boolToInt ((evalCode Boolean.interpretation false (List.ofFn x) (gs ++ [g])).getD
              (n + k) false) ∧
          ∀ v ∈ avals, intBitLen v ≤ 2 := by
        have hbrhs : (evalCode Boolean.interpretation false (List.ofFn x) (gs ++ [g])).getD
            (n + k) false =
            Boolean.interpretation g.1 fun a =>
              g.2[a.val]?.elim false ((evalCode Boolean.interpretation false (List.ofFn x) gs).getD
                · false) := by
          rw [evalCode_append_singleton]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hb_len.le, hb_len,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hbrhs]
        dsimp only [avals]
        rcases g with ⟨op, args⟩
        have hlen_args : args.length = Boolean.signature.Arity op := hgs.2.1.1
        cases op with
        | const b =>
            cases b
            · rw [translateBoolGate, hstep4]
              refine ⟨?_, ?_⟩
              · rw [hgetR]
                simp only [evalArithGateValue, arithInterpretation, arithInterpretationWith,
                  List.getD_cons_succ, List.getD_cons_zero]
                rfl
              · intro v hv
                rcases List.mem_append.mp hv with hv | hv
                · exact hbit v hv
                · simp only [evalArithGateValue, arithInterpretation, arithInterpretationWith,
                    List.mem_cons, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl <;> decide
            · rw [translateBoolGate, hstep4]
              refine ⟨?_, ?_⟩
              · rw [hgetR]
                simp only [evalArithGateValue, arithInterpretation, arithInterpretationWith,
                  List.getD_cons_succ, List.getD_cons_zero]
                rfl
              · intro v hv
                rcases List.mem_append.mp hv with hv | hv
                · exact hbit v hv
                · simp only [evalArithGateValue, arithInterpretation, arithInterpretationWith,
                    List.mem_cons, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl <;> decide
        | not =>
            have h0 : 0 < args.length := by rw [hlen_args]; decide
            obtain ⟨a0, rfl⟩ : ∃ a0, args = [a0] := by
              rcases args with _ | ⟨a0, _ | _⟩ <;> simp at hlen_args
              exact ⟨a0, rfl⟩
            have ha0_lt : a0 < n + k := ha_lt 0 h0
            have hta0 : translateBoolWire n a0 < base := htr_lt a0 ha0_lt
            have ha0_v := harg_val 0 h0
            simp only [List.getD_cons_zero] at ha0_v
            set b0 := (evalCode Boolean.interpretation false (List.ofFn x) gs).getD a0 false
            have hv2 : avals0.getD (n + 1) 0 * avals0.getD (translateBoolWire n a0) 0 =
                -boolToInt b0 := by
              rw [hm1, ha0_v]; ring
            have hv3 : avals0.getD n 0 + -boolToInt b0 = boolToInt (!b0) := by
              rw [h1]; cases b0 <;> simp
            rw [translateBoolGate, hstep4]
            have h_eval0 : evalArithGateValue avals0 (.const 0, []) = 0 := rfl
            have h_eval1 : evalArithGateValue (avals0 ++ [0]) (.const 0, []) = 0 := rfl
            have h_eval2 :
                evalArithGateValue (avals0 ++ [0, 0]) (.mul, [n + 1, translateBoolWire n a0]) =
                  -boolToInt b0 := by
              simp only [evalArithGateValue, arithInterpretation, arithInterpretationWith,
                Fin.val_zero, Fin.val_one, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.elim_some]
              rw [hgetL _ (n + 1) (by omega), hgetL _ _ hta0, hv2]
            have h_eval3 :
                evalArithGateValue (avals0 ++ [0, 0, -boolToInt b0]) (.add, [n, n + 2 + 4 * k +
                  2]) =
                  boolToInt (!b0) := by
              simp only [evalArithGateValue, arithInterpretation, arithInterpretationWith,
                Fin.val_zero, Fin.val_one, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.elim_some]
              rw [hgetL _ n (by omega), show n + 2 + 4 * k + 2 = base + 2 from rfl, hgetR _ 2,
                List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero, hv3]
            simp only [List.getD_cons_zero, h_eval0, h_eval1, h_eval2, h_eval3]
            refine ⟨?_, ?_⟩
            · rw [hgetR]
              simp only [List.getD_cons_succ, List.getD_cons_zero]
              rfl
            · intro v hv
              rcases List.mem_append.mp hv with hv | hv
              · exact hbit v hv
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · decide
                · decide
                · cases b0 <;> decide
                · cases b0 <;> decide
        | and =>
            obtain ⟨a0, a1, rfl⟩ : ∃ a0 a1, args = [a0, a1] := by
              rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen_args
              exact ⟨a0, a1, rfl⟩
            have ha0_v := harg_val 0 (by simp)
            have ha1_v := harg_val 1 (by simp)
            simp only [List.getD_cons_zero, List.getD_cons_succ] at ha0_v ha1_v
            set b0 := (evalCode Boolean.interpretation false (List.ofFn x) gs).getD a0 false
            set b1 := (evalCode Boolean.interpretation false (List.ofFn x) gs).getD a1 false
            have hta0 : translateBoolWire n a0 < base := htr_lt a0 (ha_lt 0 (by simp))
            have hta1 : translateBoolWire n a1 < base := htr_lt a1 (ha_lt 1 (by simp))
            have hmul : avals0.getD (translateBoolWire n a0) 0 *
                avals0.getD (translateBoolWire n a1) 0 = boolToInt (b0 && b1) := by
              rw [ha0_v, ha1_v]; cases b0 <;> cases b1 <;> simp
            rw [translateBoolGate, hstep4]
            have h_eval0 : evalArithGateValue avals0 (.const 0, []) = 0 := rfl
            have h_eval1 : evalArithGateValue (avals0 ++ [0]) (.const 0, []) = 0 := rfl
            have h_eval2 : evalArithGateValue (avals0 ++ [0, 0]) (.const 0, []) = 0 := rfl
            have h_eval3 : evalArithGateValue (avals0 ++ [0, 0, 0])
                (.mul, [translateBoolWire n a0, translateBoolWire n a1]) =
                  boolToInt (b0 && b1) := by
              simp only [evalArithGateValue, arithInterpretation, arithInterpretationWith,
                Fin.val_zero, Fin.val_one, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.elim_some]
              rw [hgetL _ _ hta0, hgetL _ _ hta1, hmul]
            simp only [List.getD_cons_zero, List.getD_cons_succ, h_eval0, h_eval1, h_eval2, h_eval3]
            refine ⟨?_, ?_⟩
            · rw [hgetR]
              simp only [List.getD_cons_succ, List.getD_cons_zero]
              rfl
            · intro v hv
              rcases List.mem_append.mp hv with hv | hv
              · exact hbit v hv
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · decide
                · decide
                · decide
                · cases b0 <;> cases b1 <;> decide
        | or =>
            obtain ⟨a0, a1, rfl⟩ : ∃ a0 a1, args = [a0, a1] := by
              rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen_args
              exact ⟨a0, a1, rfl⟩
            have ha0_v := harg_val 0 (by simp)
            have ha1_v := harg_val 1 (by simp)
            simp only [List.getD_cons_zero, List.getD_cons_succ] at ha0_v ha1_v
            set b0 := (evalCode Boolean.interpretation false (List.ofFn x) gs).getD a0 false
            set b1 := (evalCode Boolean.interpretation false (List.ofFn x) gs).getD a1 false
            have hta0 : translateBoolWire n a0 < base := htr_lt a0 (ha_lt 0 (by simp))
            have hta1 : translateBoolWire n a1 < base := htr_lt a1 (ha_lt 1 (by simp))
            have hsum : avals0.getD (translateBoolWire n a0) 0 +
                avals0.getD (translateBoolWire n a1) 0 = boolToInt b0 + boolToInt b1 := by
              rw [ha0_v, ha1_v]
            have hprod : avals0.getD (translateBoolWire n a0) 0 *
                avals0.getD (translateBoolWire n a1) 0 = boolToInt b0 * boolToInt b1 := by
              rw [ha0_v, ha1_v]
            have hneg : avals0.getD (n + 1) 0 * (boolToInt b0 * boolToInt b1) =
                -(boolToInt b0 * boolToInt b1) := by rw [hm1]; ring
            have hor : (boolToInt b0 + boolToInt b1) + -(boolToInt b0 * boolToInt b1) =
                boolToInt (b0 || b1) := by cases b0 <;> cases b1 <;> simp
            rw [translateBoolGate, hstep4]
            have h_eval0 : evalArithGateValue avals0
                (.add, [translateBoolWire n a0, translateBoolWire n a1]) =
                  boolToInt b0 + boolToInt b1 := by
              simp only [evalArithGateValue, arithInterpretation, arithInterpretationWith,
                Fin.val_zero, Fin.val_one, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.elim_some, hsum]
            have h_eval1 : evalArithGateValue (avals0 ++ [boolToInt b0 + boolToInt b1])
                (.mul, [translateBoolWire n a0, translateBoolWire n a1]) =
                  boolToInt b0 * boolToInt b1 := by
              simp only [evalArithGateValue, arithInterpretation, arithInterpretationWith,
                Fin.val_zero, Fin.val_one, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.elim_some]
              rw [hgetL _ _ hta0, hgetL _ _ hta1, hprod]
            have h_eval2 : evalArithGateValue
                (avals0 ++ [boolToInt b0 + boolToInt b1, boolToInt b0 * boolToInt b1])
                (.mul, [n + 1, n + 2 + 4 * k + 1]) = -(boolToInt b0 * boolToInt b1) := by
              simp only [evalArithGateValue, arithInterpretation, arithInterpretationWith,
                Fin.val_zero, Fin.val_one, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.elim_some]
              rw [hgetL _ (n + 1) (by omega), show n + 2 + 4 * k + 1 = base + 1 from rfl, hgetR _ 1,
                List.getD_cons_succ, List.getD_cons_zero, hneg]
            have h_eval3 : evalArithGateValue
                (avals0 ++ [boolToInt b0 + boolToInt b1, boolToInt b0 * boolToInt b1,
                  -(boolToInt b0 * boolToInt b1)])
                (.add, [n + 2 + 4 * k, n + 2 + 4 * k + 2]) = boolToInt (b0 || b1) := by
              simp only [evalArithGateValue, arithInterpretation, arithInterpretationWith,
                Fin.val_zero, Fin.val_one, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.elim_some]
              rw [show n + 2 + 4 * k = base + 0 from rfl,
                show base + 0 + 2 = base + 2 from rfl, hgetR _ 0, hgetR _ 2, List.getD_cons_zero,
                List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero, hor]
            simp only [List.getD_cons_zero, List.getD_cons_succ, h_eval0, h_eval1, h_eval2, h_eval3]
            refine ⟨?_, ?_⟩
            · rw [hgetR]
              simp only [List.getD_cons_succ, List.getD_cons_zero]
              rfl
            · intro v hv
              rcases List.mem_append.mp hv with hv | hv
              · exact hbit v hv
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl <;> (cases b0 <;> cases b1 <;> decide)
      refine ⟨h1', hm1', ?_, hblock.2⟩
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · have hbi : (evalCode Boolean.interpretation false (List.ofFn x) (gs ++ [g])).getD i false =
            (evalCode Boolean.interpretation false (List.ofFn x) gs).getD i false := by
          rw [evalCode_append]
          exact getD_evalCode_of_lt _ _ _ _ (by rw [hb_len]; exact hi)
        rw [hbi, hkeep _ (htr_lt i hi)]
        exact hwire i hi
      · have htr_eq : translateBoolWire n (n + k) = base + 3 := by
          simp [translateBoolWire, base]
        change avals.getD (translateBoolWire n (n + k)) 0 =
          boolToInt ((evalCode Boolean.interpretation false (List.ofFn x) (gs ++ [g])).getD (n + k)
            false)
        rw [htr_eq]
        exact hblock.1

/-- `ofBooleanCircuit c` simulates `c` on every Boolean input vector. -/
theorem eval_ofBooleanCircuit {n m : ℕ} (c : Circuit Boolean.signature n m)
    (x : Fin n → Bool) (j : Fin m) :
    (ofBooleanCircuit c).eval (arithInterpretation ℤ) (boolValuation x) j =
      boolToInt (c.eval Boolean.interpretation x j) := by
  rw [Circuit.eval_eq_getD (ofBooleanCircuit c) (arithInterpretation ℤ) 0 (boolValuation x) j,
    Circuit.eval_eq_getD c Boolean.interpretation false x j]
  have hcode : Program.IsCodeFrom Boolean.signature n 0 c.code.1 ∧ c.code.2.length = m ∧
      ∀ i ∈ c.code.2, i < n + c.code.1.length :=
    Circuit.isSome_ofCode_iff.mp (by simp)
  have hmain := (evalCode_ofBooleanCode_aux x c.code.1 hcode.1).2.2.1
  have hc_code := code_ofBooleanCircuit c
  have hprog : (ofBooleanCircuit c).program.code = (ofBooleanCode n c.code).1 :=
    congrArg Prod.fst hc_code
  have hout : ((ofBooleanCircuit c).outputs j).toNat =
      translateBoolWire n (c.outputs j).toNat := by
    have h2 := congrArg (fun p => p.2.getD j.val 0) hc_code
    simp only [Circuit.code, ofBooleanCode, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, List.getElem?_map, j.isLt, ↓reduceDIte, Option.map_some,
      Option.getD_some] at h2
    exact h2
  rw [show (ofBooleanCircuit c).code.1 = (ofBooleanCode n c.code).1 from
    congrArg Prod.fst hc_code, hout]
  exact hmain (c.outputs j).toNat (by rw [Circuit.length_code_fst]; exact (c.outputs j).toNat_lt)

/-- Every wire of `ofBooleanCircuit c` has bit-length at most `2` on Boolean inputs. -/
theorem isBitBounded_ofBooleanCircuit {n m : ℕ} (c : Circuit Boolean.signature n m) :
    IsBitBounded (ofBooleanCircuit c) 2 := by
  intro x w
  have hcode : Program.IsCodeFrom Boolean.signature n 0 c.code.1 :=
    (Circuit.isSome_ofCode_iff.mp (by rw [Circuit.ofCode_code]; rfl)).1
  have hbit := (evalCode_ofBooleanCode_aux x c.code.1 hcode).2.2.2
  have hprog : (ofBooleanCircuit c).program.code = (ofBooleanCode n c.code).1 :=
    congrArg Prod.fst (code_ofBooleanCircuit c)
  have hmem : (ofBooleanCircuit c).program.trace (arithInterpretation ℤ) (boolValuation x) w ∈
      evalCode (arithInterpretation ℤ) 0 (List.ofFn (boolValuation x))
        (ofBooleanCircuit c).program.code := by
    rw [Program.evalCode_code]
    cases w with
    | input i => exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    | gate j => exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  rw [hprog] at hmem
  exact hbit _ hmem

/-- `ofBooleanCircuit c` is tractable whenever `n + 2 + 4 * c.size ≥ 2` (in particular, always!). -/
theorem isTractable_ofBooleanCircuit {n m : ℕ} (c : Circuit Boolean.signature n m) :
    IsTractable (ofBooleanCircuit c) := by
  refine (isBitBounded_ofBooleanCircuit c).mono ?_
  rw [nodeCount, size_ofBooleanCircuit]
  omega

/-- Compiling a De Morgan circuit code to an integer arithmetic circuit code runs in polynomial
time. -/
@[fun_prop]
theorem computableInPolyTime_ofBooleanCode {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {code : γ → List (Boolean.Op × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hcode : ComputableInPolyTime code encIn Boolean.encCode) :
    ComputableInPolyTime (fun a => ofBooleanCode (n a) (code a)) encIn encIntArithCode := by
  have hwire : ComputableInPolyTime
      (fun p : ℕ × ℕ => translateBoolWire p.1 p.2) (encPair encUnary encNat) encNat := by
    have hn' := fst encUnary encNat
    have hw' := snd encUnary encNat
    have hnb := unary_to_binary.comp hn'
    have hlt := binary_lt' hw' hnb
    have hsub := binary_sub' hw' hnb
    have hmul := binary_mul' (const 4) hsub
    have hadd := binary_add' (binary_add' (binary_add' hnb (const 2)) hmul) (const 3)
    exact (hlt.ite' hw' hadd).of_enc_eq fun p => by
      dsimp only [Function.comp_apply, translateBoolWire]
      by_cases h : p.2 < p.1 <;> simp [h]
  have hgate : ComputableInPolyTime
      (fun p : ℕ × ((Boolean.Op × List ℕ) × ℕ) => translateBoolGate p.1 p.2.2 p.2.1)
      (encPair encUnary (encPair Boolean.encGate encUnary)) (encList encIntArithGate) := by
    have hbase : ComputableInPolyTime
        (fun p : ℕ × ((Boolean.Op × List ℕ) × ℕ) => p.1 + 2 + 4 * p.2.2)
        (encPair encUnary (encPair Boolean.encGate encUnary)) encNat := by
      have hn' := unary_to_binary.comp (fst encUnary (encPair Boolean.encGate encUnary))
      have hk' := unary_to_binary.comp (snd encUnary (encPair Boolean.encGate encUnary)).snd'
      exact binary_add' (binary_add' hn' (const 2)) (binary_mul' (const 4) hk')
    have ha : ComputableInPolyTime
        (fun p : ℕ × ((Boolean.Op × List ℕ) × ℕ) =>
          translateBoolWire p.1 (p.2.1.2.getD 0 0))
        (encPair encUnary (encPair Boolean.encGate encUnary)) encNat :=
      hwire.comp ((fst _ _).prod
        (listGetD_binary 0 ((snd _ _).fst'.snd') (const 0)))
    have hb : ComputableInPolyTime
        (fun p : ℕ × ((Boolean.Op × List ℕ) × ℕ) =>
          translateBoolWire p.1 (p.2.1.2.getD 1 0))
        (encPair encUnary (encPair Boolean.encGate encUnary)) encNat :=
      hwire.comp ((fst _ _).prod
        (listGetD_binary 0 ((snd _ _).fst'.snd') (const 1)))
    have hn' := unary_to_binary.comp (fst encUnary (encPair Boolean.encGate encUnary))
    have hn1 := binary_add' hn' (const 1)
    have hconst0 : ComputableInPolyTime
        (fun _ : ℕ × ((Boolean.Op × List ℕ) × ℕ) => (ArithOp.const (0 : ℤ), ([] : List ℕ)))
        (encPair encUnary (encPair Boolean.encGate encUnary)) encIntArithGate := const _
    have hconst1 : ComputableInPolyTime
        (fun _ : ℕ × ((Boolean.Op × List ℕ) × ℕ) => (ArithOp.const (1 : ℤ), ([] : List ℕ)))
        (encPair encUnary (encPair Boolean.encGate encUnary)) encIntArithGate := const _
    have hadd_ab : ComputableInPolyTime
        (fun p : ℕ × ((Boolean.Op × List ℕ) × ℕ) =>
          (ArithOp.add, [translateBoolWire p.1 (p.2.1.2.getD 0 0),
            translateBoolWire p.1 (p.2.1.2.getD 1 0)]))
        (encPair encUnary (encPair Boolean.encGate encUnary)) encIntArithGate :=
      (const ArithOp.add).prod (cons' ha (cons' hb (const [])))
    have hmul_ab : ComputableInPolyTime
        (fun p : ℕ × ((Boolean.Op × List ℕ) × ℕ) =>
          (ArithOp.mul, [translateBoolWire p.1 (p.2.1.2.getD 0 0),
            translateBoolWire p.1 (p.2.1.2.getD 1 0)]))
        (encPair encUnary (encPair Boolean.encGate encUnary)) encIntArithGate :=
      (const ArithOp.mul).prod (cons' ha (cons' hb (const [])))
    have hmul_neg_a : ComputableInPolyTime
        (fun p : ℕ × ((Boolean.Op × List ℕ) × ℕ) =>
          (ArithOp.mul, [p.1 + 1, translateBoolWire p.1 (p.2.1.2.getD 0 0)]))
        (encPair encUnary (encPair Boolean.encGate encUnary)) encIntArithGate :=
      (const ArithOp.mul).prod (cons' hn1 (cons' ha (const [])))
    have hadd_not : ComputableInPolyTime
        (fun p : ℕ × ((Boolean.Op × List ℕ) × ℕ) =>
          (ArithOp.add, [p.1, p.1 + 2 + 4 * p.2.2 + 2]))
        (encPair encUnary (encPair Boolean.encGate encUnary)) encIntArithGate :=
      (const ArithOp.add).prod (cons' hn' (cons' (binary_add' hbase (const 2)) (const [])))
    have hmul_or : ComputableInPolyTime
        (fun p : ℕ × ((Boolean.Op × List ℕ) × ℕ) =>
          (ArithOp.mul, [p.1 + 1, p.1 + 2 + 4 * p.2.2 + 1]))
        (encPair encUnary (encPair Boolean.encGate encUnary)) encIntArithGate :=
      (const ArithOp.mul).prod (cons' hn1 (cons' (binary_add' hbase (const 1)) (const [])))
    have hadd_or : ComputableInPolyTime
        (fun p : ℕ × ((Boolean.Op × List ℕ) × ℕ) =>
          (ArithOp.add, [p.1 + 2 + 4 * p.2.2, p.1 + 2 + 4 * p.2.2 + 2]))
        (encPair encUnary (encPair Boolean.encGate encUnary)) encIntArithGate :=
      (const ArithOp.add).prod (cons' hbase (cons' (binary_add' hbase (const 2)) (const [])))
    have hop : ComputableInPolyTime
        (fun p : ℕ × ((Boolean.Op × List ℕ) × ℕ) => p.2.1.1)
        (encPair encUnary (encPair Boolean.encGate encUnary)) Boolean.encOp :=
      (snd encUnary (encPair Boolean.encGate encUnary)).fst'.fst'
    have hcf : ComputableInPolyTime
        (fun p : ℕ × ((Boolean.Op × List ℕ) × ℕ) => decide (p.2.1.1 = .const false))
        (encPair encUnary (encPair Boolean.encGate encUnary)) encBool :=
      (ComputableInPolyTime.of_finite (encIn := Boolean.encOp) (encOut := encBool)
        (fun op => decide (op = .const false))).comp hop
    have hct : ComputableInPolyTime
        (fun p : ℕ × ((Boolean.Op × List ℕ) × ℕ) => decide (p.2.1.1 = .const true))
        (encPair encUnary (encPair Boolean.encGate encUnary)) encBool :=
      (ComputableInPolyTime.of_finite (encIn := Boolean.encOp) (encOut := encBool)
        (fun op => decide (op = .const true))).comp hop
    have hnot : ComputableInPolyTime
        (fun p : ℕ × ((Boolean.Op × List ℕ) × ℕ) => decide (p.2.1.1 = .not))
        (encPair encUnary (encPair Boolean.encGate encUnary)) encBool :=
      (ComputableInPolyTime.of_finite (encIn := Boolean.encOp) (encOut := encBool)
        (fun op => decide (op = .not))).comp hop
    have hand : ComputableInPolyTime
        (fun p : ℕ × ((Boolean.Op × List ℕ) × ℕ) => decide (p.2.1.1 = .and))
        (encPair encUnary (encPair Boolean.encGate encUnary)) encBool :=
      (ComputableInPolyTime.of_finite (encIn := Boolean.encOp) (encOut := encBool)
        (fun op => decide (op = .and))).comp hop
    have hb_cf := cons' hconst0 (cons' hconst0 (cons' hconst0 (cons' hconst0 (const []))))
    have hb_ct := cons' hconst0 (cons' hconst0 (cons' hconst0 (cons' hconst1 (const []))))
    have hb_not := cons' hconst0 (cons' hconst0 (cons' hmul_neg_a (cons' hadd_not (const []))))
    have hb_and := cons' hconst0 (cons' hconst0 (cons' hconst0 (cons' hmul_ab (const []))))
    have hb_or := cons' hadd_ab (cons' hmul_ab (cons' hmul_or (cons' hadd_or (const []))))
    refine (hcf.ite' hb_cf (hct.ite' hb_ct (hnot.ite' hb_not (hand.ite' hb_and hb_or)))).of_enc_eq
      fun p => ?_
    rcases p with ⟨n', ⟨op, args⟩, k'⟩
    cases op with
    | const b => cases b <;> rfl
    | not => rfl
    | and => rfl
    | or => rfl
  have hzip : ComputableInPolyTime (fun a => (code a).1.zipIdx)
      encIn (encList (encPair Boolean.encGate encUnary)) :=
    (ComputableInPolyTime.zipIdx Boolean.encGate).comp hcode.fst'
  have hflat : ComputableInPolyTime
      (fun a => ((code a).1.zipIdx.flatMap fun p => translateBoolGate (n a) p.2 p.1))
      encIn (encList encIntArithGate) :=
    (ComputableInPolyTime.flatten encIntArithGate).comp
      (mapWith hgate hn hzip)
  have hgates' : ComputableInPolyTime
      (fun a => [(.const (1 : ℤ), []), (.const (-1), [])] ++
        ((code a).1.zipIdx.flatMap fun p => translateBoolGate (n a) p.2 p.1))
      encIn (encList encIntArithGate) :=
    listAppend' (const _) hflat
  have houts : ComputableInPolyTime
      (fun a => (code a).2.map (translateBoolWire (n a))) encIn (encList encNat) :=
    mapWith hwire hn hcode.snd'
  exact hgates'.prod houts

/-! ### 6. Non-Vacuity Witnesses -/

example : IsTractable (ofBooleanCircuit (Circuit.id Boolean.signature 2)) :=
  isTractable_ofBooleanCircuit _

example : ¬ IsTractable (iteratedSquaringCircuit 4) :=
  not_isTractable_iteratedSquaringCircuit le_rfl

end PaperLib.Computability.Circuit.Arithmetic
