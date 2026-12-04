/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import PaperLib.Computability.Complexity.ConstantFreeBSS

import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symbolic Rational Straight-Line Programs and PosSLP Sign Queries

This module provides exact rational-number arithmetic over a shared growing list of constant-free
integer straight-line program gates (`GateList`) together with polynomial-time oracle routines
against `encIntSLP '' PosSLP` for deciding wire positivity (`queryPosWire`) and rational sign
classification (`signQuery`), as well as symbolic rational evaluation of constant-free BSS write
operations (`evalSymOp`).

## Main definitions

* `PaperLib.Computability.RatWire`, `PaperLib.Computability.GateList`,
  `PaperLib.Computability.RawOp`: wire-pair rational representations, raw constant-free gate lists,
  and encoded write operations.
* `PaperLib.Computability.evalZCode`, `PaperLib.Computability.optRatVal`,
  `PaperLib.Computability.initGates`: integer trace and real rational semantics of gate lists.
* `PaperLib.Computability.queryPosWire`, `PaperLib.Computability.signQuery`: polynomial-time
  `PosSLP` oracle subroutines for wire positivity and rational sign determination.
* `PaperLib.Computability.encodeBSSOp`, `PaperLib.Computability.evalSymOp`: polynomial-time
  symbolic rational evaluation of constant-free BSS arithmetic operations.
* `PaperLib.Computability.CellLogEntry`, `PaperLib.Computability.lookupCell`,
  `PaperLib.Computability.queryWorkSigns`: sparse tape cell logs and batch `PosSLP` sign queries.

## Main results

* `PaperLib.Computability.interpret_queryPosWire`,
  `PaperLib.Computability.isOraclePPTOn_queryPosWire`: correctness and oracle-PPT certificate for
  wire positivity queries.
* `PaperLib.Computability.interpret_signQuery`,
  `PaperLib.Computability.isOraclePPTOn_signQuery`: correctness and oracle-PPT certificate for
  rational sign queries.
* `PaperLib.Computability.computableInPolyTime_evalSymOp`,
  `PaperLib.Computability.evalSymOp_wf`, `PaperLib.Computability.evalSymOp_spec`: polynomial-time
  computability, gate-list well-formedness, and exact real semantics of `evalSymOp`.
* `PaperLib.Computability.computableInPolyTime_lookupCell`,
  `PaperLib.Computability.getD_interpret_queryWorkSigns`,
  `PaperLib.Computability.isOraclePPTOn_queryWorkSigns`: sparse cell lookup and batch work-tape
  sign queries.

## References

* E. Allender, P. Bürgisser, J. Kjeldgaard-Pedersen, and P. B. Miltersen (2009), *On the complexity
  of numerical analysis*, SIAM Journal on Computing 38(5):1987–2006, Proposition 1.1,
  `doi:10.1137/070697926`.
-/

public section

namespace PaperLib.Computability

open Cslib Cslib.Circuits Cslib.Complexity Cslib.Probability
open Turing Turing.MultiTapeTM

/-! ### Wire-pair rational representations and gate-list semantics -/

/-- A numerator-denominator pair `(numWire, denWire)` referencing wires of a shared `GateList`. -/
abbrev RatWire : Type := ℕ × ℕ

/-- A raw list of constant-free straight-line program gates (`(op, argWires)`). -/
abbrev GateList : Type := List (ConstFreeOp × List ℕ)

/-- Flat natural-number encoding `(tag, (j₁, j₂))` of a constant-free BSS write operation. -/
abbrev RawOp : Type := ℕ × (ℕ × ℕ)

private def cellSignEquiv : CellSign ≃ Bool × Bool where
  toFun
    | .blank => (false, false)
    | .neg => (false, true)
    | .zero => (true, false)
    | .pos => (true, true)
  invFun
    | (false, false) => .blank
    | (false, true) => .neg
    | (true, false) => .zero
    | (true, true) => .pos
  left_inv s := by cases s <;> rfl
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl

/-- Binary encoding of `CellSign`. -/
def encCellSign : CellSign ↪ List Bool :=
  cellSignEquiv.toEmbedding.trans (encPair encBool encBool)

/-- Binary encoding of `RatWire`. -/
@[expose] def encRatWire : RatWire ↪ List Bool :=
  encPair encNat encNat

/-- Binary encoding length of a `RatWire` pair. -/
theorem length_encRatWire (ab : RatWire) :
    (encRatWire ab).length = 2 * (encNat ab.1).length + 1 + (encNat ab.2).length :=
  length_encPair ab

/-- Binary encoding of `GateList`. -/
@[expose] def encGateList : GateList ↪ List Bool :=
  encList (Circuit.encGate encConstFreeOp)

/-- Binary encoding of `RawOp`. -/
@[expose] def encRawOp : RawOp ↪ List Bool :=
  encPair encNat (encPair encNat encNat)

/-- Integer wire-value trace of a variable-free `GateList`. -/
def evalZCode (gates : GateList) : List ℤ :=
  Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 [] gates

/-- Real rational value represented by an `Option RatWire` over `gates`. -/
noncomputable def optRatVal (gates : GateList) (o : Option RatWire) : Option ℝ :=
  o.map fun ab ↦ ((evalZCode gates).getD ab.1 0 : ℝ) / ((evalZCode gates).getD ab.2 0 : ℝ)

/-- `optRatVal` maps `none` to `none`. -/
@[simp]
theorem optRatVal_none (gates : GateList) : optRatVal gates none = none := by
  unfold optRatVal; rfl

/-- `optRatVal` maps `some ab` to the quotient of wire values in `ℝ`. -/
theorem optRatVal_some (gates : GateList) (ab : RatWire) :
    optRatVal gates (some ab) =
      some (((evalZCode gates).getD ab.1 0 : ℝ) / ((evalZCode gates).getD ab.2 0 : ℝ)) := by
  unfold optRatVal; rfl

/-- `evalZCode gates` has length `gates.length`. -/
@[simp]
theorem length_evalZCode (gates : GateList) : (evalZCode gates).length = gates.length := by
  unfold evalZCode; simp

private lemma evalZCode_append_singleton (gates : GateList) (g : ConstFreeOp × List ℕ) :
    evalZCode (gates ++ [g]) = evalZCode gates ++
      [constFreeInterpretation ℤ g.1 fun a ↦
        g.2[a.val]?.elim 0 ((evalZCode gates).getD · 0)] :=
  Cslib.Circuits.evalCode_append_singleton _ _ _ _ _

/-- Appending an addition gate extends `evalZCode` by the wire sum. -/
theorem evalZCode_push_add (gates : GateList) (u v : ℕ) :
    evalZCode (gates ++ [(.add, [u, v])]) =
      evalZCode gates ++ [(evalZCode gates).getD u 0 + (evalZCode gates).getD v 0] :=
  evalZCode_append_singleton _ _

/-- Appending a subtraction gate extends `evalZCode` by the wire difference. -/
theorem evalZCode_push_sub (gates : GateList) (u v : ℕ) :
    evalZCode (gates ++ [(.sub, [u, v])]) =
      evalZCode gates ++ [(evalZCode gates).getD u 0 - (evalZCode gates).getD v 0] :=
  evalZCode_append_singleton _ _

/-- Appending a multiplication gate extends `evalZCode` by the wire product. -/
theorem evalZCode_push_mul (gates : GateList) (u v : ℕ) :
    evalZCode (gates ++ [(.mul, [u, v])]) =
      evalZCode gates ++ [(evalZCode gates).getD u 0 * (evalZCode gates).getD v 0] :=
  evalZCode_append_singleton _ _

/-- Appending extra gates leaves all earlier wire values unchanged. -/
theorem getD_evalZCode_append_of_lt {gates ext : GateList} {w : ℕ} (hw : w < gates.length) :
    (evalZCode (gates ++ ext)).getD w 0 = (evalZCode gates).getD w 0 := by
  unfold evalZCode
  rw [Cslib.Circuits.evalCode_append]
  exact Cslib.Circuits.getD_evalCode_of_lt _ _ _ _ (by simpa using hw)

/-- Appending extra gates leaves `optRatVal` unchanged on in-range wire pairs. -/
theorem optRatVal_append {gates ext : GateList} {o : Option RatWire}
    (ho : ∀ ab, o = some ab → ab.1 < gates.length ∧ ab.2 < gates.length) :
    optRatVal (gates ++ ext) o = optRatVal gates o := by
  rcases o with _ | ab
  · rw [optRatVal_none, optRatVal_none]
  · obtain ⟨h1, h2⟩ := ho ab rfl
    rw [optRatVal_some, optRatVal_some, getD_evalZCode_append_of_lt h1,
      getD_evalZCode_append_of_lt h2]

/-- Appending a valid binary gate preserves `Program.IsCodeFrom`. -/
theorem isCodeFrom_push_bin {op : ConstFreeOp} (har : op.arity = 2) (u v : ℕ)
    {gates : GateList} (hc : Program.IsCodeFrom constFreeSignature 0 0 gates)
    (hu : u < gates.length) (hv : v < gates.length) :
    Program.IsCodeFrom constFreeSignature 0 0 (gates ++ [(op, [u, v])]) := by
  rw [Program.isCodeFrom_append]
  refine ⟨hc, ⟨har.symm, ?_⟩, trivial⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> omega

/-- Initial two-gate program `[(.one, []), (.sub, [0, 0])]` providing `1` at wire `0` and `0` at
wire `1`. -/
def initGates : GateList := [(.one, []), (.sub, [0, 0])]

/-- `initGates` has length `2`. -/
@[simp]
theorem length_initGates : initGates.length = 2 := by
  unfold initGates; rfl

/-- `initGates` is a valid variable-free straight-line program gate list. -/
theorem isCodeFrom_initGates : Program.IsCodeFrom constFreeSignature 0 0 initGates := by
  have h1 : Program.IsCodeFrom constFreeSignature 0 0 [(.one, [])] :=
    ⟨⟨rfl, fun _ hi ↦ by simp at hi⟩, trivial⟩
  exact isCodeFrom_push_bin (op := .sub) rfl 0 0 h1 (by decide) (by decide)

/-- `evalZCode initGates = [1, 0]`. -/
theorem evalZCode_initGates : evalZCode initGates = [1, 0] := by
  have h0 : evalZCode [] = [] := rfl
  have h1 : evalZCode [(.one, [])] = [1] := by
    have ha := evalZCode_append_singleton [] (.one, [])
    rw [List.nil_append, h0, List.nil_append] at ha
    exact ha
  have h2 : initGates = [(.one, [])] ++ [(.sub, [0, 0])] := rfl
  rw [h2, evalZCode_push_sub, h1]
  rfl

/-! ### `PosSLP` wire positivity and rational sign queries -/

/-- Query the `PosSLP` oracle for whether wire `outW` of `gates` evaluates to a strictly positive
integer. -/
def queryPosWire (gates : GateList) (outW : ℕ) : WordQueryComp Unit Bool :=
  queryBit (Circuit.encCode encConstFreeOp (gates, [outW]))

/-- Against `encIntSLP '' PosSLP`, `queryPosWire gates outW` decides `0 < (evalZCode gates)[outW]`.
-/
theorem interpret_queryPosWire {gates : GateList} {outW : ℕ}
    (hc : Program.IsCodeFrom constFreeSignature 0 0 gates) (hout : outW < gates.length) :
    OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
      (queryPosWire gates outW) = decide (0 < (evalZCode gates).getD outW 0) := by
  rw [queryPosWire, interpret_queryBit]
  have his : (Circuit.ofCode (σ := constFreeSignature) 0 1 (gates, [outW])).isSome := by
    rw [Circuit.isSome_ofCode_iff]
    refine ⟨hc, rfl, fun w hw ↦ ?_⟩
    simp only [List.mem_singleton] at hw
    subst hw
    simpa using hout
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp his
  have hPcode : P.code = (gates, [outW]) := Circuit.code_of_ofCode_eq_some hP
  have henc : Circuit.encCode encConstFreeOp (gates, [outW]) = encIntSLP P := by
    rw [← hPcode]; rfl
  have hmem_iff : Circuit.encCode encConstFreeOp (gates, [outW]) ∈ encIntSLP '' PosSLP ↔
      P ∈ PosSLP := by
    rw [henc]
    exact ⟨fun ⟨Q, hQ, hEQ⟩ ↦ encIntSLP.injective hEQ ▸ hQ, fun h ↦ ⟨P, h, rfl⟩⟩
  have hout_eq : (P.outputs 0).toNat = outW := by
    have h2 : P.code.2 = [outW] := congrArg Prod.snd hPcode
    have hget : P.code.2.getD 0 0 = (P.outputs 0).toNat := by
      simp [Circuit.code, List.getD_eq_getElem?_getD]
    rw [← hget, h2]; rfl
  have hval : intSLPVal P = (evalZCode gates).getD outW 0 := by
    change P.eval (constFreeInterpretation ℤ) Fin.elim0 0 = _
    rw [Circuit.eval_eq_getD P (constFreeInterpretation ℤ) 0 Fin.elim0 0, hout_eq]
    have h1 : P.code.1 = gates := congrArg Prod.fst hPcode
    rw [h1]; rfl
  rw [decide_eq_decide, hmem_iff, mem_PosSLP_iff, hval]

/-- `queryPosWire` is strict oracle PPT. -/
theorem isOraclePPTOn_queryPosWire :
    IsOraclePPTOn (encPair encGateList encNat) encBool
      (fun p : GateList × ℕ ↦
        OracleComp.interpret ProbOracleComp.query (queryPosWire p.1 p.2)) := by
  open ComputableInPolyTime in
  have hcode : ComputableInPolyTime (fun p : GateList × ℕ ↦ (p.1, [p.2]))
      (encPair encGateList encNat) (Circuit.encCode encConstFreeOp) :=
    (fst encGateList encNat).prod ((snd encGateList encNat).cons' (const []))
  exact isOraclePPTOn_queryBit (encoding_comp hcode)

private def signQueryPair (gates : GateList) (ab : RatWire) : WordQueryComp Unit CellSign := do
  let s := gates.length
  let gPos := gates ++ [(.mul, [ab.1, ab.2])]
  let gNeg := gPos ++ [(.sub, [1, s])]
  let bPos ← queryPosWire gPos s
  let bNeg ← queryPosWire gNeg (s + 1)
  pure (if bPos then .pos else if bNeg then .neg else .zero)

/-- Determine the `CellSign` of an optional rational wire pair `(a, b)` over `gates` using at most
two queries to `PosSLP` (`a * b > 0` and `0 - a * b > 0`). -/
def signQuery (gates : GateList) (nd : Option RatWire) : WordQueryComp Unit CellSign :=
  if nd.isSome then signQueryPair gates (nd.getD (0, 0)) else pure .blank

/-- Against `encIntSLP '' PosSLP`, `signQuery` returns the exact `cellSign` of `optRatVal`. -/
theorem interpret_signQuery {gates : GateList}
    (hc : Program.IsCodeFrom constFreeSignature 0 0 gates)
    (hlen : 2 ≤ gates.length) (h1 : (evalZCode gates).getD 1 0 = 0)
    {nd : Option RatWire}
    (hnd : ∀ ab, nd = some ab → ab.1 < gates.length ∧ ab.2 < gates.length ∧
      (evalZCode gates).getD ab.2 0 ≠ 0) :
    OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
      (signQuery gates nd) = cellSign (optRatVal gates nd) := by
  rcases nd with _ | ⟨a, b⟩
  · unfold signQuery
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure,
      optRatVal_none, cellSign_none]
    rfl
  · obtain ⟨ha, hb, hb0⟩ := hnd (a, b) rfl
    set s := gates.length
    set gPos := gates ++ [(.mul, [a, b])]
    set gNeg := gPos ++ [(.sub, [1, s])]
    have hcPos : Program.IsCodeFrom constFreeSignature 0 0 gPos :=
      isCodeFrom_push_bin (op := .mul) rfl a b hc ha hb
    have hlenPos : gPos.length = s + 1 := by simp [gPos, s]
    have hcNeg : Program.IsCodeFrom constFreeSignature 0 0 gNeg :=
      isCodeFrom_push_bin (op := .sub) rfl 1 s hcPos (by omega) (by omega)
    have hlenNeg : gNeg.length = s + 2 := by simp [gNeg, hlenPos]
    have hevPos : evalZCode gPos = evalZCode gates ++
        [(evalZCode gates).getD a 0 * (evalZCode gates).getD b 0] :=
      evalZCode_push_mul gates a b
    have hvalPos : (evalZCode gPos).getD s 0 =
        (evalZCode gates).getD a 0 * (evalZCode gates).getD b 0 := by
      rw [hevPos, List.getD_append_right _ _ _ _ (by rw [length_evalZCode]), length_evalZCode,
        Nat.sub_self, List.getD_cons_zero]
    have hval1 : (evalZCode gPos).getD 1 0 = 0 := by
      rw [getD_evalZCode_append_of_lt (by omega), h1]
    have hevNeg : evalZCode gNeg = evalZCode gPos ++
        [0 - (evalZCode gates).getD a 0 * (evalZCode gates).getD b 0] := by
      rw [evalZCode_push_sub, hval1, hvalPos]
    have hvalNeg : (evalZCode gNeg).getD (s + 1) 0 =
        0 - (evalZCode gates).getD a 0 * (evalZCode gates).getD b 0 := by
      rw [hevNeg, List.getD_append_right _ _ _ _ (by rw [length_evalZCode, hlenPos]),
        length_evalZCode, hlenPos, Nat.sub_self, List.getD_cons_zero]
    change OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
      (signQueryPair gates (a, b)) = cellSign (optRatVal gates (some (a, b)))
    rw [optRatVal_some]
    set bPos : Bool := OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
      (queryPosWire gPos s)
    set bNeg : Bool := OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
      (queryPosWire gNeg (s + 1))
    have hqPos : bPos = decide (0 < (evalZCode gates).getD a 0 * (evalZCode gates).getD b 0) := by
      rw [← hvalPos]
      exact interpret_queryPosWire (outW := s) hcPos (by omega)
    have hqNeg : bNeg =
        decide (0 < 0 - (evalZCode gates).getD a 0 * (evalZCode gates).getD b 0) := by
      rw [← hvalNeg]
      exact interpret_queryPosWire (outW := s + 1) hcNeg (by omega)
    have hres_eq : OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
        (signQueryPair gates (a, b)) =
        if bPos then .pos else if bNeg then .neg else .zero := by
      simp only [signQueryPair, OracleComp.interpret_bind, OracleComp.interpret_pure]; rfl
    rw [hres_eq, hqPos, hqNeg]
    set x : ℤ := (evalZCode gates).getD a 0
    set y : ℤ := (evalZCode gates).getD b 0
    have hpos_iff : 0 < x * y ↔ 0 < (x : ℝ) / (y : ℝ) := by
      have : (0 : ℝ) < (x : ℝ) * (y : ℝ) ↔ 0 < (x : ℝ) / (y : ℝ) := by
        rw [div_pos_iff, mul_pos_iff]
      rw [← this]; exact_mod_cast Iff.rfl
    have hneg_iff : 0 < 0 - x * y ↔ (x : ℝ) / (y : ℝ) < 0 := by
      have : (x : ℝ) * (y : ℝ) < 0 ↔ (x : ℝ) / (y : ℝ) < 0 := by
        rw [div_neg_iff, mul_neg_iff]
      rw [← this]
      have hz : 0 < 0 - x * y ↔ x * y < 0 := by omega
      rw [hz]; exact_mod_cast Iff.rfl
    by_cases hp : 0 < x * y
    · simp only [hp, decide_true, ↓reduceIte]
      exact (cellSign_some_of_pos (hpos_iff.mp hp)).symm
    · by_cases hn : 0 < 0 - x * y
      · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, hn, decide_true]
        exact (cellSign_some_of_neg (hneg_iff.mp hn)).symm
      · simp only [hp, hn, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hx0 : x = 0 := by
          have : x * y = 0 := by omega
          exact (mul_eq_zero.mp this).resolve_right hb0
        rw [hx0, Int.cast_zero, zero_div, cellSign_some_zero]

/-- `signQuery` is strict oracle PPT. -/
theorem isOraclePPTOn_signQuery :
    IsOraclePPTOn (encPair encGateList (encOption encRatWire)) encCellSign
      (fun p : GateList × Option RatWire ↦
        OracleComp.interpret ProbOracleComp.query (signQuery p.1 p.2)) := by
  open ComputableInPolyTime in
  have hpair : IsOraclePPTOn (encPair encGateList encRatWire) encCellSign
      (fun p : GateList × RatWire ↦
        OracleComp.interpret ProbOracleComp.query (signQueryPair p.1 p.2)) := by
    let encP := encPair encGateList encRatWire
    have hg := fst encGateList encRatWire
    have hab := snd encGateList encRatWire
    have hs := unary_to_binary.comp ((length_list (Circuit.encGate encConstFreeOp)).comp hg)
    have hmulGate : ComputableInPolyTime
        (fun p : GateList × RatWire ↦ (ConstFreeOp.mul, [p.2.1, p.2.2]))
        encP (Circuit.encGate encConstFreeOp) :=
      (const ConstFreeOp.mul).prod (hab.fst'.cons' (hab.snd'.cons' (const [])))
    have hgPos : ComputableInPolyTime
        (fun p : GateList × RatWire ↦ p.1 ++ [(.mul, [p.2.1, p.2.2])])
        encP encGateList :=
      listAppend' hg (hmulGate.cons' (const []))
    have hsubGate : ComputableInPolyTime
        (fun p : GateList × RatWire ↦ (ConstFreeOp.sub, [1, p.1.length]))
        encP (Circuit.encGate encConstFreeOp) :=
      (const ConstFreeOp.sub).prod ((const 1).cons' (hs.cons' (const [])))
    have hgNeg : ComputableInPolyTime
        (fun p : GateList × RatWire ↦
          (p.1 ++ [(.mul, [p.2.1, p.2.2])]) ++ [(.sub, [1, p.1.length])])
        encP encGateList :=
      listAppend' hgPos (hsubGate.cons' (const []))
    let g1 (p : GateList × RatWire) : GateList × ℕ :=
      (p.1 ++ [(.mul, [p.2.1, p.2.2])], p.1.length)
    let g2 (p : GateList × RatWire) : GateList × ℕ :=
      ((p.1 ++ [(.mul, [p.2.1, p.2.2])]) ++ [(.sub, [1, p.1.length])], p.1.length + 1)
    have hq1 : IsOraclePPTOn encP encBool
        (fun p ↦ OracleComp.interpret ProbOracleComp.query (queryPosWire (g1 p).1 (g1 p).2)) :=
      isOraclePPTOn_queryPosWire.preprocess (hgPos.prod hs)
    have harg2 : ComputableInPolyTime (fun q : (GateList × RatWire) × Bool ↦ g2 q.1)
        (encPair encP encBool) (encPair encGateList encNat) :=
      (hgNeg.prod (binary_add' hs (const 1))).comp (fst encP encBool)
    have hq2 : IsOraclePPTOn (encPair encP encBool) encBool
        (fun q ↦ OracleComp.interpret ProbOracleComp.query (queryPosWire (g2 q.1).1 (g2 q.1).2)) :=
      isOraclePPTOn_queryPosWire.preprocess harg2
    have hcomb : ComputableInPolyTime
        (fun q : ((GateList × RatWire) × Bool) × Bool ↦
          if q.1.2 then CellSign.pos else if q.2 then CellSign.neg else CellSign.zero)
        (encPair (encPair encP encBool) encBool) encCellSign := by
      have hb1 := (fst (encPair encP encBool) encBool).snd'
      have hb2 := snd (encPair encP encBool) encBool
      exact hb1.ite' (const CellSign.pos) (hb2.ite' (const CellSign.neg) (const CellSign.zero))
    have hstep2 := IsOraclePPTOn.map_with
      (f := fun (q : (GateList × RatWire) × Bool) (bNeg : Bool) ↦
        if q.2 then CellSign.pos else if bNeg then CellSign.neg else CellSign.zero)
      hq2 hcomb
    have hstep := IsOraclePPTOn.bind_with
      (second := fun (p : GateList × RatWire) (bPos : Bool) ↦
        (fun bNeg ↦
          if bPos then CellSign.pos else if bNeg then CellSign.neg else CellSign.zero) <$>
          OracleComp.interpret ProbOracleComp.query (queryPosWire (g2 p).1 (g2 p).2))
      hq1 hstep2
    have hstep_eq :
        (fun p : GateList × RatWire ↦
          OracleComp.interpret ProbOracleComp.query (signQueryPair p.1 p.2)) =
        (fun p : GateList × RatWire ↦ do
          let bPos ← OracleComp.interpret ProbOracleComp.query (queryPosWire (g1 p).1 (g1 p).2)
          (fun bNeg ↦
            if bPos then CellSign.pos else if bNeg then CellSign.neg else CellSign.zero) <$>
            OracleComp.interpret ProbOracleComp.query (queryPosWire (g2 p).1 (g2 p).2)) := by
      funext p
      simp only [signQueryPair, g1, g2, OracleComp.interpret_bind, OracleComp.interpret_pure,
        map_eq_pure_bind]
    rw [hstep_eq]
    exact hstep
  have hcond := IsOraclePPTOn.cond
    (optionIsSome (snd encGateList (encOption encRatWire)))
    (hpair.preprocess ((fst encGateList (encOption encRatWire)).prod
      (optionGetDWithInput (snd encGateList (encOption encRatWire)) (const (0, 0)))))
    (ComputableInPolyTime.const CellSign.blank).isOraclePPTOn
  have hcond_eq :
      (fun p : GateList × Option RatWire ↦
        OracleComp.interpret ProbOracleComp.query (signQuery p.1 p.2)) =
      (fun p : GateList × Option RatWire ↦
        if p.2.isSome then
          OracleComp.interpret ProbOracleComp.query (signQueryPair p.1 (p.2.getD (0, 0)))
        else pure CellSign.blank) := by
    funext p
    unfold signQuery
    by_cases h : p.2.isSome <;> simp [h]
  rw [hcond_eq]
  exact hcond

/-! ### Symbolic evaluation of constant-free BSS write operations -/

/-- Flat natural-number opcode encoding of a `BSSWriteOp k`. -/
def encodeBSSOp {k : ℕ} : BSSWriteOp k → RawOp
  | .keep => (0, (0, 0))
  | .blank => (1, (0, 0))
  | .zero => (2, (0, 0))
  | .one => (3, (0, 0))
  | .copyInput => (4, (0, 0))
  | .copyWork j => (5, (j.val, 0))
  | .add j₁ j₂ => (6, (j₁.val, j₂.val))
  | .sub j₁ j₂ => (7, (j₁.val, j₂.val))
  | .mul j₁ j₂ => (8, (j₁.val, j₂.val))
  | .div j₁ j₂ => (9, (j₁.val, j₂.val))

/-- Symbolically evaluate an encoded constant-free BSS write operation on wire-pair rationals,
appending at most `4` new gates to `gates`. -/
def evalSymOp (inpOpt : Option RatWire) (workOpts : List (Option RatWire))
    (sWorkList : List CellSign) (gates : GateList) (op : RawOp) :
    GateList × (Option (Option RatWire) × Bool) :=
  let s := gates.length
  let j₁ := op.2.1
  let j₂ := op.2.2
  if op.1 = 0 then (gates, (none, true))
  else if op.1 = 1 then (gates, (some none, true))
  else if op.1 = 2 then (gates, (some (some (1, 0)), true))
  else if op.1 = 3 then (gates, (some (some (0, 0)), true))
  else if op.1 = 4 then (gates, (some inpOpt, true))
  else if op.1 = 5 then (gates, (some (workOpts.getD j₁ none), true))
  else if op.1 = 6 then
    match workOpts.getD j₁ none, workOpts.getD j₂ none with
    | some ab₁, some ab₂ =>
      (gates ++ [(.mul, [ab₁.1, ab₂.2]), (.mul, [ab₂.1, ab₁.2]),
        (.add, [s, s + 1]), (.mul, [ab₁.2, ab₂.2])],
        (some (some (s + 2, s + 3)), true))
    | _, _ => (gates, (none, false))
  else if op.1 = 7 then
    match workOpts.getD j₁ none, workOpts.getD j₂ none with
    | some ab₁, some ab₂ =>
      (gates ++ [(.mul, [ab₁.1, ab₂.2]), (.mul, [ab₂.1, ab₁.2]),
        (.sub, [s, s + 1]), (.mul, [ab₁.2, ab₂.2])],
        (some (some (s + 2, s + 3)), true))
    | _, _ => (gates, (none, false))
  else if op.1 = 8 then
    match workOpts.getD j₁ none, workOpts.getD j₂ none with
    | some ab₁, some ab₂ =>
      (gates ++ [(.mul, [ab₁.1, ab₂.1]), (.mul, [ab₁.2, ab₂.2])],
        (some (some (s, s + 1)), true))
    | _, _ => (gates, (none, false))
  else
    match workOpts.getD j₁ none, workOpts.getD j₂ none with
    | some ab₁, some ab₂ =>
      if sWorkList.getD j₂ .blank = .zero then (gates, (none, false))
      else
        (gates ++ [(.mul, [ab₁.1, ab₂.2]), (.mul, [ab₁.2, ab₂.1])],
          (some (some (s, s + 1)), true))
    | _, _ => (gates, (none, false))

/-- `evalSymOp` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_evalSymOp :
    ComputableInPolyTime
      (fun q : ((Option RatWire × List (Option RatWire)) × (List CellSign × GateList)) × RawOp ↦
        evalSymOp q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair (encPair (encOption encRatWire) (encList (encOption encRatWire)))
          (encPair (encList encCellSign) encGateList)) encRawOp)
      (encPair encGateList (encPair (encOption (encOption encRatWire)) encBool)) := by
  open ComputableInPolyTime in
  let encL := encPair (encPair (encOption encRatWire) (encList (encOption encRatWire)))
    (encPair (encList encCellSign) encGateList)
  let encIn := encPair encL encRawOp
  have hL := fst encL encRawOp
  have hop := snd encL encRawOp
  have hinp := hL.fst'.fst'
  have hwk := hL.fst'.snd'
  have hsw := hL.snd'.fst'
  have hgates := hL.snd'.snd'
  have htag := hop.fst'
  have hj1 := hop.snd'.fst'
  have hj2 := hop.snd'.snd'
  have hs := unary_to_binary.comp ((length_list (Circuit.encGate encConstFreeOp)).comp hgates)
  have hs1 := binary_add' hs (const 1)
  have hs2 := binary_add' hs (const 2)
  have hs3 := binary_add' hs (const 3)
  have ho1 := listGetD_binary (encA := encOption encRatWire) none hwk hj1
  have ho2 := listGetD_binary (encA := encOption encRatWire) none hwk hj2
  have hab1 := optionGetDWithInput ho1 (const (0, 0))
  have hab2 := optionGetDWithInput ho2 (const (0, 0))
  let mkGate (opC : ConstFreeOp)
      (u v : (((Option RatWire × List (Option RatWire)) × (List CellSign × GateList)) × RawOp) → ℕ)
      (hu : ComputableInPolyTime u encIn encNat) (hv : ComputableInPolyTime v encIn encNat) :
      ComputableInPolyTime (fun q ↦ (opC, [u q, v q])) encIn (Circuit.encGate encConstFreeOp) :=
    (const opC).prod (hu.cons' (hv.cons' (const [])))
  have haddG := listAppend' hgates
    ((mkGate .mul _ _ hab1.fst' hab2.snd').cons'
      ((mkGate .mul _ _ hab2.fst' hab1.snd').cons'
        ((mkGate .add _ _ hs hs1).cons'
          ((mkGate .mul _ _ hab1.snd' hab2.snd').cons' (const [])))))
  have hsubG := listAppend' hgates
    ((mkGate .mul _ _ hab1.fst' hab2.snd').cons'
      ((mkGate .mul _ _ hab2.fst' hab1.snd').cons'
        ((mkGate .sub _ _ hs hs1).cons'
          ((mkGate .mul _ _ hab1.snd' hab2.snd').cons' (const [])))))
  have hmulG := listAppend' hgates
    ((mkGate .mul _ _ hab1.fst' hab2.fst').cons'
      ((mkGate .mul _ _ hab1.snd' hab2.snd').cons' (const [])))
  have hdivG := listAppend' hgates
    ((mkGate .mul _ _ hab1.fst' hab2.snd').cons'
      ((mkGate .mul _ _ hab1.snd' hab2.fst').cons' (const [])))
  have hs23 := (optionSome (encOption encRatWire)).comp
    ((optionSome encRatWire).comp (hs2.prod hs3))
  have hs01 := (optionSome (encOption encRatWire)).comp
    ((optionSome encRatWire).comp (hs.prod hs1))
  have hsw2 := listGetD_binary (encA := encCellSign) .blank hsw hj2
  have hdivZero := hsw2.decide_eq' (const CellSign.zero)
  let encOut := encPair encGateList (encPair (encOption (encOption encRatWire)) encBool)
  have hfail : ComputableInPolyTime
      (fun q ↦ (q.1.2.2, ((none : Option (Option RatWire)), false))) encIn encOut :=
    hgates.prod ((const (none : Option (Option RatWire))).prod (const false))
  have hboth := bool_and' (optionIsSome ho1) (optionIsSome ho2)
  have hdivRes := hboth.ite' (hdivZero.ite' hfail (hdivG.prod (hs01.prod (const true)))) hfail
  have hmulRes := (htag.decide_eq' (const 8)).ite'
    (hboth.ite' (hmulG.prod (hs01.prod (const true))) hfail) hdivRes
  have hsubRes := (htag.decide_eq' (const 7)).ite'
    (hboth.ite' (hsubG.prod (hs23.prod (const true))) hfail) hmulRes
  have haddRes := (htag.decide_eq' (const 6)).ite'
    (hboth.ite' (haddG.prod (hs23.prod (const true))) hfail) hsubRes
  have h5 := (htag.decide_eq' (const 5)).ite'
    (hgates.prod (((optionSome (encOption encRatWire)).comp ho1).prod (const true))) haddRes
  have h4 := (htag.decide_eq' (const 4)).ite'
    (hgates.prod (((optionSome (encOption encRatWire)).comp hinp).prod (const true))) h5
  have h3 := (htag.decide_eq' (const 3)).ite'
    (hgates.prod ((const (some (some (0, 0)))).prod (const true))) h4
  have h2 := (htag.decide_eq' (const 2)).ite'
    (hgates.prod ((const (some (some (1, 0)))).prod (const true))) h3
  have h1 := (htag.decide_eq' (const 1)).ite'
    (hgates.prod ((const (some (none : Option RatWire))).prod (const true))) h2
  have h0 := (htag.decide_eq' (const 0)).ite'
    (hgates.prod ((const (none : Option (Option RatWire))).prod (const true))) h1
  refine h0.of_enc_eq fun q ↦
    congrArg (encPair encGateList (encPair (encOption (encOption encRatWire)) encBool)) ?_
  unfold evalSymOp
  rcases q with ⟨⟨⟨inpOpt, workOpts⟩, ⟨sWorkList, gates⟩⟩, ⟨tag, ⟨j₁, j₂⟩⟩⟩
  dsimp only
  by_cases h0 : tag = 0
  · simp [h0]
  by_cases h1 : tag = 1
  · simp [h1]
  by_cases h2 : tag = 2
  · simp [h2]
  by_cases h3 : tag = 3
  · simp [h3]
  by_cases h4 : tag = 4
  · simp [h4]
  by_cases h5 : tag = 5
  · simp [h5]
  by_cases h6 : tag = 6
  · rcases workOpts.getD j₁ none with _ | ab₁ <;>
      rcases workOpts.getD j₂ none with _ | ab₂ <;> simp [h6]
  by_cases h7 : tag = 7
  · rcases workOpts.getD j₁ none with _ | ab₁ <;>
      rcases workOpts.getD j₂ none with _ | ab₂ <;> simp [h7]
  by_cases h8 : tag = 8
  · rcases workOpts.getD j₁ none with _ | ab₁ <;>
      rcases workOpts.getD j₂ none with _ | ab₂ <;> simp [h8]
  · rcases workOpts.getD j₁ none with _ | ab₁ <;>
      rcases workOpts.getD j₂ none with _ | ab₂ <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]

/-- `evalSymOp` preserves gate-list validity, appends at most `4` gates, and produces in-range
output wires. -/
theorem evalSymOp_wf {inpOpt : Option RatWire} {workOpts : List (Option RatWire)}
    {sWorkList : List CellSign} {gates : GateList} {op : RawOp}
    (hc : Program.IsCodeFrom constFreeSignature 0 0 gates)
    (hlen : 2 ≤ gates.length)
    (hinp : ∀ ab, inpOpt = some ab → ab.1 < gates.length ∧ ab.2 < gates.length)
    (hwk : ∀ o ∈ workOpts, ∀ ab, o = some ab → ab.1 < gates.length ∧ ab.2 < gates.length) :
    let res := evalSymOp inpOpt workOpts sWorkList gates op
    Program.IsCodeFrom constFreeSignature 0 0 res.1 ∧
      gates.length ≤ res.1.length ∧
      res.1.length ≤ gates.length + 4 ∧
      (∃ ext, res.1 = gates ++ ext) ∧
      (∀ wOpt, res.2.1 = some wOpt → ∀ ab, wOpt = some ab →
        ab.1 < res.1.length ∧ ab.2 < res.1.length) := by
  have hgetD (j : ℕ) : ∀ ab, workOpts.getD j none = some ab →
      ab.1 < gates.length ∧ ab.2 < gates.length := by
    intro ab hab
    rcases List.getD_mem_or workOpts j none with hmem | hnone
    · exact hwk _ hmem ab hab
    · rw [hnone] at hab; cases hab
  rcases op with ⟨tag, ⟨j₁, j₂⟩⟩
  unfold evalSymOp
  dsimp only
  by_cases ht0 : tag = 0
  · simp only [ht0, ↓reduceIte]
    exact ⟨hc, le_rfl, by omega, ⟨[], by simp⟩, fun _ h ↦ by cases h⟩
  by_cases ht1 : tag = 1
  · simp only [ht1, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨hc, le_rfl, by omega, ⟨[], by simp⟩, fun _ h ab hab ↦ by cases h; cases hab⟩
  by_cases ht2 : tag = 2
  · simp only [ht2, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨hc, le_rfl, by omega, ⟨[], by simp⟩, fun _ h ab hab ↦ by
      cases h; cases hab; exact ⟨by omega, by omega⟩⟩
  by_cases ht3 : tag = 3
  · simp only [ht3, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨hc, le_rfl, by omega, ⟨[], by simp⟩, fun _ h ab hab ↦ by
      cases h; cases hab; exact ⟨by omega, by omega⟩⟩
  by_cases ht4 : tag = 4
  · simp only [ht4, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨hc, le_rfl, by omega, ⟨[], by simp⟩, fun _ h ab hab ↦ by
      cases h; exact hinp ab hab⟩
  by_cases ht5 : tag = 5
  · simp only [ht5, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨hc, le_rfl, by omega, ⟨[], by simp⟩, fun _ h ab hab ↦ by
      cases h; exact hgetD j₁ ab hab⟩
  by_cases ht6 : tag = 6
  · simp only [ht6, Nat.reduceEqDiff, ↓reduceIte]
    rcases h1 : workOpts.getD j₁ none with _ | ab₁
    · dsimp only
      exact ⟨hc, le_rfl, by omega, ⟨[], by simp⟩, fun _ h ↦ by cases h⟩
    · rcases h2 : workOpts.getD j₂ none with _ | ab₂
      · dsimp only
        exact ⟨hc, le_rfl, by omega, ⟨[], by simp⟩, fun _ h ↦ by cases h⟩
      · dsimp only
        obtain ⟨ha1, hb1⟩ := hgetD j₁ ab₁ h1
        obtain ⟨ha2, hb2⟩ := hgetD j₂ ab₂ h2
        have c1 := isCodeFrom_push_bin (op := .mul) rfl ab₁.1 ab₂.2 hc ha1 hb2
        have c2 := isCodeFrom_push_bin (op := .mul) rfl ab₂.1 ab₁.2 c1
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
        have c3 := isCodeFrom_push_bin (op := .add) rfl gates.length (gates.length + 1) c2
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
        have c4 := isCodeFrom_push_bin (op := .mul) rfl ab₁.2 ab₂.2 c3
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at c4
        refine ⟨c4, by simp, by simp, ⟨_, rfl⟩, fun _ h ab hab ↦ ?_⟩
        cases h; cases hab; simp
  by_cases ht7 : tag = 7
  · simp only [ht7, Nat.reduceEqDiff, ↓reduceIte]
    rcases h1 : workOpts.getD j₁ none with _ | ab₁
    · dsimp only
      exact ⟨hc, le_rfl, by omega, ⟨[], by simp⟩, fun _ h ↦ by cases h⟩
    · rcases h2 : workOpts.getD j₂ none with _ | ab₂
      · dsimp only
        exact ⟨hc, le_rfl, by omega, ⟨[], by simp⟩, fun _ h ↦ by cases h⟩
      · dsimp only
        obtain ⟨ha1, hb1⟩ := hgetD j₁ ab₁ h1
        obtain ⟨ha2, hb2⟩ := hgetD j₂ ab₂ h2
        have c1 := isCodeFrom_push_bin (op := .mul) rfl ab₁.1 ab₂.2 hc ha1 hb2
        have c2 := isCodeFrom_push_bin (op := .mul) rfl ab₂.1 ab₁.2 c1
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
        have c3 := isCodeFrom_push_bin (op := .sub) rfl gates.length (gates.length + 1) c2
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
        have c4 := isCodeFrom_push_bin (op := .mul) rfl ab₁.2 ab₂.2 c3
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at c4
        refine ⟨c4, by simp, by simp, ⟨_, rfl⟩, fun _ h ab hab ↦ ?_⟩
        cases h; cases hab; simp
  by_cases ht8 : tag = 8
  · simp only [ht8, Nat.reduceEqDiff, ↓reduceIte]
    rcases h1 : workOpts.getD j₁ none with _ | ab₁
    · dsimp only
      exact ⟨hc, le_rfl, by omega, ⟨[], by simp⟩, fun _ h ↦ by cases h⟩
    · rcases h2 : workOpts.getD j₂ none with _ | ab₂
      · dsimp only
        exact ⟨hc, le_rfl, by omega, ⟨[], by simp⟩, fun _ h ↦ by cases h⟩
      · dsimp only
        obtain ⟨ha1, hb1⟩ := hgetD j₁ ab₁ h1
        obtain ⟨ha2, hb2⟩ := hgetD j₂ ab₂ h2
        have c1 := isCodeFrom_push_bin (op := .mul) rfl ab₁.1 ab₂.1 hc ha1 ha2
        have c2 := isCodeFrom_push_bin (op := .mul) rfl ab₁.2 ab₂.2 c1
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at c2
        refine ⟨c2, by simp, by simp, ⟨_, rfl⟩, fun _ h ab hab ↦ ?_⟩
        cases h; cases hab; simp
  · simp only [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ↓reduceIte]
    rcases h1 : workOpts.getD j₁ none with _ | ab₁
    · dsimp only
      exact ⟨hc, le_rfl, by omega, ⟨[], by simp⟩, fun _ h ↦ by cases h⟩
    · rcases h2 : workOpts.getD j₂ none with _ | ab₂
      · dsimp only
        exact ⟨hc, le_rfl, by omega, ⟨[], by simp⟩, fun _ h ↦ by cases h⟩
      · dsimp only
        by_cases hz : sWorkList.getD j₂ .blank = .zero
        · simp only [hz, ↓reduceIte]
          exact ⟨hc, le_rfl, by omega, ⟨[], by simp⟩, fun _ h ↦ by cases h⟩
        · simp only [hz, ↓reduceIte]
          obtain ⟨ha1, hb1⟩ := hgetD j₁ ab₁ h1
          obtain ⟨ha2, hb2⟩ := hgetD j₂ ab₂ h2
          have c1 := isCodeFrom_push_bin (op := .mul) rfl ab₁.1 ab₂.2 hc ha1 hb2
          have c2 := isCodeFrom_push_bin (op := .mul) rfl ab₁.2 ab₂.1 c1
            (by simp only [List.length_append, List.length_singleton]; omega)
            (by simp only [List.length_append, List.length_singleton]; omega)
          simp only [List.append_assoc, List.cons_append, List.nil_append] at c2
          refine ⟨c2, by simp, by simp, ⟨_, rfl⟩, fun _ h ab hab ↦ ?_⟩
          cases h; cases hab; simp

private lemma evalZCode_addSub_ext {op : ConstFreeOp} (hop : op = .add ∨ op = .sub)
    (gates : GateList) (ab₁ ab₂ : RatWire)
    (h12 : ab₁.2 < gates.length) (h21 : ab₂.1 < gates.length) (h22 : ab₂.2 < gates.length) :
    let s := gates.length
    let a₁ := (evalZCode gates).getD ab₁.1 0
    let b₁ := (evalZCode gates).getD ab₁.2 0
    let a₂ := (evalZCode gates).getD ab₂.1 0
    let b₂ := (evalZCode gates).getD ab₂.2 0
    let num := if op = .add then a₁ * b₂ + a₂ * b₁ else a₁ * b₂ - a₂ * b₁
    evalZCode (gates ++ [(.mul, [ab₁.1, ab₂.2]), (.mul, [ab₂.1, ab₁.2]),
      (op, [s, s + 1]), (.mul, [ab₁.2, ab₂.2])]) =
      evalZCode gates ++ [a₁ * b₂, a₂ * b₁, num, b₁ * b₂] := by
  dsimp only
  set s := gates.length
  let a₁ := (evalZCode gates).getD ab₁.1 0
  let b₁ := (evalZCode gates).getD ab₁.2 0
  let a₂ := (evalZCode gates).getD ab₂.1 0
  let b₂ := (evalZCode gates).getD ab₂.2 0
  have e1 : evalZCode (gates ++ [(.mul, [ab₁.1, ab₂.2])]) = evalZCode gates ++ [a₁ * b₂] :=
    evalZCode_push_mul gates ab₁.1 ab₂.2
  have e2 : evalZCode ((gates ++ [(.mul, [ab₁.1, ab₂.2])]) ++ [(.mul, [ab₂.1, ab₁.2])]) =
      evalZCode gates ++ [a₁ * b₂, a₂ * b₁] := by
    rw [evalZCode_push_mul, e1,
      List.getD_append _ _ _ _ (by rw [length_evalZCode]; exact h21),
      List.getD_append _ _ _ _ (by rw [length_evalZCode]; exact h12)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
  have e3 : evalZCode (((gates ++ [(.mul, [ab₁.1, ab₂.2])]) ++ [(.mul, [ab₂.1, ab₁.2])]) ++
      [(op, [s, s + 1])]) =
      evalZCode gates ++ [a₁ * b₂, a₂ * b₁,
        if op = .add then a₁ * b₂ + a₂ * b₁ else a₁ * b₂ - a₂ * b₁] := by
    have rs0 : (evalZCode gates ++ [a₁ * b₂, a₂ * b₁]).getD s 0 = a₁ * b₂ := by
      rw [List.getD_append_right _ _ _ _ (by rw [length_evalZCode]), length_evalZCode,
        Nat.sub_self, List.getD_cons_zero]
    have rs1 : (evalZCode gates ++ [a₁ * b₂, a₂ * b₁]).getD (s + 1) 0 = a₂ * b₁ := by
      rw [List.getD_append_right _ _ _ _ (by rw [length_evalZCode]; omega), length_evalZCode,
        show s + 1 - s = 1 by omega]; rfl
    rcases hop with rfl | rfl
    · rw [evalZCode_push_add, e2, rs0, rs1]
      simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
    · rw [evalZCode_push_sub, e2, rs0, rs1]
      simp only [reduceCtorEq, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
  have hext_eq : gates ++ [(.mul, [ab₁.1, ab₂.2]), (.mul, [ab₂.1, ab₁.2]),
      (op, [s, s + 1]), (.mul, [ab₁.2, ab₂.2])] =
      (((gates ++ [(.mul, [ab₁.1, ab₂.2])]) ++ [(.mul, [ab₂.1, ab₁.2])]) ++
        [(op, [s, s + 1])]) ++ [(.mul, [ab₁.2, ab₂.2])] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hext_eq, evalZCode_push_mul, e3,
    List.getD_append _ _ _ _ (by rw [length_evalZCode]; exact h12),
    List.getD_append _ _ _ _ (by rw [length_evalZCode]; exact h22)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl

/-- Exact real-number semantics of `evalSymOp` matching `evalBSSWriteOp`, while preserving nonzero
denominators. -/
theorem evalSymOp_spec {k : ℕ} {inpOpt : Option RatWire}
    {workOpts : List (Option RatWire)} {sWorkList : List CellSign} {gates : GateList}
    (op : BSSWriteOp k)
    (h0 : (evalZCode gates).getD 0 0 = 1) (h1 : (evalZCode gates).getD 1 0 = 0)
    (hwk : ∀ i : Fin k, ∀ ab, workOpts.getD i.val none = some ab →
      ab.1 < gates.length ∧ ab.2 < gates.length ∧ (evalZCode gates).getD ab.2 0 ≠ 0)
    (hinp : ∀ ab, inpOpt = some ab →
      ab.1 < gates.length ∧ ab.2 < gates.length ∧ (evalZCode gates).getD ab.2 0 ≠ 0)
    (hsw : ∀ i : Fin k, sWorkList.getD i.val .blank =
      cellSign (optRatVal gates (workOpts.getD i.val none))) :
    let res := evalSymOp inpOpt workOpts sWorkList gates (encodeBSSOp op)
    (res.2.1.map (optRatVal res.1), res.2.2) =
      evalBSSWriteOp (optRatVal gates inpOpt)
        (fun i : Fin k ↦ optRatVal gates (workOpts.getD i.val none)) op ∧
    (∀ wOpt, res.2.1 = some wOpt → ∀ ab, wOpt = some ab →
      (evalZCode res.1).getD ab.2 0 ≠ 0) := by
  have hlen_z : (evalZCode gates).length = gates.length := length_evalZCode gates
  dsimp only
  cases op with
  | keep => simp [encodeBSSOp, evalSymOp]
  | blank =>
    refine ⟨by simp [encodeBSSOp, evalSymOp], fun _ h ab hab ↦ by
      dsimp only [encodeBSSOp, evalSymOp] at h; cases h; cases hab⟩
  | zero =>
    simp only [encodeBSSOp, evalSymOp, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨?_, fun _ h ab hab ↦ by cases h; cases hab; rw [h0]; decide⟩
    rw [evalBSSWriteOp_zero, Option.map_some, optRatVal_some, h1, h0]
    simp
  | one =>
    simp only [encodeBSSOp, evalSymOp, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨?_, fun _ h ab hab ↦ by cases h; cases hab; rw [h0]; decide⟩
    rw [evalBSSWriteOp_one, Option.map_some, optRatVal_some, h0]
    simp
  | copyInput =>
    simp only [encodeBSSOp, evalSymOp, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨by simp, fun _ h ab hab ↦ by cases h; exact (hinp ab hab).2.2⟩
  | copyWork j =>
    simp only [encodeBSSOp, evalSymOp, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨by simp, fun _ h ab hab ↦ by cases h; exact (hwk j ab hab).2.2⟩
  | add j₁ j₂ =>
    rw [evalBSSWriteOp_add]
    simp only [encodeBSSOp, evalSymOp, Nat.reduceEqDiff, ↓reduceIte]
    rcases ho1 : workOpts.getD j₁.val none with _ | ab₁
    · simp
    · rcases ho2 : workOpts.getD j₂.val none with _ | ab₂
      · simp
      · dsimp only
        obtain ⟨ha1, hb1, hnz1⟩ := hwk j₁ ab₁ ho1
        obtain ⟨ha2, hb2, hnz2⟩ := hwk j₂ ab₂ ho2
        rw [optRatVal_some, optRatVal_some, Option.map_some, optRatVal_some]
        have hev := evalZCode_addSub_ext (Or.inl rfl) gates ab₁ ab₂ hb1 ha2 hb2
        dsimp only at hev
        set s := gates.length
        set ext := gates ++ [(.mul, [ab₁.1, ab₂.2]), (.mul, [ab₂.1, ab₁.2]),
          (.add, [s, s + 1]), (.mul, [ab₁.2, ab₂.2])]
        have g2 : (evalZCode ext).getD (s + 2) 0 =
            (evalZCode gates).getD ab₁.1 0 * (evalZCode gates).getD ab₂.2 0 +
            (evalZCode gates).getD ab₂.1 0 * (evalZCode gates).getD ab₁.2 0 := by
          rw [hev, List.getD_append_right _ _ _ _ (by omega), hlen_z,
            show s + 2 - s = 2 by omega]; rfl
        have g3 : (evalZCode ext).getD (s + 3) 0 =
            (evalZCode gates).getD ab₁.2 0 * (evalZCode gates).getD ab₂.2 0 := by
          rw [hev, List.getD_append_right _ _ _ _ (by omega), hlen_z,
            show s + 3 - s = 3 by omega]; rfl
        have hnz1R : ((evalZCode gates).getD ab₁.2 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hnz1
        have hnz2R : ((evalZCode gates).getD ab₂.2 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hnz2
        refine ⟨?_, fun _ h ab hab ↦ by cases h; cases hab; rw [g3]; exact mul_ne_zero hnz1 hnz2⟩
        rw [g2, g3]
        congr 3
        push_cast
        field_simp
  | sub j₁ j₂ =>
    rw [evalBSSWriteOp_sub]
    simp only [encodeBSSOp, evalSymOp, Nat.reduceEqDiff, ↓reduceIte]
    rcases ho1 : workOpts.getD j₁.val none with _ | ab₁
    · simp
    · rcases ho2 : workOpts.getD j₂.val none with _ | ab₂
      · simp
      · dsimp only
        obtain ⟨ha1, hb1, hnz1⟩ := hwk j₁ ab₁ ho1
        obtain ⟨ha2, hb2, hnz2⟩ := hwk j₂ ab₂ ho2
        rw [optRatVal_some, optRatVal_some, Option.map_some, optRatVal_some]
        have hev := evalZCode_addSub_ext (Or.inr rfl) gates ab₁ ab₂ hb1 ha2 hb2
        dsimp only at hev
        set s := gates.length
        set ext := gates ++ [(.mul, [ab₁.1, ab₂.2]), (.mul, [ab₂.1, ab₁.2]),
          (.sub, [s, s + 1]), (.mul, [ab₁.2, ab₂.2])]
        have g2 : (evalZCode ext).getD (s + 2) 0 =
            (evalZCode gates).getD ab₁.1 0 * (evalZCode gates).getD ab₂.2 0 -
            (evalZCode gates).getD ab₂.1 0 * (evalZCode gates).getD ab₁.2 0 := by
          rw [hev, List.getD_append_right _ _ _ _ (by omega), hlen_z,
            show s + 2 - s = 2 by omega]; rfl
        have g3 : (evalZCode ext).getD (s + 3) 0 =
            (evalZCode gates).getD ab₁.2 0 * (evalZCode gates).getD ab₂.2 0 := by
          rw [hev, List.getD_append_right _ _ _ _ (by omega), hlen_z,
            show s + 3 - s = 3 by omega]; rfl
        have hnz1R : ((evalZCode gates).getD ab₁.2 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hnz1
        have hnz2R : ((evalZCode gates).getD ab₂.2 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hnz2
        refine ⟨?_, fun _ h ab hab ↦ by cases h; cases hab; rw [g3]; exact mul_ne_zero hnz1 hnz2⟩
        rw [g2, g3]
        congr 3
        push_cast
        field_simp
  | mul j₁ j₂ =>
    rw [evalBSSWriteOp_mul]
    simp only [encodeBSSOp, evalSymOp, Nat.reduceEqDiff, ↓reduceIte]
    rcases ho1 : workOpts.getD j₁.val none with _ | ab₁
    · simp
    · rcases ho2 : workOpts.getD j₂.val none with _ | ab₂
      · simp
      · dsimp only
        obtain ⟨ha1, hb1, hnz1⟩ := hwk j₁ ab₁ ho1
        obtain ⟨ha2, hb2, hnz2⟩ := hwk j₂ ab₂ ho2
        rw [optRatVal_some, optRatVal_some, Option.map_some, optRatVal_some]
        set s := gates.length
        set ext := gates ++ [(.mul, [ab₁.1, ab₂.1]), (.mul, [ab₁.2, ab₂.2])]
        have heq : ext = (gates ++ [(.mul, [ab₁.1, ab₂.1])]) ++ [(.mul, [ab₁.2, ab₂.2])] := by
          simp [ext]
        have hev : evalZCode ext =
            evalZCode gates ++
              [(evalZCode gates).getD ab₁.1 0 * (evalZCode gates).getD ab₂.1 0,
               (evalZCode gates).getD ab₁.2 0 * (evalZCode gates).getD ab₂.2 0] := by
          rw [heq, evalZCode_push_mul, evalZCode_push_mul,
            List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
          simp
        have g0 : (evalZCode ext).getD s 0 =
            (evalZCode gates).getD ab₁.1 0 * (evalZCode gates).getD ab₂.1 0 := by
          rw [hev, List.getD_append_right _ _ _ _ (by omega), hlen_z, Nat.sub_self]; rfl
        have g1 : (evalZCode ext).getD (s + 1) 0 =
            (evalZCode gates).getD ab₁.2 0 * (evalZCode gates).getD ab₂.2 0 := by
          rw [hev, List.getD_append_right _ _ _ _ (by omega), hlen_z,
            show s + 1 - s = 1 by omega]; rfl
        refine ⟨?_, fun _ h ab hab ↦ by cases h; cases hab; rw [g1]; exact mul_ne_zero hnz1 hnz2⟩
        rw [g0, g1]
        congr 3
        push_cast
        ring
  | div j₁ j₂ =>
    rw [evalBSSWriteOp_div]
    simp only [encodeBSSOp, evalSymOp, Nat.reduceEqDiff, ↓reduceIte]
    rcases ho1 : workOpts.getD j₁.val none with _ | ab₁
    · simp
    · rcases ho2 : workOpts.getD j₂.val none with _ | ab₂
      · simp
      · dsimp only
        obtain ⟨ha1, hb1, hnz1⟩ := hwk j₁ ab₁ ho1
        obtain ⟨ha2, hb2, hnz2⟩ := hwk j₂ ab₂ ho2
        have hsw2 := hsw j₂
        rw [ho2, optRatVal_some] at hsw2
        have hzero_iff : sWorkList.getD j₂.val .blank = .zero ↔
            ((evalZCode gates).getD ab₂.1 0 : ℝ) / ((evalZCode gates).getD ab₂.2 0 : ℝ) = 0 := by
          rw [hsw2, cellSign_some_eq_zero_iff]
        rw [optRatVal_some, optRatVal_some]
        by_cases hdiv0 : sWorkList.getD j₂.val .blank = .zero
        · have hq0 := hzero_iff.mp hdiv0
          simp only [hdiv0, hq0, ↓reduceIte]
          exact ⟨rfl, fun _ h ↦ by cases h⟩
        · have hqnz := mt hzero_iff.mpr hdiv0
          have ha2_nz : (evalZCode gates).getD ab₂.1 0 ≠ 0 := fun h0 ↦ by
            apply hqnz; rw [h0]; simp
          simp only [hdiv0, hqnz, ↓reduceIte, Option.map_some, optRatVal_some]
          set s := gates.length
          set ext := gates ++ [(.mul, [ab₁.1, ab₂.2]), (.mul, [ab₁.2, ab₂.1])]
          have heq : ext = (gates ++ [(.mul, [ab₁.1, ab₂.2])]) ++ [(.mul, [ab₁.2, ab₂.1])] := by
            simp [ext]
          have hev : evalZCode ext =
              evalZCode gates ++
                [(evalZCode gates).getD ab₁.1 0 * (evalZCode gates).getD ab₂.2 0,
                 (evalZCode gates).getD ab₁.2 0 * (evalZCode gates).getD ab₂.1 0] := by
            rw [heq, evalZCode_push_mul, evalZCode_push_mul,
              List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
            simp
          have g0 : (evalZCode ext).getD s 0 =
              (evalZCode gates).getD ab₁.1 0 * (evalZCode gates).getD ab₂.2 0 := by
            rw [hev, List.getD_append_right _ _ _ _ (by omega), hlen_z, Nat.sub_self]; rfl
          have g1 : (evalZCode ext).getD (s + 1) 0 =
              (evalZCode gates).getD ab₁.2 0 * (evalZCode gates).getD ab₂.1 0 := by
            rw [hev, List.getD_append_right _ _ _ _ (by omega), hlen_z,
              show s + 1 - s = 1 by omega]; rfl
          have hnz1R : ((evalZCode gates).getD ab₁.2 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hnz1
          have hnz2R : ((evalZCode gates).getD ab₂.2 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hnz2
          have ha2R : ((evalZCode gates).getD ab₂.1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha2_nz
          refine ⟨?_, fun _ h ab hab ↦ by
            cases h; cases hab; rw [g1]; exact mul_ne_zero hnz1 ha2_nz⟩
          rw [g0, g1]
          congr 3
          push_cast
          field_simp

/-! ### Sparse tape cell logs and batch work-head sign queries -/

/-- A sparse cell-log entry `((tapeIdx, cellPos), wireOpt)` recording a tape write. -/
abbrev CellLogEntry : Type := (ℕ × ℤ) × Option RatWire

/-- Binary encoding of `CellLogEntry`. -/
@[expose] def encCellLogEntry : CellLogEntry ↪ List Bool :=
  encPair (encPair encNat encIntBin) (encOption encRatWire)

/-- Binary encoding length of a `CellLogEntry`. -/
theorem length_encCellLogEntry (e : CellLogEntry) :
    (encCellLogEntry e).length =
      2 * (encPair encNat encIntBin e.1).length + 1 + (encOption encRatWire e.2).length :=
  length_encPair e

private def lookupCellAux (target : ℕ × ℤ) (acc : Option (Option RatWire))
    (e : CellLogEntry) : Option (Option RatWire) :=
  match acc with
  | some v => some v
  | none =>
    if decide (e.1.1 = target.1) && decide (e.1.2 = target.2) then some e.2 else none

/-- Look up the most recent recorded value at tape `i`, position `z` in a sparse `CellLogEntry`
log. -/
def lookupCell (cells : List CellLogEntry) (i : ℕ) (z : ℤ) : Option RatWire :=
  (cells.foldl (lookupCellAux (i, z)) none).getD none

private lemma foldl_lookupCellAux_some (target : ℕ × ℤ) (v : Option RatWire)
    (l : List CellLogEntry) :
    l.foldl (lookupCellAux target) (some v) = some v := by
  induction l with
  | nil => rfl
  | cons e es ih => simp [lookupCellAux, ih]

private lemma foldl_lookupCellAux_mem (target : ℕ × ℤ) (l : List CellLogEntry) :
    l.foldl (lookupCellAux target) none = none ∨
      ∃ e ∈ l, l.foldl (lookupCellAux target) none = some e.2 := by
  induction l with
  | nil => exact Or.inl rfl
  | cons e es ih =>
    rw [List.foldl_cons, lookupCellAux]
    split_ifs
    · exact Or.inr ⟨e, by simp, foldl_lookupCellAux_some target e.2 es⟩
    · rcases ih with h | ⟨e', he', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨e', by simp [he'], h⟩

/-- Looking up any cell in an empty log returns `none`. -/
@[simp]
theorem lookupCell_nil (i : ℕ) (z : ℤ) : lookupCell [] i z = none := by
  unfold lookupCell; rfl

/-- Prepending a cell-log entry shadows any previous value at the same `(tapeIdx, cellPos)`. -/
theorem lookupCell_cons (e : CellLogEntry) (cells : List CellLogEntry) (i : ℕ) (z : ℤ) :
    lookupCell (e :: cells) i z =
      if e.1.1 = i ∧ e.1.2 = z then e.2 else lookupCell cells i z := by
  unfold lookupCell
  rw [List.foldl_cons, lookupCellAux]
  by_cases h : e.1.1 = i ∧ e.1.2 = z
  · simp [h, foldl_lookupCellAux_some]
  · have hb : (decide (e.1.1 = i) && decide (e.1.2 = z)) = false := by
      cases h1 : decide (e.1.1 = i) <;> cases h2 : decide (e.1.2 = z) <;> simp_all
    simp [h, hb]

/-- Any non-`none` value returned by `lookupCell` comes from some entry in `cells`. -/
theorem lookupCell_mem_of_eq_some {cells : List CellLogEntry} {i : ℕ} {z : ℤ} {ab : RatWire}
    (h : lookupCell cells i z = some ab) :
    ∃ e ∈ cells, e.2 = some ab := by
  unfold lookupCell at h
  rcases foldl_lookupCellAux_mem (i, z) cells with hn | ⟨e, he, hn⟩
  · rw [hn] at h; cases h
  · rw [hn, Option.getD_some] at h
    exact ⟨e, he, h⟩

private lemma encOption_length_le {α : Type} (e : α ↪ List Bool) (o : Option α) :
    (encOption e o).length ≤ match o with | none => 1 | some a => (e a).length + 1 := by
  cases o <;> simp [encOption_none, encOption_some]

private lemma length_le_encList_of_mem {α : Type} (e : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (e a).length ≤ (encList e l).length := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | hxs
    · omega
    · have := ih hxs; omega

/-- `lookupCell` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_lookupCell :
    ComputableInPolyTime (fun p : List CellLogEntry × (ℕ × ℤ) ↦ lookupCell p.1 p.2.1 p.2.2)
      (encPair (encList encCellLogEntry) (encPair encNat encIntBin)) (encOption encRatWire) := by
  open ComputableInPolyTime in
  let encTarget := encPair encNat encIntBin
  let encAcc := encOption (encOption encRatWire)
  let encLeft := encPair encTarget encAcc
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℤ) × Option (Option RatWire)) × CellLogEntry ↦
        lookupCellAux q.1.1 q.1.2 q.2)
      (encPair encLeft encCellLogEntry) encAcc := by
    have htar := (fst encLeft encCellLogEntry).fst'
    have hacc := (fst encLeft encCellLogEntry).snd'
    have he := snd encLeft encCellLogEntry
    have heq1 := (he.fst'.fst').decide_eq' htar.fst'
    have heq2 := (he.fst'.snd').decide_eq' htar.snd'
    have hmatch := bool_and' heq1 heq2
    have hnoneBranch := hmatch.ite' ((optionSome (encOption encRatWire)).comp he.snd') (const none)
    have hres := (optionIsSome hacc).ite' hacc hnoneBranch
    refine hres.of_enc_eq fun q ↦ congrArg encAcc ?_
    rcases q with ⟨⟨tar, _ | v⟩, e⟩ <;> simp [lookupCellAux]
  have hfold : ComputableInPolyTime
      (fun p : List CellLogEntry × (ℕ × ℤ) ↦ p.1.foldl (lookupCellAux p.2) none)
      (encPair (encList encCellLogEntry) encTarget) encAcc := by
    refine foldlWith (snd (encList encCellLogEntry) encTarget)
      (fst (encList encCellLogEntry) encTarget) (const none) hstep
      (B := fun p ↦ (encPair (encList encCellLogEntry) encTarget p).length + 2)
      (PolyBounded.self.add (.const 2)) ?_
    intro p i hi
    rcases foldl_lookupCellAux_mem p.2 (p.1.take i) with h | ⟨e, he, h⟩
    · rw [h]; simp [encAcc, encOption_none]
    · rw [h]
      have he_mem : e ∈ p.1 := List.mem_of_mem_take he
      have h1 : (encOption encRatWire e.2).length ≤ (encCellLogEntry e).length :=
        length_le_encPair_right _ _ e
      have h2 : (encCellLogEntry e).length ≤ (encList encCellLogEntry p.1).length :=
        length_le_encList_of_mem encCellLogEntry he_mem
      have h3 : (encList encCellLogEntry p.1).length ≤
          (encPair (encList encCellLogEntry) encTarget p).length :=
        length_le_encPair_left _ _ p
      have h4 := encOption_length_le (encOption encRatWire) (some e.2)
      dsimp only [encAcc] at h4 ⊢
      omega
  exact optionGetDWithInput hfold (const none)

/-- Query the `PosSLP` oracle for the `CellSign` under each of the first `m` work-tape heads. -/
def queryWorkSigns :
    ℕ → List CellLogEntry → List ℤ → GateList → WordQueryComp Unit (List CellSign)
  | 0, _, _, _ => pure []
  | m + 1, cells, workPos, gates => do
    let rest ← queryWorkSigns m cells workPos gates
    let nd := lookupCell cells m (workPos.getD m 0)
    let sg ← signQuery gates nd
    pure (rest ++ [sg])

/-- `queryWorkSigns m` always returns a list of length `m`. -/
theorem length_interpret_queryWorkSigns (A : Set (List Bool)) (m : ℕ)
    (cells : List CellLogEntry) (workPos : List ℤ) (gates : GateList) :
    (OracleComp.interpret (m := Id) (languageOracle A)
      (queryWorkSigns m cells workPos gates)).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    set rest : List CellSign := OracleComp.interpret (m := Id) (languageOracle A)
      (queryWorkSigns m cells workPos gates)
    set sg : CellSign := OracleComp.interpret (m := Id) (languageOracle A)
      (signQuery gates (lookupCell cells m (workPos.getD m 0)))
    have hstep : OracleComp.interpret (m := Id) (languageOracle A)
        (queryWorkSigns (m + 1) cells workPos gates) = rest ++ [sg] := by
      simp only [queryWorkSigns, OracleComp.interpret_bind, OracleComp.interpret_pure]; rfl
    rw [hstep, List.length_append, List.length_singleton, ih]

/-- Entry `i < m` of `queryWorkSigns m` matches the exact `cellSign` of tape `i`'s current cell. -/
theorem getD_interpret_queryWorkSigns {m : ℕ} {cells : List CellLogEntry}
    {workPos : List ℤ} {gates : GateList}
    (hc : Program.IsCodeFrom constFreeSignature 0 0 gates)
    (hlen : 2 ≤ gates.length) (h1 : (evalZCode gates).getD 1 0 = 0)
    (hnd : ∀ i < m, ∀ ab, lookupCell cells i (workPos.getD i 0) = some ab →
      ab.1 < gates.length ∧ ab.2 < gates.length ∧ (evalZCode gates).getD ab.2 0 ≠ 0)
    {i : ℕ} (hi : i < m) :
    (OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
      (queryWorkSigns m cells workPos gates)).getD i .blank =
      cellSign (optRatVal gates (lookupCell cells i (workPos.getD i 0))) := by
  induction m with
  | zero => omega
  | succ m ih =>
    set rest : List CellSign := OracleComp.interpret (m := Id)
      (languageOracle (encIntSLP '' PosSLP)) (queryWorkSigns m cells workPos gates)
    set sg : CellSign := OracleComp.interpret (m := Id)
      (languageOracle (encIntSLP '' PosSLP))
      (signQuery gates (lookupCell cells m (workPos.getD m 0)))
    have hstep : OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
        (queryWorkSigns (m + 1) cells workPos gates) = rest ++ [sg] := by
      simp only [queryWorkSigns, OracleComp.interpret_bind, OracleComp.interpret_pure]; rfl
    have hrest_len : rest.length = m :=
      length_interpret_queryWorkSigns (encIntSLP '' PosSLP) m cells workPos gates
    rw [hstep]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact ih (fun j hj ↦ hnd j (Nat.lt_succ_of_lt hj)) hlt
    · rw [List.getD_append_right _ _ _ _ (by omega), hrest_len, Nat.sub_self,
        List.getD_cons_zero]
      exact interpret_signQuery hc hlen h1 (hnd i (Nat.lt_succ_self i))

/-- `queryWorkSigns m` is strict oracle PPT. -/
theorem isOraclePPTOn_queryWorkSigns (m : ℕ) :
    IsOraclePPTOn (encPair (encList encCellLogEntry) (encPair (encList encIntBin) encGateList))
      (encList encCellSign)
      (fun p : List CellLogEntry × (List ℤ × GateList) ↦
        OracleComp.interpret ProbOracleComp.query (queryWorkSigns m p.1 p.2.1 p.2.2)) := by
  open ComputableInPolyTime in
  let encP := encPair (encList encCellLogEntry) (encPair (encList encIntBin) encGateList)
  induction m with
  | zero =>
    simpa [queryWorkSigns] using
      (ComputableInPolyTime.const ([] : List CellSign)).isOraclePPTOn
  | succ m ih =>
    have hcells := fst (encList encCellLogEntry) (encPair (encList encIntBin) encGateList)
    have hwp := (snd (encList encCellLogEntry) (encPair (encList encIntBin) encGateList)).fst'
    have hgates := (snd (encList encCellLogEntry) (encPair (encList encIntBin) encGateList)).snd'
    have hpos : ComputableInPolyTime (fun p : List CellLogEntry × (List ℤ × GateList) ↦
        p.2.1.getD m 0) encP encIntBin :=
      listGetDWithInput hwp (const m) 0
    have hnd := computableInPolyTime_lookupCell.comp (hcells.prod ((const m).prod hpos))
    have hsg := isOraclePPTOn_signQuery.preprocess
      ((hgates.prod hnd).comp (fst encP (encList encCellSign)))
    have happ : ComputableInPolyTime
        (fun q : ((List CellLogEntry × (List ℤ × GateList)) × List CellSign) × CellSign ↦
          q.1.2 ++ [q.2])
        (encPair (encPair encP (encList encCellSign)) encCellSign) (encList encCellSign) :=
      listAppend' (fst (encPair encP (encList encCellSign)) encCellSign).snd'
        ((snd (encPair encP (encList encCellSign)) encCellSign).cons' (const []))
    have hstep2 := IsOraclePPTOn.map_with
      (f := fun (q : (List CellLogEntry × (List ℤ × GateList)) × List CellSign) (sg : CellSign) ↦
        q.2 ++ [sg])
      hsg happ
    have hstep := IsOraclePPTOn.bind_with
      (second := fun (p : List CellLogEntry × (List ℤ × GateList)) (rest : List CellSign) ↦
        (fun sg ↦ rest ++ [sg]) <$>
          OracleComp.interpret ProbOracleComp.query
            (signQuery p.2.2 (lookupCell p.1 m (p.2.1.getD m 0))))
      ih hstep2
    have hstep_eq :
        (fun p : List CellLogEntry × (List ℤ × GateList) ↦
          OracleComp.interpret ProbOracleComp.query (queryWorkSigns (m + 1) p.1 p.2.1 p.2.2)) =
        (fun p : List CellLogEntry × (List ℤ × GateList) ↦ do
          let rest ← OracleComp.interpret ProbOracleComp.query
            (queryWorkSigns m p.1 p.2.1 p.2.2)
          (fun sg ↦ rest ++ [sg]) <$>
            OracleComp.interpret ProbOracleComp.query
              (signQuery p.2.2 (lookupCell p.1 m (p.2.1.getD m 0)))) := by
      funext p
      simp only [queryWorkSigns, OracleComp.interpret_bind, OracleComp.interpret_pure,
        map_eq_pure_bind]
    rw [hstep_eq]
    exact hstep

end PaperLib.Computability
