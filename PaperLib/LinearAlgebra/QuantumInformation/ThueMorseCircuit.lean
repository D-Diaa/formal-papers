/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.AutomaticSequence.MorphicWord
public import PaperLib.Computability.Circuit.MultiOutput
public import PaperLib.LinearAlgebra.QuantumInformation.BennettCompilation
public import PaperLib.LinearAlgebra.QuantumInformation.CircuitComplexity
public import Mathlib.Data.Fin.Tuple.Basic

import PaperLib.Computability.Circuit.Defs.Basic
import PaperLib.Computability.Circuit.Defs.Combinators
import PaperLib.LinearAlgebra.QuantumInformation.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Basic

/-!
# Thue–Morse Parity Functions and Reversible CNOT vs. Toffoli Compilation

This module relates little-endian binary decoding `bitNat` to the binary Thue–Morse parity
sequence (`thueMorse (bitNat v) = Fin.foldl k xor false`), constructs an ancilla-free,
Toffoli-free `k`-bit reversible CNOT circuit (`thueMorseCNOTCircuit k`) computing Thue–Morse
parity directly on `k + 1` qubits, builds explicit 2-bit and 3-bit De Morgan Boolean parity
circuits (`thueMorse2ParityCircuit`, `thueMorse3ParityCircuit`), and proves a strict Toffoli
gate-count separation between direct CNOT synthesis and generic Bennett compilation of De Morgan
parity circuits under standard Lean axioms.

## Main declarations

* `bitNat`, `bitNat_lt_two_pow`, `thueMorse_bitNat_eq_foldl_xor`.
* `thueMorseCNOTCircuit`, `elemCircuitIsClassical_thueMorseCNOTCircuit`,
  `elemCountCX_thueMorseCNOTCircuit`, `elemCountToffoli_thueMorseCNOTCircuit`,
  `thueMorseCNOTCircuit_ket`.
* `thueMorse2ParityCircuit`, `size_thueMorse2ParityCircuit`, `eval_thueMorse2ParityCircuit`,
  `thueMorse3ParityCircuit`, `size_thueMorse3ParityCircuit`, `eval_thueMorse3ParityCircuit`,
  and `thueMorseParity_reversible_separation`.
-/

public section

namespace PaperLib.LinearAlgebra.QuantumInformation

open BooleanCircuit _root_.QuantumInformation Computability

/-- Natural number encoded in little-endian binary by a Boolean tuple `v : Fin k → Bool`. -/
def bitNat {k : ℕ} (v : Fin k → Bool) : ℕ :=
  ∑ i : Fin k, if v i then 2 ^ i.val else 0

/-- Definitional unfolding of `bitNat`. -/
theorem bitNat_def {k : ℕ} (v : Fin k → Bool) :
    bitNat v = ∑ i : Fin k, if v i then 2 ^ i.val else 0 := by rfl

/-- The empty bit tuple encodes `0`. -/
@[simp]
theorem bitNat_zero (v : Fin 0 → Bool) : bitNat v = 0 := by
  simp [bitNat]

/-- Splitting `bitNat` on `Fin (k + 1)` into the first `k` bits and the high bit. -/
theorem bitNat_succ {k : ℕ} (v : Fin (k + 1) → Bool) :
    bitNat v = bitNat (fun i : Fin k ↦ v i.castSucc) +
      (if v (Fin.last k) then 2 ^ k else 0) := by
  rw [bitNat_def, Fin.sum_univ_castSucc]; rfl

/-- Every `k`-bit binary word encodes a natural number strictly less than `2 ^ k`. -/
theorem bitNat_lt_two_pow : ∀ {k : ℕ} (v : Fin k → Bool), bitNat v < 2 ^ k
  | 0, v => by simp [bitNat]
  | k + 1, v => by
    rw [bitNat_succ, Nat.pow_succ]
    have hlt := bitNat_lt_two_pow (fun i : Fin k ↦ v i.castSucc)
    cases v (Fin.last k) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma foldl_xor_init : ∀ {k : ℕ} (v : Fin k → Bool) (b : Bool),
    Fin.foldl k (fun acc i ↦ xor acc (v i)) b =
      xor b (Fin.foldl k (fun acc i ↦ xor acc (v i)) false)
  | 0, _, b => by simp
  | k + 1, v, b => by
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last,
      foldl_xor_init (fun i : Fin k ↦ v i.castSucc) b, Bool.xor_assoc]

/-- The Thue–Morse sequence at `bitNat v` equals the iterated XOR parity of `v`. -/
theorem thueMorse_bitNat_eq_foldl_xor : ∀ {k : ℕ} (v : Fin k → Bool),
    TauCeti.thueMorse (bitNat v) = Fin.foldl k (fun acc i ↦ xor acc (v i)) false
  | 0, v => by simp [bitNat, TauCeti.thueMorse_zero]
  | k + 1, v => by
    rw [bitNat_succ, Fin.foldl_succ_last]
    have ih := thueMorse_bitNat_eq_foldl_xor (fun i : Fin k ↦ v i.castSucc)
    have hlt := bitNat_lt_two_pow (fun i : Fin k ↦ v i.castSucc)
    cases hv : v (Fin.last k)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.xor_false]; exact ih
    · simp only [↓reduceIte, Bool.xor_true]
      rw [Nat.add_comm, TauCeti.thueMorse_two_pow_add hlt, ih]

private def thueMorseCNOTCircuitAux (k : ℕ) : (r : ℕ) → r ≤ k → List (ElementaryGate (k + 1))
  | 0, _ => []
  | r + 1, hr =>
    thueMorseCNOTCircuitAux k r (Nat.le_of_succ_le hr) ++
      [.cx ⟨r, by omega⟩ (Fin.last k)
        (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)]

/-- Reversible `k`-bit CNOT parity circuit on `k + 1` qubits computing the Thue–Morse parity of
the first `k` qubits into qubit `Fin.last k` with zero Toffoli gates. -/
def thueMorseCNOTCircuit (k : ℕ) : List (ElementaryGate (k + 1)) :=
  thueMorseCNOTCircuitAux k k le_rfl

private lemma thueMorseCNOTCircuitAux_isClassical (k : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ k), elemCircuitIsClassical (thueMorseCNOTCircuitAux k r hr)
  | 0, _ => elemCircuitIsClassical_nil _
  | r + 1, hr => by
    rw [thueMorseCNOTCircuitAux, elemCircuitIsClassical_append]
    exact ⟨thueMorseCNOTCircuitAux_isClassical k r (Nat.le_of_succ_le hr), by simp⟩

private lemma elemCountCX_thueMorseCNOTCircuitAux (k : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ k), elemCountCX (thueMorseCNOTCircuitAux k r hr) = r
  | 0, _ => by simp [thueMorseCNOTCircuitAux]
  | r + 1, hr => by
    rw [thueMorseCNOTCircuitAux, elemCountCX_append,
      elemCountCX_thueMorseCNOTCircuitAux k r (Nat.le_of_succ_le hr)]
    simp

private lemma elemCountToffoli_thueMorseCNOTCircuitAux (k : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ k), elemCountToffoli (thueMorseCNOTCircuitAux k r hr) = 0
  | 0, _ => by simp [thueMorseCNOTCircuitAux]
  | r + 1, hr => by
    rw [thueMorseCNOTCircuitAux, elemCountToffoli_append,
      elemCountToffoli_thueMorseCNOTCircuitAux k r (Nat.le_of_succ_le hr)]
    simp

/-- `thueMorseCNOTCircuit k` uses only classical elementary gates. -/
theorem elemCircuitIsClassical_thueMorseCNOTCircuit (k : ℕ) :
    elemCircuitIsClassical (thueMorseCNOTCircuit k) :=
  thueMorseCNOTCircuitAux_isClassical k k le_rfl

/-- `thueMorseCNOTCircuit k` uses exactly `k` CNOT gates. -/
@[simp]
theorem elemCountCX_thueMorseCNOTCircuit (k : ℕ) :
    elemCountCX (thueMorseCNOTCircuit k) = k :=
  elemCountCX_thueMorseCNOTCircuitAux k k le_rfl

/-- `thueMorseCNOTCircuit k` uses zero Toffoli gates. -/
@[simp]
theorem elemCountToffoli_thueMorseCNOTCircuit (k : ℕ) :
    elemCountToffoli (thueMorseCNOTCircuit k) = 0 :=
  elemCountToffoli_thueMorseCNOTCircuitAux k k le_rfl

private lemma elemGateEquiv_cx_update' {N : ℕ} (c t : Fin N) (hc : c ≠ t) (x : Fin N → Bool) :
    elemGateEquiv (ElementaryGate.cx c t hc) x = Function.update x t (xor (x t) (x c)) := by
  rw [elemGateEquiv_cx]
  funext q
  cases x c
  · by_cases h : q = t
    · subst h; simp
    · simp [Function.update_of_ne h]
  · simp only [↓reduceIte, Bool.xor_true, bitFlip_apply]

private lemma elemCircuitEquiv_thueMorseCNOTCircuitAux (k : ℕ) (v : Fin k → Bool) (b : Bool) :
    ∀ (r : ℕ) (hr : r ≤ k),
      elemCircuitEquiv (thueMorseCNOTCircuitAux k r hr) (Fin.snoc v b) =
        Fin.snoc v (Fin.foldl r (fun acc i ↦ xor acc (v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩)) b)
  | 0, _ => by simp [thueMorseCNOTCircuitAux]
  | r + 1, hr => by
    rw [thueMorseCNOTCircuitAux, elemCircuitEquiv_append, Equiv.trans_apply,
      elemCircuitEquiv_thueMorseCNOTCircuitAux k v b r (Nat.le_of_succ_le hr),
      elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_apply, Equiv.refl_apply,
      elemGateEquiv_cx_update', Fin.foldl_succ_last]
    funext q
    by_cases hq : q = Fin.last k
    · subst hq
      rw [Function.update_self, Fin.snoc_last, Fin.snoc_last]
      have hidx : (⟨r, by omega⟩ : Fin (k + 1)) = (⟨r, hr⟩ : Fin k).castSucc := Fin.ext rfl
      rw [hidx, Fin.snoc_castSucc]; rfl
    · rw [Function.update_of_ne hq]
      have hqlt : q.val < k := by
        have hlt := q.isLt
        have hne : q.val ≠ k := fun h ↦ hq (Fin.ext h)
        omega
      have hq' : q = (⟨q.val, hqlt⟩ : Fin k).castSucc := Fin.ext rfl
      rw [hq', Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Computational-basis unitary action of the reversible CNOT parity circuit on `Fin.snoc v b`. -/
theorem thueMorseCNOTCircuit_ket (k : ℕ) (v : Fin k → Bool) (b : Bool) :
    elemCircuitUnitary (thueMorseCNOTCircuit k) (ket (Fin.snoc v b)) =
      ket (Fin.snoc v (xor b (TauCeti.thueMorse (bitNat v)))) := by
  rw [elemCircuitUnitary_ket_of_isClassical (elemCircuitIsClassical_thueMorseCNOTCircuit k),
    thueMorseCNOTCircuit, elemCircuitEquiv_thueMorseCNOTCircuitAux k v b k le_rfl,
    thueMorse_bitNat_eq_foldl_xor, foldl_xor_init]

/-- Two-bit De Morgan Boolean parity circuit built from `BooleanCircuit.xorCircuit`. -/
def thueMorse2ParityCircuit : MultiCircuit (Fin 2) (Fin 1) :=
  ⟨BooleanCircuit.xorCircuit, fun _ ↦ BooleanCircuit.xorCircuit.output⟩

/-- Gate count of `thueMorse2ParityCircuit` is `4`. -/
@[simp]
theorem size_thueMorse2ParityCircuit : thueMorse2ParityCircuit.size = 4 := by
  simp [thueMorse2ParityCircuit, BooleanCircuit.size_xorCircuit]

/-- `thueMorse2ParityCircuit` evaluates the 2-bit Thue–Morse parity function. -/
theorem eval_thueMorse2ParityCircuit (v : Fin 2 → Bool) (y : Fin 1) :
    thueMorse2ParityCircuit.eval v y = TauCeti.thueMorse (bitNat v) := by
  have hxor : BooleanCircuit.xorCircuit.eval v = bne (v 0) (v 1) :=
    BooleanCircuit.computes_xorCircuit v
  rw [thueMorse2ParityCircuit, MultiCircuit.eval_mk, ← Circuit.eval_def, hxor,
    thueMorse_bitNat_eq_foldl_xor]
  simp only [Fin.foldl_succ_last, Fin.foldl_zero, Bool.false_xor, Bool.bne_eq_xor]
  rfl

private def parityStage1 : MultiCircuit (Fin 3) (Fin 2) :=
  let c := BooleanCircuit.xorCircuit.mapInput (fun i : Fin 2 ↦ i.castSucc)
  ⟨c, fun j ↦ if j.val = 0 then c.output else .input (Fin.last 2)⟩

/-- Three-bit De Morgan Boolean parity circuit constructed by sequential composition
`MultiCircuit.comp` of `parityStage1` and `thueMorse2ParityCircuit`. -/
def thueMorse3ParityCircuit : MultiCircuit (Fin 3) (Fin 1) :=
  parityStage1.comp thueMorse2ParityCircuit

/-- Gate count of `thueMorse3ParityCircuit` is `8`. -/
@[simp]
theorem size_thueMorse3ParityCircuit : thueMorse3ParityCircuit.size = 8 := by
  rw [thueMorse3ParityCircuit, MultiCircuit.size_comp]
  dsimp only [parityStage1]
  rw [MultiCircuit.size_def, Circuit.size_mapInput, BooleanCircuit.size_xorCircuit,
    size_thueMorse2ParityCircuit]

/-- `thueMorse3ParityCircuit` evaluates the 3-bit Thue–Morse parity function. -/
theorem eval_thueMorse3ParityCircuit (v : Fin 3 → Bool) (y : Fin 1) :
    thueMorse3ParityCircuit.eval v y = TauCeti.thueMorse (bitNat v) := by
  rw [thueMorse3ParityCircuit, MultiCircuit.eval_comp, eval_thueMorse2ParityCircuit,
    thueMorse_bitNat_eq_foldl_xor, thueMorse_bitNat_eq_foldl_xor]
  have h0 : parityStage1.eval v 0 = bne (v 0) (v 1) := by
    simp only [parityStage1, MultiCircuit.eval_mk, Fin.val_zero, ↓reduceIte, ← Circuit.eval_def,
      Circuit.eval_mapInput]
    exact BooleanCircuit.computes_xorCircuit (v ∘ fun i : Fin 2 ↦ i.castSucc)
  have h1 : parityStage1.eval v 1 = v 2 := by
    simp only [parityStage1, MultiCircuit.eval_mk, Fin.val_one, one_ne_zero, ↓reduceIte,
      Circuit.wireVal_input]
    rfl
  simp only [Fin.foldl_succ_last, Fin.foldl_zero, Bool.false_xor]
  change xor (parityStage1.eval v 0) (parityStage1.eval v 1) = xor (xor (v 0) (v 1)) (v 2)
  rw [h0, h1, Bool.bne_eq_xor]

private lemma thueMorse_iterWord_two :
    (WordMorphism.ofUniformMorphism TauCeti.thueMorseMorphism).iterWord false 2 =
      [false, true, true, false] := by
  rw [WordMorphism.ofUniformMorphism_iterWord,
    TauCeti.UniformMorphism.iterWord_succ, TauCeti.UniformMorphism.iterWord_one,
    TauCeti.UniformMorphism.expandWord_def, TauCeti.UniformMorphism.wordBlock_def]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil,
    TauCeti.thueMorseMorphism_block_zero]
  rw [show Fin.succ (0 : Fin 1) = (1 : Fin 2) from rfl, TauCeti.thueMorseMorphism_block_one]
  simp only [TauCeti.UniformMorphism.wordBlock_def, List.finRange_succ, List.finRange_zero,
    List.map_cons, List.map_nil, TauCeti.thueMorseMorphism_block_zero,
    show Fin.succ (0 : Fin 1) = (1 : Fin 2) from rfl, TauCeti.thueMorseMorphism_block_one]
  rfl

private lemma thueMorse2_toffoli_pos :
    1 ≤ elemCountToffoli (bennettCompileMulti thueMorse2ParityCircuit) := by
  rw [bennettCompileMulti_def, elemCountToffoli_embedElemCircuit, elemCountToffoli_append,
    elemCountToffoli_append, elemCountToffoli_reverse]
  suffices h : 1 ≤ elemCountToffoli (bennettForwardGates thueMorse2ParityCircuit.base 1) by omega
  have hsz4 : thueMorse2ParityCircuit.base.size = 4 := by
    simp [thueMorse2ParityCircuit, BooleanCircuit.size_xorCircuit]
  have hpos : 0 < thueMorse2ParityCircuit.base.size := by omega
  have hg0 : thueMorse2ParityCircuit.base.gates ⟨0, hpos⟩ =
      Gate.sup (.input 0) (.input 1) := by
    have hgen : ∀ (C : Circuit (Fin 2)),
        C = ((Circuit.var (0 : Fin 2)).sup (Circuit.var 1)).inf
          (((Circuit.var (0 : Fin 2)).inf (Circuit.var 1)).compl) →
        ∀ (hlt : 0 < C.size), C.gates ⟨0, hlt⟩ = Gate.sup (.input 0) (.input 1) := by
      intro C hC hlt
      subst hC
      have h1 := Circuit.gates_inf_lt_left ((Circuit.var (0 : Fin 2)).sup (Circuit.var 1))
        (((Circuit.var (0 : Fin 2)).inf (Circuit.var 1)).compl) ⟨0, hlt⟩
        (by simp [Circuit.size_sup, Circuit.size_var])
      have h2 := Circuit.gates_sup_ge (Circuit.var (0 : Fin 2)) (Circuit.var 1)
        ⟨0, by simp [Circuit.size_sup, Circuit.size_var]⟩
        (by simp [Circuit.size_var])
      rw [h1, h2]
      simp only [Circuit.output_var, Wire.castLE_input, Wire.shiftGates_input]
    exact hgen thueMorse2ParityCircuit.base BooleanCircuit.xorCircuit_def hpos
  have hstep := elemCountToffoli_bennettForwardGates_ge_first thueMorse2ParityCircuit.base 1 hpos
  refine le_trans ?_ hstep
  rw [hg0, elemCountToffoli_gateComputeGadget_sup_input_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1)]

/-- Strict reversible gate-count separation for 2-bit and 3-bit Thue–Morse parity: the 2-step
morphic word `[false, true, true, false]` matches `thueMorse (bitNat v)`; generic Bennett
compilation of `thueMorse2ParityCircuit` uses at least `1` Toffoli gate (and at most `8`),
whereas `thueMorseCNOTCircuit 2` computes the same parity with `0` Toffoli gates and `2` CNOT
gates; and the 2-bit parity function has Boolean circuit size at most `4` and strictly greater
than `0`. -/
theorem thueMorseParity_reversible_separation :
    (WordMorphism.ofUniformMorphism TauCeti.thueMorseMorphism).iterWord false 2 =
        [false, true, true, false] ∧
      (∀ (v : Fin 2 → Bool),
        ((WordMorphism.ofUniformMorphism TauCeti.thueMorseMorphism).iterWord false 2)[bitNat v]'(by
            rw [thueMorse_iterWord_two]; exact bitNat_lt_two_pow v) =
          TauCeti.thueMorse (bitNat v)) ∧
      elemCircuitIsClassical (bennettCompileMulti thueMorse2ParityCircuit) ∧
      elemCountH (bennettCompileMulti thueMorse2ParityCircuit) = 0 ∧
      elemCountZ (bennettCompileMulti thueMorse2ParityCircuit) = 0 ∧
      1 ≤ elemCountToffoli (bennettCompileMulti thueMorse2ParityCircuit) ∧
      elemCountToffoli (bennettCompileMulti thueMorse2ParityCircuit) ≤
        2 * thueMorse2ParityCircuit.size ∧
      elemCountToffoli (thueMorseCNOTCircuit 2) = 0 ∧
      elemCountCX (thueMorseCNOTCircuit 2) = 2 ∧
      (∀ (v : Fin 2 → Bool) (b : Fin 1 → Bool),
        elemCircuitUnitary (bennettCompileMulti thueMorse2ParityCircuit)
            (ket (bennettState v (fun _ ↦ false) b)) =
          ket (bennettState v (fun _ ↦ false)
            (fun y ↦ xor (b y) (TauCeti.thueMorse (bitNat v))))) ∧
      (∀ (v : Fin 3 → Bool) (b : Fin 1 → Bool),
        elemCircuitUnitary (bennettCompileMulti thueMorse3ParityCircuit)
            (ket (bennettState v (fun _ ↦ false) b)) =
          ket (bennettState v (fun _ ↦ false)
            (fun y ↦ xor (b y) (TauCeti.thueMorse (bitNat v))))) ∧
      BooleanCircuit.HasMultiCircuitSize
        (fun (v : Fin 2 → Bool) (_ : Fin 1) ↦ TauCeti.thueMorse (bitNat v)) 4 ∧
      ¬ BooleanCircuit.HasMultiCircuitSize
        (fun (v : Fin 2 → Bool) (_ : Fin 1) ↦ TauCeti.thueMorse (bitNat v)) 0 := by
  have hcl2 := elemCircuitIsClassical_bennettCompileMulti thueMorse2ParityCircuit
  have htof2 := elemCountToffoli_bennettCompileMulti_le thueMorse2ParityCircuit
  refine ⟨thueMorse_iterWord_two, ?_, hcl2.1, hcl2.2.1, hcl2.2.2, thueMorse2_toffoli_pos,
    htof2, elemCountToffoli_thueMorseCNOTCircuit 2, elemCountCX_thueMorseCNOTCircuit 2,
    ?_, ?_, ?_, ?_⟩
  · intro v
    have hget := TauCeti.UniformMorphism.IsProlongable.getElem_iterWord
      (le_refl 2) TauCeti.isProlongable_thueMorseMorphism 2
      (n := bitNat v) (by rw [TauCeti.UniformMorphism.length_iterWord]; exact bitNat_lt_two_pow v)
    simpa only [WordMorphism.ofUniformMorphism_iterWord,
      TauCeti.fixedPoint_thueMorseMorphism_apply] using hget
  · intro v b
    rw [bennettCompileMulti_ket]
    congr 1
    apply bennettState_ext
    · intro i; simp
    · intro j; simp
    · intro y; simp [eval_thueMorse2ParityCircuit]
  · intro v b
    rw [bennettCompileMulti_ket]
    congr 1
    apply bennettState_ext
    · intro i; simp
    · intro j; simp
    · intro y; simp [eval_thueMorse3ParityCircuit]
  · rw [BooleanCircuit.hasMultiCircuitSize_iff]
    refine ⟨thueMorse2ParityCircuit, by simp, ?_⟩
    intro v; funext y; exact eval_thueMorse2ParityCircuit v y
  · intro h0
    have hc0 := h0.hasCircuitSize_apply 0
    have hfun : (fun v : Fin 2 → Bool ↦ TauCeti.thueMorse (bitNat v)) =
        (fun v : Fin 2 → Bool ↦ bne (v 0) (v 1)) := by
      funext v
      rw [← eval_thueMorse2ParityCircuit v 0, thueMorse2ParityCircuit, MultiCircuit.eval_mk,
        ← Circuit.eval_def]
      exact BooleanCircuit.computes_xorCircuit v
    rw [hfun] at hc0
    exact BooleanCircuit.not_hasCircuitSize_xor_zero hc0

end PaperLib.LinearAlgebra.QuantumInformation

end
