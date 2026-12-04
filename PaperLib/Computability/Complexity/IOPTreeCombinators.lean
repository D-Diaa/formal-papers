/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.InteractiveOracleProof
public import PaperLib.Computability.Complexity.TensorSwitchPCS

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic-RAM Output Emitters, Causal IOP Tree Combinators, and 2D Padding

Under standard Lean axioms, this module provides the shared low-level building blocks for compiling
algebraic multilinear and tensor-code interactive protocols into causal `IOPTree` verifiers and
first-order `AlgProg` implementations:

1. **First-order algebraic RAM emitters (`emitRo1Prog`, `emitDecodedOptionProg`,
   `emitBoolDecisionProg`, `flattenVectors`)**: concrete `AlgProg` routines emitting arrays,
   `Option (List F)` decoder outputs, and Boolean acceptance verdicts with exact dynamic step
   counts.
2. **Causal `IOPTree` combinators (`encFin`, `decFin`, `decVec`, `lookupBatch`, `appendMsgs`,
   `sendScalars`)**: characteristic-independent injective index encodings into finite fields,
   order-independent batch-query lookup, scalar challenge chains, and congruence lemmas for
   `sumcheckVerify` and `baseFoldAccepts`.
3. **2D power-of-two padding (`pad2D`, `eqVec_split_two_mul`, `mleEval_pad2D_eq_tsBilinearEval`)**:
   links multilinear evaluation of an `s × s` matrix zero-padded into `Fin (2 ^ (2 * μ))` directly
   to `tsBilinearEval`.

## Main definitions

* `PaperLib.Complexity.emitRo1Prog`, `PaperLib.Complexity.emitDecodedOptionProg`,
  `PaperLib.Complexity.emitBoolDecisionProg`, `PaperLib.Complexity.flattenVectors`: first-order
  `AlgProg` emitters and vector flattening.
* `PaperLib.Complexity.encFin`, `PaperLib.Complexity.decFin`, `PaperLib.Complexity.decVec`,
  `PaperLib.Complexity.lookupBatch`, `PaperLib.Complexity.appendMsgs`,
  `PaperLib.Complexity.sendScalars`: `IOPTree` combinators.
* `PaperLib.Complexity.pad2D`: `2^μ × 2^μ` zero-padded embedding of an `s × s` matrix.

## Main results

* `PaperLib.Complexity.run_emitRo1Prog`, `PaperLib.Complexity.exists_ro1_emitDecodedOptionProg`,
  `PaperLib.Complexity.run_emitBoolDecisionProg`: exact output and step-count coupling lemmas.
* `PaperLib.Complexity.lookupBatch_readBatch`, `PaperLib.Complexity.eval_sendScalars`,
  `PaperLib.Complexity.sumcheckVerify_congr`, `PaperLib.Complexity.baseFoldAccepts_congr`:
  batch-lookup, scalar-chain, and verifier-congruence lemmas.
* `PaperLib.Complexity.mleEval_pad2D_eq_tsBilinearEval`: equivalence between `mleEval (pad2D W)`
  and `tsBilinearEval W`.

## References

* E. Ben-Sasson, A. Chiesa, and N. Spooner, *Interactive oracle proofs*, Proceedings of TCC 2016-B,
  Part II, LNCS **9986**, Springer, 31–60, `doi:10.1007/978-3-662-53644-5_2`.
* B. Bünz, G. Fenzi, R. D. Rothblum, and W. Wang, *TensorSwitch: Nearly Optimal Polynomial
  Commitments from Tensor Codes*, Advances in Cryptology – CRYPTO 2026, Lecture Notes in Computer
  Science, Springer, 297–329, `doi:10.1007/978-3-032-35424-2_11`.

## Tags

interactive oracle proofs, algebraic RAM, multilinear, batch lookup, TensorSwitch
-/

public section

open scoped BigOperators ENNReal
open PaperLib.Coding

namespace PaperLib.Complexity

universe u v

/-! ### 1. Reusable First-Order Algebraic RAM Emitters -/

/-- `AlgProg` that emits `ro1[0], ..., ro1[n - 1]` in `2 * n + 1` dynamic steps. -/
@[expose] def emitRo1Prog {F : Type u} (n : ℕ) : AlgProg F :=
  AlgProg.repeatN n 0 ((AlgProg.readIn1 1 0).seq (AlgProg.emitVal 1))

private lemma runLoop_emitRo1 {F : Type u} [CommRing F] [Inv F] [DecidableEq F]
    (ro0 ro1 : Array F) (roIdx : Array ℕ) :
    ∀ (rem cur : ℕ) (st : AlgState F),
      let res := AlgProg.runLoop
        (((AlgProg.readIn1 1 0).seq (AlgProg.emitVal 1)).exec ro0 ro1 roIdx) 0 rem cur st
      res.1.outVals = st.outVals ++ Array.ofFn (fun i : Fin rem ↦ (ro1[cur + i.val]?).getD 0) ∧
      res.2 = 2 * rem
  | 0, _, st => by simp
  | rem + 1, cur, st => by
    let stepFn := ((AlgProg.readIn1 1 0).seq (AlgProg.emitVal 1)).exec ro0 ro1 roIdx
    let v : F := (ro1[cur]?).getD 0
    have hmid : stepFn { st with idxRegs := Function.update st.idxRegs 0 cur } =
        ({ st with
            idxRegs := Function.update st.idxRegs 0 cur
            valRegs := Function.update st.valRegs 1 v
            outVals := st.outVals.push v }, 2) := by
      simp [stepFn, Function.update_self, v]
    have ih := runLoop_emitRo1 ro0 ro1 roIdx rem (cur + 1)
      { st with
        idxRegs := Function.update st.idxRegs 0 cur
        valRegs := Function.update st.valRegs 1 v
        outVals := st.outVals.push v }
    have hrun : AlgProg.runLoop stepFn 0 (rem + 1) cur st =
        let r := AlgProg.runLoop stepFn 0 rem (cur + 1)
          { st with
            idxRegs := Function.update st.idxRegs 0 cur
            valRegs := Function.update st.valRegs 1 v
            outVals := st.outVals.push v }
        (r.1, 2 + r.2) := by
      rw [AlgProg.runLoop_succ]; dsimp only; rw [hmid]
    rw [hrun]
    dsimp only at ih ⊢
    refine ⟨?_, by rw [ih.2]; omega⟩
    rw [ih.1, ← Array.toList_inj]
    simp only [Array.toList_append, Array.toList_push, Array.toList_ofFn, List.ofFn_succ,
      List.append_assoc, List.singleton_append, Fin.val_zero, add_zero, Fin.val_succ, v]
    congr 2; congr 1; funext i; congr 2; omega

private lemma exec_emitRo1Prog_from {F : Type u} [CommRing F] [Inv F] [DecidableEq F]
    (ro0 ro1 : Array F) (roIdx : Array ℕ) (n : ℕ) (st : AlgState F) :
    (AlgProg.exec ro0 ro1 roIdx (emitRo1Prog n) st).1.outVals =
      st.outVals ++ Array.ofFn (fun i : Fin n ↦ (ro1[i.val]?).getD 0) ∧
    (AlgProg.exec ro0 ro1 roIdx (emitRo1Prog n) st).2 = 2 * n + 1 := by
  have h := runLoop_emitRo1 ro0 ro1 roIdx n 0 st
  simpa [emitRo1Prog] using h

/-- `emitRo1Prog n` emits `Array.ofFn (fun i : Fin n ↦ (ro1[i.val]?).getD 0)` in `2 * n + 1`
steps. -/
theorem run_emitRo1Prog {F : Type u} [CommRing F] [Inv F] [DecidableEq F]
    (n : ℕ) (ro0 ro1 : Array F) (roIdx : Array ℕ) :
    ((emitRo1Prog n).run ro0 ro1 roIdx).1.outVals =
      Array.ofFn (fun i : Fin n ↦ (ro1[i.val]?).getD 0) ∧
    ((emitRo1Prog n).run ro0 ro1 roIdx).2 = 2 * n + 1 := by
  have h := exec_emitRo1Prog_from ro0 ro1 roIdx n (AlgState.empty F)
  refine ⟨?_, h.2⟩
  change (AlgProg.exec ro0 ro1 roIdx (emitRo1Prog n) (AlgState.empty F)).1.outVals = _
  simpa using h.1

/-- `AlgProg` that emits `encodeDecodedOption`: reads tag `ro1[n]` and, when `tag = 1`, emits
`ro1[0], ..., ro1[n - 1]`. Takes at most `2 * n + 6` steps. -/
@[expose] def emitDecodedOptionProg {F : Type u} [One F] (n : ℕ) : AlgProg F :=
  (AlgProg.idxConst 0 n).seq
    ((AlgProg.readIn1 0 0).seq
      ((AlgProg.fldConst 1 1).seq
        ((AlgProg.emitVal 0).seq
          (AlgProg.ifEqFld 0 1 (emitRo1Prog n) .skip))))

/-- Coupling lemma for `emitDecodedOptionProg n` on any `out : Option (List F)` with
`∀ vals, out = some vals → vals.length = n`. -/
theorem exists_ro1_emitDecodedOptionProg {F : Type u} [Field F] [DecidableEq F]
    (n : ℕ) (ro0 : Array F) (out : Option (List F))
    (hlen : ∀ vals, out = some vals → vals.length = n) :
    ∃ ro1 : Array F,
      ((emitDecodedOptionProg n).run ro0 ro1 #[]).1.outVals = encodeDecodedOption out ∧
      ((emitDecodedOptionProg n).run ro0 ro1 #[]).2 ≤ 2 * n + 6 := by
  cases out with
  | none =>
    refine ⟨#[], ?_, ?_⟩
    · simp only [emitDecodedOptionProg, AlgProg.run_seq, AlgProg.run_idxConst, AlgProg.exec_seq,
        AlgProg.exec_readIn1, AlgProg.exec_fldConst, AlgProg.exec_emitVal, AlgProg.exec_ifEqFld,
        AlgProg.exec_skip, AlgState.empty_outVals, Function.update_self,
        Function.update_of_ne (by decide : 0 ≠ 1), Array.getElem?_empty, Option.getD_none,
        zero_ne_one, ↓reduceIte, encodeDecodedOption_none]
      rfl
    · simp only [emitDecodedOptionProg, AlgProg.run_seq, AlgProg.run_idxConst, AlgProg.exec_seq,
        AlgProg.exec_readIn1, AlgProg.exec_fldConst, AlgProg.exec_emitVal, AlgProg.exec_ifEqFld,
        AlgProg.exec_skip, Function.update_self, Function.update_of_ne (by decide : 0 ≠ 1),
        Array.getElem?_empty, Option.getD_none, zero_ne_one, ↓reduceIte]
      omega
  | some vals =>
    have hvlen : vals.length = n := hlen vals rfl
    subst hvlen
    let ro1 : Array F := vals.toArray.push 1
    have htag : (ro1[vals.length]?).getD 0 = (1 : F) := by
      have hlt : vals.length < ro1.size := by simp [ro1]
      rw [Array.getElem?_eq_getElem hlt]
      simp [ro1]
    refine ⟨ro1, ?_, ?_⟩
    · simp only [emitDecodedOptionProg, AlgProg.run_seq, AlgProg.run_idxConst, AlgProg.exec_seq,
        AlgProg.exec_readIn1, AlgProg.exec_fldConst, AlgProg.exec_emitVal, AlgProg.exec_ifEqFld,
        AlgState.empty_outVals, Function.update_self, Function.update_of_ne (by decide : 0 ≠ 1),
        htag, ↓reduceIte, encodeDecodedOption_some]
      rw [(exec_emitRo1Prog_from ro0 ro1 #[] vals.length _).1]
      change #[1] ++ _ = #[1] ++ vals.toArray
      congr 1
      rw [← Array.toList_inj]
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
      have hi : i < vals.length := by simpa using h1
      have hlt_ro1 : i < ro1.size := by simp [ro1]; omega
      simp only [Array.toList_ofFn, List.getElem_ofFn]
      rw [Array.getElem?_eq_getElem hlt_ro1, Option.getD_some]
      simp [ro1, List.getElem_append_left hi]
    · simp only [emitDecodedOptionProg, AlgProg.run_seq, AlgProg.run_idxConst, AlgProg.exec_seq,
        AlgProg.exec_readIn1, AlgProg.exec_fldConst, AlgProg.exec_emitVal, AlgProg.exec_ifEqFld,
        Function.update_self, Function.update_of_ne (by decide : 0 ≠ 1),
        htag, ↓reduceIte]
      rw [(exec_emitRo1Prog_from ro0 ro1 #[] vals.length _).2]
      omega

/-- `AlgProg` that reads and emits a single decision bit from `ro1[offset]` in `3` steps. -/
@[expose] def emitBoolDecisionProg {F : Type u} (offset : ℕ) : AlgProg F :=
  (AlgProg.idxConst 0 offset).seq ((AlgProg.readIn1 0 0).seq (AlgProg.emitVal 0))

/-- Coupling lemma for `emitBoolDecisionProg`: reads `b` appended after `pre` in `3` steps. -/
theorem run_emitBoolDecisionProg {F : Type u} [CommRing F] [Inv F] [DecidableEq F]
    (ro0 pre : Array F) (b : Bool) :
    let ro1 : Array F := #[if b then (1 : F) else 0]
    ((emitBoolDecisionProg pre.size).run ro0 (pre ++ ro1) #[]).1.outVals =
      #[if b then (1 : F) else 0] ∧
    ((emitBoolDecisionProg pre.size).run ro0 (pre ++ ro1) #[]).2 = 3 := by
  intro ro1
  have hget : ((pre ++ ro1)[pre.size]?).getD 0 = if b then (1 : F) else 0 := by
    simp [ro1]
  refine ⟨?_, ?_⟩
  · simp [emitBoolDecisionProg, AlgProg.run_seq, AlgProg.run_idxConst, AlgProg.exec_seq,
      AlgProg.exec_readIn1, AlgProg.exec_emitVal, Function.update_self, hget]
  · simp [emitBoolDecisionProg]

/-- Flatten a family of finite vectors `(j : Fin r) → Fin (len j) → F` into an `Array F` of size
`∑ j, len j` with every `(j, pos)` appearing at some index. -/
@[expose] def flattenVectors {F : Type u} {r : ℕ} (len : Fin r → ℕ)
    (v : (j : Fin r) → Fin (len j) → F) : Array F :=
  ((List.finRange r).flatMap fun j ↦ List.ofFn (v j)).toArray

@[simp] theorem size_flattenVectors {F : Type u} {r : ℕ} (len : Fin r → ℕ)
    (v : (j : Fin r) → Fin (len j) → F) :
    (flattenVectors len v).size = ∑ j : Fin r, len j := by
  unfold flattenVectors
  rw [List.size_toArray, List.length_flatMap]
  have hmap : ((List.finRange r).map fun j ↦ (List.ofFn (v j)).length) =
      (List.finRange r).map len :=
    List.map_congr_left fun _ _ ↦ List.length_ofFn
  rw [hmap, ← Fin.sum_univ_def]

theorem mem_flattenVectors {F : Type u} {r : ℕ} (len : Fin r → ℕ)
    (v : (j : Fin r) → Fin (len j) → F) (j : Fin r) (pos : Fin (len j)) :
    ∃ idx : ℕ, (flattenVectors len v)[idx]? = some (v j pos) := by
  have hmem : v j pos ∈ ((List.finRange r).flatMap fun j' ↦ List.ofFn (v j')) := by
    rw [List.mem_flatMap]
    exact ⟨j, List.mem_finRange j, List.mem_ofFn.mpr ⟨pos, rfl⟩⟩
  obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hmem
  exact ⟨idx, by simp [flattenVectors, List.getElem?_eq_getElem hidx, hval]⟩

/-! ### 2. Causal `IOPTree` Combinators -/

/-- Injective encoding of `Fin ℓ` into any finite field `F` with `ℓ ≤ Fintype.card F`. -/
@[expose] noncomputable def encFin {F : Type u} [Fintype F] {ℓ : ℕ}
    (hℓ : ℓ ≤ Fintype.card F) (j : Fin ℓ) : F :=
  (Fintype.equivFin F).symm ⟨j.val, lt_of_lt_of_le j.isLt hℓ⟩

/-- Left inverse of `encFin` on any nonempty `Fin ℓ` (`1 ≤ ℓ`). -/
@[expose] noncomputable def decFin {F : Type u} [Fintype F] {ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (x : F) : Fin ℓ :=
  let n := (Fintype.equivFin F x).val
  if h : n < ℓ then ⟨n, h⟩ else ⟨0, hℓ1⟩

@[simp] theorem decFin_encFin {F : Type u} [Fintype F] {ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ Fintype.card F) (j : Fin ℓ) :
    decFin hℓ1 (encFin hℓ j) = j := by
  simp [decFin, encFin, j.isLt]

/-- Decode a length-`m` vector from a `List F` message. -/
@[expose] def decVec {F : Type u} [Zero F] (m : ℕ) (msg : List F) : Fin m → F :=
  fun k ↦ (msg[k.val]?).getD 0

@[simp] theorem decVec_ofFn {F : Type u} [Zero F] {m : ℕ} (v : Fin m → F) :
    decVec m (List.ofFn v) = v := by
  funext k; simp [decVec, k.isLt]

/-- Lookup the answer for proof address `a` in a queried batch `(addrs, ans)`. -/
@[expose] def lookupBatch {totR : ℕ} {proofLen : Fin totR → ℕ} {Alph : Type u} [Zero Alph]
    (addrs : List (Σ j : Fin totR, Fin (proofLen j)))
    (ans : Fin addrs.length → Alph) (a : Σ j : Fin totR, Fin (proofLen j)) : Alph :=
  match addrs, ans with
  | [], _ => 0
  | b :: bs, ans =>
    if b = a then ans ⟨0, Nat.zero_lt_succ _⟩
    else lookupBatch bs (fun k ↦ ans k.succ) a

/-- On every queried address `a ∈ addrs`, `lookupBatch` recovers `P`'s exact committed symbol. -/
theorem lookupBatch_readBatch {totR curRound : ℕ} {proofLen : Fin totR → ℕ}
    {Msg Alph : Type u} [Zero Alph]
    (P : CausalIOPProver totR proofLen Msg Alph) (msgs : Fin curRound → Msg)
    (addrs : List (Σ j : Fin totR, Fin (proofLen j)))
    (hcausal : ∀ a ∈ addrs, a.1.val ≤ curRound)
    (a : Σ j : Fin totR, Fin (proofLen j)) (ha : a ∈ addrs) :
    lookupBatch addrs (IOPTree.readBatch P msgs addrs hcausal) a =
      P a.1 (fun t ↦ msgs ⟨t.val, lt_of_lt_of_le t.isLt (hcausal a ha)⟩) a.2 := by
  induction addrs with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [lookupBatch]
    split_ifs with hba
    · subst hba; rfl
    · have ha' : a ∈ bs := (List.mem_cons.mp ha).resolve_left (Ne.symm hba)
      have hc' : ∀ x ∈ bs, x.1.val ≤ curRound := fun x hx ↦ hcausal x (List.mem_cons_of_mem b hx)
      have hsucc : (fun k : Fin bs.length ↦
          IOPTree.readBatch P msgs (b :: bs) hcausal k.succ) =
          IOPTree.readBatch P msgs bs hc' := rfl
      rw [hsucc]; exact ih hc' ha'

/-- Concatenate two finite message histories `Fin a → α` and `Fin b → α`. -/
@[expose] def appendMsgs {a b : ℕ} {α : Type u} (f : Fin a → α) (g : Fin b → α) :
    Fin (a + b) → α :=
  fun i ↦ if h : i.val < a then f ⟨i.val, h⟩ else g ⟨i.val - a, by omega⟩

@[simp] theorem appendMsgs_of_lt {a b : ℕ} {α : Type u} (f : Fin a → α) (g : Fin b → α)
    (i : Fin (a + b)) (h : i.val < a) : appendMsgs f g i = f ⟨i.val, h⟩ := by
  simp [appendMsgs, h]

@[simp] theorem appendMsgs_of_ge {a b : ℕ} {α : Type u} (f : Fin a → α) (g : Fin b → α)
    (i : Fin (a + b)) (h : ¬ i.val < a) :
    appendMsgs f g i = g ⟨i.val - a, by omega⟩ := by
  simp [appendMsgs, h]

theorem appendMsgs_apply {a b : ℕ} {α : Type u} (f : Fin a → α) (g : Fin b → α)
    (i : Fin (a + b)) :
    appendMsgs f g i = if h : i.val < a then f ⟨i.val, h⟩ else g ⟨i.val - a, by omega⟩ := rfl

/-- Send `m` single-element messages `[v 0], ..., [v (m - 1)]`, advancing `cur → cur + m`. -/
@[expose] def sendScalars {totR : ℕ} {proofLen : Fin totR → ℕ} {F : Type u} {Out : Type v}
    {cur : ℕ} : (m : ℕ) → (cur + m < totR) → (Fin m → F) →
    IOPTree totR proofLen (List F) F Unit Unit Out (cur + m) →
    IOPTree totR proofLen (List F) F Unit Unit Out cur
  | 0, _, _, cont => cont
  | m + 1, hlt, v, cont =>
    sendScalars m (by omega) (fun i ↦ v i.castSucc)
      (IOPTree.sendMsg hlt [v (Fin.last m)] cont)

private lemma snoc_appendMsgs {a m : ℕ} {α : Type u} (f : Fin a → α) (v : Fin (m + 1) → α) :
    Fin.snoc (α := fun _ ↦ α) (appendMsgs f (fun i : Fin m ↦ v i.castSucc)) (v (Fin.last m)) =
      appendMsgs f v := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    simp only [appendMsgs, Fin.val_last, show ¬ a + m < a by omega, ↓reduceDIte]
    congr 1; ext; dsimp; omega
  · rw [Fin.snoc_castSucc]; simp only [appendMsgs, Fin.val_castSucc]; split_ifs <;> rfl

@[simp] theorem eval_sendScalars {totR : ℕ} {proofLen : Fin totR → ℕ} {F : Type u} {Out : Type v}
    (O : Unit → Unit) (P : CausalIOPProver totR proofLen (List F) F)
    {cur : ℕ} (msgs : Fin cur → List F) :
    ∀ (m : ℕ) (hlt : cur + m < totR) (v : Fin m → F)
      (cont : IOPTree totR proofLen (List F) F Unit Unit Out (cur + m)),
      (sendScalars m hlt v cont).eval O P msgs =
        cont.eval O P (appendMsgs msgs fun i ↦ [v i])
  | 0, _, _, cont => by simp only [sendScalars]; congr 1; funext i; simp [appendMsgs, i.isLt]
  | m + 1, hlt, v, cont => by
    simp only [sendScalars]
    rw [eval_sendScalars O P msgs m (by omega) (fun i ↦ v i.castSucc) _]
    simp only [IOPTree.eval_sendMsg]
    exact congrArg (cont.eval O P) (snoc_appendMsgs msgs fun i ↦ [v i])

@[simp] theorem batchesMade_sendScalars {totR : ℕ} {proofLen : Fin totR → ℕ} {F : Type u}
    {Out : Type v} (O : Unit → Unit) (P : CausalIOPProver totR proofLen (List F) F)
    {cur : ℕ} (msgs : Fin cur → List F) :
    ∀ (m : ℕ) (hlt : cur + m < totR) (v : Fin m → F)
      (cont : IOPTree totR proofLen (List F) F Unit Unit Out (cur + m)),
      (sendScalars m hlt v cont).batchesMade O P msgs =
        cont.batchesMade O P (appendMsgs msgs fun i ↦ [v i])
  | 0, _, _, cont => by simp only [sendScalars]; congr 1; funext i; simp [appendMsgs, i.isLt]
  | m + 1, hlt, v, cont => by
    simp only [sendScalars]
    rw [batchesMade_sendScalars O P msgs m (by omega) (fun i ↦ v i.castSucc) _]
    simp only [IOPTree.batchesMade_sendMsg]
    exact congrArg (cont.batchesMade O P) (snoc_appendMsgs msgs fun i ↦ [v i])

@[simp] theorem proofQueriesMade_sendScalars {totR : ℕ} {proofLen : Fin totR → ℕ} {F : Type u}
    {Out : Type v} (O : Unit → Unit) (P : CausalIOPProver totR proofLen (List F) F)
    {cur : ℕ} (msgs : Fin cur → List F) :
    ∀ (m : ℕ) (hlt : cur + m < totR) (v : Fin m → F)
      (cont : IOPTree totR proofLen (List F) F Unit Unit Out (cur + m)),
      (sendScalars m hlt v cont).proofQueriesMade O P msgs =
        cont.proofQueriesMade O P (appendMsgs msgs fun i ↦ [v i])
  | 0, _, _, cont => by simp only [sendScalars]; congr 1; funext i; simp [appendMsgs, i.isLt]
  | m + 1, hlt, v, cont => by
    simp only [sendScalars]
    rw [proofQueriesMade_sendScalars O P msgs m (by omega) (fun i ↦ v i.castSucc) _]
    simp only [IOPTree.proofQueriesMade_sendMsg]
    exact congrArg (cont.proofQueriesMade O P) (snoc_appendMsgs msgs fun i ↦ [v i])

@[simp] theorem verMsgCostMade_sendScalars {totR : ℕ} {proofLen : Fin totR → ℕ} {F : Type u}
    {Out : Type v} (O : Unit → Unit) (P : CausalIOPProver totR proofLen (List F) F)
    {cur : ℕ} (msgs : Fin cur → List F) :
    ∀ (m : ℕ) (hlt : cur + m < totR) (v : Fin m → F)
      (cont : IOPTree totR proofLen (List F) F Unit Unit Out (cur + m)),
      (sendScalars m hlt v cont).verMsgCostMade List.length O P msgs =
        m + cont.verMsgCostMade List.length O P (appendMsgs msgs fun i ↦ [v i])
  | 0, _, _, cont => by
    simp only [sendScalars, zero_add]; congr 1; funext i; simp [appendMsgs, i.isLt]
  | m + 1, hlt, v, cont => by
    simp only [sendScalars]
    rw [verMsgCostMade_sendScalars O P msgs m (by omega) (fun i ↦ v i.castSucc) _]
    simp only [IOPTree.verMsgCostMade_sendMsg, List.length_singleton]
    have hms := congrArg (cont.verMsgCostMade List.length O P)
      (snoc_appendMsgs msgs fun i ↦ [v i])
    omega

theorem sumcheckVerify_congr {F : Type u} [CommRing F] [DecidableEq F] {d ν : ℕ} {claim : F}
    {H₁ H₂ : (k : Fin ν) → (Fin k.val → F) → Fin (d + 1) → F} {z : Fin ν → F} {fv : F}
    (hH : ∀ k : Fin ν, H₁ k (prefixVec (Nat.le_of_lt k.isLt) z) =
      H₂ k (prefixVec (Nat.le_of_lt k.isLt) z)) :
    sumcheckVerify d ν claim H₁ z fv = sumcheckVerify d ν claim H₂ z fv := by
  have hcl : ∀ (k : ℕ) (hk : k ≤ ν),
      sumcheckClaim claim H₁ z k hk = sumcheckClaim claim H₂ z k hk := by
    intro k; cases k with
    | zero => intro _; rfl
    | succ k =>
      intro hk; simp only [sumcheckClaim_succ]
      exact congrArg (fun p ↦ evalPolyVec p (z ⟨k, hk⟩)) (hH ⟨k, hk⟩)
  refine Bool.eq_iff_iff.mpr ?_
  simp only [sumcheckVerify_eq_true_iff, hcl]
  refine and_congr (forall_congr' fun k ↦ ?_) Iff.rfl
  rw [show scPrefix (Nat.le_of_lt k.isLt) z = prefixVec (Nat.le_of_lt k.isLt) z from rfl, hH k]

theorem baseFoldAccepts_congr {F : Type u} [Field F] [DecidableEq F] {c μ q : ℕ} {hc : 1 ≤ c}
    {fc : FoldableCode F c μ} {z : Fin μ → F} {v : F}
    {πTop₁ πTop₂ : Fin (c * 2 ^ μ) → F}
    {H₁ H₂ : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F}
    {Pi₁ Pi₂ : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F}
    {β : Fin μ → F}
    {J : (k : Fin μ) → Fin q → Fin (c * 2 ^ (μ - 1 - k.val))}
    (hH : ∀ k : Fin μ, H₁ k (prefixVec (Nat.le_of_lt k.isLt) β) =
      H₂ k (prefixVec (Nat.le_of_lt k.isLt) β))
    (hBase : ∀ j : Fin c, baseFoldBaseWord πTop₁ Pi₁ β j = baseFoldBaseWord πTop₂ Pi₂ β j)
    (hCur : ∀ (k : Fin μ) (t : Fin q),
      Pi₁ k (prefixVec (Nat.succ_le_of_lt k.isLt) β) (J k t) =
      Pi₂ k (prefixVec (Nat.succ_le_of_lt k.isLt) β) (J k t))
    (hPrev : ∀ (k : Fin μ) (t : Fin q),
      let prev1 := baseFoldPrevOracle πTop₁ Pi₁ β k
      let prev2 := baseFoldPrevOracle πTop₂ Pi₂ β k
      let idx := J k t
      have hpow : c * 2 ^ (μ - 1 - k.val + 1) =
          c * 2 ^ (μ - 1 - k.val) + c * 2 ^ (μ - 1 - k.val) := by rw [pow_succ]; ring
      prev1 ⟨idx.val, by have := idx.isLt; omega⟩ = prev2 ⟨idx.val, by have := idx.isLt; omega⟩ ∧
      prev1 ⟨c * 2 ^ (μ - 1 - k.val) + idx.val, by have := idx.isLt; omega⟩ =
        prev2 ⟨c * 2 ^ (μ - 1 - k.val) + idx.val, by have := idx.isLt; omega⟩) :
    baseFoldAccepts hc fc z v πTop₁ H₁ Pi₁ β J = baseFoldAccepts hc fc z v πTop₂ H₂ Pi₂ β J := by
  have hcl : ∀ (k : ℕ) (hk : k ≤ μ),
      baseFoldClaim v H₁ β k hk = baseFoldClaim v H₂ β k hk := by
    intro k; cases k with
    | zero => intro _; rfl
    | succ k => intro hk; simp only [baseFoldClaim_succ, hH ⟨k, hk⟩]
  have hsc : ((List.finRange μ).all fun k ↦
      decide (evalQuad (H₁ k (prefixVec (Nat.le_of_lt k.isLt) β)) 0 +
        evalQuad (H₁ k (prefixVec (Nat.le_of_lt k.isLt) β)) 1 =
        baseFoldClaim v H₁ β k.val (Nat.le_of_lt k.isLt))) =
      ((List.finRange μ).all fun k ↦
        decide (evalQuad (H₂ k (prefixVec (Nat.le_of_lt k.isLt) β)) 0 +
          evalQuad (H₂ k (prefixVec (Nat.le_of_lt k.isLt) β)) 1 =
          baseFoldClaim v H₂ β k.val (Nat.le_of_lt k.isLt))) := by
    congr 1; funext k; rw [hH k, hcl k.val (Nat.le_of_lt k.isLt)]
  have hbc : ((List.finRange c).all fun j ↦
      decide (baseFoldBaseWord πTop₁ Pi₁ β j = baseFoldBaseWord πTop₁ Pi₁ β ⟨0, hc⟩)) =
      ((List.finRange c).all fun j ↦
        decide (baseFoldBaseWord πTop₂ Pi₂ β j = baseFoldBaseWord πTop₂ Pi₂ β ⟨0, hc⟩)) := by
    congr 1; funext j; rw [hBase j, hBase ⟨0, hc⟩]
  have hfin : decide (baseFoldBaseWord πTop₁ Pi₁ β ⟨0, hc⟩ * eqPrefix z β μ le_rfl =
      baseFoldClaim v H₁ β μ le_rfl) =
      decide (baseFoldBaseWord πTop₂ Pi₂ β ⟨0, hc⟩ * eqPrefix z β μ le_rfl =
      baseFoldClaim v H₂ β μ le_rfl) := by rw [hBase ⟨0, hc⟩, hcl μ le_rfl]
  have hfold : ((List.finRange μ).all fun k ↦
      (List.finRange q).all fun t ↦
        decide (Pi₁ k (prefixVec (Nat.succ_le_of_lt k.isLt) β) (J k t) =
          fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k)
            (baseFoldPrevOracle πTop₁ Pi₁ β k) (J k t))) =
      ((List.finRange μ).all fun k ↦
        (List.finRange q).all fun t ↦
          decide (Pi₂ k (prefixVec (Nat.succ_le_of_lt k.isLt) β) (J k t) =
            fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k)
              (baseFoldPrevOracle πTop₂ Pi₂ β k) (J k t))) := by
    congr 1; funext k; congr 1; funext t
    obtain ⟨hL, hR⟩ := hPrev k t
    have hfold_eq :
        fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop₁ Pi₁ β k) (J k t) =
        fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop₂ Pi₂ β k) (J k t) := by
      simp only [FoldableCode.foldCode_apply]
      have hpow : c * 2 ^ (μ - 1 - k.val + 1) =
          c * 2 ^ (μ - 1 - k.val) + c * 2 ^ (μ - 1 - k.val) := by rw [pow_succ]; ring
      have hL' : baseFoldPrevOracle πTop₁ Pi₁ β k ⟨(J k t).val, by have := (J k t).isLt; omega⟩ =
          baseFoldPrevOracle πTop₂ Pi₂ β k ⟨(J k t).val, by have := (J k t).isLt; omega⟩ := hL
      have hR' : baseFoldPrevOracle πTop₁ Pi₁ β k
            ⟨c * 2 ^ (μ - 1 - k.val) + (J k t).val, by have := (J k t).isLt; omega⟩ =
          baseFoldPrevOracle πTop₂ Pi₂ β k
            ⟨c * 2 ^ (μ - 1 - k.val) + (J k t).val, by have := (J k t).isLt; omega⟩ := hR
      rw [hL', hR']
    rw [hCur k t, hfold_eq]
  exact congrArg₂ (· && ·) (congrArg₂ (· && ·) (congrArg₂ (· && ·) hsc hbc) hfin) hfold

theorem length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hB x (List.mem_cons_self ..)
    have h2 := ih fun y hy ↦ hB y (List.mem_cons_of_mem x hy)
    have hmul : (xs.length + 1) * B = B + xs.length * B := by ring
    omega

/-! ### 3. 2D Zero-Padding and Arithmetic Helpers -/

/-- Embed an `s × s` matrix `W : Fin (s * s) → F` into `Fin (2 ^ (2 * μ)) → F` (`s ≤ 2 ^ μ`) by
placing entry `(r, c)` at index `r * 2 ^ μ + c` and `0` elsewhere. -/
@[expose] def pad2D {F : Type u} [Zero F] {s μ : ℕ} (_hs : s ≤ 2 ^ μ)
    (W : Fin (s * s) → F) : Fin (2 ^ (2 * μ)) → F :=
  fun idx ↦
    let r := idx.val / 2 ^ μ
    let c := idx.val % 2 ^ μ
    if hr : r < s then
      if hc : c < s then W (finProdFinEquiv (⟨r, hr⟩, ⟨c, hc⟩)) else 0
    else 0

theorem pad2D_apply {F : Type u} [Zero F] {s μ : ℕ} (hs : s ≤ 2 ^ μ)
    (W : Fin (s * s) → F) (idx : Fin (2 ^ (2 * μ))) :
    pad2D hs W idx =
      if hr : idx.val / 2 ^ μ < s then
        if hc : idx.val % 2 ^ μ < s then
          W (finProdFinEquiv (⟨idx.val / 2 ^ μ, hr⟩, ⟨idx.val % 2 ^ μ, hc⟩))
        else 0
      else 0 := rfl

theorem eqVec_split_two_mul {F : Type u} [CommRing F] {μ : ℕ}
    (pt : Fin (2 * μ) → F) (r c : Fin (2 ^ μ)) :
    eqVec pt ⟨r.val * 2 ^ μ + c.val, by
        have h2 : 2 ^ (2 * μ) = 2 ^ μ * 2 ^ μ := by rw [two_mul, pow_add]
        have hr : r.val + 1 ≤ 2 ^ μ := r.isLt; have hc := c.isLt; nlinarith⟩ =
      eqVec (fun i : Fin μ ↦ pt ⟨i.val, by omega⟩) r *
      eqVec (fun i : Fin μ ↦ pt ⟨μ + i.val, by omega⟩) c := by
  have hgen : ∀ (a b : ℕ) (p : Fin (a + b) → F) (x : Fin (2 ^ a)) (y : Fin (2 ^ b)),
      eqVec p ⟨x.val * 2 ^ b + y.val, by
          rw [pow_add]; have hx : x.val + 1 ≤ 2 ^ a := x.isLt; have hy := y.isLt; nlinarith⟩ =
        eqVec (fun i : Fin a ↦ p ⟨i.val, by omega⟩) x *
        eqVec (fun j : Fin b ↦ p ⟨a + j.val, by omega⟩) y := by
    intro a
    induction a with
    | zero =>
      intro b p x y
      have hx0 : x.val = 0 := by have := x.isLt; simp at this; omega
      simp only [hx0, zero_mul, zero_add, eqVec_zero, one_mul]
      have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (q : Fin n₁ → F) (idx : Fin (2 ^ n₁)),
          eqVec q idx =
            eqVec (fun i : Fin n₂ ↦ q (i.cast h.symm)) (idx.cast (congrArg (2 ^ ·) h)) := by
        rintro n₁ _ rfl q idx; rfl
      rw [hcast (zero_add b)]
      congr 1
    | succ a iha =>
      intro b p x y
      have hpa : 2 ^ (a + b) = 2 ^ a * 2 ^ b := pow_add 2 a b
      have hsucc : a + 1 + b = (a + b) + 1 := by omega
      have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (q : Fin n₁ → F) (idx : Fin (2 ^ n₁)),
          eqVec q idx =
            eqVec (fun i : Fin n₂ ↦ q (i.cast h.symm)) (idx.cast (congrArg (2 ^ ·) h)) := by
        rintro n₁ _ rfl q idx; rfl
      rw [hcast hsucc]
      conv_lhs => rw [eqVec_succ_eq]
      by_cases hx : x.val < 2 ^ a
      · have hlt : x.val * 2 ^ b + y.val < 2 ^ (a + b) := by
          rw [hpa]; have : x.val + 1 ≤ 2 ^ a := hx; have := y.isLt; nlinarith
        simp only [Fin.val_cast, hlt, ↓reduceDIte]
        have hih := iha b (fun i : Fin (a + b) ↦ p ⟨i.val + 1, by omega⟩) ⟨x.val, hx⟩ y
        have h0 : p (Fin.cast hsucc.symm 0) = p ⟨0, by omega⟩ := rfl
        have hcomp : ((fun i : Fin (a + b + 1) ↦ p (Fin.cast hsucc.symm i)) ∘ Fin.succ) =
            fun i : Fin (a + b) ↦ p ⟨i.val + 1, by omega⟩ := by funext i; rfl
        rw [h0, hcomp, hih, eqVec_succ_of_lt _ _ hx, mul_assoc]
        congr 1
        exact congrArg₂ (· * ·) (congrArg (eqVec · _) (funext fun _ ↦ rfl))
          (congrArg (eqVec · y) (funext fun j ↦ congrArg p (Fin.ext (by dsimp; omega))))
      · have hge : ¬ x.val * 2 ^ b + y.val < 2 ^ (a + b) := by
          rw [hpa]
          have := Nat.mul_le_mul_right (2 ^ b) (Nat.le_of_not_lt hx)
          omega
        simp only [Fin.val_cast, hge, ↓reduceDIte]
        have hsub : x.val * 2 ^ b + y.val - 2 ^ (a + b) = (x.val - 2 ^ a) * 2 ^ b + y.val := by
          rw [hpa, Nat.sub_mul]
          have : 2 ^ a * 2 ^ b ≤ x.val * 2 ^ b := Nat.mul_le_mul_right _ (Nat.le_of_not_lt hx)
          omega
        have hx' : x.val - 2 ^ a < 2 ^ a := by
          have h2a : 2 ^ (a + 1) = 2 ^ a * 2 := pow_succ 2 a
          have hxlt := x.isLt; omega
        have hih := iha b (fun i : Fin (a + b) ↦ p ⟨i.val + 1, by omega⟩) ⟨x.val - 2 ^ a, hx'⟩ y
        have h0 : p (Fin.cast hsucc.symm 0) = p ⟨0, by omega⟩ := rfl
        have hcomp : ((fun i : Fin (a + b + 1) ↦ p (Fin.cast hsucc.symm i)) ∘ Fin.succ) =
            fun i : Fin (a + b) ↦ p ⟨i.val + 1, by omega⟩ := by funext i; rfl
        have hidx : (⟨x.val * 2 ^ b + y.val - 2 ^ (a + b), by
            rw [hsub, hpa]; have : (x.val - 2 ^ a) + 1 ≤ 2 ^ a := hx'; have := y.isLt
            nlinarith⟩ : Fin (2 ^ (a + b))) =
            ⟨(x.val - 2 ^ a) * 2 ^ b + y.val, by
              rw [hpa]; have : (x.val - 2 ^ a) + 1 ≤ 2 ^ a := hx'; have := y.isLt; nlinarith⟩ :=
          Fin.ext hsub
        rw [h0, hcomp, hidx, hih, eqVec_succ_of_ge _ _ hx, mul_assoc]
        congr 1
        exact congrArg₂ (· * ·) (congrArg (eqVec · _) (funext fun _ ↦ rfl))
          (congrArg (eqVec · y) (funext fun j ↦ congrArg p (Fin.ext (by dsimp; omega))))
  have h2m : 2 * μ = μ + μ := two_mul μ
  have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (q : Fin n₁ → F) (idx : Fin (2 ^ n₁)),
      eqVec q idx = eqVec (fun i : Fin n₂ ↦ q (i.cast h.symm)) (idx.cast (congrArg (2 ^ ·) h)) := by
    rintro n₁ _ rfl q idx; rfl
  rw [hcast h2m]
  exact hgen μ μ (fun i : Fin (μ + μ) ↦ pt (i.cast h2m.symm)) r c

/-- The multilinear extension of `pad2D hs W` at `pt = (aPt, bPt)` equals
`tsBilinearEval W (eqVec aPt|_s) (eqVec bPt|_s)`. -/
theorem mleEval_pad2D_eq_tsBilinearEval {F : Type u} [CommRing F] {s μ : ℕ}
    (hs : s ≤ 2 ^ μ) (W : Fin (s * s) → F) (pt : Fin (2 * μ) → F) :
    mleEval (pad2D hs W) pt =
      tsBilinearEval W
        (fun r : Fin s ↦ eqVec (fun i : Fin μ ↦ pt ⟨i.val, by omega⟩)
          ⟨r.val, lt_of_lt_of_le r.isLt hs⟩)
        (fun c : Fin s ↦ eqVec (fun i : Fin μ ↦ pt ⟨μ + i.val, by omega⟩)
          ⟨c.val, lt_of_lt_of_le c.isLt hs⟩) := by
  rw [mleEval_eq_sum, tsBilinearEval_eq]
  have hpow : 2 ^ (2 * μ) = 2 ^ μ * 2 ^ μ := by rw [two_mul, pow_add]
  have hpos : 0 < 2 ^ μ := by positivity
  let e : Fin (2 ^ (2 * μ)) ≃ Fin (2 ^ μ) × Fin (2 ^ μ) :=
    (Fin.castOrderIso hpow).toEquiv.trans finProdFinEquiv.symm
  rw [Fintype.sum_equiv e _ (fun p ↦ pad2D hs W (e.symm p) * eqVec pt (e.symm p))
    (fun x ↦ by simp), Fintype.sum_prod_type]
  have hsum_s : ∀ (g : Fin s → F),
      (∑ x : Fin (2 ^ μ), if hx : x.val < s then g ⟨x.val, hx⟩ else 0) =
        ∑ xs : Fin s, g xs := fun g ↦ by
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun x : Fin (2 ^ μ) ↦ x.val < s)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun x hx ↦ ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val (n := s)) h))
        (fun xs _ ↦ ⟨⟨xs.val, lt_of_lt_of_le xs.isLt hs⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, xs.isLt⟩, rfl⟩)
        (fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2])
    · intro x _ hx
      have hnot : ¬ x.val < s := by simpa using hx
      simp [hnot]
  have hstep1 : ∀ r : Fin (2 ^ μ),
      (∑ c : Fin (2 ^ μ), pad2D hs W (e.symm (r, c)) * eqVec pt (e.symm (r, c))) =
      if hr : r.val < s then
        ∑ c : Fin s,
          eqVec (fun i : Fin μ ↦ pt ⟨i.val, by omega⟩) ⟨r.val, lt_of_lt_of_le hr hs⟩ *
            W (finProdFinEquiv (⟨r.val, hr⟩, c)) *
            eqVec (fun i : Fin μ ↦ pt ⟨μ + i.val, by omega⟩) ⟨c.val, lt_of_lt_of_le c.isLt hs⟩
      else 0 := by
    intro r
    have hdiv : ∀ c : Fin (2 ^ μ), (r.val * 2 ^ μ + c.val) / 2 ^ μ = r.val := fun c ↦ by
      rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt c.isLt, add_zero]
    have hmod : ∀ c : Fin (2 ^ μ), (r.val * 2 ^ μ + c.val) % 2 ^ μ = c.val := fun c ↦ by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    by_cases hr : r.val < s
    · simp only [hr, ↓reduceDIte]
      rw [← hsum_s (fun c : Fin s ↦
        eqVec (fun i : Fin μ ↦ pt ⟨i.val, by omega⟩) ⟨r.val, lt_of_lt_of_le hr hs⟩ *
          W (finProdFinEquiv (⟨r.val, hr⟩, c)) *
          eqVec (fun i : Fin μ ↦ pt ⟨μ + i.val, by omega⟩) ⟨c.val, lt_of_lt_of_le c.isLt hs⟩)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have heq_val : (e.symm (r, c)).val = r.val * 2 ^ μ + c.val := by
        simp [e, finProdFinEquiv]; ring
      by_cases hc : c.val < s
      · simp only [hc, ↓reduceDIte, pad2D, heq_val, hdiv c, hmod c, hr]
        have heqv : eqVec pt (e.symm (r, c)) =
            eqVec (fun i : Fin μ ↦ pt ⟨i.val, by omega⟩) r *
            eqVec (fun i : Fin μ ↦ pt ⟨μ + i.val, by omega⟩) c := by
          have hfin : e.symm (r, c) =
              ⟨r.val * 2 ^ μ + c.val, by
                have hr' : r.val + 1 ≤ 2 ^ μ := r.isLt; have hc' := c.isLt; rw [hpow]; nlinarith⟩ :=
            Fin.ext heq_val
          rw [hfin]; exact eqVec_split_two_mul pt r c
        rw [heqv]; ring
      · simp [pad2D, heq_val, hdiv c, hmod c, hr, hc]
    · simp only [hr, ↓reduceDIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have heq_val : (e.symm (r, c)).val = r.val * 2 ^ μ + c.val := by
        simp [e, finProdFinEquiv]; ring
      simp [pad2D, heq_val, hdiv c, hr]
  simp_rw [hstep1]
  exact hsum_s fun r : Fin s ↦
    ∑ c : Fin s,
      eqVec (fun i : Fin μ ↦ pt ⟨i.val, by omega⟩) ⟨r.val, lt_of_lt_of_le r.isLt hs⟩ *
        W (finProdFinEquiv (r, c)) *
        eqVec (fun i : Fin μ ↦ pt ⟨μ + i.val, by omega⟩) ⟨c.val, lt_of_lt_of_le c.isLt hs⟩

theorem clog_le_log_sq_add_one {s : ℕ} (_hs1 : 1 ≤ s) :
    Nat.clog 2 s ≤ Nat.log 2 (s * s) + 1 := by
  have h1 : s ≤ 2 ^ (Nat.log 2 (s * s) + 1) := by
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (s * s)
    have hss : s ≤ s * s := Nat.le_mul_self s; omega
  exact (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr h1

theorem pow_clog_le_two_mul {s : ℕ} (hs1 : 1 ≤ s) : 2 ^ Nat.clog 2 s ≤ 2 * s := by
  rcases Nat.eq_or_lt_of_le hs1 with rfl | hgt
  · simp
  · have hpos : 0 < Nat.clog 2 s := Nat.clog_pos (by omega) hgt
    have hlt : 2 ^ (Nat.clog 2 s - 1) < s := by
      by_contra hle; push Not at hle
      have := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hle
      omega
    have hpow : 2 ^ Nat.clog 2 s = 2 * 2 ^ (Nat.clog 2 s - 1) := by
      have : Nat.clog 2 s = (Nat.clog 2 s - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    omega

theorem clog_add_one_le_two_mul {s : ℕ} (hs1 : 1 ≤ s) : Nat.clog 2 s + 1 ≤ 2 * s := by
  have hle : Nat.clog 2 s ≤ s := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr
    (le_of_lt Nat.lt_two_pow_self)
  omega

/-- Congruence lemma for `tsBatchAccepts` avoiding expensive `whnf` on `baseFoldAccepts`. -/
theorem tsBatchAccepts_congr {F : Type u} [Field F] [DecidableEq F]
    {s ℓ c μ M_cnt E_cnt qCol qRow : ℕ}
    (hc : 1 ≤ c) (E₀ : LinearEncodableCode F s ℓ)
    (hs : s ≤ 2 ^ μ) (fc : FoldableCode F c μ)
    {Ms₁ Ms₂ : Fin M_cnt → Fin (ℓ * ℓ) → F} (matIdx : Fin E_cnt → Fin M_cnt)
    (aVec bVec : Fin E_cnt → Fin s → F) (vals : Fin E_cnt → F) (zProx : Fin μ → F)
    {πProx₁ πProx₂ : Fin M_cnt → Fin (c * 2 ^ μ) → F}
    {πEval₁ πEval₂ : Fin E_cnt → Fin (c * 2 ^ μ) → F} (jCol : Fin qCol → Fin ℓ)
    {πCol₁ πCol₂ : Fin M_cnt → Fin qCol → Fin (c * 2 ^ μ) → F}
    (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F)
    {H_sc₁ H_sc₂ : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F} (z_sc : Fin μ → F)
    {y_sc₁ y_sc₂ : Fin (tsNumVecs M_cnt E_cnt qCol) → F}
    (η : Fin (tsNumVecs M_cnt E_cnt qCol) → F)
    {H_bf₁ H_bf₂ : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F}
    {Pi_bf₁ Pi_bf₂ : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F}
    (β_bf : Fin μ → F)
    (J_bf : (k : Fin μ) → Fin 64 → Fin (c * 2 ^ (μ - 1 - k.val)))
    (hComb : tsCombRhs Ms₁ vals jCol iRow γ = tsCombRhs Ms₂ vals jCol iRow γ)
    (hY : y_sc₁ = y_sc₂)
    (hHsc : ∀ k : Fin μ, H_sc₁ k (prefixVec (Nat.le_of_lt k.isLt) z_sc) =
      H_sc₂ k (prefixVec (Nat.le_of_lt k.isLt) z_sc))
    (hHbf : ∀ k : Fin μ, H_bf₁ k (prefixVec (Nat.le_of_lt k.isLt) β_bf) =
      H_bf₂ k (prefixVec (Nat.le_of_lt k.isLt) β_bf))
    (hBase : ∀ j : Fin c,
      baseFoldBaseWord (fun idx ↦ ∑ v, η v * tsPackVecs πProx₁ πEval₁ πCol₁ v idx) Pi_bf₁ β_bf j =
      baseFoldBaseWord (fun idx ↦ ∑ v, η v * tsPackVecs πProx₂ πEval₂ πCol₂ v idx) Pi_bf₂ β_bf j)
    (hCur : ∀ (k : Fin μ) (t : Fin 64),
      Pi_bf₁ k (prefixVec (Nat.succ_le_of_lt k.isLt) β_bf) (J_bf k t) =
      Pi_bf₂ k (prefixVec (Nat.succ_le_of_lt k.isLt) β_bf) (J_bf k t))
    (hPrev : ∀ (k : Fin μ) (t : Fin 64),
      let prev1 := baseFoldPrevOracle
        (fun idx ↦ ∑ v, η v * tsPackVecs πProx₁ πEval₁ πCol₁ v idx) Pi_bf₁ β_bf k
      let prev2 := baseFoldPrevOracle
        (fun idx ↦ ∑ v, η v * tsPackVecs πProx₂ πEval₂ πCol₂ v idx) Pi_bf₂ β_bf k
      let idx := J_bf k t
      have hpow : c * 2 ^ (μ - 1 - k.val + 1) =
          c * 2 ^ (μ - 1 - k.val) + c * 2 ^ (μ - 1 - k.val) := by rw [pow_succ]; ring
      prev1 ⟨idx.val, by have := idx.isLt; omega⟩ = prev2 ⟨idx.val, by have := idx.isLt; omega⟩ ∧
      prev1 ⟨c * 2 ^ (μ - 1 - k.val) + idx.val, by have := idx.isLt; omega⟩ =
        prev2 ⟨c * 2 ^ (μ - 1 - k.val) + idx.val, by have := idx.isLt; omega⟩) :
    tsBatchAccepts hc E₀ hs fc Ms₁ matIdx aVec bVec vals zProx πProx₁ πEval₁ jCol πCol₁ iRow γ
        H_sc₁ z_sc y_sc₁ η H_bf₁ Pi_bf₁ β_bf J_bf =
      tsBatchAccepts hc E₀ hs fc Ms₂ matIdx aVec bVec vals zProx πProx₂ πEval₂ jCol πCol₂ iRow γ
        H_sc₂ z_sc y_sc₂ η H_bf₂ Pi_bf₂ β_bf J_bf := by
  subst hY
  rw [tsBatchAccepts_eq, tsBatchAccepts_eq, hComb]
  exact congrArg₂ (· && ·) (sumcheckVerify_congr hHsc)
    (baseFoldAccepts_congr hHbf hBase hCur hPrev)

end PaperLib.Complexity
