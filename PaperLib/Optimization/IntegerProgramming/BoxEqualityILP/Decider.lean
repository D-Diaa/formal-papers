module

public import PaperLib.Computability.Complexity.BinaryArith.PolyTime
public import PaperLib.Computability.Complexity.DelimitedList
public import PaperLib.Computability.ParameterizedComplexity.Basic
public import PaperLib.Optimization.IntegerProgramming.BoxEqualityILP.Defs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import PaperLib.Optimization.IntegerProgramming.BoxEqualityILP.DeterminantEval
import PaperLib.Optimization.IntegerProgramming.KernelProximity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Computability.Primrec.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Unconditional FPT Decider for Bounded-Coefficient Box-Constrained Equality ILPs

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that feasibility of box-constrained equality integer linear programs
`Optimization.BoxEqualityILP` (`A x = b`, `lb ≤ x ≤ ub`, `x ∈ ℤ^d`) is fixed-parameter tractable
parameterized by `boxEqualityILPParam P = Nat.pair P.numEqs (Nat.pair P.numVars P.maxAbsEntry)`:

1. **Stage 1 (`stage1`, `computableInFPTTime_stage1`)**: extracts `(k, d)` in unary from
   `P.toIntList`, computes `M = P.maxAbsEntry` via a polynomial-time binary maximum scan, converts
   `M` to unary, and expands the FPT search bounds `(k + 1) ^ k`, `(d + 1) ^ k`, `2 ^ d`,
   `B = d * (k + 1) ^ k * (M + 1) ^ k`, and `(2 * B + 1) ^ d`.
2. **Stage 2 (`stage2Decider`, `computableInPolyTime_stage2Decider`)**: enumerates all rank-`r`
   row/column basic selections (`r ≤ min k d`) and boundary assignments `ε ∈ {0, 1}^d`, evaluates
   `boxVertexDenom` and `boxVertexVec` in polynomial time via
   `Optimization.computableInPolyTime_matrixDet`, and searches the proximity box `[-B, B]^d` around
   `Int.tdiv v D.natAbs` for an exact integer solution.
3. **Soundness, completeness, and complexity corollaries**: invokes
   `Optimization.exists_boxEquality_rational_vertex` and
   `Optimization.exists_boxEquality_int_near_rational` to prove
   `boxEqualityILPFeasibleLanguage_inFPT`, `inFPT_of_fptReducible_boxEqualityILP`,
   `inFPT_of_polyTimeMap_boxEqualityILP`, `boxEqualityILPFixed_inP`, and the non-vacuity witness
   `exists_boxEqualityILP_decider_witness`.

## Main declarations

- `Optimization.boxEqualityILPFeasibleLanguage_inFPT`
- `Optimization.inFPT_of_fptReducible_boxEqualityILP`
- `Optimization.inFPT_of_polyTimeMap_boxEqualityILP`
- `Optimization.boxEqualityILPFixed_inP`
- `Optimization.exists_boxEqualityILP_decider_witness`

## Formalization notes

None.
-/

public section

namespace Optimization

open Computability PaperLib.Computability
open Turing.MultiTapeTM (encPair encBits encUnary encBool encNat encIntBin encList)
open scoped Matrix

private abbrev MT := @Turing.MultiTapeTM.ComputableInPolyTime

private local instance instHasCslibEncodingBinaryNat : HasCslibEncoding encodeBinaryNat encNat :=
  HasCslibEncoding.of_eq fun n ↦ by rw [encodeBinaryNat_def, Turing.MultiTapeTM.encNat_apply]

private local instance instHasCslibEncodingBinaryInt : HasCslibEncoding encodeBinaryInt encIntBin :=
  HasCslibEncoding.of_eq fun z ↦ by
    rw [encodeBinaryInt_def, Turing.MultiTapeTM.encIntBin_apply, encodeBinaryNat_def]

private local instance instHasCslibEncodingBinaryIntList :
    HasCslibEncoding encodeBinaryIntList (encList encIntBin) :=
  HasCslibEncoding.of_framedList fun zs ↦ by
    simp [encodeBinaryIntList_def, encodeFramedBoolLists_def, encodeBinaryInt_def,
      Turing.MultiTapeTM.encIntBin_apply, encodeBinaryNat_def, List.flatMap_map]

private lemma cslib_tupleDigit :
    MT (fun q : (ℕ × ℕ) × ℕ ↦ tupleDigit q.fst.fst q.fst.snd q.snd)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  have hdiv : ∀ b code p : ℕ, (fun x ↦ x / b)^[p] code = code / b ^ p := fun b code p ↦ by
    induction p with
    | zero => simp
    | succ p ih => rw [Function.iterate_succ_apply', ih, Nat.div_div_eq_div_mul, ← pow_succ]
  have hbd : MT (fun q : (ℕ × ℕ) × ℕ ↦ q.fst.snd)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by fun_prop
  have hiter : MT (fun q : (ℕ × ℕ) × ℕ ↦ (fun x ↦ x / q.fst.fst)^[q.snd] q.fst.snd)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.iterateWith (par := fun q ↦ q.fst.fst)
      (count := Prod.snd) (init := fun q ↦ q.fst.snd) (step := fun b x ↦ x / b)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hbd.polyBounded
      fun q i _ ↦ by simpa [Turing.MultiTapeTM.encUnary_apply, hdiv] using Nat.div_le_self _ _
  exact (Turing.MultiTapeTM.ComputableInPolyTime.unary_mod.comp
    (hiter.prod (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).fst')).of_enc_eq fun q ↦
      congrArg encUnary (by simp only [Function.comp_apply, tupleDigit_def, hdiv])

section CslibHelpers

open Turing.MultiTapeTM.ComputableInPolyTime (fst snd range anyWithInput allWithInput iterateWith
  foldlWith mapWithInput intBin_prod_range intBin_sum intBin_isNeg intBin_neg intBin_natAbs
  intBin_signMagnitude' binary_div binary_le' unary_min bool_not decide_eq')

variable {α : Type} {enc : α ↪ List Bool}

@[local fun_prop] private lemma cslib_tupleDigit_comp {fb fc fp : α → ℕ}
    (hb : MT fb enc encUnary) (hc : MT fc enc encUnary) (hp : MT fp enc encUnary) :
    MT (fun a ↦ tupleDigit (fb a) (fc a) (fp a)) enc encUnary :=
  cslib_tupleDigit.comp ((hb.prod hc).prod hp)

@[local fun_prop] private lemma cslib_unary_eq {f g : α → ℕ}
    (hf : MT f enc encUnary) (hg : MT g enc encUnary) :
    MT (fun a ↦ decide (f a = g a)) enc encBool := decide_eq' hf hg

@[local fun_prop] private lemma cslib_unary_ne {f g : α → ℕ}
    (hf : MT f enc encUnary) (hg : MT g enc encUnary) :
    MT (fun a ↦ decide (f a ≠ g a)) enc encBool :=
  (bool_not.comp (cslib_unary_eq hf hg)).of_enc_eq fun _ ↦ congrArg encBool (by simp)

@[local fun_prop] private lemma cslib_intBin_eq {f g : α → ℤ}
    (hf : MT f enc encIntBin) (hg : MT g enc encIntBin) :
    MT (fun a ↦ decide (f a = g a)) enc encBool := decide_eq' hf hg

@[local fun_prop] private lemma cslib_intBin_sum_range {f : α → ℕ → ℤ} {r : α → ℕ}
    (hr : MT r enc encUnary)
    (hf : MT (fun p : α × ℕ ↦ f p.fst p.snd) (encPair enc encUnary) encIntBin) :
    MT (fun a ↦ ∑ i ∈ Finset.range (r a), f a i) enc encIntBin := by
  convert intBin_sum.comp (mapWithInput (f := f) (range.comp hr) hf) using 1
  funext a
  have he : (List.range (r a)).toFinset = Finset.range (r a) := by ext; simp
  simpa only [he, Function.comp_apply] using
    List.sum_toFinset (f a) (l := List.range (r a)) List.nodup_range

@[local fun_prop] private lemma cslib_intBin_tdiv_nat {fz : α → ℤ} {fd : α → ℕ}
    (hz : MT fz enc encIntBin) (hd : MT fd enc encNat) :
    MT (fun a ↦ Int.tdiv (fz a) (fd a : ℤ)) enc encIntBin := by
  have hq := binary_div.comp ((intBin_natAbs.comp hz).prod hd)
  refine (intBin_signMagnitude' (intBin_isNeg.comp hz) hq).of_enc_eq fun a ↦ congrArg encIntBin ?_
  cases h : fz a with
  | ofNat n => simp [h, Int.tdiv]
  | negSucc n =>
    simp only [h, Int.tdiv, Function.comp_apply, Int.negSucc_lt_zero, decide_true, ↓reduceIte,
      Int.natAbs_negSucc]
    cases (n + 1) / fd a <;> simp

@[local fun_prop] private lemma cslib_isInjTupleCode {fk fr fs : α → ℕ}
    (hk : MT fk enc encUnary) (hr : MT fr enc encUnary) (hs : MT fs enc encUnary) :
    MT (fun a ↦ isInjTupleCode (fk a) (fr a) (fs a)) enc encBool := by
  simp_rw [isInjTupleCode_def]; fun_prop

@[local fun_prop] private lemma cslib_tupleCodeInvCount {fk fr fs : α → ℕ}
    (hk : MT fk enc encUnary) (hr : MT fr enc encUnary) (hs : MT fs enc encUnary) :
    MT (fun a ↦ tupleCodeInvCount (fk a) (fr a) (fs a)) enc encUnary := by
  simp_rw [tupleCodeInvCount_def]; fun_prop

private lemma cslib_matrixDet {k r powK : α → ℕ}
    {M : ∀ x : α, Matrix (Fin (r x)) (Fin (r x)) ℤ} {entry : α → ℕ → ℕ → ℤ}
    (hk : MT k enc encUnary) (hr : MT r enc encUnary) (hrk : ∀ x, r x ≤ k x)
    (hpowK : MT powK enc encUnary) (hpowK_eq : ∀ x, powK x = (k x + 1) ^ k x)
    (hM : MT (fun q : (α × ℕ) × ℕ ↦ entry q.fst.fst q.fst.snd q.snd)
      (encPair (encPair enc encUnary) encUnary) encIntBin)
    (hMeq : ∀ x (p q : Fin (r x)), entry x p.val q.val = M x p q) :
    MT (fun x ↦ (M x).det) enc encIntBin := by
  have hfac : MT (fun q : (α × ℕ) × ℕ ↦
      entry q.fst.fst q.snd (tupleDigit (k q.fst.fst + 1) q.fst.snd q.snd))
      (encPair (encPair enc encUnary) encUnary) encIntBin :=
    hM.comp (by fun_prop : MT
      (fun q : (α × ℕ) × ℕ ↦ ((q.fst.fst, q.snd), tupleDigit (k q.fst.fst + 1) q.fst.snd q.snd))
      (encPair (encPair enc encUnary) encUnary) (encPair (encPair enc encUnary) encUnary))
  have hr' : MT (fun p : α × ℕ ↦ r p.fst) (encPair enc encUnary) encUnary :=
    hr.comp (fst enc encUnary)
  have hprod := intBin_prod_range (enc := encPair enc encUnary) hfac hr'
  have hinj : MT (fun p : α × ℕ ↦ isInjTupleCode (k p.fst) (r p.fst) p.snd)
      (encPair enc encUnary) encBool := by fun_prop
  have hpar : MT (fun p : α × ℕ ↦ decide (tupleCodeInvCount (k p.fst) (r p.fst) p.snd % 2 = 0))
      (encPair enc encUnary) encBool := by fun_prop
  let fTerm (x : α) (s : ℕ) : ℤ :=
    if isInjTupleCode (k x) (r x) s then
      (if decide (tupleCodeInvCount (k x) (r x) s % 2 = 0) then 1 else -1) *
        ∏ i ∈ Finset.range (r x), entry x i (tupleDigit (k x + 1) s i)
    else 0
  have hterm : MT (fun p : α × ℕ ↦ fTerm p.fst p.snd) (encPair enc encUnary) encIntBin :=
    (hinj.ite' ((hpar.ite' (.const 1) (.const (-1))).intBin_mul' hprod) (.const 0)).of_enc_eq
      fun _ ↦ rfl
  refine (cslib_intBin_sum_range (f := fTerm) hpowK hterm).of_enc_eq fun x ↦ congrArg encIntBin ?_
  rw [hpowK_eq x, ← sum_range_detTermOfCode_eq_det (hrk x) (M x)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [detTermOfCode_def]
  by_cases h : isInjTupleCode (k x) (r x) s = true
  · simp only [fTerm, h, ↓reduceIte, decide_eq_true_eq]
    congr 1; refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpr : p < r x := Finset.mem_range.mp hp
    have hqr : tupleDigit (k x + 1) s p < r x := by
      simp only [isInjTupleCode_def, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        decide_eq_true_eq] at h
      exact h.left.left p hpr
    simp only [hpr, hqr, ↓reduceDIte, hMeq x ⟨p, hpr⟩ ⟨_, hqr⟩]
  · simp [fTerm, h]

/-! ### Section 1: Stage-1 FPT Parameter Extraction and Bound Expansion -/

private abbrev Stage1a := List ℤ × (ℕ × ℕ)

private abbrev BoundsTuple := (ℕ × ℕ) × (ℕ × ℕ × ℕ)

private abbrev BoxMid := Stage1a × BoundsTuple

private def encStage1a : Stage1a → List (Bool ⊕ (Unit ⊕ Unit)) :=
  encodeProdList encodeBinaryIntList (encodeProdList unaryUnit unaryUnit)

private abbrev cslibStage1a : Stage1a ↪ List Bool :=
  encPair (encList encIntBin) (encPair encUnary encUnary)

private local instance instHasCslibEncodingStage1a : HasCslibEncoding encStage1a cslibStage1a :=
  inferInstanceAs (HasCslibEncoding (encodeProdList encodeBinaryIntList
    (encodeProdList unaryUnit unaryUnit)) cslibStage1a)

private def encBounds : BoundsTuple → List ((Unit ⊕ Unit) ⊕ (Unit ⊕ (Unit ⊕ Unit))) :=
  encodeProdList (encodeProdList unaryUnit unaryUnit)
    (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit))

private abbrev cslibBounds : BoundsTuple ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encUnary (encPair encUnary encUnary))

private local instance instHasCslibEncodingBounds : HasCslibEncoding encBounds cslibBounds :=
  inferInstanceAs (HasCslibEncoding (encodeProdList (encodeProdList unaryUnit unaryUnit)
    (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit))) cslibBounds)

private def encBoxMid :
    BoxMid → List ((Bool ⊕ (Unit ⊕ Unit)) ⊕ ((Unit ⊕ Unit) ⊕ (Unit ⊕ (Unit ⊕ Unit)))) :=
  encodeProdList encStage1a encBounds

private def cslibBoxMid : BoxMid ↪ List Bool := encPair cslibStage1a cslibBounds

private local instance instHasCslibEncodingBoxMid : HasCslibEncoding encBoxMid cslibBoxMid :=
  inferInstanceAs (HasCslibEncoding (encodeProdList encStage1a encBounds)
    (encPair cslibStage1a cslibBounds))

private def stage1a (P : BoxEqualityILP) : Stage1a :=
  (P.toIntList, (P.numEqs, P.numVars))

private def elemAbsAt (q : Stage1a × ℕ) : ℕ :=
  (q.fst.fst.getD (2 + (q.snd / q.fst.snd.snd) * (1 + q.fst.snd.snd) + 1 +
    (q.snd % q.fst.snd.snd)) 0).natAbs

private def maxEntryPrefix (w : Stage1a) (m : ℕ) : ℕ :=
  Finset.sup (Finset.range m) fun idx ↦ elemAbsAt (w, idx)

private lemma maxEntryPrefix_stage1a (P : BoxEqualityILP) :
    maxEntryPrefix (stage1a P) (P.numEqs * P.numVars) = P.maxAbsEntry := by
  refine le_antisymm ?_ ?_
  · rw [maxEntryPrefix, Finset.sup_le_iff]
    intro idx hidx
    rw [Finset.mem_range] at hidx
    have hd_pos : 0 < P.numVars := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hidx
    have hi : idx / P.numVars < P.numEqs := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hj : idx % P.numVars < P.numVars := Nat.mod_lt _ hd_pos
    dsimp only [elemAbsAt, stage1a]
    rw [P.getD_toIntList_A ⟨idx / P.numVars, hi⟩ ⟨idx % P.numVars, hj⟩]
    exact P.natAbs_le_maxAbsEntry _ _
  · rw [P.maxAbsEntry_le_iff]
    intro i j
    have hidx : i.val * P.numVars + j.val < P.numEqs * P.numVars := by
      have hi1 : i.val + 1 ≤ P.numEqs := i.isLt
      nlinarith [j.isLt]
    have hdiv : (i.val * P.numVars + j.val) / P.numVars = i.val := by
      rw [Nat.mul_comm i.val P.numVars, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),
        Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (i.val * P.numVars + j.val) % P.numVars = j.val := by
      rw [Nat.mul_comm i.val P.numVars, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have helem : elemAbsAt (stage1a P, i.val * P.numVars + j.val) = (P.A i j).natAbs := by
      dsimp only [elemAbsAt, stage1a]; rw [hdiv, hmod, P.getD_toIntList_A i j]
    rw [← helem]
    exact Finset.le_sup (f := fun idx ↦ elemAbsAt (stage1a P, idx)) (Finset.mem_range.mpr hidx)

private lemma computableInPolyTime_maxEntryPrefix :
    ComputableInPolyTime encStage1a encodeBinaryNat
      (fun w ↦ maxEntryPrefix w (w.snd.fst * w.snd.snd)) := by
  have hfold_eq : ∀ w m,
      (List.range m).foldl (fun acc idx ↦ max acc (elemAbsAt (w, idx))) 0 = maxEntryPrefix w m := by
    intro w m; induction m with
    | zero => simp [maxEntryPrefix]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        maxEntryPrefix, maxEntryPrefix, Finset.range_add_one, Finset.sup_insert, max_comm]
  have helem : MT (fun q : (Stage1a × ℕ) × ℕ ↦ elemAbsAt (q.fst.fst, q.snd))
      (encPair (encPair cslibStage1a encNat) encUnary) encNat := by
    dsimp only [elemAbsAt]; fun_prop
  have hacc : MT (fun q : (Stage1a × ℕ) × ℕ ↦ q.fst.snd)
      (encPair (encPair cslibStage1a encNat) encUnary) encNat := (fst _ _).snd'
  have hmax : MT (fun q : (Stage1a × ℕ) × ℕ ↦ max q.fst.snd (elemAbsAt (q.fst.fst, q.snd)))
      (encPair (encPair cslibStage1a encNat) encUnary) encNat :=
    ((binary_le' hacc helem).ite' helem hacc).of_enc_eq fun q ↦
      congrArg encNat (by
        by_cases h : q.fst.snd ≤ elemAbsAt (q.fst.fst, q.snd) <;> simp [h, Nat.le_of_not_le])
  have hlen : ∀ w m, (encNat (maxEntryPrefix w m)).length ≤ (cslibStage1a w).length := fun w m ↦ by
    have hzs : (encNat (maxEntryPrefix w m)).length ≤ (encList encIntBin w.fst).length := by
      induction m with
      | zero => simp [maxEntryPrefix]
      | succ m ih =>
        rw [maxEntryPrefix, Finset.range_add_one, Finset.sup_insert]
        change (encNat (max (elemAbsAt (w, m)) (maxEntryPrefix w m))).length ≤ _
        rcases le_total (elemAbsAt (w, m)) (maxEntryPrefix w m) with h | h
        · rwa [max_eq_right h]
        · rw [max_eq_left h, elemAbsAt]
          by_cases hlt : 2 + (m / w.snd.snd) * (1 + w.snd.snd) + 1 + (m % w.snd.snd) < w.fst.length
          · rw [List.getD_eq_getElem _ _ hlt]
            have hmem := Turing.MultiTapeTM.length_le_encList_of_mem encIntBin
              (List.getElem_mem hlt)
            simp only [Turing.MultiTapeTM.length_encIntBin, Turing.MultiTapeTM.encNat_apply,
              ← Nat.size_eq_bits_len] at hmem ⊢
            omega
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; simp
    exact hzs.trans (Turing.MultiTapeTM.length_le_encPair_left _ _ w)
  refine computableInPolyTime_of_cslib <|
    (foldlWith (encIn := cslibStage1a) (encA := encUnary) (encL := encList encUnary)
      (encB := encNat) (encP := cslibStage1a) (par := id)
      (list := fun w ↦ List.range (w.snd.fst * w.snd.snd)) (init := fun _ ↦ 0)
      (step := fun w acc idx ↦ max acc (elemAbsAt (w, idx)))
      .id' (by fun_prop) (.const 0) hmax .self
      fun w i _ ↦ by rw [List.take_range, hfold_eq]; exact hlen w _).of_enc_eq
      fun w ↦ congrArg encNat (hfold_eq w _).symm

private def stage1 (P : BoxEqualityILP) : BoxMid :=
  let k := P.numEqs
  let d := P.numVars
  let M := P.maxAbsEntry
  let powK := (k + 1) ^ k
  let B := d * powK * (M + 1) ^ k
  (stage1a P, ((powK, (d + 1) ^ k), (2 ^ d, B, (2 * B + 1) ^ d)))

private lemma computableInFPTTime_stage1 :
    ComputableInFPTTime encodeBoxEqualityILP encBoxMid boxEqualityILPParam stage1 := by
  let u1 : ℕ → ℕ := fun z ↦ (Nat.unpair z).fst
  let u2 : ℕ → ℕ := fun z ↦ (Nat.unpair (Nat.unpair z).snd).fst
  let u3 : ℕ → ℕ := fun z ↦ (Nat.unpair (Nat.unpair z).snd).snd
  have hu1 : Computable u1 := Computable.fst.comp Primrec.unpair.to_comp
  have hu2 : Computable u2 :=
    Computable.fst.comp (Primrec.unpair.to_comp.comp (Computable.snd.comp Primrec.unpair.to_comp))
  have hu3 : Computable u3 :=
    Computable.snd.comp (Primrec.unpair.to_comp.comp (Computable.snd.comp Primrec.unpair.to_comp))
  have cPair : ∀ {f g : ℕ → ℕ}, Computable f → Computable g →
      Computable (fun z ↦ Nat.pair (f z) (g z)) := fun hf hg ↦
    (Primrec.encode : Primrec (fun p : ℕ × ℕ ↦ Nat.pair p.fst p.snd)).to_comp.comp
      (Computable.pair hf hg)
  have hzs : ComputableInPolyTime encodeBoxEqualityILP encodeBinaryIntList
      BoxEqualityILP.toIntList :=
    computableInPolyTime_reencode_along (computableInPolyTime_id encodeBinaryIntList)
      BoxEqualityILP.toIntList encodeBoxEqualityILP_def (fun _ ↦ rfl)
  have hkBin : ComputableInPolyTime encodeBoxEqualityILP encodeBinaryNat BoxEqualityILP.numEqs :=
    (hzs.comp (computableInPolyTime_of_cslib (f := fun zs : List ℤ ↦ (zs.getD 0 0).natAbs)
      (by fun_prop))).of_eq fun P ↦ by
        dsimp only [Function.comp_apply]
        rw [BoxEqualityILP.getD_toIntList_zero, Int.natAbs_natCast]
  have hdBin : ComputableInPolyTime encodeBoxEqualityILP encodeBinaryNat BoxEqualityILP.numVars :=
    (hzs.comp (computableInPolyTime_of_cslib (f := fun zs : List ℤ ↦ (zs.getD 1 0).natAbs)
      (by fun_prop))).of_eq fun P ↦ by
        dsimp only [Function.comp_apply]; rw [BoxEqualityILP.getD_toIntList_one, Int.natAbs_natCast]
  have hkUn : ComputableInFPTTime encodeBoxEqualityILP unaryUnit boxEqualityILPParam
      BoxEqualityILP.numEqs :=
    hkBin.computableInFPTTime.comp computableInFPTTime_unary_of_binaryNat
      ⟨u1, hu1, fun P ↦ by simp [u1, boxEqualityILPParam_apply, Nat.unpair_pair]⟩
  have hdUn : ComputableInFPTTime encodeBoxEqualityILP unaryUnit boxEqualityILPParam
      BoxEqualityILP.numVars :=
    hdBin.computableInFPTTime.comp computableInFPTTime_unary_of_binaryNat
      ⟨u2, hu2, fun P ↦ by simp [u2, boxEqualityILPParam_apply, Nat.unpair_pair]⟩
  have hStage1a : ComputableInFPTTime encodeBoxEqualityILP encStage1a boxEqualityILPParam stage1a :=
    hzs.computableInFPTTime.prodMk (hkUn.prodMk hdUn)
  have hMUn : ComputableInFPTTime encodeBoxEqualityILP unaryUnit boxEqualityILPParam
      BoxEqualityILP.maxAbsEntry :=
    ((hStage1a.comp_polyTime computableInPolyTime_maxEntryPrefix).of_eq
      maxEntryPrefix_stage1a).comp computableInFPTTime_unary_of_binaryNat
      ⟨u3, hu3, fun P ↦ by simp [u3, boxEqualityILPParam_apply, Nat.unpair_pair]⟩
  have fptPow : ∀ {fe fb : BoxEqualityILP → ℕ} (φe φb : ℕ → ℕ),
      ComputableInFPTTime encodeBoxEqualityILP unaryUnit boxEqualityILPParam fe →
      ComputableInFPTTime encodeBoxEqualityILP unaryUnit boxEqualityILPParam fb →
      Computable φe → Computable φb →
      (∀ P, fe P = φe (boxEqualityILPParam P)) → (∀ P, fb P = φb (boxEqualityILPParam P)) →
      ComputableInFPTTime encodeBoxEqualityILP unaryUnit boxEqualityILPParam
        (fun P ↦ (fb P + 1) ^ fe P) := fun φe φb hfe hfb hφe hφb hbe hbb ↦
    (hfe.prodMk hfb).comp computableInFPTTime_pow_unary
      ⟨fun z ↦ Nat.pair (φe z) (φb z), cPair hφe hφb, fun P ↦ by rw [hbe P, hbb P]⟩
  have hku : ∀ P, P.numEqs = u1 (boxEqualityILPParam P) := fun P ↦ by
    simp [u1, boxEqualityILPParam_apply, Nat.unpair_pair]
  have hdu : ∀ P, P.numVars = u2 (boxEqualityILPParam P) := fun P ↦ by
    simp [u2, boxEqualityILPParam_apply, Nat.unpair_pair]
  have hMu : ∀ P, P.maxAbsEntry = u3 (boxEqualityILPParam P) := fun P ↦ by
    simp [u3, boxEqualityILPParam_apply, Nat.unpair_pair]
  have hpowK := fptPow u1 u1 hkUn hkUn hu1 hu1 hku hku
  have hpowD := fptPow u1 u2 hkUn hdUn hu1 hu2 hku hdu
  have hpowMK := fptPow u1 u3 hkUn hMUn hu1 hu3 hku hMu
  have hpow2D : ComputableInFPTTime encodeBoxEqualityILP unaryUnit boxEqualityILPParam
      (fun P ↦ 2 ^ P.numVars) :=
    fptPow u2 (fun _ ↦ 1) hdUn (computableInPolyTime_const _ unaryUnit 1).computableInFPTTime hu2
      (Computable.const 1) hdu (fun _ ↦ rfl)
  have hB : ComputableInFPTTime encodeBoxEqualityILP unaryUnit boxEqualityILPParam
      (fun P ↦ P.numVars * (P.numEqs + 1) ^ P.numEqs * (P.maxAbsEntry + 1) ^ P.numEqs) :=
    ((hdUn.prodMk hpowK).comp_polyTime computableInPolyTime_mul_unary |>.prodMk
      hpowMK).comp_polyTime computableInPolyTime_mul_unary
  have h2B := ((computableInPolyTime_const _ _ 2).computableInFPTTime.prodMk hB).comp_polyTime
    computableInPolyTime_mul_unary
  have hpow1 : Computable (fun z ↦ (u1 z + 1) ^ u1 z) :=
    computable_natPow.comp (Computable.pair (Primrec.nat_add.to_comp.comp hu1 (.const 1)) hu1)
  have hpow2 : Computable (fun z ↦ (u3 z + 1) ^ u1 z) :=
    computable_natPow.comp (Computable.pair (Primrec.nat_add.to_comp.comp hu3 (.const 1)) hu1)
  have hφ2B : Computable (fun z ↦ 2 * (u2 z * (u1 z + 1) ^ u1 z * (u3 z + 1) ^ u1 z)) :=
    Primrec.nat_mul.to_comp.comp (.const 2)
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp hu2 hpow1) hpow2)
  have hnumBox := fptPow u2 _ hdUn h2B hu2 hφ2B hdu fun P ↦ by
    simp [u1, u2, u3, boxEqualityILPParam_apply, Nat.unpair_pair]
  exact hStage1a.prodMk ((hpowK.prodMk hpowD).prodMk (hpow2D.prodMk (hB.prodMk hnumBox)))

/-! ### Section 2: Stage-2 Clamped Power Validation and Polynomial-Time Decider -/

private def isValidPowK (k powK : ℕ) : Bool :=
  decide (((fun n ↦ min (n * (k + 1)) (powK + 1))^[k] 1) = powK)

private lemma iter_clampedPowK_eq (k powK m : ℕ) :
    ((fun n ↦ min (n * (k + 1)) (powK + 1))^[m] 1) = min ((k + 1) ^ m) (powK + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    rcases le_total ((k + 1) ^ m) (powK + 1) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, min_eq_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)),
        min_eq_right (h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)))]

private lemma isValidPowK_iff (k powK : ℕ) : isValidPowK k powK = true ↔ (k + 1) ^ k = powK := by
  rw [isValidPowK, iter_clampedPowK_eq, decide_eq_true_eq]
  omega

private lemma cslib_isValidPowK :
    MT (fun p : ℕ × ℕ ↦ isValidPowK p.fst p.snd) (encPair encUnary encUnary) encBool := by
  have hbd : MT (fun p : ℕ × ℕ ↦ p.snd + 1) (encPair encUnary encUnary) encUnary := by fun_prop
  have hiter : MT (fun p : ℕ × ℕ ↦ (fun n ↦ min (n * (p.fst + 1)) (p.snd + 1))^[p.fst] 1)
      (encPair encUnary encUnary) encUnary :=
    iterateWith (par := id) (count := Prod.fst)
      (init := fun _ ↦ 1) (step := fun p n ↦ min (n * (p.fst + 1)) (p.snd + 1))
      .id' (fst _ _) (.const 1) (by fun_prop) hbd.polyBounded fun p i _ ↦ by
        rw [Turing.MultiTapeTM.encUnary_apply, List.length_replicate, iter_clampedPowK_eq]
        exact min_le_right _ _
  dsimp only [isValidPowK]; fun_prop

@[local fun_prop] private lemma cslib_isValidPowK_comp {fk fp : α → ℕ}
    (hk : MT fk enc encUnary) (hp : MT fp enc encUnary) :
    MT (fun a ↦ isValidPowK (fk a) (fp a)) enc encBool := cslib_isValidPowK.comp (hk.prod hp)

private def effK (w : BoxMid) : ℕ :=
  if isValidPowK w.fst.snd.fst w.snd.fst.fst then w.fst.snd.fst else 0

private def effPowK (w : BoxMid) : ℕ :=
  if isValidPowK w.fst.snd.fst w.snd.fst.fst then w.snd.fst.fst else 1

private lemma effPowK_eq (w : BoxMid) : effPowK w = (effK w + 1) ^ effK w := by
  by_cases h : isValidPowK w.fst.snd.fst w.snd.fst.fst = true
  · simp [effK, effPowK, h, (isValidPowK_iff _ _).mp h]
  · simp [effK, effPowK, Bool.eq_false_iff.mpr h]

private lemma effK_stage1 (P : BoxEqualityILP) : effK (stage1 P) = P.numEqs := by
  dsimp only [effK, stage1, stage1a]; rw [(isValidPowK_iff _ _).mpr rfl]; rfl

private lemma effPowK_stage1 (P : BoxEqualityILP) :
    effPowK (stage1 P) = (P.numEqs + 1) ^ P.numEqs := by
  rw [effPowK_eq, effK_stage1]

private abbrev Cand := ((BoxMid × ℕ) × (ℕ × ℕ)) × ℕ

private def cslibCand : Cand ↪ List Bool :=
  encPair (encPair (encPair cslibBoxMid encUnary) (encPair encUnary encUnary)) encUnary

private def candW (c : Cand) : BoxMid := c.fst.fst.fst

private def candK (c : Cand) : ℕ := effK (candW c)

private def candD (c : Cand) : ℕ := (candW c).fst.snd.snd

private def candR (c : Cand) : ℕ := min c.fst.fst.snd (min (candK c) (candD c))

private def candB (c : Cand) : ℕ := (candW c).snd.snd.snd.fst

private def candZs (c : Cand) : List ℤ := (candW c).fst.fst

private def candRow (c : Cand) (p : ℕ) : ℕ := tupleDigit (candK c + 1) c.fst.snd.fst p

private def candCol (c : Cand) (q : ℕ) : ℕ := tupleDigit (candD c + 1) c.fst.snd.snd q

private def candEps (c : Cand) (j : ℕ) : Bool := decide (tupleDigit 2 c.snd j = 1)

private def candA (c : Cand) (i j : ℕ) : ℤ := (candZs c).getD (2 + i * (1 + candD c) + 1 + j) 0

private def candBVec (c : Cand) (i : ℕ) : ℤ := (candZs c).getD (2 + i * (1 + candD c)) 0

private def candLb (c : Cand) (j : ℕ) : ℤ := (candZs c).getD (2 + candK c * (1 + candD c) + j) 0

private def candUb (c : Cand) (j : ℕ) : ℤ :=
  (candZs c).getD (2 + candK c * (1 + candD c) + candD c + j) 0

private def candBdry (c : Cand) (j : ℕ) : ℤ := if candEps c j then candUb c j else candLb c j

private def candIsHitCol (c : Cand) (j : ℕ) : Bool :=
  (List.range (candR c)).any fun q ↦ decide (candCol c q = j)

private def candHitIdx (c : Cand) (j : ℕ) : ℕ :=
  ((List.range (candR c)).find? fun q ↦ decide (candCol c q = j)).getD 0

private def candSubMat (c : Cand) : Matrix (Fin (candR c)) (Fin (candR c)) ℤ :=
  Matrix.of fun p q ↦ candA c (candRow c p.val) (candCol c q.val)

private def candRhs (c : Cand) (p : ℕ) : ℤ :=
  candBVec c (candRow c p) -
    ∑ j ∈ Finset.range (candD c),
      if candIsHitCol c j then 0 else candA c (candRow c p) j * candBdry c j

private def candSubMatUpd (c : Cand) (q0 : ℕ) : Matrix (Fin (candR c)) (Fin (candR c)) ℤ :=
  Matrix.of fun p q ↦
    if q.val = q0 then candRhs c p.val else candA c (candRow c p.val) (candCol c q.val)

private def candDenom (c : Cand) : ℤ := (candSubMat c).det

private def candUpdDet (c : Cand) (q0 : ℕ) : ℤ := (candSubMatUpd c q0).det

private def candVCoord (c : Cand) (j : ℕ) : ℤ :=
  let D := candDenom c
  let vRaw := if candIsHitCol c j then candUpdDet c (candHitIdx c j) else D * candBdry c j
  if D < 0 then -vRaw else vRaw

private def candZCoord (c : Cand) (boxIdx j : ℕ) : ℤ :=
  Int.tdiv (candVCoord c j) (candDenom c).natAbs +
    ((tupleDigit (2 * candB c + 1) boxIdx j : ℤ) - (candB c : ℤ))

private def candCheckValidBasis (c : Cand) : Bool :=
  (List.range (candR c)).all (fun p ↦ decide (candRow c p < candK c)) &&
    (List.range (candR c)).all (fun q ↦ decide (candCol c q < candD c)) &&
    (List.range (candR c)).all (fun q₁ ↦ (List.range (candR c)).all (fun q₂ ↦
      decide (q₁ = q₂) || decide (candCol c q₁ ≠ candCol c q₂))) &&
    !decide (candDenom c = 0)

private def candCheckIntSol (c : Cand) (boxIdx : ℕ) : Bool :=
  (List.range (candK c)).all (fun i ↦
    decide (∑ j ∈ Finset.range (candD c), candA c i j * candZCoord c boxIdx j = candBVec c i)) &&
    (List.range (candD c)).all (fun j ↦
      decide (candLb c j ≤ candZCoord c boxIdx j) &&
        decide (candZCoord c boxIdx j ≤ candUb c j))

private def mkCand (w : BoxMid) (r rows cols eps : ℕ) : Cand := (((w, r), (rows, cols)), eps)

private def stage2Decider (w : BoxMid) : Bool :=
  (List.range (min (effK w) w.fst.snd.snd + 1)).any fun r ↦
    (List.range (effPowK w)).any fun rowsCode ↦
      (List.range w.snd.fst.snd).any fun colsCode ↦
        (List.range w.snd.snd.fst).any fun epsCode ↦
          let c : Cand := mkCand w r rowsCode colsCode epsCode
          candCheckValidBasis c &&
            (List.range w.snd.snd.snd.snd).any fun boxIdx ↦ candCheckIntSol c boxIdx

private lemma mt_effK_base : MT effK cslibBoxMid encUnary := by
  change MT (fun w : BoxMid ↦ effK w) (encPair cslibStage1a cslibBounds) encUnary
  dsimp only [effK]; fun_prop

private lemma mt_effPowK_base : MT effPowK cslibBoxMid encUnary := by
  change MT (fun w : BoxMid ↦ effPowK w) (encPair cslibStage1a cslibBounds) encUnary
  dsimp only [effPowK]; fun_prop

@[local fun_prop] private lemma mt_effK {f : α → BoxMid} (hf : MT f enc cslibBoxMid) :
    MT (fun a ↦ effK (f a)) enc encUnary := mt_effK_base.comp hf

@[local fun_prop] private lemma mt_effPowK {f : α → BoxMid} (hf : MT f enc cslibBoxMid) :
    MT (fun a ↦ effPowK (f a)) enc encUnary := mt_effPowK_base.comp hf

@[local fun_prop] private lemma mt_mkCand {fw : α → BoxMid} {fr frows fcols feps : α → ℕ}
    (hw : MT fw enc cslibBoxMid) (hr : MT fr enc encUnary) (hrows : MT frows enc encUnary)
    (hcols : MT fcols enc encUnary) (heps : MT feps enc encUnary) :
    MT (fun a ↦ mkCand (fw a) (fr a) (frows a) (fcols a) (feps a)) enc cslibCand :=
  ((hw.prod hr).prod (hrows.prod hcols)).prod heps

@[local fun_prop] private lemma mt_candW {f : α → Cand} (hf : MT f enc cslibCand) :
    MT (fun a ↦ candW (f a)) enc cslibBoxMid := ((fst _ _).fst'.fst').comp hf

@[local fun_prop] private lemma mt_candK {f : α → Cand} (hf : MT f enc cslibCand) :
    MT (fun a ↦ candK (f a)) enc encUnary := mt_effK (mt_candW hf)

@[local fun_prop] private lemma mt_candD {f : α → Cand} (hf : MT f enc cslibCand) :
    MT (fun a ↦ candD (f a)) enc encUnary :=
  ((fst cslibStage1a cslibBounds).snd'.snd').comp (mt_candW hf)

@[local fun_prop] private lemma mt_candR {f : α → Cand} (hf : MT f enc cslibCand) :
    MT (fun a ↦ candR (f a)) enc encUnary :=
  unary_min.comp
    ((((fst _ _).fst'.snd').comp hf).prod (unary_min.comp ((mt_candK hf).prod (mt_candD hf))))

@[local fun_prop] private lemma mt_candB {f : α → Cand} (hf : MT f enc cslibCand) :
    MT (fun a ↦ candB (f a)) enc encUnary :=
  ((snd cslibStage1a cslibBounds).snd'.snd'.fst').comp (mt_candW hf)

@[local fun_prop] private lemma mt_candZs {f : α → Cand} (hf : MT f enc cslibCand) :
    MT (fun a ↦ candZs (f a)) enc (encList encIntBin) :=
  ((fst cslibStage1a cslibBounds).fst').comp (mt_candW hf)

@[local fun_prop] private lemma mt_candRow {fc : α → Cand} {fp : α → ℕ}
    (hc : MT fc enc cslibCand) (hp : MT fp enc encUnary) :
    MT (fun a ↦ candRow (fc a) (fp a)) enc encUnary :=
  cslib_tupleDigit_comp (by fun_prop) (((fst _ _).snd'.fst').comp hc) hp

@[local fun_prop] private lemma mt_candCol {fc : α → Cand} {fq : α → ℕ}
    (hc : MT fc enc cslibCand) (hq : MT fq enc encUnary) :
    MT (fun a ↦ candCol (fc a) (fq a)) enc encUnary :=
  cslib_tupleDigit_comp (by fun_prop) (((fst _ _).snd'.snd').comp hc) hq

@[local fun_prop] private lemma mt_candEps {fc : α → Cand} {fj : α → ℕ}
    (hc : MT fc enc cslibCand) (hj : MT fj enc encUnary) :
    MT (fun a ↦ candEps (fc a) (fj a)) enc encBool :=
  cslib_unary_eq (cslib_tupleDigit_comp (.const 2) ((snd _ _).comp hc) hj) (.const 1)

@[local fun_prop] private lemma mt_candA {fc : α → Cand} {fi fj : α → ℕ}
    (hc : MT fc enc cslibCand) (hi : MT fi enc encUnary) (hj : MT fj enc encUnary) :
    MT (fun a ↦ candA (fc a) (fi a) (fj a)) enc encIntBin := by dsimp only [candA]; fun_prop

@[local fun_prop] private lemma mt_candBVec {fc : α → Cand} {fi : α → ℕ}
    (hc : MT fc enc cslibCand) (hi : MT fi enc encUnary) :
    MT (fun a ↦ candBVec (fc a) (fi a)) enc encIntBin := by dsimp only [candBVec]; fun_prop

@[local fun_prop] private lemma mt_candLb {fc : α → Cand} {fj : α → ℕ}
    (hc : MT fc enc cslibCand) (hj : MT fj enc encUnary) :
    MT (fun a ↦ candLb (fc a) (fj a)) enc encIntBin := by dsimp only [candLb]; fun_prop

@[local fun_prop] private lemma mt_candUb {fc : α → Cand} {fj : α → ℕ}
    (hc : MT fc enc cslibCand) (hj : MT fj enc encUnary) :
    MT (fun a ↦ candUb (fc a) (fj a)) enc encIntBin := by dsimp only [candUb]; fun_prop

@[local fun_prop] private lemma mt_candBdry {fc : α → Cand} {fj : α → ℕ}
    (hc : MT fc enc cslibCand) (hj : MT fj enc encUnary) :
    MT (fun a ↦ candBdry (fc a) (fj a)) enc encIntBin := by dsimp only [candBdry]; fun_prop

@[local fun_prop] private lemma mt_candIsHitCol {fc : α → Cand} {fj : α → ℕ}
    (hc : MT fc enc cslibCand) (hj : MT fj enc encUnary) :
    MT (fun a ↦ candIsHitCol (fc a) (fj a)) enc encBool := by dsimp only [candIsHitCol]; fun_prop

@[local fun_prop] private lemma mt_candHitIdx {fc : α → Cand} {fj : α → ℕ}
    (hc : MT fc enc cslibCand) (hj : MT fj enc encUnary) :
    MT (fun a ↦ candHitIdx (fc a) (fj a)) enc encUnary := by dsimp only [candHitIdx]; fun_prop

@[local fun_prop] private lemma mt_candRhs {fc : α → Cand} {fp : α → ℕ}
    (hc : MT fc enc cslibCand) (hp : MT fp enc encUnary) :
    MT (fun a ↦ candRhs (fc a) (fp a)) enc encIntBin := by dsimp only [candRhs]; fun_prop

private lemma mt_candDenom_base : MT candDenom cslibCand encIntBin :=
  cslib_matrixDet (k := candK) (r := candR) (powK := fun c ↦ effPowK (candW c)) (M := candSubMat)
    (entry := fun c p q ↦ candA c (candRow c p) (candCol c q))
    (by fun_prop) (by fun_prop) (fun _ ↦ min_le_of_right_le (min_le_left _ _))
    (by fun_prop) (fun c ↦ effPowK_eq (candW c)) (by fun_prop) (fun _ _ _ ↦ rfl)

@[local fun_prop] private lemma mt_candDenom {fc : α → Cand} (hc : MT fc enc cslibCand) :
    MT (fun a ↦ candDenom (fc a)) enc encIntBin := mt_candDenom_base.comp hc

private lemma mt_candUpdDet_base :
    MT (fun cq : Cand × ℕ ↦ candUpdDet cq.fst cq.snd) (encPair cslibCand encUnary) encIntBin := by
  let e0 := encPair (encPair (encPair cslibCand encUnary) encUnary) encUnary
  have hc : MT (fun u : ((Cand × ℕ) × ℕ) × ℕ ↦ u.fst.fst.fst) e0 cslibCand := (fst _ _).fst'.fst'
  have hq0 : MT (fun u : ((Cand × ℕ) × ℕ) × ℕ ↦ u.fst.fst.snd) e0 encUnary := (fst _ _).fst'.snd'
  have hp : MT (fun u : ((Cand × ℕ) × ℕ) × ℕ ↦ u.fst.snd) e0 encUnary := (fst _ _).snd'
  have hq : MT (fun u : ((Cand × ℕ) × ℕ) × ℕ ↦ u.snd) e0 encUnary := snd _ _
  have hM := (cslib_unary_eq hq hq0).ite' (mt_candRhs hc hp)
    (mt_candA hc (mt_candRow hc hp) (mt_candCol hc hq))
  exact cslib_matrixDet (enc := encPair cslibCand encUnary)
    (k := fun cq ↦ candK cq.fst) (r := fun cq ↦ candR cq.fst)
    (powK := fun cq ↦ effPowK (candW cq.fst)) (M := fun cq ↦ candSubMatUpd cq.fst cq.snd)
    (entry := fun cq p q ↦ if decide (q = cq.snd) then candRhs cq.fst p
      else candA cq.fst (candRow cq.fst p) (candCol cq.fst q))
    (mt_candK (fst cslibCand encUnary)) (mt_candR (fst cslibCand encUnary))
    (fun _ ↦ min_le_of_right_le (min_le_left _ _))
    (mt_effPowK (mt_candW (fst cslibCand encUnary))) (fun cq ↦ effPowK_eq (candW cq.fst))
    hM (fun _ _ _ ↦ by simp only [candSubMatUpd, Matrix.of_apply, decide_eq_true_eq])

@[local fun_prop] private lemma mt_candUpdDet {fc : α → Cand} {fq0 : α → ℕ}
    (hc : MT fc enc cslibCand) (hq0 : MT fq0 enc encUnary) :
    MT (fun a ↦ candUpdDet (fc a) (fq0 a)) enc encIntBin :=
  (mt_candUpdDet_base.comp (hc.prod hq0)).of_enc_eq fun _ ↦ rfl

@[local fun_prop] private lemma mt_candVCoord {fc : α → Cand} {fj : α → ℕ}
    (hc : MT fc enc cslibCand) (hj : MT fj enc encUnary) :
    MT (fun a ↦ candVCoord (fc a) (fj a)) enc encIntBin := by
  have hraw : MT (fun a ↦ if candIsHitCol (fc a) (fj a) then
      candUpdDet (fc a) (candHitIdx (fc a) (fj a)) else candDenom (fc a) * candBdry (fc a) (fj a))
      enc encIntBin := by fun_prop
  exact ((intBin_isNeg.comp (mt_candDenom hc)).ite' (intBin_neg.comp hraw) hraw).of_enc_eq fun _ ↦
    by simp [candVCoord]

@[local fun_prop] private lemma mt_candZCoord {fc : α → Cand} {fb fj : α → ℕ}
    (hc : MT fc enc cslibCand) (hb : MT fb enc encUnary) (hj : MT fj enc encUnary) :
    MT (fun a ↦ candZCoord (fc a) (fb a) (fj a)) enc encIntBin := by
  dsimp only [candZCoord]; fun_prop

@[local fun_prop] private lemma mt_candCheckValidBasis {fc : α → Cand} (hc : MT fc enc cslibCand) :
    MT (fun a ↦ candCheckValidBasis (fc a)) enc encBool := by
  have h1 : MT (fun p : α × ℕ ↦ decide (candRow (fc p.fst) p.snd < candK (fc p.fst)))
      (encPair enc encUnary) encBool := by fun_prop
  have h2 : MT (fun p : α × ℕ ↦ decide (candCol (fc p.fst) p.snd < candD (fc p.fst)))
      (encPair enc encUnary) encBool := by fun_prop
  have h3 : MT (fun q : (α × ℕ) × ℕ ↦
      decide (q.fst.snd = q.snd) || decide (candCol (fc q.fst.fst) q.fst.snd ≠
        candCol (fc q.fst.fst) q.snd)) (encPair (encPair enc encUnary) encUnary) encBool :=
    (cslib_unary_eq ((fst _ _).snd') (snd _ _)).bool_or'
      (cslib_unary_ne (mt_candCol (hc.comp (fst _ _).fst') ((fst _ _).snd'))
        (mt_candCol (hc.comp (fst _ _).fst') (snd _ _)))
  exact ((((allWithInput (range.comp (mt_candR hc)) h1).bool_and'
    (allWithInput (range.comp (mt_candR hc)) h2)).bool_and'
    (allWithInput (range.comp (mt_candR hc))
      (allWithInput (range.comp (mt_candR (hc.comp (fst _ _)))) h3))).bool_and'
    (bool_not.comp (cslib_intBin_eq (mt_candDenom hc) (.const 0))))

@[local fun_prop] private lemma mt_candCheckIntSol {fc : α → Cand} {fb : α → ℕ}
    (hc : MT fc enc cslibCand) (hb : MT fb enc encUnary) :
    MT (fun a ↦ candCheckIntSol (fc a) (fb a)) enc encBool := by
  have heq : MT (fun p : α × ℕ ↦
      decide (∑ j ∈ Finset.range (candD (fc p.fst)),
        candA (fc p.fst) p.snd j * candZCoord (fc p.fst) (fb p.fst) j =
        candBVec (fc p.fst) p.snd)) (encPair enc encUnary) encBool :=
    cslib_intBin_eq (cslib_intBin_sum_range (mt_candD (hc.comp (fst _ _)))
      ((mt_candA (hc.comp (fst _ _).fst') ((fst _ _).snd') (snd _ _)).intBin_mul'
        (mt_candZCoord (hc.comp (fst _ _).fst') (hb.comp (fst _ _).fst') (snd _ _))))
      (mt_candBVec (hc.comp (fst _ _)) (snd _ _))
  have hbox : MT (fun p : α × ℕ ↦
      decide (candLb (fc p.fst) p.snd ≤ candZCoord (fc p.fst) (fb p.fst) p.snd) &&
        decide (candZCoord (fc p.fst) (fb p.fst) p.snd ≤ candUb (fc p.fst) p.snd))
      (encPair enc encUnary) encBool :=
    ((mt_candLb (hc.comp (fst _ _)) (snd _ _)).intBin_le'
      (mt_candZCoord (hc.comp (fst _ _)) (hb.comp (fst _ _)) (snd _ _))).bool_and'
      ((mt_candZCoord (hc.comp (fst _ _)) (hb.comp (fst _ _)) (snd _ _)).intBin_le'
        (mt_candUb (hc.comp (fst _ _)) (snd _ _)))
  exact (allWithInput (range.comp (mt_candK hc)) heq).bool_and'
    (allWithInput (range.comp (mt_candD hc)) hbox)

private lemma computableInPolyTime_stage2Decider :
    ComputableInPolyTime encBoxMid encodeBool stage2Decider := by
  have hd : MT (fun w : BoxMid ↦ w.fst.snd.snd) cslibBoxMid encUnary :=
    (fst cslibStage1a cslibBounds).snd'.snd'
  have hpowD : MT (fun w : BoxMid ↦ w.snd.fst.snd) cslibBoxMid encUnary :=
    (snd cslibStage1a cslibBounds).fst'.snd'
  have hpow2D : MT (fun w : BoxMid ↦ w.snd.snd.fst) cslibBoxMid encUnary :=
    (snd cslibStage1a cslibBounds).snd'.fst'
  have hnumBox : MT (fun w : BoxMid ↦ w.snd.snd.snd.snd) cslibBoxMid encUnary :=
    (snd cslibStage1a cslibBounds).snd'.snd'.snd'
  refine computableInPolyTime_of_cslib (f := fun w ↦ stage2Decider w) ?_
  dsimp only [stage2Decider]
  have h0 : MT (fun w : BoxMid ↦ min (effK w) w.fst.snd.snd + 1) cslibBoxMid encUnary := by
    fun_prop
  refine anyWithInput (range.comp h0) ?_
  refine anyWithInput (range.comp (mt_effPowK (fst cslibBoxMid encUnary))) ?_
  refine anyWithInput (range.comp (hpowD.comp (fst _ _).fst')) ?_
  refine anyWithInput (range.comp (hpow2D.comp (fst _ _).fst'.fst')) ?_
  let e4 := encPair (encPair (encPair (encPair cslibBoxMid encUnary) encUnary) encUnary) encUnary
  have hw4 : MT (fun z : (((BoxMid × ℕ) × ℕ) × ℕ) × ℕ ↦ z.fst.fst.fst.fst) e4 cslibBoxMid :=
    (fst _ _).fst'.fst'.fst'
  have hc : MT (fun z : (((BoxMid × ℕ) × ℕ) × ℕ) × ℕ ↦
      mkCand z.fst.fst.fst.fst z.fst.fst.fst.snd z.fst.fst.snd z.fst.snd z.snd) e4 cslibCand :=
    mt_mkCand hw4 (fst _ _).fst'.fst'.snd' (fst _ _).fst'.snd' (fst _ _).snd' (snd _ _)
  exact (mt_candCheckValidBasis hc).bool_and'
    (anyWithInput (range.comp (hnumBox.comp hw4))
      (mt_candCheckIntSol (hc.comp (fst e4 encUnary)) (snd e4 encUnary)))

end CslibHelpers

/-! ### Section 3: Soundness, Completeness, and Unconditional FPT Decidability -/

private lemma isFeasible_of_stage2Decider_stage1 {P : BoxEqualityILP}
    (h : stage2Decider (stage1 P) = true) : P.IsFeasible := by
  dsimp only [stage2Decider] at h
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
  rcases h with ⟨r, _, rowsCode, _, colsCode, _, epsCode, _, _, boxIdx, _, hsol⟩
  let c : Cand := mkCand (stage1 P) r rowsCode colsCode epsCode
  have hcK : candK c = P.numEqs := effK_stage1 P
  have hcD : candD c = P.numVars := rfl
  have hcZs : candZs c = P.toIntList := rfl
  simp only [candCheckIntSol, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hsol
  refine (BoxEqualityILP.isFeasible_iff).mpr ⟨fun j ↦ candZCoord c boxIdx j.val, funext fun i ↦ ?_,
    fun j ↦ ?_⟩
  · have hi := hsol.left i.val (by rw [hcK]; exact i.isLt)
    rw [hcD, ← Fin.sum_univ_eq_sum_range _ P.numVars] at hi
    change ∑ j : Fin P.numVars, P.A i j * candZCoord c boxIdx j.val = P.b i
    calc (∑ j : Fin P.numVars, P.A i j * candZCoord c boxIdx j.val)
        = ∑ j : Fin P.numVars, candA c i.val j.val * candZCoord c boxIdx j.val :=
          Finset.sum_congr rfl fun j _ ↦ by dsimp only [candA]; rw [hcD, hcZs, P.getD_toIntList_A]
      _ = candBVec c i.val := hi
      _ = P.b i := by dsimp only [candBVec]; rw [hcD, hcZs, P.getD_toIntList_b]
  · have hj := hsol.right j.val (by rw [hcD]; exact j.isLt)
    dsimp only [candLb, candUb] at hj
    rwa [hcK, hcD, hcZs, P.getD_toIntList_lb j, P.getD_toIntList_ub j] at hj

private lemma stage2Decider_stage1_eq_true_of_isFeasible {P : BoxEqualityILP}
    (hfeas : P.IsFeasible) : stage2Decider (stage1 P) = true := by
  rcases (BoxEqualityILP.isFeasible_iff).mp hfeas with ⟨z, hzA, hzBox⟩
  let k := P.numEqs; let d := P.numVars; let M := P.maxAbsEntry; let w := stage1 P
  have hfeasQ : ∃ y : Fin d → ℚ, (P.A.map (Int.cast : ℤ → ℚ)) *ᵥ y = (fun i ↦ (P.b i : ℚ)) ∧
      ∀ j : Fin d, (P.lb j : ℚ) ≤ y j ∧ y j ≤ (P.ub j : ℚ) :=
    ⟨fun j ↦ (z j : ℚ), funext fun i ↦ by
        simpa [Matrix.mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) (congrFun hzA i),
      fun j ↦ ⟨Int.cast_le.mpr (hzBox j).left, Int.cast_le.mpr (hzBox j).right⟩⟩
  obtain ⟨r, hr_min, rows, cols, ε, hDne, hvA, hvBox⟩ :=
    exists_boxEquality_rational_vertex P.A P.b P.lb P.ub hfeasQ
  let D : ℤ := boxVertexDenom P.A rows cols
  let v : Fin d → ℤ := boxVertexVec P.A P.b P.lb P.ub rows cols ε
  have hcols_inj : Function.Injective cols := fun q₁ q₂ hq ↦ by
    by_contra hne
    exact hDne <| (boxVertexDenom_def P.A rows cols).symm ▸
      Matrix.det_zero_of_column_eq hne fun p ↦ by simp [Matrix.submatrix_apply, hq]
  obtain ⟨z', hz'A, hz'Box, hz'Prox⟩ :=
    exists_boxEquality_int_near_rational P.A P.b P.lb P.ub M P.natAbs_le_maxAbsEntry
      hzA hzBox (Int.natAbs_pos.mpr hDne) hvA hvBox
  have hrk : r ≤ k := hr_min.trans (min_le_left k d)
  let rowsCode := tupleCode (k + 1) (fun p : Fin r ↦ (rows p).val)
  let colsCode := tupleCode (d + 1) (fun q : Fin r ↦ (cols q).val)
  let epsCode := tupleCode 2 (fun j : Fin d ↦ if ε j then 1 else 0)
  let B := d * (k + 1) ^ k * (M + 1) ^ k
  let dNat : Fin d → ℕ := fun j ↦ (z' j - Int.tdiv (v j) (D.natAbs : ℤ) + (B : ℤ)).toNat
  let boxIdx := tupleCode (2 * B + 1) dNat
  have hrows_lt : rowsCode < effPowK w := by
    rw [effPowK_stage1]
    exact (tupleCode_lt_pow (Nat.succ_pos k) _ fun p ↦ (rows p).isLt.trans (Nat.lt_succ_self k)
      ).trans_le (Nat.pow_le_pow_right (Nat.succ_pos k) hrk)
  have hcols_lt : colsCode < w.snd.fst.snd :=
    (tupleCode_lt_pow (Nat.succ_pos d) _ fun q ↦ (cols q).isLt.trans (Nat.lt_succ_self d)
      ).trans_le (Nat.pow_le_pow_right (Nat.succ_pos d) hrk)
  have heps_lt : epsCode < w.snd.snd.fst :=
    tupleCode_lt_pow (by decide : 0 < 2) _ fun j ↦ by cases ε j <;> decide
  have hdNat_eq : ∀ j : Fin d, (dNat j : ℤ) = z' j - Int.tdiv (v j) (D.natAbs : ℤ) + (B : ℤ) :=
    fun j ↦ Int.toNat_of_nonneg (by
      have hnat : (z' j - Int.tdiv (v j) (D.natAbs : ℤ)).natAbs ≤ B := hz'Prox j; omega)
  have hdNat_lt : ∀ j : Fin d, dNat j < 2 * B + 1 := fun j ↦ by
    have hnat : (z' j - Int.tdiv (v j) (D.natAbs : ℤ)).natAbs ≤ B := hz'Prox j
    have := hdNat_eq j; omega
  have hbox_lt : boxIdx < w.snd.snd.snd.snd := tupleCode_lt_pow (Nat.succ_pos (2 * B)) dNat hdNat_lt
  let c : Cand := mkCand w r rowsCode colsCode epsCode
  have hcK : candK c = k := effK_stage1 P
  have hcD : candD c = d := rfl
  have hcR : candR c = r := by dsimp only [candR]; rw [hcK, hcD]; exact min_eq_left hr_min
  have hcB : candB c = B := rfl
  have hcZs : candZs c = P.toIntList := rfl
  have hcRow : ∀ p : Fin r, candRow c p.val = (rows p).val := fun p ↦ by
    dsimp only [candRow]; rw [hcK]
    exact tupleDigit_tupleCode (fun p ↦ (rows p).isLt.trans (Nat.lt_succ_self k)) p
  have hcCol : ∀ q : Fin r, candCol c q.val = (cols q).val := fun q ↦
    tupleDigit_tupleCode (fun q ↦ (cols q).isLt.trans (Nat.lt_succ_self d)) q
  have hcEps : ∀ j : Fin d, candEps c j.val = ε j := fun j ↦ by
    dsimp only [candEps, c, mkCand]
    rw [tupleDigit_tupleCode (fun j ↦ by cases ε j <;> decide) j]; cases ε j <;> rfl
  have hcHit : ∀ j : Fin d,
      candIsHitCol c j.val = (List.finRange r).any (fun q ↦ decide (cols q = j)) := fun j ↦ by
    rw [Bool.eq_iff_iff]
    simp only [candIsHitCol, List.any_eq_true, List.mem_range, List.mem_finRange, true_and,
      decide_eq_true_eq, hcR]
    exact ⟨fun ⟨q, hqr, hq⟩ ↦ ⟨⟨q, hqr⟩, Fin.ext (by simpa [hcCol ⟨q, hqr⟩] using hq)⟩,
      fun ⟨q, hq⟩ ↦ ⟨q.val, q.isLt, hq ▸ hcCol q⟩⟩
  have hcHitIdx : ∀ q : Fin r, candHitIdx c (cols q).val = q.val := fun q ↦ by
    dsimp only [candHitIdx]; rw [hcR]
    cases hf : (List.range r).find? (fun q' ↦ decide (candCol c q' = (cols q).val)) with
    | none =>
      exfalso; have h := List.find?_eq_none.mp hf q.val (List.mem_range.mpr q.isLt)
      simp [hcCol q] at h
    | some q' =>
      have hsat := List.find?_some hf
      rw [decide_eq_true_eq, hcCol ⟨q', List.mem_range.mp (List.mem_of_find?_eq_some hf)⟩] at hsat
      simpa using congrArg Fin.val (hcols_inj (Fin.ext hsat))
  let e : Fin (candR c) ≃ Fin r := finCongr hcR
  have hSubMat : candSubMat c = (P.A.submatrix rows cols).reindex e.symm e.symm := by
    ext p q
    simp only [candSubMat, candA, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, hcD, hcZs]
    have hp : candRow c p.val = (rows (e p)).val := hcRow (e p)
    have hq : candCol c q.val = (cols (e q)).val := hcCol (e q)
    rw [hp, hq, P.getD_toIntList_A]
  have hcDenom : candDenom c = D := by
    rw [candDenom, hSubMat, Matrix.det_reindex_self, ← boxVertexDenom_def]
  let rhs : Fin r → ℤ := fun p ↦ P.b (rows p) - ∑ j : Fin d,
    if (List.finRange r).any (fun q ↦ decide (cols q = j)) then 0
    else P.A (rows p) j * (if ε j then P.ub j else P.lb j)
  have hcRhs : ∀ p : Fin r, candRhs c p.val = rhs p := fun p ↦ by
    dsimp only [candRhs, rhs, candBVec]
    rw [hcD, hcZs, hcRow p, P.getD_toIntList_b, ← Fin.sum_univ_eq_sum_range _ d]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcHit j]
    by_cases hj : ((List.finRange r).any fun q ↦ decide (cols q = j)) = true
    · simp [hj]
    · simp only [hj, Bool.false_eq_true, ↓reduceIte]
      dsimp only [candA, candBdry, candLb, candUb]
      rw [hcK, hcD, hcZs, hcEps j, P.getD_toIntList_A, P.getD_toIntList_lb, P.getD_toIntList_ub]
  have hcUpdDet : ∀ q₀ : Fin r,
      candUpdDet c q₀.val = ((P.A.submatrix rows cols).updateCol q₀ rhs).det := fun q₀ ↦ by
    have hMat : candSubMatUpd c q₀.val =
        ((P.A.submatrix rows cols).updateCol q₀ rhs).reindex e.symm e.symm := by
      ext p q
      simp only [candSubMatUpd, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, Matrix.updateCol_apply]
      by_cases h1 : q.val = q₀.val
      · have h2 : e q = q₀ := Fin.ext h1
        simp only [h1, h2, ↓reduceIte]; exact hcRhs (e p)
      · have h2 : e q ≠ q₀ := fun he ↦ h1 (congrArg Fin.val he)
        simp only [h1, h2, ↓reduceIte, candA, hcD, hcZs]
        have hp : candRow c p.val = (rows (e p)).val := hcRow (e p)
        have hq : candCol c q.val = (cols (e q)).val := hcCol (e q)
        rw [hp, hq, P.getD_toIntList_A]
    rw [candUpdDet, hMat, Matrix.det_reindex_self]
  have hcVCoord : ∀ j : Fin d, candVCoord c j.val = v j := fun j ↦ by
    dsimp only [v]; rw [boxVertexVec_apply]; dsimp only [candVCoord]; rw [hcDenom, hcHit j]
    by_cases hj : (List.finRange r).any (fun q ↦ decide (cols q = j)) = true
    · obtain ⟨q, _, hq_eq⟩ := List.any_eq_true.mp hj
      rw [decide_eq_true_eq] at hq_eq; subst hq_eq
      have hfind : (List.finRange r).find? (fun q' ↦ decide (cols q' = cols q)) = some q := by
        cases hf : (List.finRange r).find? (fun q' ↦ decide (cols q' = cols q)) with
        | none => exfalso; simpa using List.find?_eq_none.mp hf q (List.mem_finRange q)
        | some q' =>
          have hs := List.find?_some hf; rw [decide_eq_true_eq] at hs; rw [hcols_inj hs]
      simp only [hj, ↓reduceIte, hfind, hcHitIdx q, hcUpdDet q, D, boxVertexDenom_def]; rfl
    · have hfind : (List.finRange r).find? (fun q ↦ decide (cols q = j)) = none :=
        List.find?_eq_none.mpr fun q hqm ht ↦ hj (List.any_eq_true.mpr ⟨q, hqm, ht⟩)
      have hbdry : candBdry c j.val = if ε j then P.ub j else P.lb j := by
        dsimp only [candBdry, candLb, candUb]
        rw [hcEps j, hcK, hcD, hcZs, P.getD_toIntList_lb, P.getD_toIntList_ub]
      simp only [hj, Bool.false_eq_true, ↓reduceIte, hfind, hbdry, D, boxVertexDenom_def]
  have hcZCoord : ∀ j : Fin d, candZCoord c boxIdx j.val = z' j := fun j ↦ by
    dsimp only [candZCoord]
    rw [hcVCoord j, hcDenom, hcB, tupleDigit_tupleCode hdNat_lt j, hdNat_eq j]; ring
  have hvalid : candCheckValidBasis c = true := by
    simp only [candCheckValidBasis, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      List.mem_range, Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, hcR, hcK, hcD,
      hcDenom]
    refine ⟨⟨⟨fun p hp ↦ (hcRow ⟨p, hp⟩).symm ▸ (rows ⟨p, hp⟩).isLt,
      fun q hq ↦ (hcCol ⟨q, hq⟩).symm ▸ (cols ⟨q, hq⟩).isLt⟩, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩, hDne⟩
    rw [hcCol ⟨q₁, hq₁⟩, hcCol ⟨q₂, hq₂⟩]
    exact (em (q₁ = q₂)).imp_right fun h12 heq ↦ h12 (congrArg Fin.val (hcols_inj (Fin.ext heq)))
  have hint : candCheckIntSol c boxIdx = true := by
    simp only [candCheckIntSol, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, hcK, hcD]
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · rw [← Fin.sum_univ_eq_sum_range _ d]
      calc (∑ j : Fin d, candA c i j.val * candZCoord c boxIdx j.val)
          = ∑ j : Fin d, P.A ⟨i, hi⟩ j * z' j := Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [candA]; rw [hcD, hcZs, P.getD_toIntList_A ⟨i, hi⟩ j, hcZCoord j]
        _ = P.b ⟨i, hi⟩ := congrFun hz'A ⟨i, hi⟩
        _ = candBVec c i := by dsimp only [candBVec]; rw [hcD, hcZs, P.getD_toIntList_b ⟨i, hi⟩]
    · dsimp only [candLb, candUb]
      rw [hcK, hcD, hcZs, P.getD_toIntList_lb ⟨j, hj⟩, P.getD_toIntList_ub ⟨j, hj⟩,
        hcZCoord ⟨j, hj⟩]
      exact hz'Box ⟨j, hj⟩
  dsimp only [stage2Decider]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact ⟨r, Nat.lt_succ_of_le (by rw [effK_stage1]; exact hr_min),
    rowsCode, hrows_lt, colsCode, hcols_lt, epsCode, heps_lt, hvalid, boxIdx, hbox_lt, hint⟩

private lemma stage2Decider_stage1_iff (P : BoxEqualityILP) :
    stage2Decider (stage1 P) = true ↔ P.IsFeasible :=
  ⟨isFeasible_of_stage2Decider_stage1, stage2Decider_stage1_eq_true_of_isFeasible⟩

/-- Unconditional fixed-parameter tractability of `boxEqualityILPFeasibleLanguage`
parameterized by `boxEqualityILPParam P = Nat.pair P.numEqs (Nat.pair P.numVars P.maxAbsEntry)`
under standard Lean axioms. -/
theorem boxEqualityILPFeasibleLanguage_inFPT :
    Computability.InFPT encodeBoxEqualityILP boxEqualityILPParam
      boxEqualityILPFeasibleLanguage :=
  Computability.inFPT_iff.mpr
    ⟨stage2Decider ∘ stage1,
      fun P ↦ (mem_boxEqualityILPFeasibleLanguage_iff).trans (stage2Decider_stage1_iff P).symm,
      computableInFPTTime_stage1.comp_polyTime computableInPolyTime_stage2Decider⟩

/-- Transfer of `Computability.InFPT` across any parameter-bounded FPT many-one reduction into
`boxEqualityILPFeasibleLanguage` parameterized by `boxEqualityILPParam`. -/
theorem inFPT_of_fptReducible_boxEqualityILP
    {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L : Set α}
    (hred : Computability.FPTReducible ea encodeBoxEqualityILP
      κ boxEqualityILPParam L boxEqualityILPFeasibleLanguage) :
    Computability.InFPT ea κ L :=
  boxEqualityILPFeasibleLanguage_inFPT.of_fptReducible hred

/-- Transfer of `Computability.InFPT` across any polynomial-time reduction into
`boxEqualityILPFeasibleLanguage` whose parameter `boxEqualityILPParam (r x)` is bounded by a
computable function `φ (κ x)`. -/
theorem inFPT_of_polyTimeMap_boxEqualityILP
    {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L : Set α}
    (φ : ℕ → ℕ) (hφ : Computable φ) {r : α → BoxEqualityILP}
    (hr : ComputableInPolyTime ea encodeBoxEqualityILP r)
    (hL : ∀ x, x ∈ L ↔ r x ∈ boxEqualityILPFeasibleLanguage)
    (hparam : ∀ x, boxEqualityILPParam (r x) ≤ φ (κ x)) :
    Computability.InFPT ea κ L :=
  boxEqualityILPFeasibleLanguage_inFPT.of_polyTimeMap φ hφ hr hL hparam

/-- Every fixed-parameter slice
`{P : BoxEqualityILP // boxEqualityILPParam P = Nat.pair k (Nat.pair d M)}` of box-constrained
equality integer programming is decidable in deterministic polynomial time `Computability.InP`. -/
theorem boxEqualityILPFixed_inP (k d M : ℕ) :
    Computability.InP (encodeBoxEqualityILP ∘ Subtype.val)
      {P : {P : BoxEqualityILP // boxEqualityILPParam P = Nat.pair k (Nat.pair d M)} |
        P.1.IsFeasible} := by
  classical
  rcases Computability.inFPT_iff.mp boxEqualityILPFeasibleLanguage_inFPT with
    ⟨dec, hdec, hcomp⟩
  rcases Computability.computableInFPTTime_iff_exists_poly.mp hcomp with ⟨F, p, _, ⟨TM⟩⟩
  refine Computability.inP_iff.mpr
    ⟨dec ∘ Subtype.val, fun P ↦ (mem_boxEqualityILPFeasibleLanguage_iff).symm.trans (hdec P.1), ?_⟩
  refine Computability.computableInPolyTime_iff.mpr
    ⟨{ tm := TM.tm
       inputAlphabet := TM.inputAlphabet
       outputAlphabet := TM.outputAlphabet
       time := Polynomial.C (F (Nat.pair k (Nat.pair d M))) * p
       outputsFun := fun P ↦ ?_ }⟩
  have hout := TM.outputsFun P.1
  rw [P.2] at hout
  simpa only [Function.comp_apply, Polynomial.eval_mul, Polynomial.eval_C] using hout

/-- Intended-domain non-vacuity witness bundling `boxEqualityILPFeasibleLanguage_inFPT` jointly with
a concrete feasible `(2, 3)` system (`boxEqualityILPParam P₁ = Nat.pair 2 (Nat.pair 3 2)`) and a
concrete real-feasible yet integer-infeasible `(1, 1)` system
(`boxEqualityILPParam P₂ = Nat.pair 1 (Nat.pair 1 2)`). -/
theorem exists_boxEqualityILP_decider_witness :
    Computability.InFPT encodeBoxEqualityILP boxEqualityILPParam
      boxEqualityILPFeasibleLanguage ∧
      ∃ P₁ P₂ : BoxEqualityILP,
        boxEqualityILPParam P₁ = Nat.pair 2 (Nat.pair 3 2) ∧ P₁ ∈ boxEqualityILPFeasibleLanguage ∧
        boxEqualityILPParam P₂ = Nat.pair 1 (Nat.pair 1 2) ∧ P₂.realPolyhedron.Nonempty ∧
          P₂ ∉ boxEqualityILPFeasibleLanguage := by
  let P₁ : BoxEqualityILP :=
    { numEqs := 2
      numVars := 3
      A := Matrix.of ![![2, 1, 1], ![1, 2, 0]]
      b := ![3, 2]
      lb := ![0, 0, 0]
      ub := ![2, 2, 2] }
  let P₂ : BoxEqualityILP :=
    { numEqs := 1
      numVars := 1
      A := Matrix.of ![![2]]
      b := ![1]
      lb := ![0]
      ub := ![1] }
  have hM₁ : P₁.maxAbsEntry = 2 :=
    le_antisymm
      ((P₁.maxAbsEntry_le_iff 2).mpr (by decide : ∀ (i : Fin 2) (j : Fin 3), (P₁.A i j).natAbs ≤ 2))
      (le_trans (by decide : 2 ≤ (P₁.A 0 0).natAbs) (P₁.natAbs_le_maxAbsEntry 0 0))
  have hM₂ : P₂.maxAbsEntry = 2 :=
    le_antisymm
      ((P₂.maxAbsEntry_le_iff 2).mpr (by decide : ∀ (i : Fin 1) (j : Fin 1), (P₂.A i j).natAbs ≤ 2))
      (le_trans (by decide : 2 ≤ (P₂.A 0 0).natAbs) (P₂.natAbs_le_maxAbsEntry 0 0))
  have hP₁_feas : P₁ ∈ boxEqualityILPFeasibleLanguage := by
    rw [mem_boxEqualityILPFeasibleLanguage_iff, BoxEqualityILP.isFeasible_iff]
    refine ⟨![0, 1, 2], ?_, ?_⟩
    · ext i; revert i; decide
    · intro j; revert j; decide
  have hP₂_real : P₂.realPolyhedron.Nonempty := by
    refine ⟨fun _ ↦ (1 / 2 : ℝ), BoxEqualityILP.mem_realPolyhedron_iff.mpr ⟨?_, ?_⟩⟩
    · ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [P₂, Matrix.mulVec, dotProduct]
    · intro j
      simp [P₂]
      norm_num
  have hP₂_infeas : P₂ ∉ boxEqualityILPFeasibleLanguage := by
    rw [mem_boxEqualityILPFeasibleLanguage_iff, BoxEqualityILP.isFeasible_iff]
    rintro ⟨x, hxA, _⟩
    have h0 := congrFun hxA 0
    simp [P₂, Matrix.mulVec, dotProduct] at h0
    omega
  exact ⟨boxEqualityILPFeasibleLanguage_inFPT, P₁, P₂,
    by rw [boxEqualityILPParam_apply, hM₁], hP₁_feas,
    by rw [boxEqualityILPParam_apply, hM₂], hP₂_real, hP₂_infeas⟩

end Optimization
