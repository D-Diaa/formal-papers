/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cslib.Computability.Machines.Turing.MultiTape.Configuration
public import CslibFrontier.Computability.Complexity.Reduction
public import Mathlib.Basic.Real.Basic
public import PaperLib.Computability.Complexity.PosSLP

import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Basic.Countable.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Succinct Integer Inequalities and Constant-Free Real Blum–Shub–Smale Machines

This module defines the succinct integer product inequality decision problem (`SuccIneq`),
constructs its deterministic polynomial-time reduction to `PosSLP`
(`polyTimeReducible_succIneq_posSLP`), and defines constant-free multi-tape Blum–Shub–Smale
machines over $\mathbb{R}$ (`ConstFreeBSSMachine`, `PR0`, `BoolPartPR0`) together with unconditional
inclusion `P encBits ⊆ BoolPartPR0` and Cantor countability sharpness
(`exists_language_not_mem_BoolPartPR0`).

## Main definitions

* `PaperLib.Computability.SuccIneqInstance`, `PaperLib.Computability.SuccIneq`: succinct integer
  product inequality problem $\prod_i a_i^{b_i} \ge \prod_j c_j^{d_j}$.
* `PaperLib.Computability.ConstFreeBSSMachine`, `PaperLib.Computability.PR0`,
  `PaperLib.Computability.BoolPartPR0`: constant-free multi-tape real BSS machines and Boolean part
  $\mathrm{BP}(\mathsf{P}_{\mathbb{R}}^0)$.

## Main results

* `PaperLib.Computability.polyTimeReducible_succIneq_posSLP`: polynomial-time many-one reduction
  from `SuccIneq` to `PosSLP`.
* `PaperLib.Computability.P_subset_BoolPartPR0`, `PaperLib.Computability.countable_BoolPartPR0`,
  `PaperLib.Computability.exists_language_not_mem_BoolPartPR0`: unconditional inclusion
  `P encBits ⊆ BoolPartPR0` and Cantor countability sharpness `BoolPartPR0 ≠ Set.univ`.

## References

* L. Blum, F. Cucker, M. Shub, and S. Smale (1998), *Complexity and Real Computation*, Springer,
  Chapters 2–3, `doi:10.1007/978-1-4612-0701-6`.
* K. Etessami, A. Stewart, and M. Yannakakis (2014), *A note on the complexity of comparing
  succinctly represented integers, with an application to maximum probability parsing*, ACM
  Transactions on Computation Theory 6(2), Article 9, `doi:10.1145/2601327`.
-/

public section

namespace PaperLib.Computability

open Cslib.Circuits Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Succinct integer inequality `SuccIneq` reduces to `PosSLP` -/

/-- Instance of succinct integer product inequality (`SuccIneq`): two lists of `(base, exponent)`
pairs of natural numbers representing $\prod a_i^{b_i} \ge \prod c_j^{d_j}$. -/
@[ext]
structure SuccIneqInstance where
  /-- Left-hand `(base, exponent)` factors `(a_i, b_i)`. -/
  lhs : List (ℕ × ℕ)
  /-- Right-hand `(base, exponent)` factors `(c_j, d_j)`. -/
  rhs : List (ℕ × ℕ)
  deriving DecidableEq

/-- Binary encoding of `SuccIneqInstance`. -/
@[expose] def encSuccIneqInstance : SuccIneqInstance ↪ List Bool :=
  (⟨fun s ↦ (s.lhs, s.rhs), fun s₁ s₂ h ↦ by
    cases s₁; cases s₂; cases h; rfl⟩ : SuccIneqInstance ↪ _).trans
    (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat)))

/-- **`SuccIneq`**: the set of `SuccIneqInstance` records with positive bases and exponents
satisfying `∏ (c, d) ∈ s.rhs, c ^ d ≤ ∏ (a, b) ∈ s.lhs, a ^ b`. -/
def SuccIneq : Set SuccIneqInstance :=
  {s | (∀ p ∈ s.lhs, 0 < p.1 ∧ 0 < p.2) ∧ (∀ p ∈ s.rhs, 0 < p.1 ∧ 0 < p.2) ∧
    (s.rhs.map fun p ↦ p.1 ^ p.2).prod ≤ (s.lhs.map fun p ↦ p.1 ^ p.2).prod}

private def powPairInit (a : ℕ) : Circuit constFreeSignature 0 2 :=
  (natConstSLP 0 a).append (oneConstFreeSLP 0)

private def powBit0Step : Circuit constFreeSignature 2 2 where
  size := 1
  program := Program.empty.gate ⟨ConstFreeOp.mul, fun _ ↦ .input 1⟩
  outputs := ![.input 0, .gate (Fin.last 0)]

private def powBit1Step : Circuit constFreeSignature 2 2 where
  size := 2
  program := (Program.empty.gate ⟨ConstFreeOp.mul, fun _ ↦ .input 1⟩).gate
    ⟨ConstFreeOp.mul, ![.gate (Fin.last 0), .input 0]⟩
  outputs := ![.input 0, .gate (Fin.last 1)]

private def powBitStep (b : Bool) : Circuit constFreeSignature 2 2 :=
  if b then powBit1Step else powBit0Step

private def powBitsCircuit (a : ℕ) (bits : List Bool) : Circuit constFreeSignature 0 2 :=
  bits.foldl (fun c b ↦ (powBitStep b).comp c) (powPairInit a)

private def natPowSLP (ab : ℕ × ℕ) : IntSLP :=
  (powBitsCircuit ab.1 (encNat ab.2).reverse).comapOutputs (fun _ ↦ 1)

private lemma intSLPVal_natPowSLP (ab : ℕ × ℕ) :
    intSLPVal (natPowSLP ab) = ((ab.1 ^ ab.2 : ℕ) : ℤ) := by
  have hev (bits : List Bool) :
      (powBitsCircuit ab.1 bits).eval (constFreeInterpretation ℤ) Fin.elim0 =
        ![(ab.1 : ℤ), (ab.1 : ℤ) ^ (bits.foldl (fun acc b ↦ 2 * acc + b.toNat) 0)] := by
    induction bits using List.reverseRecOn with
    | nil =>
      funext j
      rw [powBitsCircuit, List.foldl_nil, powPairInit, Circuit.eval_append]
      fin_cases j
      · exact (Fin.append_left _ _ (0 : Fin 1)).trans (eval_natConstSLP 0 ab.1 Fin.elim0)
      · exact (Fin.append_right _ _ (0 : Fin 1)).trans (eval_oneConstFreeSLP 0 Fin.elim0)
    | append_singleton bits b ih =>
      simp only [powBitsCircuit, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Circuit.eval_comp]
      change (powBitStep b).eval (constFreeInterpretation ℤ)
        ((powBitsCircuit ab.1 bits).eval (constFreeInterpretation ℤ) Fin.elim0) = _
      rw [ih]
      set e := bits.foldl (fun acc b ↦ 2 * acc + b.toNat) 0
      funext j
      cases b <;> fin_cases j
      · rfl
      · change (ab.1 : ℤ) ^ e * (ab.1 : ℤ) ^ e = (ab.1 : ℤ) ^ (2 * e + 0)
        rw [Nat.add_zero, two_mul, pow_add]
      · rfl
      · change ((ab.1 : ℤ) ^ e * (ab.1 : ℤ) ^ e) * (ab.1 : ℤ) = (ab.1 : ℤ) ^ (2 * e + 1)
        rw [pow_add, two_mul, pow_add, pow_one]
  have hbits : (encNat ab.2).reverse.foldl (fun acc b ↦ 2 * acc + b.toNat) 0 = ab.2 := by
    simpa [encNat_apply, Cslib.BitString.binaryValue] using
      Cslib.BitString.binaryValue_reverse_bits ab.2
  have h1 := congrFun (hev (encNat ab.2).reverse) 1
  change (powBitsCircuit ab.1 (encNat ab.2).reverse).eval (constFreeInterpretation ℤ) Fin.elim0 1 =
    ((ab.1 ^ ab.2 : ℕ) : ℤ)
  rw [h1, hbits]
  exact (Nat.cast_pow ab.1 ab.2).symm

private lemma computableInPolyTime_natPowSLP :
    ComputableInPolyTime natPowSLP (encPair encNat encNat) encIntSLP := by
  open ComputableInPolyTime in
  let stepRaw (c : List (ConstFreeOp × List ℕ) × List ℕ) (b : Bool) :=
    Circuit.compCode 0 (powBitStep b).code c
  have hbits : ComputableInPolyTime (fun ab : ℕ × ℕ ↦ (encNat ab.2).reverse)
      (encPair encNat encNat) encBits :=
    bitsReverse.comp (natBits.comp (snd encNat encNat))
  have hinit : ComputableInPolyTime (fun ab : ℕ × ℕ ↦ (powPairInit ab.1).code)
      (encPair encNat encNat) (Circuit.encCode encConstFreeOp) := by
    have ha := ((of_eq (encIn := encIntSLP) (encOut := Circuit.encCode encConstFreeOp)
      fun _ ↦ rfl).comp ((computableInPolyTime_natConstSLP 0).comp (fst encNat encNat)))
    refine (Circuit.computableInPolyTime_appendCode (const 0) ha
      (const (oneConstFreeSLP 0).code)).of_enc_eq fun ab ↦
      congrArg (Circuit.encCode encConstFreeOp) ?_
    simp [powPairInit, Circuit.code_append]
  have hstep : ComputableInPolyTime
      (fun p : (List (ConstFreeOp × List ℕ) × List ℕ) × Bool ↦ stepRaw p.1 p.2)
      (encPair (Circuit.encCode encConstFreeOp) encBool) (Circuit.encCode encConstFreeOp) :=
    Circuit.computableInPolyTime_compCode (const 0)
      ((of_finite fun b : Bool ↦ (powBitStep b).code).comp
        (snd (Circuit.encCode encConstFreeOp) encBool))
      (fst (Circuit.encCode encConstFreeOp) encBool)
  have hfold_eq (a : ℕ) (bits : List Bool) :
      bits.foldl stepRaw (powPairInit a).code = (powBitsCircuit a bits).code := by
    induction bits using List.reverseRecOn with
    | nil => rfl
    | append_singleton bits b ih =>
      simp [powBitsCircuit, stepRaw, ih, Circuit.code_comp]
  have hsize_pow (a : ℕ) (bits : List Bool) :
      (powBitsCircuit a bits).size ≤ 4 + 2 * a.size + 2 * bits.length := by
    induction bits using List.reverseRecOn with
    | nil =>
      have := size_natConstSLP_le 0 a
      simp only [powBitsCircuit, powPairInit, List.foldl_nil,
        Circuit.size_append, size_oneConstFreeSLP, List.length_nil]
      omega
    | append_singleton bits b ih =>
      simp only [powBitsCircuit, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Circuit.size_comp, List.length_append, List.length_singleton]
      have hst : (powBitStep b).size ≤ 2 := by cases b <;> decide
      change (powBitsCircuit a bits).size + (powBitStep b).size ≤ _
      omega
  have hfold : ComputableInPolyTime
      (fun ab : ℕ × ℕ ↦ (encNat ab.2).reverse.foldl stepRaw (powPairInit ab.1).code)
      (encPair encNat encNat) (Circuit.encCode encConstFreeOp) := by
    let B (ab : ℕ × ℕ) :=
      (2 * (encPair encNat encNat ab).length + 8) *
        (16 * (2 * (encPair encNat encNat ab).length + 6) + 20)
    refine foldl' hbits hinit hstep (B := B)
      ((((PolyBounded.const 2).mul .self).add (.const 8)).mul
        (((PolyBounded.const 16).mul (((PolyBounded.const 2).mul .self).add (.const 6))).add
          (.const 20))) ?_
    intro ab i hi
    rw [hfold_eq]
    have hlen := encCode_circuit_length_le (by decide : 2 ≤ 3)
      (powBitsCircuit ab.1 ((encNat ab.2).reverse.take i))
    have hsz := hsize_pow ab.1 ((encNat ab.2).reverse.take i)
    have ha_le : ab.1.size ≤ (encNat ab.1).length := by simp [Nat.size_eq_bits_len]
    have hb_le : ((encNat ab.2).reverse.take i).length ≤ (encNat ab.2).length := by simp
    have hpair_len : (encNat ab.1).length + (encNat ab.2).length ≤
        (encPair encNat encNat ab).length := by
      rw [length_encPair]; omega
    have hsz2 : (powBitsCircuit ab.1 ((encNat ab.2).reverse.take i)).size ≤
        2 * (encPair encNat encNat ab).length + 4 := by omega
    dsimp only [B]
    nlinarith
  have hproj : ComputableInPolyTime
      (fun raw : List (ConstFreeOp × List ℕ) × List ℕ ↦ (raw.1, [raw.2.getD 1 0]))
      (Circuit.encCode encConstFreeOp) (Circuit.encCode encConstFreeOp) :=
    (fst (encList (Circuit.encGate encConstFreeOp)) (encList encNat)).prod
      (((listGetD_binary (encA := encNat) 0
        (snd (encList (Circuit.encGate encConstFreeOp)) (encList encNat)) (const 1)).cons'
        (const [])))
  refine (hproj.comp hfold).of_enc_eq fun ab ↦ congrArg (Circuit.encCode encConstFreeOp) ?_
  rw [Function.comp_apply, hfold_eq]
  simp [natPowSLP, Circuit.code, List.getD_eq_getElem?_getD]

/-- `SuccIneq` reduces to `PosSLP` in deterministic polynomial time (`a ≥ b ↔ a - b + 1 > 0`). -/
theorem polyTimeReducible_succIneq_posSLP :
    PolyTimeReducible encSuccIneqInstance encIntSLP SuccIneq PosSLP := by
  open ComputableInPolyTime in
  let prodList (l : List (ℕ × ℕ)) : IntSLP :=
    l.foldl (fun acc p ↦ mulConstFreeSLP acc (natPowSLP p)) (oneConstFreeSLP 0)
  have hval_prod (l : List (ℕ × ℕ)) :
      intSLPVal (prodList l) = (((l.map fun p ↦ p.1 ^ p.2).prod : ℕ) : ℤ) := by
    have haux : ∀ (xs : List (ℕ × ℕ)) (init : IntSLP),
        intSLPVal (xs.foldl (fun acc p ↦ mulConstFreeSLP acc (natPowSLP p)) init) =
          intSLPVal init * (((xs.map fun p ↦ p.1 ^ p.2).prod : ℕ) : ℤ) := by
      intro xs
      induction xs with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        have hmul : intSLPVal (mulConstFreeSLP init (natPowSLP x)) =
            intSLPVal init * intSLPVal (natPowSLP x) :=
          eval_mulConstFreeSLP init (natPowSLP x) Fin.elim0
        rw [List.foldl_cons, ih, hmul, intSLPVal_natPowSLP]
        simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
        ring
    have hone : intSLPVal (oneConstFreeSLP 0) = 1 := eval_oneConstFreeSLP 0 Fin.elim0
    simpa [prodList, hone] using haux l (oneConstFreeSLP 0)
  have hpoly_prod : ComputableInPolyTime prodList
      (encList (encPair encNat encNat)) encIntSLP := by
    have hstep_raw :=
      ((fst encIntSLP (encPair encNat encNat)).prod
        ((snd encIntSLP (encPair encNat encNat)).trans computableInPolyTime_natPowSLP)).trans
        (computableInPolyTime_mulConstFreeSLP 0)
    have hstep : ComputableInPolyTime
        (fun q : IntSLP × (ℕ × ℕ) ↦ mulConstFreeSLP q.1 (natPowSLP q.2))
        (encPair encIntSLP (encPair encNat encNat)) encIntSLP :=
      hstep_raw.of_enc_eq fun _ ↦ rfl
    have hsize_prod (l : List (ℕ × ℕ)) :
        (prodList l).size ≤ 1 + 6 * (encList (encPair encNat encNat) l).length := by
      have hrec : ∀ (xs : List (ℕ × ℕ)) (init : IntSLP),
          (xs.foldl (fun acc p ↦ mulConstFreeSLP acc (natPowSLP p)) init).size ≤
            init.size + 6 * (encList (encPair encNat encNat) xs).length := by
        intro xs
        induction xs with
        | nil => intro init; simp
        | cons x xs ih_xs =>
          intro init
          have ih := ih_xs (mulConstFreeSLP init (natPowSLP x))
          have hpow_sz : (natPowSLP x).size ≤ 4 + 2 * x.1.size + 2 * x.2.size := by
            have hrec_b : ∀ bits : List Bool,
                (powBitsCircuit x.1 bits).size ≤ 4 + 2 * x.1.size + 2 * bits.length := by
              intro bits
              induction bits using List.reverseRecOn with
              | nil =>
                have := size_natConstSLP_le 0 x.1
                simp only [powBitsCircuit, powPairInit, List.foldl_nil,
                  Circuit.size_append, size_oneConstFreeSLP, List.length_nil]
                omega
              | append_singleton bits b ihb =>
                simp only [powBitsCircuit, List.foldl_append, List.foldl_cons, List.foldl_nil,
                  Circuit.size_comp, List.length_append, List.length_singleton]
                have hst : (powBitStep b).size ≤ 2 := by cases b <;> decide
                change (powBitsCircuit x.1 bits).size + (powBitStep b).size ≤ _
                omega
            simpa [natPowSLP, Nat.size_eq_bits_len] using hrec_b (encNat x.2).reverse
          have hmul_sz : (mulConstFreeSLP init (natPowSLP x)).size =
              init.size + (natPowSLP x).size + 1 :=
            size_mulConstFreeSLP init (natPowSLP x)
          have hx_enc : x.1.size + x.2.size + 1 ≤ (encPair encNat encNat x).length := by
            simp [Nat.size_eq_bits_len]; omega
          simp only [List.foldl_cons, encList_cons, List.length_append, length_frame] at ih ⊢
          omega
      simpa [prodList] using hrec l (oneConstFreeSLP 0)
    let B (l : List (ℕ × ℕ)) :=
      (6 * (encList (encPair encNat encNat) l).length + 5) *
        (16 * (6 * (encList (encPair encNat encNat) l).length + 2) + 20)
    refine foldl' id' (const (oneConstFreeSLP 0)) hstep (B := B)
      ((((PolyBounded.const 6).mul .self).add (.const 5)).mul
        (((PolyBounded.const 16).mul (((PolyBounded.const 6).mul .self).add (.const 2))).add
          (.const 20))) ?_
    intro l i hi
    have hlen := encCode_circuit_length_le (by decide : 1 ≤ 3) (prodList (l.take i))
    have hsz := hsize_prod (l.take i)
    have htake_enc : (encList (encPair encNat encNat) (l.take i)).length ≤
        (encList (encPair encNat encNat) l).length := by
      have htake_aux : ∀ (xs : List (ℕ × ℕ)) (k : ℕ),
          (encList (encPair encNat encNat) (xs.take k)).length ≤
            (encList (encPair encNat encNat) xs).length := by
        intro xs
        induction xs with
        | nil => intro k; simp
        | cons y ys ih_ys =>
          intro k
          cases k with
          | zero => simp
          | succ k =>
            have ih := ih_ys k
            simp [encList_cons]; omega
      exact htake_aux l i
    change (Circuit.encCode encConstFreeOp (Circuit.code (prodList (l.take i)))).length ≤ B l
    dsimp only [B]
    exact hlen.trans (Nat.mul_le_mul (by omega) (by omega))
  have hraw : ComputableInPolyTime (fun s : SuccIneqInstance ↦ (s.lhs, s.rhs))
      encSuccIneqInstance
      (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat))) :=
    of_eq fun _ ↦ rfl
  have hpos_list : ComputableInPolyTime
      (fun l : List (ℕ × ℕ) ↦ l.all fun p ↦ decide (0 < p.1) && decide (0 < p.2))
      (encList (encPair encNat encNat)) encBool :=
    allWithInput id' (bool_and'
      (binary_lt' (const 0)
        ((snd (encList (encPair encNat encNat)) (encPair encNat encNat)).fst'))
      (binary_lt' (const 0)
        ((snd (encList (encPair encNat encNat)) (encPair encNat encNat)).snd')))
  have hguard := bool_and' (hraw.fst'.trans hpos_list) (hraw.snd'.trans hpos_list)
  have hdiff_raw :=
    ((((hraw.fst'.trans hpoly_prod).prod (hraw.snd'.trans hpoly_prod)).trans
      (computableInPolyTime_subConstFreeSLP 0)).prod (const (oneConstFreeSLP 0))).trans
      (computableInPolyTime_addConstFreeSLP 0)
  refine ⟨fun s ↦ if (s.lhs.all fun p ↦ decide (0 < p.1) && decide (0 < p.2)) &&
      (s.rhs.all fun p ↦ decide (0 < p.1) && decide (0 < p.2))
    then addConstFreeSLP (subConstFreeSLP (prodList s.lhs) (prodList s.rhs)) (oneConstFreeSLP 0)
    else zeroConstFreeSLP 0,
    (hguard.ite' hdiff_raw (const (zeroConstFreeSLP 0))).of_enc_eq fun _ ↦ rfl, fun s ↦ ?_⟩
  have hvalid_iff :
      ((s.lhs.all fun p ↦ decide (0 < p.1) && decide (0 < p.2)) &&
       (s.rhs.all fun p ↦ decide (0 < p.1) && decide (0 < p.2))) = true ↔
      (∀ p ∈ s.lhs, 0 < p.1 ∧ 0 < p.2) ∧ (∀ p ∈ s.rhs, 0 < p.1 ∧ 0 < p.2) := by
    simp [List.all_eq_true]
  by_cases hv : ((s.lhs.all fun p ↦ decide (0 < p.1) && decide (0 < p.2)) &&
      (s.rhs.all fun p ↦ decide (0 < p.1) && decide (0 < p.2))) = true
  · simp only [hv, ↓reduceIte, mem_PosSLP_iff, SuccIneq, Set.mem_ofPred_eq]
    have hv' := hvalid_iff.mp hv
    have hadd_sub :
        intSLPVal (addConstFreeSLP (subConstFreeSLP (prodList s.lhs) (prodList s.rhs))
          (oneConstFreeSLP 0)) =
        intSLPVal (prodList s.lhs) - intSLPVal (prodList s.rhs) + 1 := by
      simp
    rw [hadd_sub, hval_prod, hval_prod]
    exact ⟨fun ⟨_, _, _⟩ ↦ by omega, fun _ ↦ ⟨hv'.1, hv'.2, by omega⟩⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, mem_PosSLP_iff, SuccIneq,
      Set.mem_ofPred_eq]
    have hv' : ¬ ((∀ p ∈ s.lhs, 0 < p.1 ∧ 0 < p.2) ∧ (∀ p ∈ s.rhs, 0 < p.1 ∧ 0 < p.2)) :=
      mt hvalid_iff.mpr hv
    simp only [intSLPVal_zeroConstFreeSLP, lt_irrefl, iff_false]
    tauto

/-! ### Constant-free real Blum–Shub–Smale machines and $\mathrm{BP}(\mathsf{P}_{\mathbb{R}}^0)$ -/

/-- Sign and blank classification of a real tape cell (`none` for blank, or sign relative to
`0`). -/
inductive CellSign : Type
  /-- Blank tape cell (`none`). -/
  | blank
  /-- Negative real entry (`x < 0`). -/
  | neg
  /-- Zero real entry (`x = 0`). -/
  | zero
  /-- Positive real entry (`0 < x`). -/
  | pos
  deriving DecidableEq, Repr

instance instFintypeCellSign : Fintype CellSign where
  elems := {.blank, .neg, .zero, .pos}
  complete c := by cases c <;> simp

/-- Classify an `Option ℝ` tape cell by blank or real sign. -/
noncomputable def cellSign : Option ℝ → CellSign
  | none => .blank
  | some x => if x < 0 then .neg else if 0 < x then .pos else .zero

/-- `cellSign` maps `none` to `.blank`. -/
@[simp]
theorem cellSign_none : cellSign none = .blank := by
  unfold cellSign; rfl

/-- `cellSign` maps `some x` with `x < 0` to `.neg`. -/
theorem cellSign_some_of_neg {x : ℝ} (h : x < 0) : cellSign (some x) = .neg := by
  simp [cellSign, h]

/-- `cellSign` maps `some x` with `0 < x` to `.pos`. -/
theorem cellSign_some_of_pos {x : ℝ} (h : 0 < x) : cellSign (some x) = .pos := by
  have hnot : ¬ x < 0 := by linarith
  simp [cellSign, hnot, h]

/-- `cellSign` maps `some 0` to `.zero`. -/
@[simp]
theorem cellSign_some_zero : cellSign (some 0) = .zero := by
  simp [cellSign]

/-- `cellSign` maps `some 1` to `.pos`. -/
@[simp]
theorem cellSign_some_one : cellSign (some 1) = .pos :=
  cellSign_some_of_pos zero_lt_one

/-- `cellSign` maps `some (-1)` to `.neg`. -/
@[simp]
theorem cellSign_some_neg_one : cellSign (some (-1)) = .neg :=
  cellSign_some_of_neg (by linarith)

/-- Sign characterization of `cellSign (some x) = .neg`. -/
theorem cellSign_some_eq_neg_iff {x : ℝ} : cellSign (some x) = .neg ↔ x < 0 := by
  by_cases h : x < 0
  · simp [cellSign, h]
  · by_cases hp : 0 < x <;> simp [cellSign, h, hp]

/-- Sign characterization of `cellSign (some x) = .pos`. -/
theorem cellSign_some_eq_pos_iff {x : ℝ} : cellSign (some x) = .pos ↔ 0 < x := by
  by_cases h : x < 0
  · have hnp : ¬ 0 < x := by linarith
    simp [cellSign, h, hnp]
  · by_cases hp : 0 < x <;> simp [cellSign, h, hp]

/-- Sign characterization of `cellSign (some x) = .zero`. -/
theorem cellSign_some_eq_zero_iff {x : ℝ} : cellSign (some x) = .zero ↔ x = 0 := by
  by_cases h : x < 0
  · have hne : x ≠ 0 := by linarith
    simp [cellSign, h, hne]
  · by_cases hp : 0 < x
    · have hne : x ≠ 0 := by linarith
      simp [cellSign, h, hp, hne]
    · have heq : x = 0 := by linarith
      simp [cellSign, heq]

/-- Constant-free write expression for a work tape or output cell of a `k`-work-tape BSS machine
over $\mathbb{R}$. Only constants `0` and `1`, cell copies, and ring/field operations
`+, -, ×, ÷` are permitted. -/
inductive BSSWriteOp (k : ℕ) : Type
  /-- Leave the cell unchanged (or emit no output symbol). -/
  | keep
  /-- Write blank (`none`). -/
  | blank
  /-- Write constant `0`. -/
  | zero
  /-- Write constant `1`. -/
  | one
  /-- Copy the symbol currently under the input head. -/
  | copyInput
  /-- Copy the symbol currently under work head `j`. -/
  | copyWork (j : Fin k)
  /-- Write the sum of work heads `j₁` and `j₂`. -/
  | add (j₁ j₂ : Fin k)
  /-- Write the difference of work heads `j₁` and `j₂`. -/
  | sub (j₁ j₂ : Fin k)
  /-- Write the product of work heads `j₁` and `j₂`. -/
  | mul (j₁ j₂ : Fin k)
  /-- Write the quotient of work heads `j₁` and `j₂` when `j₂` holds a nonzero real; halts
  rejecting on division by zero or blank operands. -/
  | div (j₁ j₂ : Fin k)
  deriving DecidableEq

instance instFiniteBSSWriteOp (k : ℕ) : Finite (BSSWriteOp k) := by
  let e : BSSWriteOp k ≃
      Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin k ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕
        (Fin k × Fin k) ⊕ (Fin k × Fin k) :=
    { toFun := fun
        | .keep => Sum.inl ()
        | .blank => Sum.inr (Sum.inl ())
        | .zero => Sum.inr (Sum.inr (Sum.inl ()))
        | .one => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
        | .copyInput => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
        | .copyWork j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
        | .add a b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, b)))))))
        | .sub a b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inr (Sum.inl (a, b))))))))
        | .mul a b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (Sum.inl (a, b)))))))))
        | .div a b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (Sum.inr (a, b)))))))))
      invFun := fun
        | Sum.inl () => .keep
        | Sum.inr (Sum.inl ()) => .blank
        | Sum.inr (Sum.inr (Sum.inl ())) => .zero
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .one
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => .copyInput
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) => .copyWork j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, b))))))) => .add a b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, b)))))))) =>
            .sub a b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (Sum.inl (a, b))))))))) => .mul a b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (Sum.inr (a, b))))))))) => .div a b
      left_inv := fun op ↦ by cases op <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | j | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rfl }
  exact Finite.of_equiv _ e.symm

/-- A constant-free multi-tape Blum–Shub–Smale machine over $\mathbb{R}$ with `k` work tapes and
control states `State`, inspecting only blank/sign comparisons to `0` under its heads. -/
@[ext]
structure ConstFreeBSSMachine (k : ℕ) (State : Type) where
  /-- Initial control state. -/
  q₀ : State
  /-- Input-head movement as a function of `(state, inputSign, workSigns)`. -/
  inputMove : State → CellSign → (Fin k → CellSign) → SignType
  /-- Work-tape write expression and head movement for each tape `i : Fin k`. -/
  workAction : State → CellSign → (Fin k → CellSign) → Fin k → BSSWriteOp k × SignType
  /-- Optional output write expression (`zero`, `one`, copy, or arithmetic; `keep` emits none). -/
  outputOp : State → CellSign → (Fin k → CellSign) → BSSWriteOp k
  /-- Next control state, or `none` to halt. -/
  nextState : State → CellSign → (Fin k → CellSign) → Option State

/-- Evaluate a `BSSWriteOp k` on current input and work tape symbols, returning `(writeCell, ok)`
where `ok = false` signals an invalid operation (arithmetic on blanks or division by zero). -/
noncomputable def evalBSSWriteOp {k : ℕ} (inp : Option ℝ) (work : Fin k → Option ℝ) :
    BSSWriteOp k → Option (Option ℝ) × Bool
  | .keep => (none, true)
  | .blank => (some none, true)
  | .zero => (some (some 0), true)
  | .one => (some (some 1), true)
  | .copyInput => (some inp, true)
  | .copyWork j => (some (work j), true)
  | .add j₁ j₂ =>
    match work j₁, work j₂ with
    | some x, some y => (some (some (x + y)), true)
    | _, _ => (none, false)
  | .sub j₁ j₂ =>
    match work j₁, work j₂ with
    | some x, some y => (some (some (x - y)), true)
    | _, _ => (none, false)
  | .mul j₁ j₂ =>
    match work j₁, work j₂ with
    | some x, some y => (some (some (x * y)), true)
    | _, _ => (none, false)
  | .div j₁ j₂ =>
    match work j₁, work j₂ with
    | some x, some y =>
      if y = 0 then (none, false) else (some (some (x / y)), true)
    | _, _ => (none, false)

/-- `evalBSSWriteOp` on `.keep`. -/
@[simp]
theorem evalBSSWriteOp_keep {k : ℕ} (inp : Option ℝ) (work : Fin k → Option ℝ) :
    evalBSSWriteOp inp work .keep = (none, true) := by
  unfold evalBSSWriteOp; rfl

/-- `evalBSSWriteOp` on `.blank`. -/
@[simp]
theorem evalBSSWriteOp_blank {k : ℕ} (inp : Option ℝ) (work : Fin k → Option ℝ) :
    evalBSSWriteOp inp work .blank = (some none, true) := by
  unfold evalBSSWriteOp; rfl

/-- `evalBSSWriteOp` on `.zero`. -/
@[simp]
theorem evalBSSWriteOp_zero {k : ℕ} (inp : Option ℝ) (work : Fin k → Option ℝ) :
    evalBSSWriteOp inp work .zero = (some (some 0), true) := by
  unfold evalBSSWriteOp; rfl

/-- `evalBSSWriteOp` on `.one`. -/
@[simp]
theorem evalBSSWriteOp_one {k : ℕ} (inp : Option ℝ) (work : Fin k → Option ℝ) :
    evalBSSWriteOp inp work .one = (some (some 1), true) := by
  unfold evalBSSWriteOp; rfl

/-- `evalBSSWriteOp` on `.copyInput`. -/
@[simp]
theorem evalBSSWriteOp_copyInput {k : ℕ} (inp : Option ℝ) (work : Fin k → Option ℝ) :
    evalBSSWriteOp inp work .copyInput = (some inp, true) := by
  unfold evalBSSWriteOp; rfl

/-- `evalBSSWriteOp` on `.copyWork j`. -/
@[simp]
theorem evalBSSWriteOp_copyWork {k : ℕ} (inp : Option ℝ) (work : Fin k → Option ℝ) (j : Fin k) :
    evalBSSWriteOp inp work (.copyWork j) = (some (work j), true) := by
  unfold evalBSSWriteOp; rfl

/-- `evalBSSWriteOp` on `.add j₁ j₂`. -/
theorem evalBSSWriteOp_add {k : ℕ} (inp : Option ℝ) (work : Fin k → Option ℝ) (j₁ j₂ : Fin k) :
    evalBSSWriteOp inp work (.add j₁ j₂) =
      match work j₁, work j₂ with
      | some x, some y => (some (some (x + y)), true)
      | _, _ => (none, false) := by
  unfold evalBSSWriteOp; rfl

/-- `evalBSSWriteOp` on `.sub j₁ j₂`. -/
theorem evalBSSWriteOp_sub {k : ℕ} (inp : Option ℝ) (work : Fin k → Option ℝ) (j₁ j₂ : Fin k) :
    evalBSSWriteOp inp work (.sub j₁ j₂) =
      match work j₁, work j₂ with
      | some x, some y => (some (some (x - y)), true)
      | _, _ => (none, false) := by
  unfold evalBSSWriteOp; rfl

/-- `evalBSSWriteOp` on `.mul j₁ j₂`. -/
theorem evalBSSWriteOp_mul {k : ℕ} (inp : Option ℝ) (work : Fin k → Option ℝ) (j₁ j₂ : Fin k) :
    evalBSSWriteOp inp work (.mul j₁ j₂) =
      match work j₁, work j₂ with
      | some x, some y => (some (some (x * y)), true)
      | _, _ => (none, false) := by
  unfold evalBSSWriteOp; rfl

/-- `evalBSSWriteOp` on `.div j₁ j₂`. -/
theorem evalBSSWriteOp_div {k : ℕ} (inp : Option ℝ) (work : Fin k → Option ℝ) (j₁ j₂ : Fin k) :
    evalBSSWriteOp inp work (.div j₁ j₂) =
      match work j₁, work j₂ with
      | some x, some y => if y = 0 then (none, false) else (some (some (x / y)), true)
      | _, _ => (none, false) := by
  unfold evalBSSWriteOp; rfl

/-- Single-step transition of a `ConstFreeBSSMachine` on `Turing.Cfg k ℝ State input`. Invalid
arithmetic (such as division by zero or arithmetic on blanks) halts immediately with output `[0]`
(rejecting). -/
noncomputable def ConstFreeBSSMachine.step {k : ℕ} {State : Type} {input : List ℝ}
    (M : ConstFreeBSSMachine k State) (cfg : Cfg k ℝ State input) : Cfg k ℝ State input :=
  match cfg.state with
  | none => cfg
  | some q =>
    let inp := cfg.inputSymbol
    let work := cfg.workTapeSymbols
    let sInp := cellSign inp
    let sWork := fun i ↦ cellSign (work i)
    let wRes := fun i ↦ evalBSSWriteOp inp work (M.workAction q sInp sWork i).1
    let oRes := evalBSSWriteOp inp work (M.outputOp q sInp sWork)
    if (∀ i, (wRes i).2 = true) ∧ oRes.2 = true then
      let outSym : Option ℝ :=
        match oRes.1 with
        | some (some v) => some v
        | _ => none
      let act : Turing.Action k ℝ State :=
        { inputTape := M.inputMove q sInp sWork
          workTapes := fun i ↦ ((wRes i).1, (M.workAction q sInp sWork i).2)
          output := outSym
          state := M.nextState q sInp sWork }
      act.apply cfg
    else
      { cfg with state := none, output := [0] }

/-- A halted configuration is fixed by `ConstFreeBSSMachine.step`. -/
theorem ConstFreeBSSMachine.step_of_state_none {k : ℕ} {State : Type} {input : List ℝ}
    (M : ConstFreeBSSMachine k State) {cfg : Cfg k ℝ State input} (h : cfg.state = none) :
    M.step cfg = cfg := by
  unfold ConstFreeBSSMachine.step
  rw [h]

/-- Single-step transition when `cfg.state = some q`. -/
theorem ConstFreeBSSMachine.step_of_state_some {k : ℕ} {State : Type} {input : List ℝ}
    (M : ConstFreeBSSMachine k State) {cfg : Cfg k ℝ State input} {q : State}
    (h : cfg.state = some q) :
    M.step cfg =
      let inp := cfg.inputSymbol
      let work := cfg.workTapeSymbols
      let sInp := cellSign inp
      let sWork := fun i ↦ cellSign (work i)
      let wRes := fun i ↦ evalBSSWriteOp inp work (M.workAction q sInp sWork i).1
      let oRes := evalBSSWriteOp inp work (M.outputOp q sInp sWork)
      if (∀ i, (wRes i).2 = true) ∧ oRes.2 = true then
        let outSym : Option ℝ :=
          match oRes.1 with
          | some (some v) => some v
          | _ => none
        let act : Turing.Action k ℝ State :=
          { inputTape := M.inputMove q sInp sWork
            workTapes := fun i ↦ ((wRes i).1, (M.workAction q sInp sWork i).2)
            output := outSym
            state := M.nextState q sInp sWork }
        act.apply cfg
      else
        { cfg with state := none, output := [0] } := by
  unfold ConstFreeBSSMachine.step
  rw [h]
  rfl

/-- A constant-free BSS machine `M` decides `L : Set (List ℝ)` in polynomial time when there exist
`c, d : ℕ` such that for every `x : List ℝ`, running `M` for `c * (x.length + 1) ^ d` steps halts
and outputs `[1]` if `x ∈ L` and `[0]` if `x ∉ L`. -/
def ConstFreeBSSMachine.DecidesInPolyTime {k : ℕ} {State : Type}
    (M : ConstFreeBSSMachine k State) (L : Set (List ℝ)) : Prop :=
  ∃ c d : ℕ, ∀ x : List ℝ,
    let final := M.step^[c * (x.length + 1) ^ d] (Cfg.init M.q₀ x)
    final.Halted ∧ (final.output = [1] ↔ x ∈ L) ∧ (final.output = [0] ↔ x ∉ L)

/-- Unfolding characterization of `ConstFreeBSSMachine.DecidesInPolyTime`. -/
theorem ConstFreeBSSMachine.decidesInPolyTime_iff {k : ℕ} {State : Type}
    {M : ConstFreeBSSMachine k State} {L : Set (List ℝ)} :
    M.DecidesInPolyTime L ↔
      ∃ c d : ℕ, ∀ x : List ℝ,
        let final := M.step^[c * (x.length + 1) ^ d] (Cfg.init M.q₀ x)
        final.Halted ∧ (final.output = [1] ↔ x ∈ L) ∧ (final.output = [0] ↔ x ∉ L) :=
  Iff.rfl

/-- **`PR0`** ($\mathsf{P}_{\mathbb{R}}^0$, Blum–Cucker–Shub–Smale 1998): languages over
$\mathbb{R}$ decided in polynomial time by finite-state constant-free real BSS machines. -/
def PR0 : Set (Set (List ℝ)) :=
  {L | ∃ (k : ℕ) (State : Type) (_ : Fintype State) (M : ConstFreeBSSMachine k State),
    M.DecidesInPolyTime L}

/-- Unfolding characterization of membership in `PR0`. -/
theorem mem_PR0_iff {L : Set (List ℝ)} :
    L ∈ PR0 ↔ ∃ (k : ℕ) (State : Type) (_ : Fintype State) (M : ConstFreeBSSMachine k State),
      M.DecidesInPolyTime L :=
  Iff.rfl

/-- Embed a Boolean word `w : List Bool` into `List ℝ` via `false ↦ 0` and `true ↦ 1`. -/
def boolListToReal (w : List Bool) : List ℝ :=
  w.map fun b ↦ if b then (1 : ℝ) else 0

/-- `boolListToReal w` is `w.map (fun b ↦ if b then 1 else 0)`. -/
theorem boolListToReal_eq_map (w : List Bool) :
    boolListToReal w = w.map fun b ↦ if b then (1 : ℝ) else 0 := by
  unfold boolListToReal; rfl

/-- `boolListToReal` preserves word length. -/
@[simp]
theorem length_boolListToReal (w : List Bool) : (boolListToReal w).length = w.length :=
  List.length_map _

/-- The Boolean part $L \cap \{0, 1\}^*$ of a real language `L : Set (List ℝ)`. -/
def booleanPart (L : Set (List ℝ)) : Set (List Bool) :=
  {w : List Bool | boolListToReal w ∈ L}

/-- Unfolding characterization of membership in `booleanPart L`. -/
theorem mem_booleanPart_iff {L : Set (List ℝ)} {w : List Bool} :
    w ∈ booleanPart L ↔ boolListToReal w ∈ L :=
  Iff.rfl

/-- **`BoolPartPR0`** ($\mathrm{BP}(\mathsf{P}_{\mathbb{R}}^0)$, Allender et al. 2009): the Boolean
part of $\mathsf{P}_{\mathbb{R}}^0$. -/
def BoolPartPR0 : Set (Set (List Bool)) :=
  booleanPart '' PR0

/-- Unfolding characterization of membership in `BoolPartPR0`. -/
theorem mem_BoolPartPR0_iff {L : Set (List Bool)} :
    L ∈ BoolPartPR0 ↔ ∃ L_R ∈ PR0, booleanPart L_R = L :=
  Iff.rfl

private lemma cfg_ext {k : ℕ} {Γ S : Type*} {inp : List Γ} {c₁ c₂ : Cfg k Γ S inp}
    (hstate : c₁.state = c₂.state)
    (hinp : c₁.inputPos = c₂.inputPos)
    (hwt : c₁.workTapes = c₂.workTapes)
    (hwp : c₁.workTapePos = c₂.workTapePos)
    (hout : c₁.output = c₂.output) : c₁ = c₂ := by
  cases c₁; cases c₂; simp_all

/-- Every classical polynomial-time language `L ∈ P encBits` belongs to `BoolPartPR0`, proved under
standard Lean axioms by step-exact simulation of Boolean multi-tape Turing machines. -/
theorem P_subset_BoolPartPR0 : P encBits ⊆ BoolPartPR0 := by
  classical
  rintro L ⟨f, ⟨t, s, ht, _, k, State, hfin, tm, htm⟩, hf⟩
  have hfin_fintype : Fintype State := Fintype.ofFinite State
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  let toOptBool : CellSign → Option Bool
    | .blank => none
    | .pos => some true
    | .neg | .zero => some false
  let ofWrite : Option (Option Bool) → BSSWriteOp k
    | none => .keep
    | some none => .blank
    | some (some false) => .zero
    | some (some true) => .one
  let ofOut : Option Bool → BSSWriteOp k
    | none => .keep
    | some false => .zero
    | some true => .one
  let M : ConstFreeBSSMachine k State :=
    { q₀ := tm.q₀
      inputMove := fun q sI sW ↦ (tm.tr q (toOptBool sI) (fun i ↦ toOptBool (sW i))).inputTape
      workAction := fun q sI sW i ↦
        let a := (tm.tr q (toOptBool sI) (fun j ↦ toOptBool (sW j))).workTapes i
        (ofWrite a.1, a.2)
      outputOp := fun q sI sW ↦
        ofOut (tm.tr q (toOptBool sI) (fun j ↦ toOptBool (sW j))).output
      nextState := fun q sI sW ↦
        (tm.tr q (toOptBool sI) (fun j ↦ toOptBool (sW j))).state }
  let realToBool (r : ℝ) : Bool := decide (0 < r)
  have hsign_real (o : Option ℝ) :
      toOptBool (cellSign o) = o.map realToBool := by
    cases o with
    | none => rfl
    | some r =>
      by_cases hneg : r < 0
      · have hn : ¬ (0 < r) := by linarith
        simp [cellSign, hneg, toOptBool, realToBool, hn]
      · by_cases hpos : 0 < r
        · simp [cellSign, hneg, hpos, toOptBool, realToBool]
        · simp [cellSign, hneg, hpos, toOptBool, realToBool]
  let b2r (b : Bool) : ℝ := if b then 1 else 0
  have hb2r_rb (b : Bool) : realToBool (b2r b) = b := by
    cases b <;> simp [b2r, realToBool]
  let mapCfg {x : List ℝ} (cfg : Cfg k Bool State (x.map realToBool)) : Cfg k ℝ State x :=
    { state := cfg.state
      inputPos := ⟨cfg.inputPos.val, by simpa using cfg.inputPos.isLt⟩
      workTapes := fun i z ↦ (cfg.workTapes i z).map b2r
      workTapePos := cfg.workTapePos
      output := cfg.output.map b2r }
  have hstep_comm {x : List ℝ} (cfg : Cfg k Bool State (x.map realToBool)) :
      M.step (mapCfg cfg) = mapCfg (tm.step cfg) := by
    rcases hq : cfg.state with _ | q
    · simp [ConstFreeBSSMachine.step, mapCfg, hq]
    · have hinp : toOptBool (cellSign (mapCfg cfg).inputSymbol) = cfg.inputSymbol := by
        rw [hsign_real]
        by_cases h1 : cfg.inputPos.val = 0
        · rw [inputSymbol_eq_none_of_boundary (cfg := mapCfg cfg) (Or.inl h1),
            inputSymbol_eq_none_of_boundary (cfg := cfg) (Or.inl h1), Option.map_none]
        · by_cases h2 : cfg.inputPos.val = x.length + 1
          · rw [inputSymbol_eq_none_of_boundary (cfg := mapCfg cfg) (Or.inr h2),
              inputSymbol_eq_none_of_boundary (cfg := cfg) (Or.inr (by simpa using h2)),
              Option.map_none]
          · have hlt : cfg.inputPos.val - 1 < x.length := by
              have := cfg.inputPos.isLt; simp only [List.length_map] at this; omega
            rw [inputSymbolInner (cfg.inputPos.val - 1) (by dsimp [mapCfg]; omega) hlt,
              inputSymbolInner (cfg.inputPos.val - 1) (by omega) (by simpa using hlt)]
            simp
      have hwork : (fun j ↦ toOptBool (cellSign ((mapCfg cfg).workTapeSymbols j))) =
          cfg.workTapeSymbols := by
        funext j
        rw [hsign_real]
        change ((cfg.workTapes j (cfg.workTapePos j)).map b2r).map realToBool =
          cfg.workTapes j (cfg.workTapePos j)
        rcases cfg.workTapes j (cfg.workTapePos j) with _ | b
        · rfl
        · simp [hb2r_rb]
      have htm_step : tm.step cfg =
          (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg :=
        MultiTapeTM.step_of_state hq
      rw [htm_step]
      unfold ConstFreeBSSMachine.step
      simp only [show (mapCfg cfg).state = some q from hq, M, hinp, hwork]
      have hw_ok (i : Fin k) :
          (evalBSSWriteOp (mapCfg cfg).inputSymbol (mapCfg cfg).workTapeSymbols
            (ofWrite ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).1)).2 = true := by
        rcases ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).1 with
          _ | (_ | _ | _) <;> rfl
      have ho_ok :
          (evalBSSWriteOp (mapCfg cfg).inputSymbol (mapCfg cfg).workTapeSymbols
            (ofOut (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).output)).2 = true := by
        rcases (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).output with _ | _ | _ <;> rfl
      rw [ite_eq_left ⟨hw_ok, ho_ok⟩]
      refine cfg_ext rfl ?_ ?_ rfl ?_
      · apply Fin.ext
        apply Int.ofNat.inj
        simp [mapCfg, val_moveInputPos_eq]
      · funext i z
        simp only [Action.apply_workTapes, mapCfg]
        rcases ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).1 with
          _ | (_ | _ | _)
        · rfl
        · by_cases hz : z = cfg.workTapePos i <;> simp [hz, ofWrite, evalBSSWriteOp]
        · by_cases hz : z = cfg.workTapePos i <;> simp [hz, ofWrite, evalBSSWriteOp, b2r]
        · by_cases hz : z = cfg.workTapePos i <;> simp [hz, ofWrite, evalBSSWriteOp, b2r]
      · simp only [Action.apply_output, mapCfg, List.map_append]
        rcases (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).output with _ | _ | _ <;>
          simp [ofOut, evalBSSWriteOp, b2r]
  have hiter {x : List ℝ} (n : ℕ) :
      M.step^[n] (Cfg.init M.q₀ x) =
        mapCfg (tm.step^[n] (Cfg.init tm.q₀ (x.map realToBool))) := by
    induction n with
    | zero => exact cfg_ext rfl (Fin.ext (by simp [mapCfg])) rfl rfl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep_comm]
  let L_R : Set (List ℝ) := {x : List ℝ | f (x.map realToBool) = true}
  have hdec : M.DecidesInPolyTime L_R := by
    refine ⟨c, d, fun x ↦ ?_⟩
    set w := x.map realToBool
    have hw_len : w.length = x.length := List.length_map realToBool
    have hrun : tm.ComputesInTimeAndSpace w (encBool (f w)) (t w.length) (s w.length) := htm w
    rw [MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath] at hrun
    obtain ⟨p, hhead, hhalt, hout, hplen, _⟩ := hrun
    have htw : p.length ≤ c * (x.length + 1) ^ d :=
      hplen.trans (hw_len ▸ hcd w.length)
    have hfinal_eq : tm.runFrom (tm.initCfg w) (c * (x.length + 1) ^ d) = p.last := by
      have hp_eq : tm.runFrom (tm.initCfg w) p.length = p.last := by
        rw [← hhead, MultiTapeTM.runPath_last_eq_runFrom]
      rw [MultiTapeTM.runFrom_eq_of_halt tm (tm.initCfg w) htw (hp_eq ▸ hhalt), hp_eq]
    have hfinal_eq' : tm.step^[c * (x.length + 1) ^ d] (Cfg.init tm.q₀ w) = p.last := hfinal_eq
    dsimp only
    rw [hiter, hfinal_eq']
    have hhalt' : (mapCfg p.last).Halted := hhalt
    have hout' : (mapCfg p.last).output = [b2r (f w)] := by
      change p.last.output.map b2r = [b2r (f w)]
      rw [hout]
      rfl
    refine ⟨hhalt', ?_, ?_⟩
    · rw [hout']
      cases hfw : f w <;> simp [L_R, w, hfw, b2r]
    · rw [hout']
      cases hfw : f w <;> simp [L_R, w, hfw, b2r]
  refine ⟨L_R, ⟨k, State, hfin_fintype, M, hdec⟩, ?_⟩
  ext w
  simp only [booleanPart, Set.mem_ofPred_eq, L_R, boolListToReal, List.map_map]
  have hcomp : (realToBool ∘ fun b : Bool ↦ if b then (1 : ℝ) else 0) = _root_.id := by
    funext b; exact hb2r_rb b
  rw [hcomp, List.map_id, hf w]

/-- `BoolPartPR0` is countable because every `ConstFreeBSSMachine k (Fin s)` has a finite discrete
transition table. -/
theorem countable_BoolPartPR0 : Set.Countable BoolPartPR0 := by
  let signEquiv : SignType ≃ Fin 3 :=
    { toFun := fun | .neg => 0 | .zero => 1 | .pos => 2
      invFun := fun i ↦ match i with | ⟨0, _⟩ => .neg | ⟨1, _⟩ => .zero | ⟨_ + 2, _⟩ => .pos
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hfin_mc (k s : ℕ) : Finite (ConstFreeBSSMachine k (Fin s)) := by
    let e : ConstFreeBSSMachine k (Fin s) ≃ Fin s ×
        (Fin s → CellSign → (Fin k → CellSign) →
          Fin 3 × (Fin k → BSSWriteOp k × Fin 3) × BSSWriteOp k × Option (Fin s)) :=
      { toFun := fun M ↦ (M.q₀, fun q sI sW ↦
          (signEquiv (M.inputMove q sI sW),
           fun i ↦ ((M.workAction q sI sW i).1, signEquiv (M.workAction q sI sW i).2),
           M.outputOp q sI sW, M.nextState q sI sW))
        invFun := fun p ↦
          { q₀ := p.1
            inputMove := fun q sI sW ↦ signEquiv.symm (p.2 q sI sW).1
            workAction := fun q sI sW i ↦
              (((p.2 q sI sW).2.1 i).1, signEquiv.symm ((p.2 q sI sW).2.1 i).2)
            outputOp := fun q sI sW ↦ (p.2 q sI sW).2.2.1
            nextState := fun q sI sW ↦ (p.2 q sI sW).2.2.2 }
        left_inv := fun M ↦ by
          cases M
          simp only [Equiv.symm_apply_apply, Prod.mk.eta]
        right_inv := fun p ↦ by
          rcases p with ⟨q0, f⟩
          ext : 1
          · rfl
          · funext q sI sW
            rcases f q sI sW with ⟨m1, wa, oo, ns⟩
            simp [Equiv.apply_symm_apply] }
    have hprod {A B : Type} (_ : Finite A) (_ : Finite B) : Finite (A × B) := inferInstance
    have hpi {A B : Type} (_ : Finite A) (_ : Finite B) : Finite (A → B) := Pi.finite
    have hR : Finite (Fin 3 × (Fin k → BSSWriteOp k × Fin 3) × BSSWriteOp k × Option (Fin s)) :=
      hprod inferInstance (hprod (hpi inferInstance (hprod inferInstance inferInstance))
        (hprod inferInstance inferInstance))
    have hDom : Finite (Fin s × (Fin s → CellSign → (Fin k → CellSign) →
        Fin 3 × (Fin k → BSSWriteOp k × Fin 3) × BSSWriteOp k × Option (Fin s))) :=
      hprod inferInstance (hpi inferInstance (hpi inferInstance
        (hpi (hpi inferInstance inferInstance) hR)))
    exact @Finite.of_equiv _ _ hDom e.symm
  let langOf (k s : ℕ) (M : ConstFreeBSSMachine k (Fin s)) : Set (List ℝ) :=
    {x : List ℝ | ∃ c d : ℕ,
      (∀ y : List ℝ,
        let f := M.step^[c * (y.length + 1) ^ d] (Cfg.init M.q₀ y)
        f.Halted ∧ (f.output = [1] ∨ f.output = [0])) ∧
      (M.step^[c * (x.length + 1) ^ d] (Cfg.init M.q₀ x)).output = [1]}
  have hsub : PR0 ⊆ ⋃ (k : ℕ) (s : ℕ), langOf k s '' Set.univ := by
    rintro L ⟨k, State, hfin, M, c, d, hM⟩
    let eqv := Fintype.equivFin State
    let M' : ConstFreeBSSMachine k (Fin (Fintype.card State)) :=
      { q₀ := eqv M.q₀
        inputMove := fun q sI sW ↦ M.inputMove (eqv.symm q) sI sW
        workAction := fun q sI sW ↦ M.workAction (eqv.symm q) sI sW
        outputOp := fun q sI sW ↦ M.outputOp (eqv.symm q) sI sW
        nextState := fun q sI sW ↦ (M.nextState (eqv.symm q) sI sW).map eqv }
    have hmap_step : ∀ {x : List ℝ} (cfg : Cfg k ℝ State x),
        M'.step (cfg.mapState (Option.map eqv)) = (M.step cfg).mapState (Option.map eqv) := by
      intro x cfg
      rcases hq : cfg.state with _ | q
      · simp [ConstFreeBSSMachine.step, hq]
      · simp only [ConstFreeBSSMachine.step, Cfg.mapState_state, hq, Option.map_some, M',
          Equiv.symm_apply_apply]
        have hinp : (cfg.mapState (Option.map eqv)).inputSymbol = cfg.inputSymbol := rfl
        have hwk : (cfg.mapState (Option.map eqv)).workTapeSymbols = cfg.workTapeSymbols := rfl
        rw [hinp, hwk]
        split_ifs
        · exact cfg_ext (by simp) rfl rfl rfl rfl
        · exact cfg_ext (by simp) rfl rfl rfl rfl
    have hiter_eq : ∀ (x : List ℝ) (n : ℕ),
        M'.step^[n] (Cfg.init M'.q₀ x) =
          (M.step^[n] (Cfg.init M.q₀ x)).mapState (Option.map eqv) := by
      intro x n
      have h0 : Cfg.init (k := k) M'.q₀ x =
          (Cfg.init (k := k) M.q₀ x).mapState (Option.map eqv) := rfl
      rw [h0]
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hmap_step]
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Fintype.card State, M', trivial, ?_⟩⟩
    ext x
    constructor
    · intro ⟨c', d', hall, hx1⟩
      let t1 := c * (x.length + 1) ^ d
      let t2 := c' * (x.length + 1) ^ d'
      have h1 := hM x
      have h2 := (hall x).1
      rw [hiter_eq] at hx1 h2
      simp only [Cfg.mapState_output] at hx1
      change ((M.step^[t2] (Cfg.init M.q₀ x)).mapState (Option.map eqv)).state = none at h2
      simp only [Cfg.mapState_state, Option.map_eq_none_iff] at h2
      have hstep_halt : ∀ cfg : Cfg k ℝ State x, cfg.state = none → M.step cfg = cfg := by
        intro cfg hnone
        unfold ConstFreeBSSMachine.step
        rw [hnone]
      have hstop : ∀ {a b : ℕ} (hab : a ≤ b),
          (M.step^[a] (Cfg.init M.q₀ x)).Halted →
          M.step^[b] (Cfg.init M.q₀ x) = M.step^[a] (Cfg.init M.q₀ x) := by
        intro a b hab hhalta
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction r with
        | zero => rfl
        | succ r ihr =>
          rw [Nat.add_succ, Function.iterate_succ_apply', ihr (Nat.le_add_right a r)]
          exact hstep_halt _ hhalta
      have heq_out : (M.step^[t1] (Cfg.init M.q₀ x)).output =
          (M.step^[t2] (Cfg.init M.q₀ x)).output := by
        rcases le_total t1 t2 with hle | hle
        · rw [hstop hle h1.1]
        · rw [hstop hle h2]
      exact h1.2.1.mp (heq_out.trans hx1)
    · intro hxL
      refine ⟨c, d, fun y ↦ ?_, ?_⟩
      · have hy := hM y
        have hh : (M.step^[c * (y.length + 1) ^ d] (Cfg.init M.q₀ y)).state = none := hy.1
        dsimp only
        rw [hiter_eq]
        refine ⟨?_, ?_⟩
        · change ((M.step^[c * (y.length + 1) ^ d] (Cfg.init M.q₀ y)).mapState
            (Option.map eqv)).state = none
          simp only [Cfg.mapState_state, hh, Option.map_none]
        · by_cases hyL : y ∈ L
          · left; exact hy.2.1.mpr hyL
          · right; exact hy.2.2.mpr hyL
      · rw [hiter_eq]
        exact (hM x).2.1.mpr hxL
  have hcnt_union : (⋃ (k : ℕ) (s : ℕ), langOf k s '' Set.univ).Countable :=
    Set.countable_iUnion fun k ↦ Set.countable_iUnion fun s ↦
      (@Set.finite_univ _ (hfin_mc k s)).countable.image (langOf k s)
  exact (hcnt_union.mono hsub).image booleanPart

/-- Cantor sharpness for constant-free BSS machines: there exist Boolean languages outside
`BoolPartPR0` (contrasting with unrestricted real constants in
$\mathrm{BP}(\mathsf{P}_{\mathbb{R}})$). -/
theorem exists_language_not_mem_BoolPartPR0 : ∃ L : Set (List Bool), L ∉ BoolPartPR0 := by
  by_contra hall
  push Not at hall
  have huniv : BoolPartPR0 = Set.univ := Set.eq_univ_of_forall hall
  have hcnt_univ : Set.Countable (Set.univ : Set (Set (List Bool))) := huniv ▸ countable_BoolPartPR0
  have hc_bool : Countable (Set (List Bool)) := Set.countable_univ_iff.mp hcnt_univ
  let tally : Set ℕ → Set (List Bool) := fun S ↦ {w : List Bool | w.length ∈ S}
  have hinj : Function.Injective tally := by
    intro S₁ S₂ h
    ext n
    have := Set.ext_iff.mp h (List.replicate n true)
    simpa [tally] using this
  have hc_nat : Countable (Set ℕ) := @Function.Injective.countable _ _ hc_bool tally hinj
  obtain ⟨f, hf⟩ := @Countable.exists_injective_nat (Set ℕ) hc_nat
  let D : Set ℕ := {n : ℕ | ∀ S : Set ℕ, f S = n → n ∉ S}
  have hD : f D ∈ D ↔ f D ∉ D :=
    ⟨fun h ↦ h D rfl, fun h S hS ↦ by have := hf hS; subst this; exact h⟩
  tauto

end PaperLib.Computability
