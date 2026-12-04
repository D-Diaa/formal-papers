/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Circuit.Quantum.Controlled
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Computability.Circuit.Quantum.PathSum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
public import PaperLib.Computability.Quantum.CatalystGate

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Circuit Bitstring Encodings, EPR Mixed-State Preparation, and Classical Prefix Checks

This module provides reusable polynomial-time quantum-circuit gadgets and linear-algebraic lemmas
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Linear-algebraic & EPR primitives** (`norm_apply_sq_le_sum_ket`, `eprPairCodes`,
   `eval_eprPairCodes_zero`, `projOutcomes_eval_ofCodes_comm`,
   `acceptProb_append_hadamard_nonzero`, `norm_sum_embedState_sq`): preparing maximally mixed
   advice registers via EPR pairs, commuting projective measurements past disjoint-wire circuits,
   padding Hadamard counts on isolated nonzero wires, and Cauchy–Schwarz trace bounds.
2. **Bitstring circuit encoding** (`decodeCircuit`, `exists_code_decodeCircuit`,
   `computableInPolyTime_decodeCircuit`): fixed-width bitstring encoding of arbitrary size-`≤ S`
   well-formed Hadamard–Toffoli circuits on `W` qubits.
3. **Input-XOR and prefix-match classical layers** (`xorInputCodes`, `matchPrefsCodes`,
   `classicalRun_xorInputCodes_embedState`, `classicalRun_matchPrefsCodes_mem_accepting`):
   reversible input loading and classical multi-wire pattern matching with swap into qubit `0`.

## Main definitions

* `PaperLib.Computability.Quantum.eprPairCodes`: EPR pair preparation circuit on two disjoint
  `len`-qubit registers.
* `PaperLib.Computability.Quantum.decodeCircuit`: fixed-width bitstring decoder to well-formed
  Hadamard–Toffoli gate lists.
* `PaperLib.Computability.Quantum.xorInputCodes`: classical NOT-gate layer loading a bitstring onto
  wires `0 .. x.length - 1`.
* `PaperLib.Computability.Quantum.matchPrefsCodes`: classical multi-wire pattern checker writing
  its conjunction into `accW` and swapping with qubit `0`.

## Main results

* `PaperLib.Computability.Quantum.norm_apply_sq_le_sum_ket`: Cauchy–Schwarz trace lower bound
  `‖A ψ‖ ^ 2 ≤ ∑ z, ‖A (ket z)‖ ^ 2` for unit `ψ`.
* `PaperLib.Computability.Quantum.eval_eprPairCodes_zero`: exact EPR superposition semantics.
* `PaperLib.Computability.Quantum.projOutcomes_eval_ofCodes_comm`,
  `PaperLib.Computability.Quantum.acceptProb_append_hadamard_nonzero`: commutation of projections
  with disjoint-wire circuits and Hadamard-padding invariance.
* `PaperLib.Computability.Quantum.exists_code_decodeCircuit`,
  `PaperLib.Computability.Quantum.computableInPolyTime_decodeCircuit`: surjectivity and
  polynomial-time computability of `decodeCircuit`.
* `PaperLib.Computability.Quantum.classicalRun_matchPrefsCodes_mem_accepting`: exact acceptance
  predicate of `matchPrefsCodes`.

## References

* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* (2010), Cambridge
  University Press, 10th Anniversary Edition, ISBN 978-1-107-00217-3.
* S. Aaronson, *QMA/qpoly ⊆ PSPACE/poly: De-Merlinizing Quantum Protocols* (2006), Proceedings of
  the 21st Annual IEEE Conference on Computational Complexity (CCC 2006), 340–354,
  doi:10.1109/CCC.2006.32.

## Tags

quantum circuits, EPR pairs, circuit encoding, Hadamard padding, reversible matching
-/

public section

namespace PaperLib.Computability.Quantum

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Finset
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime encBits encBool encList encNat encPair encUnary ofBits ofBits_lowBits)
open scoped InnerProductSpace

/-! ### 1. Linear-algebraic, projection-commutation, and EPR preparation primitives -/

/-- Additivity of `hadamardCount` over list concatenation. -/
private lemma hadamardCount_append (gs₁ gs₂ : List GateCode) :
    hadamardCount (gs₁ ++ gs₂) = hadamardCount gs₁ + hadamardCount gs₂ := by
  simp [hadamardCount_eq_countP, List.countP_append]

/-- Cauchy–Schwarz trace bound: for any linear map `A : Qubits p →ₗ[ℂ] Qubits W` and unit vector
`ψ : Qubits p`, `‖A ψ‖ ^ 2 ≤ ∑ z, ‖A (ket z)‖ ^ 2`. -/
theorem norm_apply_sq_le_sum_ket {p W : ℕ} (A : Qubits p →ₗ[ℂ] Qubits W)
    {ψ : Qubits p} (hψ : ‖ψ‖ = 1) :
    ‖A ψ‖ ^ 2 ≤ ∑ z : Fin p → Bool, ‖A (ket z)‖ ^ 2 := by
  have htri : ‖A ψ‖ ≤ ∑ z : Fin p → Bool, ‖ψ.ofLp z‖ * ‖A (ket z)‖ := by
    calc
      ‖A ψ‖ = ‖A (∑ z : Fin p → Bool, ψ.ofLp z • ket z)‖ := by rw [sum_smul_ket]
      _ = ‖∑ z : Fin p → Bool, ψ.ofLp z • A (ket z)‖ := by simp only [map_sum, map_smul]
      _ ≤ ∑ z : Fin p → Bool, ‖ψ.ofLp z • A (ket z)‖ := norm_sum_le _ _
      _ = ∑ z : Fin p → Bool, ‖ψ.ofLp z‖ * ‖A (ket z)‖ := by
          refine sum_congr rfl fun z _ ↦ norm_smul _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin p → Bool))
    (fun z ↦ ‖ψ.ofLp z‖) (fun z ↦ ‖A (ket z)‖)
  have hψsum : ∑ z : Fin p → Bool, ‖ψ.ofLp z‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hsq : ‖A ψ‖ ^ 2 ≤ (∑ z : Fin p → Bool, ‖ψ.ofLp z‖ * ‖A (ket z)‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _)
      (sum_nonneg fun z _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr htri
  rw [hψsum, one_mul] at hcs
  exact hsq.trans hcs

/-- EPR preparation circuit on two disjoint `len`-qubit registers starting at `baseA` and `baseB`:
Hadamards on `baseA .. baseA + len - 1` followed by CNOTs from `baseA + i` into `baseB + i`. -/
def eprPairCodes (baseA baseB len : ℕ) : List GateCode :=
  hadamardCodes baseA len ++ (List.range len).map fun i ↦ (false, baseB + i, [baseA + i])

@[simp]
theorem hadamardCount_eprPairCodes (baseA baseB len : ℕ) :
    hadamardCount (eprPairCodes baseA baseB len) = len := by
  have h1 : hadamardCount (hadamardCodes baseA len) = len := by
    simp [hadamardCount_eq_countP, hadamardCodes, List.countP_map, Function.comp_def]
  have h2 : hadamardCount ((List.range len).map fun i ↦ ((false, baseB + i, [baseA + i]) :
      GateCode)) = 0 := by
    simp [hadamardCount_eq_countP, List.countP_map, Function.comp_def]
  rw [eprPairCodes, hadamardCount_append, h1, h2, Nat.add_zero]

theorem wellFormed_eprPairCodes {W baseA baseB len : ℕ}
    (hA : baseA + len ≤ W) (hB : baseB + len ≤ W)
    (hdisj : baseA + len ≤ baseB ∨ baseB + len ≤ baseA) :
    ∀ g ∈ eprPairCodes baseA baseB len, WellFormed W g := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact wellFormed_hadamardCodes hA g hg
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    exact ⟨by simp, by simp; omega, by simp; omega⟩

theorem computableInPolyTime_eprPairCodes {γ : Type} {enc : γ ↪ List Bool}
    {baseA baseB len : γ → ℕ}
    (hA : ComputableInPolyTime baseA enc encUnary)
    (hB : ComputableInPolyTime baseB enc encUnary)
    (hlen : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime (fun c ↦ eprPairCodes (baseA c) (baseB c) (len c))
      enc (encList encGateCode) := by
  have h1 := computableInPolyTime_hadamardCodes hA hlen
  have h2 : ComputableInPolyTime
      (fun c ↦ (List.range (len c)).map fun i ↦ ((false, baseB c + i, [baseA c + i]) : GateCode))
      enc (encList encGateCode) := by fun_prop
  unfold eprPairCodes
  fun_prop

/-- Exact EPR state prepared by `eprPairCodes baseA baseB len` on the all-zero state:
`2 ^ (-len / 2) ∑ z, |z⟩_A |z⟩_B |0⟩_rest`. -/
theorem eval_eprPairCodes_zero {Wsub Wtot baseA baseB len : ℕ}
    (hsub : 0 + Wsub ≤ Wtot) (hA : baseA + len ≤ Wsub)
    (hB_ge : Wsub ≤ baseB) (hB_lt : baseB + len ≤ Wtot) :
    let eSub : Fin Wsub ↪ Fin Wtot := blockEmb 0 hsub
    let eA_sub : Fin len ↪ Fin Wsub := blockEmb baseA hA
    let eB : Fin len ↪ Fin Wtot := blockEmb baseB hB_lt
    Circuit.eval (Circuit.ofCodes Wtot (eprPairCodes baseA baseB len)) (ket fun _ ↦ false) =
      ∑ z : Fin len → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ len •
        embedState eSub (glue eB z fun _ ↦ false)
          (embedState eA_sub (fun _ ↦ false) (ket z)) := by
  intro eSub eA_sub eB
  have hA_tot : baseA + len ≤ Wtot := by omega
  let cnotGs : List GateCode := (List.range len).map fun i ↦ (false, baseB + i, [baseA + i])
  have hcnot_cl : IsClassical Wtot cnotGs := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  rw [eprPairCodes, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
    eval_hadamardCodes_ket hA_tot (fun _ ↦ false) (fun _ ↦ rfl), map_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [map_smul, Circuit.eval_ofCodes_ket hcnot_cl, embedState_ket, embedState_ket]
  congr 2
  refine funext_readBit fun c ↦ ?_
  have hlt : ∀ g ∈ cnotGs, target g < Wtot := by
    intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi; dsimp; omega
  have hnd : (cnotGs.map target).Nodup := by
    rw [List.map_map]
    exact List.nodup_range.map fun _ _ h ↦ by dsimp at h; omega
  have hread : ∀ g ∈ cnotGs, ∀ g' ∈ cnotGs, target g ∉ controls g' := by
    intro g hg g' hg'
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
    have := List.mem_range.mp hj
    simp; omega
  by_cases hcB : baseB ≤ c ∧ c < baseB + len
  · have hg_mem : ((false, baseB + (c - baseB), [baseA + (c - baseB)]) : GateCode) ∈ cnotGs :=
      List.mem_map.mpr ⟨c - baseB, List.mem_range.mpr (by omega), rfl⟩
    have hval := readBit_classicalRun_of_mem hlt hnd hread
      (glue (blockEmb baseA hA_tot) z fun _ ↦ false) hg_mem
    simp only [target_mk, show baseB + (c - baseB) = c by omega, controls_mk,
      List.all_cons, List.all_nil, Bool.and_true] at hval
    rw [hval]
    have hnotA : ∀ i : Fin len, blockEmb baseA hA_tot i ≠ ⟨c, by omega⟩ := by
      intro i hi; have := i.2; have := congrArg Fin.val hi; simp at this; omega
    have h1 : readBit (glue (blockEmb baseA hA_tot) z fun _ ↦ false) c = false := by
      rw [readBit_of_lt _ (by omega), glue_of_not _ _ _ hnotA]
    have h2 : readBit (glue (blockEmb baseA hA_tot) z fun _ ↦ false) (baseA + (c - baseB)) =
        z ⟨c - baseB, by omega⟩ := by
      rw [readBit_of_lt _ (by omega)]
      have he : (⟨baseA + (c - baseB), by omega⟩ : Fin Wtot) =
          blockEmb baseA hA_tot ⟨c - baseB, by omega⟩ := Fin.ext (by simp; omega)
      rw [he, glue_apply_emb]
    have hnotSub : ∀ i : Fin Wsub, eSub i ≠ ⟨c, by omega⟩ := by
      intro i hi; have := i.2; have := congrArg Fin.val hi; simp [eSub] at this; omega
    have h3 : readBit (glue eSub (glue eA_sub z fun _ ↦ false) (glue eB z fun _ ↦ false)) c =
        z ⟨c - baseB, by omega⟩ := by
      rw [readBit_of_lt _ (by omega), glue_of_not eSub _ _ hnotSub]
      have hr : (⟨c, by omega⟩ : Fin Wtot) = eB ⟨c - baseB, by omega⟩ :=
        Fin.ext (by simp [eB]; omega)
      rw [hr, glue_apply_emb]
    rw [h1, h2, Bool.false_xor, h3]
  · rw [readBit_classicalRun_of_forall_ne (fun g hg h ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hi; dsimp at h; omega)]
    by_cases hc_lt : c < Wtot
    · rw [readBit_of_lt _ hc_lt, readBit_of_lt _ hc_lt]
      by_cases hcA : baseA ≤ c ∧ c < baseA + len
      · have heA1 : (⟨c, hc_lt⟩ : Fin Wtot) = blockEmb baseA hA_tot ⟨c - baseA, by omega⟩ :=
          Fin.ext (by simp; omega)
        have heSub : (⟨c, hc_lt⟩ : Fin Wtot) = eSub ⟨c, by omega⟩ := Fin.ext (by simp [eSub])
        have heA2 : (⟨c, by omega⟩ : Fin Wsub) = eA_sub ⟨c - baseA, by omega⟩ :=
          Fin.ext (by simp [eA_sub]; omega)
        rw [heA1, glue_apply_emb, ← heA1, heSub, glue_apply_emb, heA2, glue_apply_emb]
      · have hnotA : ∀ i : Fin len, blockEmb baseA hA_tot i ≠ ⟨c, hc_lt⟩ := by
          intro i hi; have := i.2; have := congrArg Fin.val hi; simp at this; omega
        rw [glue_of_not _ _ _ hnotA]
        by_cases hcSub : c < Wsub
        · have heSub : (⟨c, hc_lt⟩ : Fin Wtot) = eSub ⟨c, hcSub⟩ := Fin.ext (by simp [eSub])
          have hnotA2 : ∀ i : Fin len, eA_sub i ≠ ⟨c, hcSub⟩ := by
            intro i hi; have := i.2; have := congrArg Fin.val hi; simp [eA_sub] at this; omega
          rw [heSub, glue_apply_emb, glue_of_not eA_sub _ _ hnotA2]
        · have hnotSub : ∀ i : Fin Wsub, eSub i ≠ ⟨c, hc_lt⟩ := by
            intro i hi; have := i.2; have := congrArg Fin.val hi; simp [eSub] at this; omega
          have hnotB : ∀ i : Fin len, eB i ≠ ⟨c, hc_lt⟩ := by
            intro i hi; have := i.2; have := congrArg Fin.val hi; simp [eB] at this; omega
          rw [glue_of_not eSub _ _ hnotSub, glue_of_not eB _ _ hnotB]
    · rw [readBit_of_le _ (not_lt.mp hc_lt), readBit_of_le _ (not_lt.mp hc_lt)]

/-- Applying a circuit whose gates never touch a wire set `S` commutes with projecting onto any
predicate depending only on wires in `S`. -/
theorem projOutcomes_eval_ofCodes_comm {W : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g)
    {P : (Fin W → Bool) → Prop} [DecidablePred P]
    (hP : ∀ g ∈ gs, ∀ y : Fin W → Bool, ∀ b : Bool,
      (ht : target g < W) → P (Function.update y ⟨target g, ht⟩ b) ↔ P y)
    (Φ : Qubits W) :
    projOutcomes P (Circuit.eval (Circuit.ofCodes W gs) Φ) =
      Circuit.eval (Circuit.ofCodes W gs) (projOutcomes P Φ) := by
  induction gs generalizing Φ with
  | nil => simp
  | cons g gs ih =>
    have hg : WellFormed W g := hgs g (List.mem_cons_self ..)
    have hgs' : ∀ g' ∈ gs, WellFormed W g' := fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')
    have hP_g := hP g (List.mem_cons_self ..)
    have hP' : ∀ g' ∈ gs, ∀ y b (ht : target g' < W),
        P (Function.update y ⟨target g', ht⟩ b) ↔ P y :=
      fun g' hg' ↦ hP g' (List.mem_cons_of_mem _ hg')
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr hg)
    have hstep (Ψ : Qubits W) : projOutcomes P (pg.eval Ψ) = pg.eval (projOutcomes P Ψ) := by
      have hket (z : Fin W → Bool) :
          projOutcomes P (pg.eval (ket z)) = pg.eval (projOutcomes P (ket z)) := by
        have hproj_ket (y : Fin W → Bool) :
            projOutcomes P (ket y) = if P y then ket y else 0 := by
          ext u; simp only [projOutcomes_apply, ket_apply]
          by_cases hu : u = y
          · subst hu; by_cases h : P u <;> simp [h]
          · by_cases h : P u <;> by_cases hy : P y <;> simp [h, hy, hu]
        obtain ⟨_ | _, t, cs⟩ := g
        · have ht : t < W := hg.2.2 t (List.mem_cons_self ..)
          rw [eval_toPlacedGate_ket hpg ht, hproj_ket, hproj_ket]
          have hiff :
              P (Function.update z ⟨t, ht⟩
                (z ⟨t, ht⟩ ^^ cs.all fun c ↦ (List.ofFn z).getD c false)) ↔ P z :=
            hP_g z _ ht
          by_cases hz : P z
          · rw [ite_eq_left hz, ite_eq_left (hiff.mpr hz), eval_toPlacedGate_ket hpg ht]
          · rw [ite_eq_right hz, ite_eq_right (mt hiff.mp hz), map_zero]
        · have ht : t < W := hg.1
          cases hg.2
          rw [eval_toPlacedGate_hadamard_ket hpg ht, map_sum, hproj_ket]
          by_cases hz : P z
          · simp only [hz, ↓reduceIte, eval_toPlacedGate_hadamard_ket hpg ht]
            refine sum_congr rfl fun b _ ↦ ?_
            rw [map_smul, hproj_ket, ite_eq_left ((hP_g z b ht).mpr hz)]
          · simp only [hz, ↓reduceIte, map_zero]
            refine sum_eq_zero fun b _ ↦ ?_
            rw [map_smul, hproj_ket, ite_eq_right (mt (hP_g z b ht).mp hz), smul_zero]
      rw [← sum_smul_ket Ψ]
      simp only [map_sum, map_smul, hket]
    have hC : Circuit.ofCodes W (g :: gs) = pg :: Circuit.ofCodes W gs := by
      simp [Circuit.ofCodes, hpg]
    rw [hC, Circuit.eval_cons, Circuit.eval_cons, ih hgs' hP', hstep]

/-- Appending Hadamard gates on a nonzero wire `padW` preserves `acceptProb` identically. -/
theorem acceptProb_append_hadamard_nonzero {W padW m : ℕ}
    (hpad0 : 0 < padW) (hpadW : padW < W) {gs : List GateCode} (x : List Bool) :
    Cslib.Quantum.acceptProb W (gs ++ List.replicate m (true, padW, [])) x =
      Cslib.Quantum.acceptProb W gs x := by
  have hpad_wf : ∀ g ∈ List.replicate m ((true, padW, []) : GateCode), WellFormed W g := by
    intro g hg
    rw [List.mem_replicate] at hg
    rcases hg with ⟨-, rfl⟩
    exact ⟨hpadW, rfl⟩
  have hW0 : 0 < W := Nat.lt_trans hpad0 hpadW
  have hcomm := projOutcomes_eval_ofCodes_comm hpad_wf
    (P := fun y : Fin W → Bool ↦ y ⟨0, hW0⟩ = true)
    (fun g hg y b ht ↦ by
      rw [List.mem_replicate] at hg
      rcases hg with ⟨-, rfl⟩
      have hne : (⟨0, hW0⟩ : Fin W) ≠ ⟨padW, ht⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [Function.update_of_ne hne])
  change measureProb (Circuit.eval (Circuit.ofCodes W (gs ++ List.replicate m (true, padW, [])))
      (ket (inputState W x))) (accepting W) =
    measureProb (Circuit.eval (Circuit.ofCodes W gs) (ket (inputState W x))) (accepting W)
  have hacc : accepting W = univ.filter (fun y : Fin W → Bool ↦ y ⟨0, hW0⟩ = true) := by
    ext y; simp [mem_accepting hW0]
  rw [hacc, ← norm_projOutcomes_sq, ← norm_projOutcomes_sq, Circuit.ofCodes_append,
    Quantum.Circuit.eval_append, hcomm, LinearIsometryEquiv.norm_map]

/-- Orthogonal states supported on disjoint values of an external register add in squared norm. -/
theorem norm_sum_embedState_sq {Wsub Wtot : ℕ} {eSub : Fin Wsub ↪ Fin Wtot}
    {ι : Type*} [Fintype ι] (aux : ι → Fin Wtot → Bool)
    (hdisj : ∀ {i j : ι}, i ≠ j →
      ∃ q : Fin Wtot, (∀ s : Fin Wsub, eSub s ≠ q) ∧ aux i q ≠ aux j q)
    (v : ι → Qubits Wsub) :
    ‖∑ i : ι, embedState eSub (aux i) (v i)‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by
  have horth : ∀ i j : ι, i ≠ j →
      @inner ℂ (Qubits Wtot) _ (embedState eSub (aux i) (v i)) (embedState eSub (aux j) (v j)) =
        0 := by
    intro i j hij
    obtain ⟨q, hq_off, hq_ne⟩ := hdisj hij
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine sum_eq_zero fun y _ ↦ ?_
    simp only [Pi.star_apply, embedState_apply]
    by_cases h1 : AgreeOff eSub y (aux j)
    · by_cases h2 : AgreeOff eSub y (aux i)
      · exact False.elim (hq_ne ((h2 q hq_off).symm.trans (h1 q hq_off)))
      · simp [h2]
    · simp [h1]
  rw [← Complex.ofReal_inj]
  have hnorm_sq (w : Qubits Wtot) : ((‖w‖ ^ 2 : ℝ) : ℂ) = @inner ℂ (Qubits Wtot) _ w w := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  rw [hnorm_sq, sum_inner]
  simp_rw [inner_sum]
  push_cast
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single i (fun j _ hji ↦ horth i j hji.symm) (by simp)]
  rw [← hnorm_sq, LinearIsometry.norm_map, Complex.ofReal_pow]

/-! ### 2. Fixed-width bitstring circuit decoding -/

/-- Decode a bitstring `c` into up to `S` well-formed gates on `W` qubits by splitting `c` into
`S` blocks of `b` bits and mapping each block value `idx < (allValidGates W).length` to
`(allValidGates W)[idx]` (and `idx ≥ (allValidGates W).length` to no gate). -/
def decodeCircuit (W S b : ℕ) (c : List Bool) : List GateCode :=
  (List.range S).flatMap fun s ↦
    let idx := ofBits (BitString.listRow b s c)
    if idx < (allValidGates W).length then
      [(allValidGates W).getD idx (false, 0, [])]
    else []

theorem length_decodeCircuit_le (W S b : ℕ) (c : List Bool) :
    (decodeCircuit W S b c).length ≤ S := by
  unfold decodeCircuit
  have : ∀ m, ((List.range m).flatMap fun s ↦
      if ofBits (BitString.listRow b s c) < (allValidGates W).length then
        [(allValidGates W).getD (ofBits (BitString.listRow b s c)) (false, 0, [])]
      else []).length ≤ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
      split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> omega
  exact this S

theorem wellFormed_decodeCircuit {W S b : ℕ} {c : List Bool} :
    ∀ g ∈ decodeCircuit W S b c, WellFormed W g := by
  intro g hg
  simp only [decodeCircuit, List.mem_flatMap, List.mem_range] at hg
  obtain ⟨s, -, hg⟩ := hg
  split_ifs at hg with hlt
  · rw [List.mem_singleton] at hg
    subst hg
    have hmem : (allValidGates W).getD (ofBits (BitString.listRow b s c)) (false, 0, []) ∈
        allValidGates W := by
      simp [List.getD_eq_getElem?_getD, hlt]
    exact wellFormed_mem_allValidGates.mp hmem
  · cases hg

theorem exists_code_decodeCircuit {W S : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) (hlen : gs.length ≤ S) :
    let b := ((allValidGates W).length + 1).size
    ∃ c : Fin (S * b) → Bool, decodeCircuit W S b (List.ofFn c) = gs := by
  intro b
  have hG_lt : (allValidGates W).length < 2 ^ b :=
    Nat.lt_of_succ_le (Nat.lt_size_self ((allValidGates W).length + 1)).le
  have hex_idx (s : ℕ) :
      ∃ idx : ℕ, idx < 2 ^ b ∧
        (if h : s < gs.length then
          idx < (allValidGates W).length ∧
          (allValidGates W).getD idx (false, 0, []) = gs[s]
        else idx = (allValidGates W).length) := by
    by_cases hs : s < gs.length
    · have hmem : gs[s] ∈ allValidGates W :=
        wellFormed_mem_allValidGates.mpr (hgs _ (List.getElem_mem hs))
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
      refine ⟨idx, hidx_lt.trans hG_lt, ?_⟩
      simp [hs, hidx_lt, List.getD_eq_getElem?_getD, hidx_eq]
    · exact ⟨(allValidGates W).length, hG_lt, by simp [hs]⟩
  choose idx hidx_lt hidx_spec using hex_idx
  let bitsList : List Bool := (List.range S).flatMap fun s ↦ BitString.lowBits b (idx s)
  have hbits_len : bitsList.length = S * b := by
    dsimp [bitsList]
    have : ∀ m, ((List.range m).flatMap fun s ↦ BitString.lowBits b (idx s)).length = m * b := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
          BitString.length_lowBits]
        ring
    exact this S
  let c : Fin (S * b) → Bool := fun i ↦ bitsList[i.val]'(by omega)
  have hc_ofFn : List.ofFn c = bitsList := by
    apply List.ext_getElem (by simp [hbits_len])
    intro i hi _
    simp [c]
  have hrow (s : ℕ) (hs : s < S) :
      BitString.listRow b s bitsList = BitString.lowBits b (idx s) := by
    have hpref :
        bitsList =
          ((List.range s).flatMap fun j ↦ BitString.lowBits b (idx j)) ++
          BitString.lowBits b (idx s) ++
          ((List.range (S - (s + 1))).map (s + 1 + ·)).flatMap
            (fun j ↦ BitString.lowBits b (idx j)) := by
      have hr : List.range S =
          List.range s ++ [s] ++ (List.range (S - (s + 1))).map (s + 1 + ·) := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          rw [List.getElem_range]
          by_cases h1 : i < s
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_range]
          · by_cases h2 : i = s
            · subst h2
              rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
              simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_append, List.length_range, List.length_singleton,
                List.getElem_map, List.getElem_range]
              omega
      dsimp [bitsList]
      rw [hr, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    have hpref_len :
        ((List.range s).flatMap fun j ↦ BitString.lowBits b (idx j)).length = s * b := by
      have : ∀ m, ((List.range m).flatMap fun j ↦ BitString.lowBits b (idx j)).length = m * b := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
            BitString.length_lowBits]
          ring
      exact this s
    rw [BitString.listRow, hpref, List.append_assoc, List.drop_left' hpref_len,
      List.append_assoc, List.take_left' (BitString.length_lowBits b (idx s))]
  refine ⟨c, ?_⟩
  rw [hc_ofFn, decodeCircuit]
  have hstep (s : ℕ) (hs : s < S) :
      (if ofBits (BitString.listRow b s bitsList) < (allValidGates W).length then
        [(allValidGates W).getD (ofBits (BitString.listRow b s bitsList)) (false, 0, [])]
      else []) =
      if h : s < gs.length then [gs[s]] else [] := by
    rw [hrow s hs, ofBits_lowBits (hidx_lt s)]
    have hsp := hidx_spec s
    by_cases h : s < gs.length
    · simp only [h, ↓reduceDIte] at hsp ⊢
      simp only [hsp.1, ↓reduceIte, hsp.2]
    · simp only [h, ↓reduceDIte] at hsp ⊢
      simp [hsp]
  have hcongr :
      ((List.range S).flatMap fun s ↦
        if ofBits (BitString.listRow b s bitsList) < (allValidGates W).length then
          [(allValidGates W).getD (ofBits (BitString.listRow b s bitsList)) (false, 0, [])]
        else []) =
      (List.range S).flatMap fun s ↦ if h : s < gs.length then [gs[s]] else [] :=
    List.flatMap_congr fun s hs ↦ hstep s (List.mem_range.mp hs)
  rw [hcongr]
  have htake : ∀ m ≤ S,
      ((List.range m).flatMap fun s ↦ if h : s < gs.length then [gs[s]] else []) =
        gs.take m := by
    intro m _; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (by omega)]
      by_cases hm : m < gs.length
      · rw [dite_eq_left hm, List.take_succ_eq_append_getElem hm]
      · rw [dite_eq_right hm, List.append_nil,
          List.take_of_length_le (show gs.length ≤ m by omega),
          List.take_of_length_le (show gs.length ≤ m + 1 by omega)]
  rw [htake S le_rfl, List.take_of_length_le hlen]

theorem computableInPolyTime_decodeCircuit {γ : Type} {enc : γ ↪ List Bool}
    {W S b : γ → ℕ} {c : γ → List Bool}
    (hW : ComputableInPolyTime W enc encUnary)
    (hS : ComputableInPolyTime S enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hc : ComputableInPolyTime c enc encBits) :
    ComputableInPolyTime (fun a ↦ decodeCircuit (W a) (S a) (b a) (c a))
      enc (encList encGateCode) := by
  have hgates : ComputableInPolyTime (fun a ↦ allValidGates (W a)) enc (encList encGateCode) :=
    computableInPolyTime_allValidGates hW
  have hstep : ComputableInPolyTime
      (fun p : γ × ℕ ↦
        let idx := ofBits (BitString.listRow (b p.1) p.2 (c p.1))
        if idx < (allValidGates (W p.1)).length then
          [(allValidGates (W p.1)).getD idx (false, 0, [])]
        else [])
      (encPair enc encUnary) (encList encGateCode) := by
    let idxBin : γ × ℕ → ℕ := fun p ↦ ofBits (BitString.listRow (b p.1) p.2 (c p.1))
    have hrow : ComputableInPolyTime (fun p : γ × ℕ ↦ BitString.listRow (b p.1) p.2 (c p.1))
        (encPair enc encUnary) encBits := by
      unfold BitString.listRow
      fun_prop
    have hidxBin : ComputableInPolyTime idxBin (encPair enc encUnary) encNat :=
      ComputableInPolyTime.bitsToNat.comp hrow
    have hGlen : ComputableInPolyTime (fun p : γ × ℕ ↦ (allValidGates (W p.1)).length)
        (encPair enc encUnary) encUnary := by
      have : ComputableInPolyTime (fun p : γ × ℕ ↦ allValidGates (W p.1))
          (encPair enc encUnary) (encList encGateCode) := hgates.comp (.fst _ _)
      fun_prop
    have hidxUn : ComputableInPolyTime
        (fun p : γ × ℕ ↦ min (allValidGates (W p.1)).length (idxBin p))
        (encPair enc encUnary) encUnary :=
      ComputableInPolyTime.binary_min_unary' hGlen hidxBin
    have hlt : ComputableInPolyTime
        (fun p : γ × ℕ ↦ decide (idxBin p < (allValidGates (W p.1)).length))
        (encPair enc encUnary) encBool :=
      ComputableInPolyTime.binary_lt' hidxBin
        (ComputableInPolyTime.unary_to_binary.comp hGlen)
    have hget : ComputableInPolyTime
        (fun p : γ × ℕ ↦
          [(allValidGates (W p.1)).getD (min (allValidGates (W p.1)).length (idxBin p))
            (false, 0, [])])
        (encPair enc encUnary) (encList encGateCode) := by
      have hg' : ComputableInPolyTime (fun p : γ × ℕ ↦ allValidGates (W p.1))
          (encPair enc encUnary) (encList encGateCode) := hgates.comp (.fst _ _)
      fun_prop
    have hite := hlt.ite' hget (ComputableInPolyTime.const ([] : List GateCode))
    convert hite using 1
    funext p
    dsimp only [idxBin]
    by_cases h : ofBits (BitString.listRow (b p.1) p.2 (c p.1)) < (allValidGates (W p.1)).length
    · simp [h, min_eq_right h.le]
    · simp [h]
  unfold decodeCircuit
  exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hS) hstep

/-! ### 3. Input-XOR and prefix-match classical layers -/

/-- Classical NOT-gate layer XORing bitstring `x` onto wires `0 .. x.length - 1`. -/
def xorInputCodes (x : List Bool) : List GateCode :=
  (List.range x.length).flatMap fun i ↦ if x.getD i false then [(false, i, [])] else []

theorem isClassical_xorInputCodes {W : ℕ} {x : List Bool} (hx : x.length ≤ W) :
    IsClassical W (xorInputCodes x) := by
  refine IsClassical.flatMap fun i hi ↦ ?_
  have := List.mem_range.mp hi
  split_ifs
  · simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
    exact ⟨by simp, by simp, by simp; omega⟩
  · intro _ h; cases h

@[simp]
theorem hadamardCount_xorInputCodes (x : List Bool) :
    hadamardCount (xorInputCodes x) = 0 := by
  rw [hadamardCount_eq_countP, List.countP_eq_zero]
  intro g hg
  simp only [xorInputCodes, List.mem_flatMap, List.mem_range] at hg
  obtain ⟨i, -, hg⟩ := hg
  split_ifs at hg
  · rw [List.mem_singleton] at hg; subst hg; simp
  · cases hg

theorem computableInPolyTime_xorInputCodes {γ : Type} {enc : γ ↪ List Bool}
    {x : γ → List Bool} (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun a ↦ xorInputCodes (x a)) enc (encList encGateCode) := by
  unfold xorInputCodes
  fun_prop

/-- Bitwise semantics of `xorInputCodes x` on an arbitrary basis string `z : Fin W → Bool`. -/
theorem readBit_classicalRun_xorInputCodes {W : ℕ} {x : List Bool} (hx : x.length ≤ W)
    (z : Fin W → Bool) (c : ℕ) :
    readBit (classicalRun (xorInputCodes x) z) c =
      (readBit z c ^^ (if c < x.length then x.getD c false else false)) := by
  have hcl : IsClassical W (xorInputCodes x) := isClassical_xorInputCodes hx
  have hread : ∀ g ∈ xorInputCodes x, ∀ g' ∈ xorInputCodes x, target g ∉ controls g' := by
    intro _ _ g' hg'
    simp only [xorInputCodes, List.mem_flatMap, List.mem_range] at hg'
    obtain ⟨j, -, hg'⟩ := hg'
    split_ifs at hg'
    · rw [List.mem_singleton] at hg'; subst hg'; simp
    · cases hg'
  rw [readBit_classicalRun_of_forall_notMem hcl hread, xorInputCodes, List.foldl_flatMap]
  have hfold : ∀ m ≤ x.length,
      (List.range m).foldl
        (fun acc i ↦ (if x.getD i false then [((false, i, []) : GateCode)] else []).foldl
          (fun b g ↦ b ^^ (decide (c = g.2.1) && g.2.2.all (readBit z))) acc)
        (readBit z c) =
      (readBit z c ^^ (if c < m then x.getD c false else false)) := by
    intro m _; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      by_cases hcm : c = m
      · subst hcm
        cases hxm : x.getD c false <;> simp
      · have hiff : c < m + 1 ↔ c < m := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        cases hxm : x.getD m false <;> simp [hcm, hiff]
  exact hfold x.length le_rfl

theorem classicalRun_xorInputCodes_embedState {W n p : ℕ}
    (hnp : n + p ≤ W) {x : List Bool} (hx : x.length = n) (z : Fin p → Bool) :
    classicalRun (xorInputCodes x) (glue (blockEmb n hnp) z (inputState W [])) =
      glue (blockEmb n hnp) z (inputState W x) := by
  have hcl : IsClassical W (xorInputCodes x) := isClassical_xorInputCodes (by omega)
  have hread : ∀ g ∈ xorInputCodes x, ∀ g' ∈ xorInputCodes x, target g ∉ controls g' := by
    intro _ _ g' hg'
    simp only [xorInputCodes, List.mem_flatMap, List.mem_range] at hg'
    obtain ⟨j, -, hg'⟩ := hg'
    split_ifs at hg'
    · rw [List.mem_singleton] at hg'; subst hg'; simp
    · cases hg'
  refine funext_readBit fun c ↦ ?_
  rw [readBit_classicalRun_of_forall_notMem hcl hread, xorInputCodes, List.foldl_flatMap]
  have hfold : ∀ m ≤ x.length,
      (List.range m).foldl
        (fun acc i ↦ (if x.getD i false then [((false, i, []) : GateCode)] else []).foldl
          (fun b g ↦ b ^^ (decide (c = g.2.1) &&
            g.2.2.all (readBit (glue (blockEmb n hnp) z (inputState W []))))) acc)
        (readBit (glue (blockEmb n hnp) z (inputState W [])) c) =
      (readBit (glue (blockEmb n hnp) z (inputState W [])) c ^^
        (decide (c < m) && x.getD c false)) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      by_cases hcm : c = m
      · subst hcm
        cases hxm : x.getD c false <;> simp
      · have hiff : c < m + 1 ↔ c < m := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        cases hxm : x.getD m false <;> simp [hcm, hiff]
  rw [hfold x.length le_rfl]
  by_cases hcn : c < n
  · have hnot : ∀ i : Fin p, blockEmb n hnp i ≠ ⟨c, by omega⟩ := by
      intro i hi; have := congrArg Fin.val hi; simp at this; omega
    rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega),
      glue_of_not _ _ _ hnot, glue_of_not _ _ _ hnot]
    simp [inputState, hx, hcn]
  · simp only [show ¬ c < x.length by omega, decide_false, Bool.false_and, Bool.xor_false]
    by_cases hcW : c < W
    · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW]
      by_cases hcp : n ≤ c ∧ c < n + p
      · have he : (⟨c, hcW⟩ : Fin W) = blockEmb n hnp ⟨c - n, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [he, glue_apply_emb, glue_apply_emb]
      · have hnot : ∀ i : Fin p, blockEmb n hnp i ≠ ⟨c, hcW⟩ := by
          intro i hi; have := i.2; have := congrArg Fin.val hi; simp at this; omega
        rw [glue_of_not _ _ _ hnot, glue_of_not _ _ _ hnot]
        simp [inputState, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (show x.length ≤ c by omega)]
    · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]

/-- Classical circuit checking whether wires `recBase .. recBase + prefs.length - 1` match `prefs`,
writing the conjunction into `accW` (using clean scratch `andBase .. andBase + prefs.length - 1`)
and swapping `0` with `accW`. -/
def matchPrefsCodes (recBase andBase accW : ℕ) (prefs : List Bool) : List GateCode :=
  (match prefs.length with
  | 0 => [(false, accW, [])]
  | k + 1 =>
    ((List.range (k + 1)).flatMap fun t ↦
      if prefs.getD t false then [] else [(false, recBase + t, [])]) ++
    [(false, andBase, [recBase])] ++
    ((List.range k).map fun t ↦ (false, andBase + t + 1, [andBase + t, recBase + t + 1])) ++
    [(false, accW, [andBase + k])]) ++
  [(false, 0, [accW]), (false, accW, [0]), (false, 0, [accW])]

@[simp]
theorem hadamardCount_matchPrefsCodes (recBase andBase accW : ℕ) (prefs : List Bool) :
    hadamardCount (matchPrefsCodes recBase andBase accW prefs) = 0 := by
  rw [hadamardCount_eq_countP, List.countP_eq_zero]
  intro g hg
  unfold matchPrefsCodes at hg
  rcases List.mem_append.mp hg with hg | hg
  · cases hlen : prefs.length with
    | zero =>
      simp only [hlen, List.mem_singleton] at hg; subst hg; simp
    | succ k =>
      simp only [hlen, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton,
        List.mem_map] at hg
      rcases hg with (((⟨t, -, hg⟩ | rfl) | ⟨t, -, rfl⟩) | rfl)
      · split_ifs at hg
        · cases hg
        · rw [List.mem_singleton] at hg; subst hg; simp
      · simp
      · simp
      · simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp

theorem isClassical_matchPrefsCodes {W recBase andBase accW : ℕ} {prefs : List Bool}
    (hrec0 : 0 < recBase) (hrec_and : recBase + prefs.length ≤ andBase)
    (hand_acc : andBase + prefs.length ≤ accW) (haccW : accW < W) :
    IsClassical W (matchPrefsCodes recBase andBase accW prefs) := by
  unfold matchPrefsCodes
  rw [IsClassical.append]
  refine ⟨?_, ?_⟩
  · cases hlen : prefs.length with
    | zero =>
      simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
      exact ⟨by simp, by simp, by simp; omega⟩
    | succ k =>
      rw [IsClassical.append, IsClassical.append, IsClassical.append]
      refine ⟨⟨⟨IsClassical.flatMap fun t ht ↦ ?_, ?_⟩, ?_⟩, ?_⟩
      · have := List.mem_range.mp ht
        split_ifs
        · intro _ h; cases h
        · simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
          exact ⟨by simp, by simp, by simp; omega⟩
      · simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
        exact ⟨by simp, by simp; omega, by simp; omega⟩
      · intro g hg
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
        have := List.mem_range.mp ht
        exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
      · simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
        exact ⟨by simp, by simp; omega, by simp; omega⟩
  · simp only [IsClassical, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, true_and]
    exact ⟨⟨by simp, by simp; omega, by simp; omega⟩,
      ⟨by simp, by simp; omega, by simp; omega⟩,
      ⟨by simp, by simp; omega, by simp; omega⟩⟩

theorem computableInPolyTime_matchPrefsCodes {γ : Type} {enc : γ ↪ List Bool}
    {recBase andBase accW : γ → ℕ} {prefs : γ → List Bool}
    (hrec : ComputableInPolyTime recBase enc encUnary)
    (hand : ComputableInPolyTime andBase enc encUnary)
    (hacc : ComputableInPolyTime accW enc encUnary)
    (hprefs : ComputableInPolyTime prefs enc encBits) :
    ComputableInPolyTime (fun a ↦ matchPrefsCodes (recBase a) (andBase a) (accW a) (prefs a))
      enc (encList encGateCode) := by
  have hzero : ComputableInPolyTime (fun a ↦ [((false, accW a, []) : GateCode)])
      enc (encList encGateCode) := by fun_prop
  have hneg : ComputableInPolyTime
      (fun a ↦ (List.range (prefs a).length).flatMap fun t ↦
        if (prefs a).getD t false then ([] : List GateCode) else [(false, recBase a + t, [])])
      enc (encList encGateCode) := by fun_prop
  have hmk1 (t c : γ → ℕ) (ht : ComputableInPolyTime t enc encUnary)
      (hc : ComputableInPolyTime c enc encUnary) :
      ComputableInPolyTime (fun a ↦ [((false, t a, [c a]) : GateCode)])
        enc (encList encGateCode) := by fun_prop
  have hfirst := hmk1 andBase recBase hand hrec
  have hchain : ComputableInPolyTime
      (fun a ↦ (List.range ((prefs a).length - 1)).map fun t ↦
        ((false, andBase a + t + 1, [andBase a + t, recBase a + t + 1]) : GateCode))
      enc (encList encGateCode) := by fun_prop
  have hlastW : ComputableInPolyTime (fun a ↦ andBase a + ((prefs a).length - 1)) enc encUnary := by
    fun_prop
  have hlast := hmk1 accW (fun a ↦ andBase a + ((prefs a).length - 1)) hacc hlastW
  have hswap : ComputableInPolyTime
      (fun a ↦ ([((false, 0, [accW a]) : GateCode), (false, accW a, [0]), (false, 0, [accW a])]))
      enc (encList encGateCode) := by fun_prop
  have hbody : ComputableInPolyTime
      (fun a ↦
        if (prefs a).length = 0 then [((false, accW a, []) : GateCode)]
        else
          ((List.range (prefs a).length).flatMap fun t ↦
            if (prefs a).getD t false then [] else [(false, recBase a + t, [])]) ++
          [(false, andBase a, [recBase a])] ++
          ((List.range ((prefs a).length - 1)).map fun t ↦
            (false, andBase a + t + 1, [andBase a + t, recBase a + t + 1])) ++
          [(false, accW a, [andBase a + ((prefs a).length - 1)])])
      enc (encList encGateCode) := by
    have hnonempty : ComputableInPolyTime
        (fun a ↦
          ((List.range (prefs a).length).flatMap fun t ↦
            if (prefs a).getD t false then [] else [(false, recBase a + t, [])]) ++
          [(false, andBase a, [recBase a])] ++
          ((List.range ((prefs a).length - 1)).map fun t ↦
            (false, andBase a + t + 1, [andBase a + t, recBase a + t + 1])) ++
          [(false, accW a, [andBase a + ((prefs a).length - 1)])])
        enc (encList encGateCode) := by
      exact (ComputableInPolyTime.listAppend encGateCode).comp
        (((ComputableInPolyTime.listAppend encGateCode).comp
          (((ComputableInPolyTime.listAppend encGateCode).comp (hneg.prod hfirst)).prod
            hchain)).prod hlast)
    have hcond : ComputableInPolyTime (fun a ↦ decide ((prefs a).length = 0)) enc encBool := by
      fun_prop
    simpa only [decide_eq_true_eq] using hcond.ite' hzero hnonempty
  have htot := (ComputableInPolyTime.listAppend encGateCode).comp (hbody.prod hswap)
  convert htot using 1
  funext a
  unfold matchPrefsCodes
  cases h : prefs a <;> simp [h]

/-- Exact acceptance condition of `matchPrefsCodes`: on any basis string `Y` with zero scratch
wires `andBase .. accW`, `classicalRun (matchPrefsCodes ...) Y ∈ accepting W` iff
`∀ t < prefs.length, readBit Y (recBase + t) = prefs.getD t false`. -/
theorem classicalRun_matchPrefsCodes_mem_accepting {W recBase andBase accW : ℕ}
    {prefs : List Bool} (hrec0 : 0 < recBase) (hrec_and : recBase + prefs.length ≤ andBase)
    (hand_acc : andBase + prefs.length ≤ accW) (haccW : accW < W)
    {Y : Fin W → Bool} (hscr : ∀ w, andBase ≤ w → w ≤ accW → readBit Y w = false) :
    classicalRun (matchPrefsCodes recBase andBase accW prefs) Y ∈ accepting W ↔
      ∀ t < prefs.length, readBit Y (recBase + t) = prefs.getD t false := by
  have hW0 : 0 < W := by omega
  rw [mem_accepting hW0,
    ← readBit_fin (classicalRun (matchPrefsCodes recBase andBase accW prefs) Y) ⟨0, hW0⟩]
  change readBit (classicalRun (matchPrefsCodes recBase andBase accW prefs) Y) 0 = true ↔ _
  unfold matchPrefsCodes
  rw [classicalRun_append]
  have hswap (Z : Fin W → Bool) :
      readBit (classicalRun [(false, 0, [accW]), (false, accW, [0]), (false, 0, [accW])] Z) 0 =
        readBit Z accW := by
    rw [classicalRun_cons, classicalRun_cons, classicalRun_cons, classicalRun_nil]
    simp only [readBit_classicalStep, target_mk, controls_mk, List.all_cons, List.all_nil,
      Bool.and_true, hW0, haccW, and_self, decide_true, Bool.true_and,
      show 0 ≠ accW by omega, show accW ≠ 0 by omega]
    cases readBit Z 0 <;> cases readBit Z accW <;> rfl
  rw [hswap]
  cases hlen : prefs.length with
  | zero =>
    rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
    simp [haccW, hscr accW (by omega) le_rfl]
  | succ k =>
    let negGs := (List.range (k + 1)).flatMap fun t ↦
      if prefs.getD t false then ([] : List GateCode) else [(false, recBase + t, [])]
    let Y₀ := classicalRun negGs Y
    have hcl_neg : IsClassical W negGs := by
      refine IsClassical.flatMap fun t ht ↦ ?_
      have := List.mem_range.mp ht
      split_ifs
      · intro _ h; cases h
      · simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
        exact ⟨by simp, by simp, by simp; omega⟩
    have hread_neg : ∀ g ∈ negGs, ∀ g' ∈ negGs, target g ∉ controls g' := by
      intro _ _ g' hg'
      simp only [negGs, List.mem_flatMap, List.mem_range] at hg'
      obtain ⟨j, -, hg'⟩ := hg'
      split_ifs at hg'
      · cases hg'
      · rw [List.mem_singleton] at hg'; subst hg'; simp
    have hY₀_rec (t : ℕ) (ht : t < k + 1) :
        readBit Y₀ (recBase + t) = (readBit Y (recBase + t) == prefs.getD t false) := by
      dsimp only [Y₀, negGs]
      rw [readBit_classicalRun_of_forall_notMem hcl_neg hread_neg, List.foldl_flatMap]
      have hfold : ∀ m ≤ k + 1,
          (List.range m).foldl
            (fun acc j ↦ (if prefs.getD j false then ([] : List GateCode)
              else [(false, recBase + j, [])]).foldl
              (fun b g ↦ b ^^ (decide (recBase + t = g.2.1) && g.2.2.all (readBit Y))) acc)
            (readBit Y (recBase + t)) =
          if t < m then (readBit Y (recBase + t) == prefs.getD t false)
          else readBit Y (recBase + t) := by
        intro m hm; induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
          by_cases htm : t = m
          · subst htm
            cases prefs.getD t false <;> cases readBit Y (recBase + t) <;> simp
          · have hiff : t < m + 1 ↔ t < m := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
            rw [if_congr hiff rfl rfl]
            cases prefs.getD m false <;> simp [htm]
      simpa [ht] using hfold (k + 1) le_rfl
    have hY₀_scr (w : ℕ) (hw1 : andBase ≤ w) (hw2 : w ≤ accW) : readBit Y₀ w = false := by
      dsimp only [Y₀]
      rw [readBit_classicalRun_of_forall_ne (fun g hg ↦ by
        simp only [negGs, List.mem_flatMap, List.mem_range] at hg
        obtain ⟨j, hj, hg⟩ := hg
        split_ifs at hg
        · cases hg
        · rw [List.mem_singleton] at hg; subst hg; dsimp; omega), hscr w hw1 hw2]
    let Y₁ := classicalStep (false, andBase, [recBase]) Y₀
    have hchain : ∀ s ≤ k,
        let Z := classicalRun ((List.range s).map fun t ↦
          ((false, andBase + t + 1, [andBase + t, recBase + t + 1]) : GateCode)) Y₁
        readBit Z (andBase + s) =
          decide (∀ t < s + 1, readBit Y (recBase + t) = prefs.getD t false) ∧
        (∀ t < k + 1, readBit Z (recBase + t) = (readBit Y (recBase + t) == prefs.getD t false)) ∧
        (∀ w, andBase + s < w → w ≤ accW → readBit Z w = false) := by
      intro s hs; induction s with
      | zero =>
        refine ⟨?_, fun t ht ↦ ?_, fun w hw1 hw2 ↦ ?_⟩
        · dsimp only [Y₁]
          rw [List.range_zero, List.map_nil, classicalRun_nil, Nat.add_zero, readBit_classicalStep]
          simp only [target_mk, show andBase < W by omega, and_self, decide_true, Bool.true_and,
            controls_mk, List.all_cons, List.all_nil, Bool.and_true, hY₀_scr andBase le_rfl
            (by omega), Bool.false_xor]
          have h0 := hY₀_rec 0 (by omega)
          rw [Nat.add_zero] at h0
          rw [h0, Bool.beq_eq_decide_eq]
          refine decide_eq_decide.mpr ⟨?_, ?_⟩
          · intro h t ht
            obtain rfl : t = 0 := by omega
            simpa using h
          · intro h
            simpa using h 0 (by omega)
        · dsimp only [Y₁]
          rw [List.range_zero, List.map_nil, classicalRun_nil, readBit_classicalStep]
          simp [show recBase + t ≠ andBase by omega, hY₀_rec t ht]
        · dsimp only [Y₁]
          rw [List.range_zero, List.map_nil, classicalRun_nil, readBit_classicalStep]
          simp [show w ≠ andBase by omega, hY₀_scr w (by omega) hw2]
      | succ s ih =>
        obtain ⟨ih_and, ih_rec, ih_scr⟩ := ih (by omega)
        dsimp only
        rw [List.range_succ, List.map_append, List.map_singleton, classicalRun_append,
          classicalRun_cons, classicalRun_nil]
        set Z := classicalRun ((List.range s).map fun t ↦
          ((false, andBase + t + 1, [andBase + t, recBase + t + 1]) : GateCode)) Y₁
        refine ⟨?_, fun t ht ↦ ?_, fun w hw1 hw2 ↦ ?_⟩
        · rw [readBit_classicalStep]
          simp only [target_mk, show andBase + s + 1 = andBase + (s + 1) by omega,
            show recBase + s + 1 = recBase + (s + 1) by omega,
            show andBase + (s + 1) < W by omega, and_self, decide_true, Bool.true_and,
            controls_mk, List.all_cons, List.all_nil, Bool.and_true,
            ih_scr (andBase + (s + 1)) (by omega) (by omega), Bool.false_xor, ih_and,
            ih_rec (s + 1) (by omega), Bool.beq_eq_decide_eq]
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨h1, h2⟩ t ht
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
            · exact h1 t hlt
            · exact h2
          · intro h
            exact ⟨fun t ht ↦ h t (by omega), h (s + 1) (by omega)⟩
        · rw [readBit_classicalStep]
          simp [show recBase + t ≠ andBase + s + 1 by omega, ih_rec t ht]
        · rw [readBit_classicalStep]
          simp [show w ≠ andBase + s + 1 by omega, ih_scr w (by omega) hw2]
    obtain ⟨hfinal_and, -, hfinal_scr⟩ := hchain k le_rfl
    rw [classicalRun_append, classicalRun_append, classicalRun_append, classicalRun_cons,
      classicalRun_nil]
    have hY₁_eq : classicalRun [(false, andBase, [recBase])] Y₀ = Y₁ := by
      rw [classicalRun_cons, classicalRun_nil]
    change readBit (classicalStep (false, accW, [andBase + k])
      (classicalRun ((List.range k).map fun t ↦
        ((false, andBase + t + 1, [andBase + t, recBase + t + 1]) : GateCode))
        (classicalRun [(false, andBase, [recBase])] Y₀))) accW = true ↔ _
    rw [hY₁_eq, readBit_classicalStep]
    simp only [target_mk, haccW, and_self, decide_true, Bool.true_and, controls_mk,
      List.all_cons, List.all_nil, Bool.and_true]
    rw [hfinal_scr accW (by omega) le_rfl, Bool.false_xor, hfinal_and, decide_eq_true_iff]

-- Non-vacuity check: `eprPairCodes` has `len` Hadamards and `xorInputCodes` is classical.
example :
    hadamardCount (eprPairCodes 0 2 2) = 2 ∧
    IsClassical 3 (xorInputCodes [true, false, true]) :=
  ⟨hadamardCount_eprPairCodes 0 2 2, isClassical_xorInputCodes le_rfl⟩

end PaperLib.Computability.Quantum
