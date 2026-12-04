/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Circuit.Quantum.Reversible
public import CslibFrontier.Computability.Circuit.Quantum.Reversible.Sampling
public import CslibFrontier.Computability.Complexity.Classes.QMA.Amplification
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
public import CslibFrontier.Foundations.Quantum.Measurement.Restrict

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reversible Polynomial-Time Subroutines, Product-State Amplification, and Gentle Telescoping

This module collects four reusable quantum-circuit primitives proved strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Product-state two-sided amplification** (`tensorPowerQubits`,
   `measureProb_qmaAmplify_tensorPower_ge`, `measureProb_qmaAmplify_tensorPower_le`): running
   Kitaev's `2 * R`-copy parallel majority circuit (`QMAAmplify.codes`) on the product witness
   `ψ^{⊗ (2 * R)}` amplifies both `≥ 2 / 3` completeness to `≥ 1 - (8 / 9) ^ R` and `≤ 1 / 3`
   soundness to `≤ (8 / 9) ^ R`.
2. **Gentle measurement and sequential telescoping** (`applySeq`, `norm_applySeq_sub_le`,
   `one_sub_two_mul_le_norm_sq_applySeq`, `norm_uncomputeProj_sub_sq`, `recordAndUncomputeCodes`,
   `eval_recordAndUncomputeCodes`, `recordBitsAndUncomputeCodes`,
   `eval_recordBitsAndUncomputeCodes`): bounding cumulative Hilbert-space disturbance of sequential
   projected-and-uncomputed quantum queries by the sum of square roots of their single-query error
   probabilities.
3. **Clean uncomputed reversible compilation of polynomial-time functions** (`cleanRevCodes`,
   `exists_cleanReversibleFamily`, `relabelGate`): compiling any polynomial-time multi-output
   function `F : α × List Bool → List Bool` into a uniform classical `NOT`/`CNOT`/`Toffoli` circuit
   that XORs `F(a, x)` into a designated output block while leaving inputs unchanged and restoring
   all ancilla wires to `false`.
4. **Controlled Fredkin block swaps** (`fredkinSwapCodes`, `fredkinBlockCodes`,
   `readBit_classicalRun_fredkinBlockCodes`): swapping two `L`-qubit blocks controlled on a
   classical wire using `3 * L` classical gates.

## Main definitions

* `PaperLib.Computability.Quantum.tensorPowerQubits`: `k`-fold tensor power of a pure `m`-qubit
  state aligned with `BitString.blocksEquiv`.
* `PaperLib.Computability.Quantum.applySeq`: left-to-right sequential application of a list of
  linear operators.
* `PaperLib.Computability.Quantum.uncomputeProj`: uncomputed projective operator
  `U† ∘ Π_P ∘ U`.
* `PaperLib.Computability.Quantum.recordAndUncomputeCodes`,
  `PaperLib.Computability.Quantum.recordBitsAndUncomputeCodes`: CNOT-copy-and-uncompute wrappers
  around a unitary circuit block.
* `PaperLib.Computability.Quantum.cleanRevCodes`: uncomputed reversible realization of a De Morgan
  Boolean circuit code.
* `PaperLib.Computability.Quantum.relabelGate`: wire relabeling on `GateCode`.
* `PaperLib.Computability.Quantum.fredkinSwapCodes`,
  `PaperLib.Computability.Quantum.fredkinBlockCodes`: classically controlled swap of single qubits
  and contiguous `L`-qubit registers.

## Main results

* `PaperLib.Computability.Quantum.measureProb_qmaAmplify_tensorPower_ge`,
  `PaperLib.Computability.Quantum.measureProb_qmaAmplify_tensorPower_le`: two-sided exponential
  amplification for product advice states.
* `PaperLib.Computability.Quantum.norm_applySeq_sub_le`,
  `PaperLib.Computability.Quantum.one_sub_two_mul_le_norm_sq_applySeq`,
  `PaperLib.Computability.Quantum.eval_recordAndUncomputeCodes`,
  `PaperLib.Computability.Quantum.eval_recordBitsAndUncomputeCodes`: sequential gentle measurement
  and uncomputation telescoping bounds.
* `PaperLib.Computability.Quantum.exists_cleanReversibleFamily`: uniform polynomial-time clean
  reversible compilation of any polynomial-time bitstring function family.
* `PaperLib.Computability.Quantum.readBit_classicalRun_fredkinBlockCodes`: exact action of
  controlled block swaps on computational basis states.

## References

* A. Yu. Kitaev, A. H. Shen, and M. N. Vyalyi, *Classical and Quantum Computation* (2002), Graduate
  Studies in Mathematics 47, American Mathematical Society, Section 14.2, ISBN 978-0-8218-3229-5.
* A. Winter, *Coding theorem and strong converse for quantum channels* (1999), IEEE Transactions on
  Information Theory 45(7), 2481–2485, Lemma 9, doi:10.1109/18.796385.
* C. H. Bennett, *Logical reversibility of computation* (1973), IBM Journal of Research and
  Development 17(6), 525–532, doi:10.1147/rd.176.0525.

## Tags

quantum circuits, reversible computation, gentle measurement, parallel amplification, Fredkin gate
-/

public section

namespace PaperLib.Computability.Quantum

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Quantum
  Cslib.Quantum.GateCode Finset
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime encBits encList encPair encUnary)
open scoped InnerProductSpace

/-! ### 1. Product-state two-sided amplification via `QMAAmplify` -/

/-- The `k`-fold tensor power `ψ^{⊗ k}` of an `m`-qubit pure state `ψ`, indexed by
`Fin (k * m) → Bool` via `BitString.blocksEquiv`. -/
noncomputable def tensorPowerQubits (k m : ℕ) (ψ : Qubits m) : Qubits (k * m) :=
  WithLp.toLp 2 fun Z ↦ ∏ j : Fin k, ψ.ofLp (BitString.blocksEquiv Z j)

/-- The `k`-fold tensor power of a unit state has unit norm. -/
theorem norm_tensorPowerQubits {k m : ℕ} {ψ : Qubits m} (hψ : ‖ψ‖ = 1) :
    ‖tensorPowerQubits k m ψ‖ = 1 := by
  have hψsum : ∑ w, ‖ψ.ofLp w‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hsq : ‖tensorPowerQubits k m ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ Z : Fin (k * m) → Bool, ‖(tensorPowerQubits k m ψ).ofLp Z‖ ^ 2
        = ∑ u : Fin k → Fin m → Bool, ∏ j : Fin k, ‖ψ.ofLp (u j)‖ ^ 2 :=
          Fintype.sum_equiv BitString.blocksEquiv _ _ fun Z ↦ by
            simp only [tensorPowerQubits, WithLp.ofLp_toLp, prod_pow, ← norm_prod]
      _ = 1 := by rw [← Fintype.sum_pow (fun w ↦ ‖ψ.ofLp w‖ ^ 2), hψsum, one_pow]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq

/-- Exact product-state acceptance formula for `QMAAmplify.codes` on
`tensorPowerQubits (2 * R) p ψ`. -/
theorem measureProb_qmaAmplify_tensorPower {n p m W R : ℕ}
    (hnp : n + p ≤ m) (hm : m ≤ W) (hW : n + 2 * R * p ≤ W) (hm0 : 0 < m)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, WellFormed m g)
    {x : List Bool} (hx : x.length = n) (ψ : Qubits p) :
    measureProb
        (Circuit.eval (Circuit.ofCodes (Amplify.width W (2 * R) R) (QMAAmplify.codes n p W R gs))
          (embedState (blockEmb n (QMAAmplify.witBlock_le hW))
            (inputState (Amplify.width W (2 * R) R) x) (tensorPowerQubits (2 * R) p ψ)))
        (accepting (Amplify.width W (2 * R) R)) =
      ∑ u : Fin (2 * R) → Fin m → Bool with R < (univ.filter fun j ↦ u j ∈ accepting m).card,
        ∏ j : Fin (2 * R),
          ‖(Circuit.eval (Circuit.ofCodes m gs)
            (embedState (blockEmb n hnp) (inputState m x) ψ)).ofLp (u j)‖ ^ 2 := by
  rw [QMAAmplify.measureProb_codes hnp hm hW hm0 hgs x hx]
  refine sum_congr rfl fun u _ ↦ ?_
  have hprod :
      tensorPowerApply (QMAAmplify.amp hnp gs x)
          ((tensorPowerQubits (2 * R) p ψ).ofLp ∘ BitString.blocksEquiv.symm) u =
        ∏ j : Fin (2 * R),
          ∑ w : Fin p → Bool, QMAAmplify.amp hnp gs x (u j) w * ψ.ofLp w := by
    rw [tensorPowerApply, Fintype.prod_sum]
    refine sum_congr rfl fun w _ ↦ ?_
    change (∏ j, ψ.ofLp (BitString.blocksEquiv (BitString.blocksEquiv.symm w) j)) * _ = _
    rw [Equiv.apply_symm_apply, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ ↦ mul_comm _ _
  have hamp (v : Fin m → Bool) :
      (∑ w : Fin p → Bool, QMAAmplify.amp hnp gs x v w * ψ.ofLp w) =
        (Circuit.eval (Circuit.ofCodes m gs)
          (embedState (blockEmb n hnp) (inputState m x) ψ)).ofLp v := by
    rw [embedState_eq_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    simp [QMAAmplify.amp, Circuit.run]
  rw [hprod, norm_prod, ← prod_pow]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [hamp (u j)]

/-- **Product-state completeness amplification**: if a raw circuit accepts `(x, ψ)` (`‖ψ‖ = 1`)
with probability `≥ 2 / 3`, then `QMAAmplify.codes` accepts `(x, ψ^{⊗ 2 R})` with probability at
least `1 - (8 / 9) ^ R`. -/
theorem measureProb_qmaAmplify_tensorPower_ge {n p m W R : ℕ}
    (hnp : n + p ≤ m) (hm : m ≤ W) (hW : n + 2 * R * p ≤ W) (hm0 : 0 < m)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, WellFormed m g)
    {x : List Bool} (hx : x.length = n) {ψ : Qubits p} (hψ : ‖ψ‖ = 1)
    (hacc : 2 / 3 ≤
      measureProb
        (Circuit.eval (Circuit.ofCodes m gs) (embedState (blockEmb n hnp) (inputState m x) ψ))
        (accepting m)) :
    1 - ((8 : ℝ) / 9) ^ R ≤
      measureProb
        (Circuit.eval (Circuit.ofCodes (Amplify.width W (2 * R) R) (QMAAmplify.codes n p W R gs))
          (embedState (blockEmb n (QMAAmplify.witBlock_le hW))
            (inputState (Amplify.width W (2 * R) R) x) (tensorPowerQubits (2 * R) p ψ)))
        (accepting (Amplify.width W (2 * R) R)) := by
  rw [measureProb_qmaAmplify_tensorPower hnp hm hW hm0 hgs hx ψ]
  let Φ := Circuit.eval (Circuit.ofCodes m gs) (embedState (blockEmb n hnp) (inputState m x) ψ)
  let q : (Fin m → Bool) → ℝ := fun v ↦ ‖Φ.ofLp v‖ ^ 2
  have hq0 : ∀ v, 0 ≤ q v := fun v ↦ sq_nonneg _
  have hqsum : ∑ v, q v = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map, hψ,
      one_pow]
  have hqacc : 2 ≤ 3 * ∑ v ∈ accepting m, q v := by
    change 2 / 3 ≤ ∑ v ∈ accepting m, q v at hacc
    linarith
  have hbad := sum_prod_le_of_card_filter_le q hq0 hqsum (accepting m) hqacc R
  have htot := (Fintype.sum_pow q (2 * R)).symm
  rw [hqsum, one_pow, ← sum_filter_add_sum_filter_not univ
    (fun u : Fin (2 * R) → Fin m → Bool ↦ R < (univ.filter fun j ↦ u j ∈ accepting m).card)]
    at htot
  simp only [not_lt] at htot
  linarith

/-- **Product-state soundness amplification**: if a raw circuit accepts `(x, ψ)` (`‖ψ‖ = 1`) with
probability `≤ 1 / 3`, then `QMAAmplify.codes` accepts `(x, ψ^{⊗ 2 R})` with probability at most
`(8 / 9) ^ R`. -/
theorem measureProb_qmaAmplify_tensorPower_le {n p m W R : ℕ}
    (hnp : n + p ≤ m) (hm : m ≤ W) (hW : n + 2 * R * p ≤ W) (hm0 : 0 < m)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, WellFormed m g)
    {x : List Bool} (hx : x.length = n) {ψ : Qubits p} (hψ : ‖ψ‖ = 1)
    (hrej :
      measureProb
        (Circuit.eval (Circuit.ofCodes m gs) (embedState (blockEmb n hnp) (inputState m x) ψ))
        (accepting m) ≤ 1 / 3) :
    measureProb
        (Circuit.eval (Circuit.ofCodes (Amplify.width W (2 * R) R) (QMAAmplify.codes n p W R gs))
          (embedState (blockEmb n (QMAAmplify.witBlock_le hW))
            (inputState (Amplify.width W (2 * R) R) x) (tensorPowerQubits (2 * R) p ψ)))
        (accepting (Amplify.width W (2 * R) R)) ≤
      ((8 : ℝ) / 9) ^ R := by
  rw [measureProb_qmaAmplify_tensorPower hnp hm hW hm0 hgs hx ψ]
  let Φ := Circuit.eval (Circuit.ofCodes m gs) (embedState (blockEmb n hnp) (inputState m x) ψ)
  let q : (Fin m → Bool) → ℝ := fun v ↦ ‖Φ.ofLp v‖ ^ 2
  have hq0 : ∀ v, 0 ≤ q v := fun v ↦ sq_nonneg _
  have hqsum : ∑ v, q v = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map, hψ,
      one_pow]
  have hq_compl : 2 ≤ 3 * ∑ v ∈ (accepting m)ᶜ, q v := by
    change ∑ v ∈ accepting m, q v ≤ 1 / 3 at hrej
    have hadd : (∑ v ∈ accepting m, q v) + ∑ v ∈ (accepting m)ᶜ, q v = 1 := by
      rw [sum_add_sum_compl, hqsum]
    linarith
  have htail := sum_prod_le_of_card_filter_le q hq0 hqsum (accepting m)ᶜ hq_compl R
  refine (sum_le_sum_of_subset_of_nonneg (fun u hu ↦ ?_) fun _ _ _ ↦
    prod_nonneg fun _ _ ↦ hq0 _).trans htail
  simp only [mem_filter, mem_univ, true_and, mem_compl] at hu ⊢
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * R))))
    (fun j ↦ u j ∈ accepting m)
  simp only [card_univ, Fintype.card_fin] at hcard
  omega

/-- Convenience power bound: `(8 / 9) ^ (6 * e) ≤ (2 ^ e)⁻¹`. -/
theorem eight_ninths_pow_six_mul_le (e : ℕ) :
    ((8 : ℝ) / 9) ^ (6 * e) ≤ ((2 : ℝ) ^ e)⁻¹ := by
  rw [pow_mul, ← inv_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num : ((8 : ℝ) / 9) ^ 6 ≤ (2 : ℝ)⁻¹) e

/-! ### 2. Gentle measurement, sequential telescoping, and uncomputed query circuits -/

/-- Apply a list of linear operators sequentially from left to right. -/
@[expose]
def applySeq {E : Type*} [AddCommGroup E] [Module ℂ E] (ops : List (E →ₗ[ℂ] E)) (v : E) : E :=
  ops.foldl (fun acc M ↦ M acc) v

@[simp]
theorem applySeq_nil {E : Type*} [AddCommGroup E] [Module ℂ E] (v : E) :
    applySeq ([] : List (E →ₗ[ℂ] E)) v = v := rfl

@[simp]
theorem applySeq_cons {E : Type*} [AddCommGroup E] [Module ℂ E] (M : E →ₗ[ℂ] E)
    (ops : List (E →ₗ[ℂ] E)) (v : E) :
    applySeq (M :: ops) v = applySeq ops (M v) := rfl

theorem applySeq_append {E : Type*} [AddCommGroup E] [Module ℂ E] (ops₁ ops₂ : List (E →ₗ[ℂ] E))
    (v : E) :
    applySeq (ops₁ ++ ops₂) v = applySeq ops₂ (applySeq ops₁ v) :=
  List.foldl_append

theorem norm_applySeq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (ops : List (E →ₗ[ℂ] E)) (hcon : ∀ M ∈ ops, ∀ w, ‖M w‖ ≤ ‖w‖) (v : E) :
    ‖applySeq ops v‖ ≤ ‖v‖ := by
  induction ops generalizing v with
  | nil => exact le_rfl
  | cons M ops ih =>
    rw [applySeq_cons]
    exact (ih (fun N hN ↦ hcon N (List.mem_cons_of_mem _ hN)) (M v)).trans
      (hcon M (List.mem_cons_self ..) v)

/-- **Sequential telescoping disturbance bound**: applying a list of contractions `ops` sequentially
to `v` moves `v` by at most the sum of single-step displacements `‖M v - v‖`. -/
theorem norm_applySeq_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (ops : List (E →ₗ[ℂ] E)) (hcon : ∀ M ∈ ops, ∀ w, ‖M w‖ ≤ ‖w‖) (v : E) :
    ‖applySeq ops v - v‖ ≤ (ops.map fun M ↦ ‖M v - v‖).sum := by
  induction ops with
  | nil => simp
  | cons M ops ih =>
    have hcon_tail : ∀ N ∈ ops, ∀ w, ‖N w‖ ≤ ‖w‖ := fun N hN ↦ hcon N (List.mem_cons_of_mem _ hN)
    have hlin : applySeq ops (M v) - applySeq ops v = applySeq ops (M v - v) := by
      clear ih hcon hcon_tail
      generalize M v = u
      induction ops generalizing v u with
      | nil => simp
      | cons N ops ih =>
        rw [applySeq_cons, applySeq_cons, applySeq_cons, map_sub]
        exact ih (N v) (N u)
    calc
      ‖applySeq (M :: ops) v - v‖
        = ‖(applySeq ops (M v) - applySeq ops v) + (applySeq ops v - v)‖ := by
          rw [applySeq_cons, sub_add_sub_cancel]
      _ ≤ ‖applySeq ops (M v) - applySeq ops v‖ + ‖applySeq ops v - v‖ := norm_add_le _ _
      _ = ‖applySeq ops (M v - v)‖ + ‖applySeq ops v - v‖ := by rw [hlin]
      _ ≤ ‖M v - v‖ + (ops.map fun N ↦ ‖N v - v‖).sum :=
          add_le_add (norm_applySeq_le ops hcon_tail (M v - v)) (ih hcon_tail)
      _ = ((M :: ops).map fun N ↦ ‖N v - v‖).sum := rfl

/-- **Gentle sequential survival probability**: for a unit vector `v`, `‖applySeq ops v‖ ^ 2` is at
least `1 - 2 * ∑_{M ∈ ops} ‖M v - v‖`. -/
theorem one_sub_two_mul_le_norm_sq_applySeq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (ops : List (E →ₗ[ℂ] E)) (hcon : ∀ M ∈ ops, ∀ w, ‖M w‖ ≤ ‖w‖) {v : E} (hv : ‖v‖ = 1) :
    1 - 2 * (ops.map fun M ↦ ‖M v - v‖).sum ≤ ‖applySeq ops v‖ ^ 2 := by
  set d := ‖applySeq ops v - v‖
  have h1 : 1 - d ≤ ‖applySeq ops v‖ := by
    have htri : ‖v‖ ≤ ‖applySeq ops v‖ + ‖applySeq ops v - v‖ := by
      calc
        ‖v‖ = ‖applySeq ops v - (applySeq ops v - v)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖applySeq ops v‖ + ‖applySeq ops v - v‖ := norm_sub_le _ _
    linarith
  have h2 : 1 - 2 * d ≤ ‖applySeq ops v‖ ^ 2 := by
    by_cases hd : d ≤ 1
    · nlinarith [sq_nonneg d]
    · nlinarith [sq_nonneg ‖applySeq ops v‖]
  have h3 : d ≤ (ops.map fun M ↦ ‖M v - v‖).sum := norm_applySeq_sub_le ops hcon v
  linarith

/-- Uncomputed projective operator `U† ∘ Π_P ∘ U` on `Qubits W`. -/
noncomputable def uncomputeProj {W : ℕ} (U : Qubits W ≃ₗᵢ[ℂ] Qubits W)
    (P : (Fin W → Bool) → Prop) [DecidablePred P] : Qubits W →ₗ[ℂ] Qubits W :=
  U.symm.toLinearMap ∘ₗ projOutcomes P ∘ₗ U.toLinearMap

theorem uncomputeProj_apply {W : ℕ} (U : Qubits W ≃ₗᵢ[ℂ] Qubits W)
    (P : (Fin W → Bool) → Prop) [DecidablePred P] (v : Qubits W) :
    uncomputeProj U P v = U.symm (projOutcomes P (U v)) := by
  rfl

private lemma projOutcomes_ket {W : ℕ} (P : (Fin W → Bool) → Prop) [DecidablePred P]
    (z : Fin W → Bool) :
    projOutcomes P (ket z) = if P z then ket z else 0 := by
  ext y
  simp only [projOutcomes_apply, ket_apply]
  by_cases hy : y = z
  · subst hy; by_cases h : P y <;> simp [h]
  · by_cases h : P y <;> by_cases hz : P z <;> simp [h, hz, hy]

/-- `uncomputeProj U P` is a contraction on `Qubits W`. -/
theorem norm_uncomputeProj_le {W : ℕ} (U : Qubits W ≃ₗᵢ[ℂ] Qubits W)
    (P : (Fin W → Bool) → Prop) [DecidablePred P] (v : Qubits W) :
    ‖uncomputeProj U P v‖ ≤ ‖v‖ := by
  dsimp [uncomputeProj]
  rw [LinearIsometryEquiv.norm_map]
  have hsq : ‖projOutcomes P (U v)‖ ^ 2 ≤ ‖U v‖ ^ 2 := by
    rw [norm_projOutcomes_sq, ← measureProb_univ (U v)]
    exact measureProb_le_measureProb_univ _ _
  have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rwa [LinearIsometryEquiv.norm_map] at hle

/-- **Exact squared norm of an uncomputed projection**: `‖U† Π_P U v‖ ^ 2 = measureProb (U v)
{y | P y}`. -/
theorem norm_uncomputeProj_sq {W : ℕ} (U : Qubits W ≃ₗᵢ[ℂ] Qubits W)
    (P : (Fin W → Bool) → Prop) [DecidablePred P] (v : Qubits W) :
    ‖uncomputeProj U P v‖ ^ 2 = measureProb (U v) (univ.filter P) := by
  dsimp [uncomputeProj]
  rw [LinearIsometryEquiv.norm_map, norm_projOutcomes_sq]

/-- Conjugation composition law for `uncomputeProj` under `V.trans U`. -/
theorem uncomputeProj_trans {W : ℕ} (V U : Qubits W ≃ₗᵢ[ℂ] Qubits W)
    (P : (Fin W → Bool) → Prop) [DecidablePred P] (v : Qubits W) :
    uncomputeProj (V.trans U) P v = V.symm (uncomputeProj U P (V v)) := by
  dsimp [uncomputeProj]

/-- **Exact squared displacement of an uncomputed projection**: `‖U† Π_P U v - v‖ ^ 2` equals the
failure probability `measureProb (U v) {y | ¬ P y}`. -/
theorem norm_uncomputeProj_sub_sq {W : ℕ} (U : Qubits W ≃ₗᵢ[ℂ] Qubits W)
    (P : (Fin W → Bool) → Prop) [DecidablePred P] (v : Qubits W) :
    ‖uncomputeProj U P v - v‖ ^ 2 = measureProb (U v) (univ.filter fun y ↦ ¬ P y) := by
  have hsub : uncomputeProj U P v - v = - U.symm (projOutcomes (fun y ↦ ¬ P y) (U v)) := by
    have hsplit : projOutcomes P (U v) + projOutcomes (fun y ↦ ¬ P y) (U v) = U v := by
      ext y
      simp only [WithLp.ofLp_add, Pi.add_apply, projOutcomes_apply]
      by_cases h : P y <;> simp [h]
    apply U.injective
    change U (U.symm (projOutcomes P (U v)) - v) =
      U (- U.symm (projOutcomes (fun y ↦ ¬ P y) (U v)))
    rw [map_sub, map_neg, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
    exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, hsplit, sub_self])
  rw [hsub, norm_neg, LinearIsometryEquiv.norm_map, norm_projOutcomes_sq]

/-- Single-bit record-and-uncompute circuit: apply `gs`, CNOT `outW` into `recW`, then uncompute
`gs.reverse`. -/
def recordAndUncomputeCodes (outW recW : ℕ) (gs : List GateCode) : List GateCode :=
  gs ++ [(false, recW, [outW])] ++ gs.reverse

theorem mem_recordAndUncomputeCodes {outW recW : ℕ} {gs : List GateCode} {g : GateCode} :
    g ∈ recordAndUncomputeCodes outW recW gs ↔ g ∈ gs ∨ g = (false, recW, [outW]) := by
  simp only [recordAndUncomputeCodes, List.mem_append, List.mem_singleton, List.mem_reverse]
  tauto

theorem countP_recordAndUncomputeCodes (p : GateCode → Bool) (outW recW : ℕ) (gs : List GateCode) :
    (recordAndUncomputeCodes outW recW gs).countP p =
      2 * gs.countP p + if p (false, recW, [outW]) then 1 else 0 := by
  simp only [recordAndUncomputeCodes, List.countP_append, List.countP_singleton,
    List.countP_reverse]
  omega

theorem computableInPolyTime_recordAndUncomputeCodes {γ : Type} {enc : γ ↪ List Bool}
    {outW recW : γ → ℕ} {gs : γ → List GateCode}
    (hout : ComputableInPolyTime outW enc encUnary)
    (hrec : ComputableInPolyTime recW enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime (fun c ↦ recordAndUncomputeCodes (outW c) (recW c) (gs c))
      enc (encList encGateCode) := by
  unfold recordAndUncomputeCodes
  fun_prop

theorem wellFormed_recordAndUncomputeCodes {Wsub Wtot outW recW : ℕ}
    (hsub : Wsub ≤ Wtot) (hout : outW < Wsub) (hrec_ge : Wsub ≤ recW) (hrec_lt : recW < Wtot)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, WellFormed Wsub g) :
    ∀ g ∈ recordAndUncomputeCodes outW recW gs, WellFormed Wtot g := by
  have hmono : ∀ g, WellFormed Wsub g → WellFormed Wtot g := by
    rintro ⟨_ | _, t, cs⟩ hg
    · exact ⟨hg.1, hg.2.1, fun i hi ↦ (hg.2.2 i hi).trans_le hsub⟩
    · exact ⟨hg.1.trans_le hsub, hg.2⟩
  intro g hg
  simp only [recordAndUncomputeCodes, List.mem_append, List.mem_singleton, List.mem_reverse] at hg
  rcases hg with (hg | rfl) | hg
  · exact hmono g (hgs g hg)
  · exact ⟨by simp, by simp; omega, by simp; omega⟩
  · exact hmono g (hgs g hg)

/-- **Exact branch decomposition of `recordAndUncomputeCodes`**: on `embedState eSub aux Φ` with
`aux recW = false`, `recordAndUncomputeCodes outW recW gs` splits cleanly into the `recW = true`
branch with `U† Π_{outW=true} U Φ` and the `recW = false` branch with `U† Π_{outW=false} U Φ`. -/
theorem eval_recordAndUncomputeCodes {Wsub Wtot outW recW : ℕ}
    (hsub : 0 + Wsub ≤ Wtot) (hout : outW < Wsub) (hrec_ge : Wsub ≤ recW) (hrec_lt : recW < Wtot)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, WellFormed Wsub g)
    (aux : Fin Wtot → Bool) (hrec0 : aux ⟨recW, hrec_lt⟩ = false) (Φ : Qubits Wsub) :
    let eSub : Fin Wsub ↪ Fin Wtot := blockEmb 0 hsub
    let U := Circuit.eval (Circuit.ofCodes Wsub gs)
    Circuit.eval (Circuit.ofCodes Wtot (recordAndUncomputeCodes outW recW gs))
        (embedState eSub aux Φ) =
      embedState eSub (Function.update aux ⟨recW, hrec_lt⟩ true)
          (uncomputeProj U (fun y ↦ y ⟨outW, hout⟩ = true) Φ) +
        embedState eSub aux
          (uncomputeProj U (fun y ↦ y ⟨outW, hout⟩ = false) Φ) := by
  intro eSub U
  have hmap_gs :
      Circuit.ofCodes Wtot gs = (Circuit.ofCodes Wsub gs).mapWires eSub := by
    conv_lhs => rw [← List.map_id'' GateCode.shift_zero gs]
    exact Circuit.ofCodes_map_shift hsub hgs
  have hgs_rev : ∀ g ∈ gs.reverse, WellFormed Wsub g :=
    fun g hg ↦ hgs g (List.mem_reverse.mp hg)
  have hmap_rev :
      Circuit.ofCodes Wtot gs.reverse = (Circuit.ofCodes Wsub gs.reverse).mapWires eSub := by
    conv_lhs => rw [← List.map_id'' GateCode.shift_zero gs.reverse]
    exact Circuit.ofCodes_map_shift hsub hgs_rev
  have hU_symm (v : Qubits Wsub) :
      Circuit.eval (Circuit.ofCodes Wsub gs.reverse) v = U.symm v := by
    have h := Circuit.eval_ofCodes_reverse hgs (U.symm v)
    simpa [U] using h
  have hcnot : IsClassical Wtot [(false, recW, [outW])] := by
    simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
    exact ⟨by simp, by simp; omega, by simp; omega⟩
  have heval_cnot (Ψ : Qubits Wsub) :
      Circuit.eval (Circuit.ofCodes Wtot [(false, recW, [outW])]) (embedState eSub aux Ψ) =
        embedState eSub (Function.update aux ⟨recW, hrec_lt⟩ true)
          (projOutcomes (fun y ↦ y ⟨outW, hout⟩ = true) Ψ) +
        embedState eSub aux
          (projOutcomes (fun y ↦ y ⟨outW, hout⟩ = false) Ψ) := by
    have hket (z : Fin Wsub → Bool) :
        Circuit.eval (Circuit.ofCodes Wtot [(false, recW, [outW])]) (embedState eSub aux (ket z)) =
          embedState eSub (Function.update aux ⟨recW, hrec_lt⟩ true)
            (projOutcomes (fun y ↦ y ⟨outW, hout⟩ = true) (ket z)) +
          embedState eSub aux
            (projOutcomes (fun y ↦ y ⟨outW, hout⟩ = false) (ket z)) := by
      rw [embedState_ket, Circuit.eval_ofCodes_ket hcnot]
      have hstep :
          classicalRun [(false, recW, [outW])] (glue eSub z aux) =
            glue eSub z
              (if z ⟨outW, hout⟩ then Function.update aux ⟨recW, hrec_lt⟩ true else aux) := by
        refine funext_readBit fun c ↦ ?_
        rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
        simp only [target_mk, hrec_lt, and_true, controls_mk, List.all_cons, List.all_nil,
          Bool.and_true]
        have hout_emb : (⟨outW, by omega⟩ : Fin Wtot) = eSub ⟨outW, hout⟩ :=
          Fin.ext (by simp [eSub])
        have hread_out : readBit (glue eSub z aux) outW = z ⟨outW, hout⟩ := by
          rw [readBit_of_lt _ (by omega), hout_emb, glue_apply_emb]
        rw [hread_out]
        by_cases hcr : c = recW
        · rcases hcr with rfl
          have hnot_eSub : ∀ i : Fin Wsub, eSub i ≠ ⟨c, hrec_lt⟩ := by
            intro i hi; have := congrArg Fin.val hi; simp [eSub] at this; omega
          rw [readBit_of_lt _ hrec_lt, readBit_of_lt _ hrec_lt,
            glue_of_not eSub _ _ hnot_eSub, glue_of_not eSub _ _ hnot_eSub, hrec0]
          cases z ⟨outW, hout⟩ <;> simp [hrec0]
        · simp only [hcr, decide_false, Bool.false_and, Bool.xor_false]
          by_cases hc_lt : c < Wtot
          · rw [readBit_of_lt _ hc_lt, readBit_of_lt _ hc_lt]
            by_cases hc_sub : c < Wsub
            · have he : (⟨c, hc_lt⟩ : Fin Wtot) = eSub ⟨c, hc_sub⟩ := Fin.ext (by simp [eSub])
              rw [he, glue_apply_emb, glue_apply_emb]
            · have hnot : ∀ i : Fin Wsub, eSub i ≠ ⟨c, hc_lt⟩ := by
                intro i hi; have := congrArg Fin.val hi; simp [eSub] at this; omega
              have hne : (⟨c, hc_lt⟩ : Fin Wtot) ≠ ⟨recW, hrec_lt⟩ :=
                fun h ↦ hcr (congrArg Fin.val h)
              rw [glue_of_not eSub _ _ hnot, glue_of_not eSub _ _ hnot]
              cases z ⟨outW, hout⟩ <;> simp [Function.update_of_ne hne]
          · rw [readBit_of_le _ (not_lt.mp hc_lt), readBit_of_le _ (not_lt.mp hc_lt)]
      rw [hstep]
      cases hz : z ⟨outW, hout⟩ <;>
        simp [projOutcomes_ket, hz, embedState_ket]
    rw [← sum_smul_ket Ψ]
    simp only [map_sum, map_smul, hket, smul_add, sum_add_distrib]
  rw [recordAndUncomputeCodes, Circuit.ofCodes_append, Circuit.ofCodes_append,
    Quantum.Circuit.eval_append, Quantum.Circuit.eval_append, hmap_gs,
    Circuit.eval_mapWires_embedState, heval_cnot, map_add, hmap_rev,
    Circuit.eval_mapWires_embedState, Circuit.eval_mapWires_embedState, hU_symm, hU_symm]
  rfl

/-- Multi-bit record-and-uncompute circuit: apply `gs`, CNOT `len` bits `outBase .. outBase + len -
1` into `recBase .. recBase + len - 1`, then uncompute `gs.reverse`. -/
def recordBitsAndUncomputeCodes (outBase recBase len : ℕ) (gs : List GateCode) : List GateCode :=
  gs ++ ((List.range len).map fun i ↦ (false, recBase + i, [outBase + i])) ++ gs.reverse

theorem mem_recordBitsAndUncomputeCodes {outBase recBase len : ℕ} {gs : List GateCode}
    {g : GateCode} :
    g ∈ recordBitsAndUncomputeCodes outBase recBase len gs ↔
      g ∈ gs ∨ ∃ i < len, g = (false, recBase + i, [outBase + i]) := by
  simp only [recordBitsAndUncomputeCodes, List.mem_append, List.mem_map, List.mem_range,
    List.mem_reverse]
  constructor
  · rintro ((hg | ⟨i, hi, rfl⟩) | hg)
    · exact Or.inl hg
    · exact Or.inr ⟨i, hi, rfl⟩
    · exact Or.inl hg
  · rintro (hg | ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inl hg)
    · exact Or.inl (Or.inr ⟨i, hi, rfl⟩)

theorem computableInPolyTime_recordBitsAndUncomputeCodes {γ : Type} {enc : γ ↪ List Bool}
    {outBase recBase len : γ → ℕ} {gs : γ → List GateCode}
    (hout : ComputableInPolyTime outBase enc encUnary)
    (hrec : ComputableInPolyTime recBase enc encUnary)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime
      (fun c ↦ recordBitsAndUncomputeCodes (outBase c) (recBase c) (len c) (gs c))
      enc (encList encGateCode) := by
  unfold recordBitsAndUncomputeCodes
  fun_prop

theorem wellFormed_recordBitsAndUncomputeCodes {Wsub Wtot outBase recBase len : ℕ}
    (hsub : Wsub ≤ Wtot) (hout : outBase + len ≤ Wsub) (hrec_ge : Wsub ≤ recBase)
    (hrec_lt : recBase + len ≤ Wtot)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, WellFormed Wsub g) :
    ∀ g ∈ recordBitsAndUncomputeCodes outBase recBase len gs, WellFormed Wtot g := by
  have hmono : ∀ g, WellFormed Wsub g → WellFormed Wtot g := by
    rintro ⟨_ | _, t, cs⟩ hg
    · exact ⟨hg.1, hg.2.1, fun i hi ↦ (hg.2.2 i hi).trans_le hsub⟩
    · exact ⟨hg.1.trans_le hsub, hg.2⟩
  intro g hg
  simp only [recordBitsAndUncomputeCodes, List.mem_append, List.mem_map, List.mem_range,
    List.mem_reverse] at hg
  rcases hg with (hg | ⟨i, hi, rfl⟩) | hg
  · exact hmono g (hgs g hg)
  · exact ⟨by simp, by simp; omega, by simp; omega⟩
  · exact hmono g (hgs g hg)

/-- **Exact multi-bit branch decomposition of `recordBitsAndUncomputeCodes`**: on
`embedState eSub aux Φ` with `aux (recBase + i) = false` (`i < len`),
`recordBitsAndUncomputeCodes outBase recBase len gs` splits orthogonally over all `2 ^ len`
outcome bitstrings `v : Fin len → Bool` into `U† Π_{out=v} U Φ` on the `rec = v` sector. -/
theorem eval_recordBitsAndUncomputeCodes {Wsub Wtot outBase recBase len : ℕ}
    (hsub : 0 + Wsub ≤ Wtot) (hout : outBase + len ≤ Wsub) (hrec_ge : Wsub ≤ recBase)
    (hrec_lt : recBase + len ≤ Wtot)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, WellFormed Wsub g)
    (aux : Fin Wtot → Bool) (hrec0 : ∀ i : Fin len, aux ⟨recBase + i.val, by omega⟩ = false)
    (Φ : Qubits Wsub) :
    let eSub : Fin Wsub ↪ Fin Wtot := blockEmb 0 hsub
    let eRec : Fin len ↪ Fin Wtot := blockEmb recBase hrec_lt
    let U := Circuit.eval (Circuit.ofCodes Wsub gs)
    Circuit.eval (Circuit.ofCodes Wtot (recordBitsAndUncomputeCodes outBase recBase len gs))
        (embedState eSub aux Φ) =
      ∑ v : Fin len → Bool,
        embedState eSub (glue eRec v aux)
          (uncomputeProj U (fun y ↦ ∀ i : Fin len, y ⟨outBase + i.val, by omega⟩ = v i) Φ) := by
  intro eSub eRec U
  have hmap_gs :
      Circuit.ofCodes Wtot gs = (Circuit.ofCodes Wsub gs).mapWires eSub := by
    conv_lhs => rw [← List.map_id'' GateCode.shift_zero gs]
    exact Circuit.ofCodes_map_shift hsub hgs
  have hgs_rev : ∀ g ∈ gs.reverse, WellFormed Wsub g :=
    fun g hg ↦ hgs g (List.mem_reverse.mp hg)
  have hmap_rev :
      Circuit.ofCodes Wtot gs.reverse = (Circuit.ofCodes Wsub gs.reverse).mapWires eSub := by
    conv_lhs => rw [← List.map_id'' GateCode.shift_zero gs.reverse]
    exact Circuit.ofCodes_map_shift hsub hgs_rev
  have hU_symm (w : Qubits Wsub) :
      Circuit.eval (Circuit.ofCodes Wsub gs.reverse) w = U.symm w := by
    have h := Circuit.eval_ofCodes_reverse hgs (U.symm w)
    simpa [U] using h
  let copyGs : List GateCode := (List.range len).map fun i ↦ (false, recBase + i, [outBase + i])
  have hcopy_cl : IsClassical Wtot copyGs := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  have hcopy_eval (Ψ : Qubits Wsub) :
      Circuit.eval (Circuit.ofCodes Wtot copyGs) (embedState eSub aux Ψ) =
        ∑ v : Fin len → Bool,
          embedState eSub (glue eRec v aux)
            (projOutcomes (fun y ↦ ∀ i : Fin len, y ⟨outBase + i.val, by omega⟩ = v i) Ψ) := by
    have hket (z : Fin Wsub → Bool) :
        Circuit.eval (Circuit.ofCodes Wtot copyGs) (embedState eSub aux (ket z)) =
          ∑ v : Fin len → Bool,
            embedState eSub (glue eRec v aux)
              (projOutcomes (fun y ↦ ∀ i : Fin len, y ⟨outBase + i.val, by omega⟩ = v i)
                (ket z)) := by
      let v₀ : Fin len → Bool := fun i ↦ z ⟨outBase + i.val, by omega⟩
      rw [sum_eq_single v₀ (fun v _ hne ↦ ?_) (by simp)]
      · rw [embedState_ket, Circuit.eval_ofCodes_ket hcopy_cl,
          projOutcomes_ket, ite_eq_left (fun _ ↦ rfl), embedState_ket]
        congr 1
        refine funext_readBit fun c ↦ ?_
        have hlt : ∀ g ∈ copyGs, target g < Wtot := by
          intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
          have := List.mem_range.mp hi; dsimp; omega
        have hnd : (copyGs.map target).Nodup := by
          rw [List.map_map]
          exact List.nodup_range.map fun i₁ i₂ h ↦ by dsimp at h; omega
        have hread : ∀ g ∈ copyGs, ∀ g' ∈ copyGs, target g ∉ controls g' := by
          intro g hg g' hg'
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
          have := List.mem_range.mp hj
          simp; omega
        by_cases hcr : recBase ≤ c ∧ c < recBase + len
        · have hg_mem : ((false, recBase + (c - recBase), [outBase + (c - recBase)]) : GateCode) ∈
              copyGs :=
            List.mem_map.mpr ⟨c - recBase, List.mem_range.mpr (by omega), rfl⟩
          have hval := readBit_classicalRun_of_mem hlt hnd hread (glue eSub z aux) hg_mem
          simp only [target_mk, show recBase + (c - recBase) = c by omega, controls_mk,
            List.all_cons, List.all_nil, Bool.and_true] at hval
          rw [hval]
          have hnot_sub : ∀ i : Fin Wsub, eSub i ≠ ⟨c, by omega⟩ := by
            intro i hi; have := congrArg Fin.val hi; simp [eSub] at this; omega
          have h1 : readBit (glue eSub z aux) c = false := by
            rw [readBit_of_lt _ (by omega), glue_of_not eSub _ _ hnot_sub]
            have hc_eq : (⟨c, by omega⟩ : Fin Wtot) = ⟨recBase + (c - recBase), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hc_eq]
            exact hrec0 ⟨c - recBase, by omega⟩
          have h2 : readBit (glue eSub z aux) (outBase + (c - recBase)) =
              z ⟨outBase + (c - recBase), by omega⟩ := by
            rw [readBit_of_lt _ (by omega)]
            have he : (⟨outBase + (c - recBase), by omega⟩ : Fin Wtot) =
                eSub ⟨outBase + (c - recBase), by omega⟩ := Fin.ext (by simp [eSub])
            rw [he, glue_apply_emb]
          have h3 : readBit (glue eSub z (glue eRec v₀ aux)) c =
              z ⟨outBase + (c - recBase), by omega⟩ := by
            rw [readBit_of_lt _ (by omega), glue_of_not eSub _ _ hnot_sub]
            have hr : (⟨c, by omega⟩ : Fin Wtot) = eRec ⟨c - recBase, by omega⟩ :=
              Fin.ext (by simp [eRec]; omega)
            rw [hr, glue_apply_emb]
          rw [h1, h2, Bool.false_xor, h3]
        · rw [readBit_classicalRun_of_forall_ne (fun g hg h ↦ by
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
            have := List.mem_range.mp hi; dsimp at h; omega)]
          by_cases hc_lt : c < Wtot
          · rw [readBit_of_lt _ hc_lt, readBit_of_lt _ hc_lt]
            by_cases hc_sub : c < Wsub
            · have he : (⟨c, hc_lt⟩ : Fin Wtot) = eSub ⟨c, hc_sub⟩ := Fin.ext (by simp [eSub])
              rw [he, glue_apply_emb, glue_apply_emb]
            · have hnot_sub : ∀ i : Fin Wsub, eSub i ≠ ⟨c, hc_lt⟩ := by
                intro i hi; have := congrArg Fin.val hi; simp [eSub] at this; omega
              have hnot_rec : ∀ i : Fin len, eRec i ≠ ⟨c, hc_lt⟩ := by
                intro i hi; have := congrArg Fin.val hi; simp [eRec] at this; omega
              rw [glue_of_not eSub _ _ hnot_sub, glue_of_not eSub _ _ hnot_sub,
                glue_of_not eRec _ _ hnot_rec]
          · rw [readBit_of_le _ (not_lt.mp hc_lt), readBit_of_le _ (not_lt.mp hc_lt)]
      · have hnot : ¬ (∀ i : Fin len, z ⟨outBase + i.val, by omega⟩ = v i) :=
          fun h ↦ hne (funext fun i ↦ (h i).symm)
        rw [projOutcomes_ket, ite_eq_right hnot, map_zero]
    rw [← sum_smul_ket Ψ]
    simp only [map_sum, map_smul, hket, smul_sum]
    rw [sum_comm]
  rw [recordBitsAndUncomputeCodes, Circuit.ofCodes_append, Circuit.ofCodes_append,
    Quantum.Circuit.eval_append, Quantum.Circuit.eval_append, hmap_gs,
    Circuit.eval_mapWires_embedState]
  change Circuit.eval (Circuit.ofCodes Wtot gs.reverse)
      (Circuit.eval (Circuit.ofCodes Wtot copyGs) (embedState eSub aux (U Φ))) = _
  rw [hcopy_eval (U Φ), map_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [hmap_rev, Circuit.eval_mapWires_embedState, hU_symm]
  rfl

/-! ### 3. Wire relabeling and clean uncomputed reversible compilation -/

/-- Relabel all target and control wire indices of a `GateCode` by `f : ℕ → ℕ`. -/
def relabelGate (f : ℕ → ℕ) : GateCode → GateCode
  | (h, t, cs) => (h, f t, cs.map f)

@[simp]
theorem relabelGate_fst (f : ℕ → ℕ) (g : GateCode) : (relabelGate f g).1 = g.1 := by
  obtain ⟨_, _, _⟩ := g; rfl

@[simp]
theorem relabelGate_target (f : ℕ → ℕ) (g : GateCode) :
    target (relabelGate f g) = f (target g) := by
  obtain ⟨_, _, _⟩ := g; rfl

@[simp]
theorem relabelGate_controls (f : ℕ → ℕ) (g : GateCode) :
    controls (relabelGate f g) = (controls g).map f := by
  obtain ⟨_, _, _⟩ := g; rfl

/-- Relabeling a well-formed gate along a map that is injective and bounded on `< W₁` produces a
well-formed gate on `W₂`. -/
theorem wellFormed_relabelGate {W₁ W₂ : ℕ} {f : ℕ → ℕ}
    (hf_lt : ∀ w < W₁, f w < W₂)
    (hf_inj : ∀ w₁ < W₁, ∀ w₂ < W₁, f w₁ = f w₂ → w₁ = w₂)
    {g : GateCode} (hg : WellFormed W₁ g) :
    WellFormed W₂ (relabelGate f g) := by
  obtain ⟨_ | _, t, cs⟩ := g
  · obtain ⟨hlen, hnd, hlt⟩ := hg
    refine ⟨by simpa using hlen, ?_, ?_⟩
    · change ((t :: cs).map f).Nodup
      exact hnd.map_on fun a ha b hb hab ↦ hf_inj a (hlt a ha) b (hlt b hb) hab
    · intro w hw
      simp only [List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨u, hu, rfl⟩
      · exact hf_lt t (hlt t (List.mem_cons_self ..))
      · exact hf_lt u (hlt u (List.mem_cons_of_mem _ hu))
  · obtain ⟨ht, hcs⟩ := hg
    exact ⟨hf_lt t ht, by simp [hcs]⟩

theorem isClassical_map_relabelGate {W₁ W₂ : ℕ} {f : ℕ → ℕ}
    (hf_lt : ∀ w < W₁, f w < W₂)
    (hf_inj : ∀ w₁ < W₁, ∀ w₂ < W₁, f w₁ = f w₂ → w₁ = w₂)
    {gs : List GateCode} (hgs : IsClassical W₁ gs) :
    IsClassical W₂ (gs.map (relabelGate f)) := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  exact ⟨(hgs g₀ hg₀).1, wellFormed_relabelGate hf_lt hf_inj (hgs g₀ hg₀).2⟩

/-- Classical execution commutes with injective wire relabeling `e : Fin W₁ ↪ Fin W₂`. -/
theorem classicalRun_map_relabelGate {W₁ W₂ : ℕ} (e : Fin W₁ ↪ Fin W₂) {f : ℕ → ℕ}
    (hf : ∀ i : Fin W₁, f i.val = (e i).val)
    {gs : List GateCode} (hgs : IsClassical W₁ gs)
    (X : Fin W₁ → Bool) (aux : Fin W₂ → Bool) :
    classicalRun (gs.map (relabelGate f)) (glue e X aux) =
      glue e (classicalRun gs X) aux := by
  have hstep (g : GateCode) (hg : g.1 = false ∧ WellFormed W₁ g)
      (Y : Fin W₁ → Bool) :
      classicalStep (relabelGate f g) (glue e Y aux) =
        glue e (classicalStep g Y) aux := by
    obtain ⟨h1, hwf⟩ := hg
    obtain ⟨_ | _, t, cs⟩ := g
    · obtain ⟨_, _, hlt⟩ := hwf
      have ht : t < W₁ := hlt t (List.mem_cons_self ..)
      have hcs : ∀ c ∈ cs, c < W₁ := fun c hc ↦ hlt c (List.mem_cons_of_mem _ hc)
      have hall :
          (cs.map f).all (readBit (glue e Y aux)) = cs.all (readBit Y) := by
        rw [List.all_map, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall_congr' fun c ↦ imp_congr_right fun hc ↦ ?_
        have hclt : c < W₁ := hcs c hc
        dsimp only [Function.comp_apply]
        rw [hf ⟨c, hclt⟩, readBit_of_lt _ (e ⟨c, hclt⟩).2, glue_apply_emb, readBit_of_lt _ hclt]
      refine funext_readBit fun w ↦ ?_
      rw [readBit_classicalStep, relabelGate_target, relabelGate_controls, hall]
      by_cases hwe : ∃ i : Fin W₁, (e i).val = w
      · obtain ⟨i, rfl⟩ := hwe
        rw [readBit_of_lt _ (e i).2, glue_apply_emb, readBit_of_lt _ (e i).2, glue_apply_emb,
          ← readBit_fin (classicalStep (false, t, cs) Y) i, readBit_classicalStep]
        have hft : f t = (e ⟨t, ht⟩).val := hf ⟨t, ht⟩
        have hiff : ((e i).val = f t ∧ f t < W₂) ↔ (i.val = t ∧ t < W₁) := by
          rw [hft]
          refine ⟨fun ⟨heq, _⟩ ↦ ⟨?_, ht⟩, fun ⟨heq, _⟩ ↦ ⟨?_, (e ⟨t, ht⟩).2⟩⟩
          · have : i = ⟨t, ht⟩ := e.injective (Fin.ext heq)
            exact congrArg Fin.val this
          · have : i = ⟨t, ht⟩ := Fin.ext heq
            rw [this]
        simp only [target_mk, controls_mk, hiff]
        rw [readBit_fin Y i]
      · push Not at hwe
        have hne_ft : w ≠ f t := by
          rw [hf ⟨t, ht⟩]; exact Ne.symm (hwe ⟨t, ht⟩)
        simp only [hne_ft, false_and, decide_false, Bool.false_and, Bool.xor_false]
        by_cases hw : w < W₂
        · rw [readBit_of_lt _ hw, readBit_of_lt _ hw,
            glue_of_not e _ _ (fun i hi ↦ hwe i (congrArg Fin.val hi)),
            glue_of_not e _ _ (fun i hi ↦ hwe i (congrArg Fin.val hi))]
        · rw [readBit_of_le _ (not_lt.mp hw), readBit_of_le _ (not_lt.mp hw)]
    · cases h1
  induction gs generalizing X with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨hg, htail⟩ := IsClassical.cons.mp hgs
    rw [List.map_cons, classicalRun_cons, classicalRun_cons, hstep g hg X, ih htail]

/-- **Wire-relabeling bridge for `Circuit.ofCodes`**: mapping well-formed gate codes by
`relabelGate f` where `f` agrees with an injective wire embedding `e : Fin W₁ ↪ Fin W₂` produces
the `mapWires e` circuit. -/
theorem ofCodes_map_relabelGate {W₁ W₂ : ℕ} (e : Fin W₁ ↪ Fin W₂) {f : ℕ → ℕ}
    (hf : ∀ i : Fin W₁, f i.val = (e i).val)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, WellFormed W₁ g) :
    Circuit.ofCodes W₂ (gs.map (relabelGate f)) = (Circuit.ofCodes W₁ gs).mapWires e := by
  have key {k : ℕ} (U : Gate k) (A : Fin k ↪ Fin W₁) (A' : Fin k ↪ Fin W₂)
      (hA : ∀ i, (A' i : ℕ) = (e (A i) : ℕ)) :
      (⟨k, U, A'⟩ : PlacedGate W₂) = PlacedGate.mapWires e ⟨k, U, A⟩ := by
    simp only [PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
    exact Function.Embedding.ext fun i ↦ Fin.ext (hA i)
  have hsingle (g : GateCode) (hg : WellFormed W₁ g) :
      toPlacedGate? W₂ (relabelGate f g) = (toPlacedGate? W₁ g).map (PlacedGate.mapWires e) := by
    have hinj {a b : ℕ} (ha : a < W₁) (hb : b < W₁) (hne : a ≠ b) : f a ≠ f b := by
      rw [hf ⟨a, ha⟩, hf ⟨b, hb⟩]
      exact fun h ↦ hne (congrArg Fin.val (e.injective (Fin.ext h)))
    have hlt {a : ℕ} (ha : a < W₁) : f a < W₂ := by
      rw [hf ⟨a, ha⟩]; exact (e ⟨a, ha⟩).2
    match g, hg with
    | (true, t, []), hg =>
      have ht : t < W₁ := hg.1
      simp only [relabelGate, toPlacedGate?, ht, ↓reduceDIte, hlt ht, Option.map_some,
        List.map_nil, Option.some.injEq]
      exact key _ _ _ fun i ↦ by fin_cases i; exact hf ⟨t, ht⟩
    | (true, _, _ :: _), hg => exact absurd hg.2 (List.cons_ne_nil _ _)
    | (false, t, []), hg =>
      have ht : t < W₁ := hg.2.2 t (List.mem_cons_self ..)
      simp only [relabelGate, toPlacedGate?, ht, ↓reduceDIte, hlt ht, Option.map_some,
        List.map_nil, Option.some.injEq]
      exact key _ _ _ fun i ↦ by fin_cases i; exact hf ⟨t, ht⟩
    | (false, t, [c]), hg =>
      obtain ⟨-, hnd, hlt'⟩ := hg
      have ht : t < W₁ := hlt' t (by simp)
      have hc : c < W₁ := hlt' c (by simp)
      have hct : c ≠ t := by simp only [List.nodup_cons, List.mem_singleton] at hnd; omega
      simp only [relabelGate, toPlacedGate?, List.map_cons, List.map_nil,
        dite_eq_left (show c < W₁ ∧ t < W₁ ∧ c ≠ t from ⟨hc, ht, hct⟩),
        dite_eq_left (show f c < W₂ ∧ f t < W₂ ∧ f c ≠ f t from ⟨hlt hc, hlt ht, hinj hc ht hct⟩),
        Option.map_some, Option.some.injEq]
      exact key _ _ _ fun i ↦ by fin_cases i <;> [exact hf ⟨c, hc⟩; exact hf ⟨t, ht⟩]
    | (false, t, [c₁, c₂]), hg =>
      obtain ⟨-, hnd, hlt'⟩ := hg
      have ht : t < W₁ := hlt' t (by simp)
      have hc₁ : c₁ < W₁ := hlt' c₁ (by simp)
      have hc₂ : c₂ < W₁ := hlt' c₂ (by simp)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true] at hnd
      have h12 : c₁ ≠ c₂ := by omega
      have h1t : c₁ ≠ t := by omega
      have h2t : c₂ ≠ t := by omega
      simp only [relabelGate, toPlacedGate?, List.map_cons, List.map_nil,
        dite_eq_left (show c₁ < W₁ ∧ c₂ < W₁ ∧ t < W₁ ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t from
          ⟨hc₁, hc₂, ht, h12, h1t, h2t⟩),
        dite_eq_left (show f c₁ < W₂ ∧ f c₂ < W₂ ∧ f t < W₂ ∧ f c₁ ≠ f c₂ ∧ f c₁ ≠ f t ∧
            f c₂ ≠ f t from
          ⟨hlt hc₁, hlt hc₂, hlt ht, hinj hc₁ hc₂ h12, hinj hc₁ ht h1t, hinj hc₂ ht h2t⟩),
        Option.map_some, Option.some.injEq]
      exact key _ _ _ fun i ↦ by
        fin_cases i <;> [exact hf ⟨c₁, hc₁⟩; exact hf ⟨c₂, hc₂⟩; exact hf ⟨t, ht⟩]
    | (false, _, _ :: _ :: _ :: _), hg => exact absurd hg.1 (by simp)
  simp only [Circuit.ofCodes, Circuit.mapWires, List.filterMap_map, List.map_filterMap]
  exact List.filterMap_congr fun g hg ↦ hsingle g (hgs g hg)

theorem computableInPolyTime_relabelGate {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ → ℕ}
    (hf : ComputableInPolyTime (fun q : γ × ℕ ↦ f q.1 q.2) (encPair enc encUnary) encUnary) :
    ComputableInPolyTime (fun q : γ × GateCode ↦ relabelGate (f q.1) q.2)
      (encPair enc encGateCode) encGateCode := by
  unfold relabelGate
  have hcs : ComputableInPolyTime (fun q : γ × GateCode ↦ q.2.2.2.map (f q.1))
      (encPair enc encGateCode) (encList encUnary) := by
    have hlist : ComputableInPolyTime (fun q : γ × GateCode ↦ q.2.2.2)
        (encPair enc encGateCode) (encList encUnary) := by fun_prop
    exact ComputableInPolyTime.mapWithInput hlist
      (hf.comp ((ComputableInPolyTime.fst (encPair enc encGateCode) encUnary).fst'.prod
        (ComputableInPolyTime.snd (encPair enc encGateCode) encUnary)))
  have ht : ComputableInPolyTime (fun q : γ × GateCode ↦ f q.1 q.2.2.1)
      (encPair enc encGateCode) encUnary :=
    hf.comp ((ComputableInPolyTime.fst enc encGateCode).prod (by fun_prop))
  have hb : ComputableInPolyTime (fun q : γ × GateCode ↦ q.2.1)
      (encPair enc encGateCode) Turing.MultiTapeTM.encBool := by fun_prop
  exact hb.prod (ht.prod hcs)

/-- **Clean uncomputed reversible realization** of a De Morgan circuit code `(gates, outputs)` on
`n` inputs: compute `gates` into `n .. n + gates.length - 1`, XOR `outputs` into
`n + gates.length + 1 ..`, then uncompute `gates.reverse`. -/
def cleanRevCodes (n : ℕ) (code : List (Op × List ℕ) × List ℕ) : List GateCode :=
  Reversible.codes n (Reversible.samplerZero n code) code.1 ++
    Reversible.outputCopyCodes (Reversible.samplerZero n code)
      (Reversible.samplerOutputStart n code) code.2 ++
    (Reversible.codes n (Reversible.samplerZero n code) code.1).reverse

theorem le_target_of_mem_cleanRevCodes {n : ℕ} {code : List (Op × List ℕ) × List ℕ}
    {g : GateCode} (hg : g ∈ cleanRevCodes n code) : n ≤ target g := by
  simp only [cleanRevCodes, List.mem_append, List.mem_reverse] at hg
  have hcodes (g' : GateCode)
      (hg' : g' ∈ Reversible.codes n (Reversible.samplerZero n code) code.1) :
      n ≤ target g' := by
    simp only [Reversible.codes, List.mem_flatMap] at hg'
    obtain ⟨⟨⟨op, args⟩, j⟩, -, hg'⟩ := hg'
    cases op <;> simp only [Reversible.gateCodes] at hg' <;> (try split_ifs at hg') <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg' <;>
      rcases hg' with rfl | rfl | rfl <;> simp
  rcases hg with (hg | hg) | hg
  · exact hcodes g hg
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hg
    simp only [target_mk, Reversible.samplerOutputStart, Reversible.samplerZero]; omega
  · exact hcodes g hg

theorem isClassical_cleanRevCodes (n : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    IsClassical (Reversible.samplerWidth n code) (cleanRevCodes n code) := by
  have h1 := Reversible.isClassical_codes (W := Reversible.samplerWidth n code)
    (n := n) (z := Reversible.samplerZero n code) (gates := code.1) le_rfl
    (by dsimp only [Reversible.samplerWidth, Reversible.samplerOutputStart,
          Reversible.samplerZero]; omega)
  have h2 := Reversible.isClassical_outputCopyCodes (W := Reversible.samplerWidth n code)
    (z := Reversible.samplerZero n code) (base := Reversible.samplerOutputStart n code)
    (outputs := code.2) (by dsimp only [Reversible.samplerOutputStart]; omega) le_rfl
  have h1rev : IsClassical (Reversible.samplerWidth n code)
      (Reversible.codes n (Reversible.samplerZero n code) code.1).reverse :=
    fun g hg ↦ h1 g (List.mem_reverse.mp hg)
  exact IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨h1, h2⟩, h1rev⟩

/-- Polynomial-time computability of `cleanRevCodes`. -/
theorem computableInPolyTime_cleanRevCodes {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {code : γ → List (Op × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hcode : ComputableInPolyTime code enc encCode) :
    ComputableInPolyTime (fun c ↦ cleanRevCodes (n c) (code c)) enc (encList encGateCode) := by
  have hz : ComputableInPolyTime (fun c ↦ Reversible.samplerZero (n c) (code c)) enc encUnary := by
    unfold Reversible.samplerZero; fun_prop
  have houtStart :
      ComputableInPolyTime (fun c ↦ Reversible.samplerOutputStart (n c) (code c)) enc encUnary := by
    unfold Reversible.samplerOutputStart; fun_prop
  have hcodes := Reversible.computableInPolyTime_codes hn hz (gates := fun c ↦ (code c).1)
    (by fun_prop)
  have hcopy := Reversible.computableInPolyTime_outputCopyCodes hz houtStart
    (outputs := fun c ↦ (code c).2) (by fun_prop)
  unfold cleanRevCodes
  fun_prop

/-- **Exact clean-uncomputation semantics of `cleanRevCodes`**: on any basis state `X` on
`Reversible.samplerWidth n code` qubits whose scratch wires `n .. n + code.1.length` are `false`,
`cleanRevCodes n code` leaves all wires `< samplerOutputStart` unchanged (restoring all scratch
wires to `false`) and XORs each output wire `j < code.2.length` with
`evalOutput (List.ofFn (fun i : Fin n ↦ X ⟨i, _⟩)) code.1 (code.2.getD j 0)`. -/
theorem readBit_classicalRun_cleanRevCodes {n : ℕ} (code : List (Op × List ℕ) × List ℕ)
    (X : Fin (Reversible.samplerWidth n code) → Bool)
    (hscr : ∀ w, n ≤ w → w ≤ Reversible.samplerZero n code → readBit X w = false) (p : ℕ) :
    let outStart := Reversible.samplerOutputStart n code
    let xs : List Bool := List.ofFn fun i : Fin n ↦ readBit X i.val
    readBit (classicalRun (cleanRevCodes n code) X) p =
      if outStart ≤ p ∧ p < outStart + code.2.length then
        readBit X p ^^ evalOutput xs code.1 (code.2.getD (p - outStart) 0)
      else readBit X p := by
  intro outStart xs
  let z := Reversible.samplerZero n code
  let W := Reversible.samplerWidth n code
  have hz_lt : z < W := by
    dsimp only [W, z, Reversible.samplerWidth, Reversible.samplerOutputStart,
      Reversible.samplerZero]; omega
  have houtStart_eq : outStart = z + 1 := rfl
  have hW_eq : W = outStart + code.2.length := rfl
  have hcl_codes : IsClassical W (Reversible.codes n z code.1) :=
    Reversible.isClassical_codes le_rfl hz_lt
  have hcl_copy : IsClassical W (Reversible.outputCopyCodes z outStart code.2) :=
    Reversible.isClassical_outputCopyCodes (by omega) le_rfl
  have hcodes_lt : ∀ g ∈ Reversible.codes n z code.1,
      target g < z ∧ ∀ c ∈ controls g, c ≤ z := by
    intro g hg
    simp only [Reversible.codes, List.mem_flatMap] at hg
    obtain ⟨⟨⟨op, args⟩, j⟩, hmem, hg⟩ := hg
    have hj_lt : j < code.1.length := by
      simpa only [Nat.zero_add] using (List.mem_zipIdx hmem).2.1
    have htz : n + j < z := by dsimp [z, Reversible.samplerZero]; omega
    have harg (i : ℕ) : Reversible.argQubit z (n + j) args i ≤ z := by
      rcases Reversible.argQubit_lt_or_eq z (n + j) args i with h | h <;> omega
    cases op <;> simp only [Reversible.gateCodes] at hg <;> (try split_ifs at hg) <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      rcases hg with rfl | rfl | rfl <;>
      refine ⟨htz, fun c hc ↦ ?_⟩ <;>
      simp only [controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
      rcases hc with rfl | rfl <;> exact harg _
  have hout_le : 0 + outStart ≤ W := by omega
  let eLow : Fin outStart ↪ Fin W := blockEmb 0 hout_le
  let X_low : Fin outStart → Bool := fun i ↦ readBit X i.val
  have hX_split : X = glue eLow X_low X := by
    funext q
    by_cases hq : q.val < outStart
    · have he : q = eLow ⟨q.val, hq⟩ := Fin.ext (by simp [eLow])
      rw [he, glue_apply_emb]; dsimp [X_low]; exact (readBit_fin X _).symm
    · rw [glue_of_not eLow _ _ fun i hi ↦ hq (by
        have := congrArg Fin.val hi; simp [eLow] at this; omega)]
  have hcodes_Wlow : IsClassical outStart (Reversible.codes n z code.1) :=
    Reversible.isClassical_codes le_rfl (by omega)
  have hY₁_eq :
      classicalRun (Reversible.codes n z code.1) X =
        glue eLow (classicalRun (Reversible.codes n z code.1) X_low) X := by
    conv_lhs => rw [hX_split]
    have hmap := classicalRun_map_relabelGate eLow (f := id)
      (fun i ↦ by simp [eLow]) hcodes_Wlow X_low X
    have hrel : (Reversible.codes n z code.1).map (relabelGate id) =
        Reversible.codes n z code.1 := by
      refine List.map_id'' (fun g ↦ ?_) _
      obtain ⟨_, _, _⟩ := g; simp [relabelGate]
    rwa [hrel] at hmap
  have hY₁_low (w : ℕ) (hw : w ≤ z) :
      readBit (classicalRun (Reversible.codes n z code.1) X) w =
        (evalCode interpretation false xs code.1).getD w false := by
    rw [hY₁_eq, readBit_of_lt _ (by omega)]
    have he : (⟨w, by omega⟩ : Fin W) = eLow ⟨w, by omega⟩ := Fin.ext (by simp [eLow])
    rw [he, glue_apply_emb,
      ← readBit_fin (classicalRun (Reversible.codes n z code.1) X_low) ⟨w, by omega⟩]
    refine Reversible.readBit_classicalRun_codes (W := outStart) (n := n) (z := z)
      (gates := code.1) le_rfl (by omega) (by simp [xs]) (fun q ↦ ?_) w
    by_cases hqn : q < n
    · rw [readBit_of_lt _ (by dsimp only [outStart, z, Reversible.samplerOutputStart,
        Reversible.samplerZero]; omega)]
      dsimp [X_low, xs]
      simp [List.getD_eq_getElem?_getD, hqn]
    · by_cases hqz : q ≤ z
      · rw [readBit_of_lt _ (by omega)]; dsimp [X_low]
        rw [hscr q (not_lt.mp hqn) hqz, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp [xs]; omega)]; rfl
      · rw [readBit_of_le _ (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp [xs]; omega)]; rfl
  set Y₁ := classicalRun (Reversible.codes n z code.1) X
  set Y₂ := classicalRun (Reversible.outputCopyCodes z outStart code.2) Y₁
  have hcopy_lt : ∀ g ∈ Reversible.outputCopyCodes z outStart code.2, target g < W := by
    intro g hg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
    have := (List.mem_zipIdx hq).2.1
    dsimp; omega
  have hcopy_nd : ((Reversible.outputCopyCodes z outStart code.2).map target).Nodup := by
    have hmap :
        (Reversible.outputCopyCodes z outStart code.2).map target =
          (List.range code.2.length).map (outStart + ·) := by
      apply List.ext_getElem (by simp [Reversible.outputCopyCodes])
      intro i hi1 hi2
      simp [Reversible.outputCopyCodes]
    rw [hmap]
    exact List.nodup_range.map fun _ _ h ↦ by omega
  have hcopy_read :
      ∀ g ∈ Reversible.outputCopyCodes z outStart code.2,
        ∀ g' ∈ Reversible.outputCopyCodes z outStart code.2, target g ∉ controls g' := by
    intro g hg g' hg'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg'
    have hq_le : Reversible.outQubit z q.1 ≤ z := by unfold Reversible.outQubit; omega
    simp only [target_mk, controls_mk, List.mem_singleton]
    omega
  have hY₂_out (j : ℕ) (hj : j < code.2.length) :
      readBit Y₂ (outStart + j) =
        (readBit X (outStart + j) ^^ evalOutput xs code.1 (code.2.getD j 0)) := by
    have hmem_zip : (code.2[j], j) ∈ code.2.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp [hj]
    have hg_mem : ((false, outStart + j, [Reversible.outQubit z code.2[j]]) : GateCode) ∈
        Reversible.outputCopyCodes z outStart code.2 :=
      List.mem_map.mpr ⟨(code.2[j], j), hmem_zip, rfl⟩
    have hval := readBit_classicalRun_of_mem hcopy_lt hcopy_nd hcopy_read Y₁ hg_mem
    simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true] at hval
    have hY₁_hi : readBit Y₁ (outStart + j) = readBit X (outStart + j) := by
      rw [hY₁_eq, readBit_of_lt _ (by omega), readBit_of_lt _ (by omega),
        glue_of_not eLow _ _ fun i hi ↦ by
          have := i.2; have := congrArg Fin.val hi; simp [eLow] at this; omega]
    have hY₁_src : readBit Y₁ (Reversible.outQubit z code.2[j]) =
        evalOutput xs code.1 (code.2.getD j 0) := by
      have hout_le_z : Reversible.outQubit z code.2[j] ≤ z := by
        unfold Reversible.outQubit; omega
      have hgetj : code.2.getD j 0 = code.2[j] := by
        simp [List.getD_eq_getElem?_getD, hj]
      rw [hY₁_low _ hout_le_z, evalOutput, hgetj]
      unfold Reversible.outQubit
      have hlen : (evalCode interpretation false xs code.1).length = z := by
        simp [xs, z, Reversible.samplerZero]
      rcases le_or_gt z code.2[j] with hle | hlt
      · rw [min_eq_left hle, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      · rw [min_eq_right hlt.le]
    rw [hval, hY₁_hi, hY₁_src]
  have hY₂_low (i : Fin outStart) :
      Y₂ (eLow i) = (classicalRun (Reversible.codes n z code.1) X_low) i := by
    rw [← readBit_fin Y₂ (eLow i)]
    have hne : ∀ g ∈ Reversible.outputCopyCodes z outStart code.2, target g ≠ (eLow i).val := by
      intro g hg
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
      have := i.2; simp [eLow]; omega
    rw [readBit_classicalRun_of_forall_ne hne Y₁, readBit_fin, hY₁_eq, glue_apply_emb]
  have hY₂_split : Y₂ = glue eLow (classicalRun (Reversible.codes n z code.1) X_low) Y₂ := by
    funext q
    by_cases hq : q.val < outStart
    · have he : q = eLow ⟨q.val, hq⟩ := Fin.ext (by simp [eLow])
      rw [he, glue_apply_emb, hY₂_low]
    · rw [glue_of_not eLow _ _ fun i hi ↦ hq (by
        have := congrArg Fin.val hi; simp [eLow] at this; omega)]
  have hY₃_eq :
      classicalRun (cleanRevCodes n code) X = glue eLow X_low Y₂ := by
    rw [cleanRevCodes, classicalRun_append, classicalRun_append]
    change classicalRun (Reversible.codes n z code.1).reverse Y₂ = _
    conv_lhs => rw [hY₂_split]
    have hcodes_Wlow_rev : IsClassical outStart (Reversible.codes n z code.1).reverse :=
      fun g hg ↦ hcodes_Wlow g (List.mem_reverse.mp hg)
    have hmap := classicalRun_map_relabelGate eLow (f := id) (fun i ↦ by simp [eLow])
      hcodes_Wlow_rev (classicalRun (Reversible.codes n z code.1) X_low) Y₂
    have hrel : (Reversible.codes n z code.1).reverse.map (relabelGate id) =
        (Reversible.codes n z code.1).reverse := by
      refine List.map_id'' (fun g ↦ ?_) _
      obtain ⟨_, _, _⟩ := g; simp [relabelGate]
    rw [hrel] at hmap
    rw [hmap, ← classicalUnrun_eq_classicalRun_reverse, classicalUnrun_classicalRun hcodes_Wlow]
  rw [hY₃_eq]
  split_ifs with hp
  · have hp_lt : p < W := by omega
    rw [readBit_of_lt _ hp_lt, glue_of_not eLow _ _ fun i hi ↦ by
      have := i.2; have := congrArg Fin.val hi; simp [eLow] at this; omega,
      ← readBit_fin Y₂ ⟨p, hp_lt⟩]
    dsimp only
    have hp_eq : p = outStart + (p - outStart) := by omega
    conv_lhs => rw [hp_eq]
    rw [hY₂_out (p - outStart) (by omega), ← hp_eq]
  · by_cases hp_low : p < outStart
    · rw [readBit_of_lt _ (by omega)]
      have he : (⟨p, by omega⟩ : Fin W) = eLow ⟨p, hp_low⟩ := Fin.ext (by simp [eLow])
      rw [he, glue_apply_emb]
    · have hp_ge : W ≤ p := by omega
      rw [readBit_of_le _ hp_ge, readBit_of_le _ hp_ge]

/-- **Uniform polynomial-time clean reversible compilation**: any polynomial-time bitstring
function family `F : α × List Bool → List Bool` with polynomial-time unary input/output widths
`nIn, nOut` compiles to a polynomial-time uniform clean classical circuit family `(revW, revGs)`
with `nIn a + nOut a ≤ revW a` whose execution XORs `(F (a, x)).getD j false` into output wires
`outStart a + j` while preserving inputs and restoring all scratch wires `nIn a .. outStart a - 1`
to `false`. -/
theorem exists_cleanReversibleFamily {α : Type} {enc : α ↪ List Bool}
    {nIn nOut : α → ℕ} {F : α × List Bool → List Bool}
    (hnIn : ComputableInPolyTime nIn enc encUnary)
    (hnOut : ComputableInPolyTime nOut enc encUnary)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits) :
    ∃ (outStart revW : α → ℕ) (revGs : α → List GateCode),
      ComputableInPolyTime outStart enc encUnary ∧
      ComputableInPolyTime revW enc encUnary ∧
      ComputableInPolyTime revGs enc (encList encGateCode) ∧
      (∀ a, nIn a < outStart a ∧ revW a = outStart a + nOut a) ∧
      (∀ a, IsClassical (revW a) (revGs a)) ∧
      (∀ a, ∀ g ∈ revGs a, nIn a ≤ target g) ∧
      ∀ (a : α) (X : Fin (revW a) → Bool),
        (∀ w, nIn a ≤ w → w < outStart a → readBit X w = false) →
        let xs : List Bool := List.ofFn fun i : Fin (nIn a) ↦ readBit X i.val
        ∀ p : ℕ,
          readBit (classicalRun (revGs a) X) p =
            if outStart a ≤ p ∧ p < outStart a + nOut a then
              readBit X p ^^ (F (a, xs)).getD (p - outStart a) false
            else readBit X p := by
  obtain ⟨cs, hcode, hsem⟩ := CircuitValue.exists_uniformCircuitFamily hnIn hnOut hF
  refine ⟨fun a ↦ Reversible.samplerOutputStart (nIn a) (cs a).code,
    fun a ↦ Reversible.samplerWidth (nIn a) (cs a).code,
    fun a ↦ cleanRevCodes (nIn a) (cs a).code,
    ?_, ?_, computableInPolyTime_cleanRevCodes hnIn hcode, ?_,
    fun a ↦ isClassical_cleanRevCodes (nIn a) (cs a).code,
    fun a _ hg ↦ le_target_of_mem_cleanRevCodes hg, fun a X hscr p ↦ ?_⟩
  · unfold Reversible.samplerOutputStart Reversible.samplerZero; fun_prop
  · unfold Reversible.samplerWidth Reversible.samplerOutputStart Reversible.samplerZero; fun_prop
  · intro a
    have hlen : (cs a).code.2.length = nOut a := by simp [Circuit.code]
    refine ⟨by dsimp only [Reversible.samplerOutputStart, Reversible.samplerZero]; omega, ?_⟩
    simp [Reversible.samplerWidth, hlen]
  · have hlen : (cs a).code.2.length = nOut a := by simp [Circuit.code]
    have hrun := readBit_classicalRun_cleanRevCodes (n := nIn a) (cs a).code X
      (fun w h1 h2 ↦ hscr w h1 (by dsimp only [Reversible.samplerOutputStart]; omega)) p
    rw [hlen] at hrun
    rw [hrun]
    dsimp only
    split_ifs with hp
    · congr 1
      let xFin : Fin (nIn a) → Bool := fun i ↦ readBit X i.val
      let jFin : Fin (nOut a) := ⟨p - Reversible.samplerOutputStart (nIn a) (cs a).code, by omega⟩
      have heval := hsem a xFin jFin
      rw [Circuit.eval_eq_evalOutput] at heval
      have hget : (cs a).code.2.getD jFin.val 0 = ((cs a).outputs jFin).toNat := by
        simp [Circuit.code, List.getD_eq_getElem?_getD]
      rw [hget]
      exact heval
    · rfl

/-! ### 4. Controlled Fredkin block swaps -/

/-- Three-gate classical Fredkin (CSWAP) decomposition swapping wires `a` and `b` controlled on
`ctrl`: `CNOT(b → a)`, `Toffoli(ctrl, a → b)`, `CNOT(b → a)`. -/
def fredkinSwapCodes (ctrl a b : ℕ) : List GateCode :=
  [(false, a, [b]), (false, b, [ctrl, a]), (false, a, [b])]

/-- Classically controlled swap of two contiguous `len`-qubit registers starting at `baseA` and
`baseB`, controlled on wire `ctrl`. -/
def fredkinBlockCodes (ctrl baseA baseB len : ℕ) : List GateCode :=
  (List.range len).flatMap fun i ↦ fredkinSwapCodes ctrl (baseA + i) (baseB + i)

theorem isClassical_fredkinBlockCodes {W ctrl baseA baseB len : ℕ}
    (hctrl : ctrl < W) (hA : baseA + len ≤ W) (hB : baseB + len ≤ W)
    (hdisjAB : baseA + len ≤ baseB ∨ baseB + len ≤ baseA)
    (hctrlA : ctrl < baseA ∨ baseA + len ≤ ctrl)
    (hctrlB : ctrl < baseB ∨ baseB + len ≤ ctrl) :
    IsClassical W (fredkinBlockCodes ctrl baseA baseB len) := by
  refine IsClassical.flatMap fun i hi ↦ ?_
  have hi_lt : i < len := List.mem_range.mp hi
  have h1 : baseA + i ≠ baseB + i := by omega
  have h2 : ctrl ≠ baseA + i := by omega
  have h3 : ctrl ≠ baseB + i := by omega
  simp only [fredkinSwapCodes, IsClassical, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, true_and]
  exact ⟨⟨by simp, by simp; omega, by simp; omega⟩,
    ⟨by simp, by simp; omega, by simp; omega⟩,
    ⟨by simp, by simp; omega, by simp; omega⟩⟩

theorem computableInPolyTime_fredkinBlockCodes {γ : Type} {enc : γ ↪ List Bool}
    {ctrl baseA baseB len : γ → ℕ}
    (hctrl : ComputableInPolyTime ctrl enc encUnary)
    (hA : ComputableInPolyTime baseA enc encUnary)
    (hB : ComputableInPolyTime baseB enc encUnary)
    (hlen : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime (fun c ↦ fredkinBlockCodes (ctrl c) (baseA c) (baseB c) (len c))
      enc (encList encGateCode) := by
  unfold fredkinBlockCodes fredkinSwapCodes
  fun_prop

/-- Exact action of one `fredkinSwapCodes ctrl a b` gate triple on a basis string. -/
theorem readBit_classicalRun_fredkinSwapCodes {W ctrl a b : ℕ}
    (ha : a < W) (hb : b < W) (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b)
    (X : Fin W → Bool) (p : ℕ) :
    readBit (classicalRun (fredkinSwapCodes ctrl a b) X) p =
      if readBit X ctrl then
        if p = a then readBit X b
        else if p = b then readBit X a
        else readBit X p
      else readBit X p := by
  rw [fredkinSwapCodes, classicalRun_cons, classicalRun_cons, classicalRun_cons, classicalRun_nil]
  simp only [readBit_classicalStep, target_mk, controls_mk, List.all_cons, List.all_nil,
    Bool.and_true, ha, hb, and_true, hca, hab.symm,
    decide_false, Bool.false_and, Bool.xor_false, decide_true, Bool.true_and]
  by_cases hpa : p = a
  · subst hpa
    simp only [↓reduceIte, hab, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.xor_false]
    cases readBit X ctrl <;> cases readBit X p <;> cases readBit X b <;> rfl
  · by_cases hpb : p = b
    · subst hpb
      simp only [hpa, ↓reduceIte, decide_true, decide_false, Bool.true_and, Bool.false_and,
        Bool.xor_false]
      cases readBit X ctrl <;> cases readBit X a <;> cases readBit X p <;> rfl
    · simp [hpa, hpb]

/-- Exact action of `fredkinBlockCodes ctrl baseA baseB len` on a basis string: when `readBit X
ctrl = true`, swaps `baseA + i` with `baseB + i` for every `i < len`, leaving all other wires
unchanged; when `readBit X ctrl = false`, acts as the identity. -/
theorem readBit_classicalRun_fredkinBlockCodes {W ctrl baseA baseB len : ℕ}
    (hA : baseA + len ≤ W) (hB : baseB + len ≤ W)
    (hdisjAB : baseA + len ≤ baseB ∨ baseB + len ≤ baseA)
    (hctrlA : ctrl < baseA ∨ baseA + len ≤ ctrl)
    (hctrlB : ctrl < baseB ∨ baseB + len ≤ ctrl)
    (X : Fin W → Bool) (p : ℕ) :
    readBit (classicalRun (fredkinBlockCodes ctrl baseA baseB len) X) p =
      if readBit X ctrl then
        if baseA ≤ p ∧ p < baseA + len then readBit X (baseB + (p - baseA))
        else if baseB ≤ p ∧ p < baseB + len then readBit X (baseA + (p - baseB))
        else readBit X p
      else readBit X p := by
  induction len generalizing p with
  | zero =>
    simp only [fredkinBlockCodes, List.range_zero, List.flatMap_nil, classicalRun_nil, Nat.add_zero,
      show ∀ a : ℕ, ¬ (a ≤ p ∧ p < a) from fun _ h ↦ by omega, ↓reduceIte, ite_self]
  | succ len ih =>
    have hA' : baseA + len ≤ W := by omega
    have hB' : baseB + len ≤ W := by omega
    have hdisj' : baseA + len ≤ baseB ∨ baseB + len ≤ baseA := by omega
    have hctrlA' : ctrl < baseA ∨ baseA + len ≤ ctrl := by omega
    have hctrlB' : ctrl < baseB ∨ baseB + len ≤ ctrl := by omega
    rw [fredkinBlockCodes, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      classicalRun_append]
    set Y := classicalRun (fredkinBlockCodes ctrl baseA baseB len) X
    have hY_ctrl : readBit Y ctrl = readBit X ctrl := by
      have := ih hA' hB' hdisj' hctrlA' hctrlB' ctrl
      simp only [show ¬ (baseA ≤ ctrl ∧ ctrl < baseA + len) by omega,
        show ¬ (baseB ≤ ctrl ∧ ctrl < baseB + len) by omega, ↓reduceIte, ite_self] at this
      exact this
    have hY_Alast : readBit Y (baseA + len) = readBit X (baseA + len) := by
      have := ih hA' hB' hdisj' hctrlA' hctrlB' (baseA + len)
      simp only [show ¬ (baseA ≤ baseA + len ∧ baseA + len < baseA + len) by omega,
        show ¬ (baseB ≤ baseA + len ∧ baseA + len < baseB + len) by omega, ↓reduceIte,
        ite_self] at this
      exact this
    have hY_Blast : readBit Y (baseB + len) = readBit X (baseB + len) := by
      have := ih hA' hB' hdisj' hctrlA' hctrlB' (baseB + len)
      simp only [show ¬ (baseA ≤ baseB + len ∧ baseB + len < baseA + len) by omega,
        show ¬ (baseB ≤ baseB + len ∧ baseB + len < baseB + len) by omega, ↓reduceIte,
        ite_self] at this
      exact this
    change readBit (classicalRun (fredkinSwapCodes ctrl (baseA + len) (baseB + len)) Y) p = _
    rw [readBit_classicalRun_fredkinSwapCodes (by omega) (by omega) (by omega) (by omega)
      (by omega), hY_ctrl, hY_Alast, hY_Blast]
    by_cases hc : readBit X ctrl = true
    · simp only [hc, ↓reduceIte]
      by_cases hpa : p = baseA + len
      · subst hpa
        simp only [↓reduceIte,
          show baseA ≤ baseA + len ∧ baseA + len < baseA + (len + 1) by omega,
          and_self, Nat.add_sub_cancel_left]
      · by_cases hpb : p = baseB + len
        · subst hpb
          simp only [hpa, ↓reduceIte,
            show ¬ (baseA ≤ baseB + len ∧ baseB + len < baseA + (len + 1)) by omega,
            show baseB ≤ baseB + len ∧ baseB + len < baseB + (len + 1) by omega,
            and_self, Nat.add_sub_cancel_left]
        · simp only [hpa, hpb, ↓reduceIte]
          have hprev := ih hA' hB' hdisj' hctrlA' hctrlB' p
          simp only [hc, ↓reduceIte] at hprev
          rw [hprev]
          have hiffA : (baseA ≤ p ∧ p < baseA + len) ↔ (baseA ≤ p ∧ p < baseA + (len + 1)) := by
            omega
          have hiffB : (baseB ≤ p ∧ p < baseB + len) ↔ (baseB ≤ p ∧ p < baseB + (len + 1)) := by
            omega
          rw [if_congr hiffA rfl (if_congr hiffB rfl rfl)]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hprev := ih hA' hB' hdisj' hctrlA' hctrlB' p
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hprev
      exact hprev

-- Non-vacuity check: `tensorPowerQubits` preserves unit norm and `fredkinBlockCodes` is classical.
example :
    ‖tensorPowerQubits 2 1 (ket (fun _ ↦ true))‖ = 1 ∧
    IsClassical 5 (fredkinBlockCodes 0 1 3 2) :=
  ⟨norm_tensorPowerQubits (norm_ket _),
    isClassical_fredkinBlockCodes (by omega) (by omega) (by omega) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))⟩

end PaperLib.Computability.Quantum

