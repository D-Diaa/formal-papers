/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Complexity.Classes.PP
public import PaperLib.Computability.Complexity.APP
public import PaperLib.Computability.Quantum.WireCompression

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Circuit.Quantum.PathSum
import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Complexity.Classes.PP.Characterization
import CslibFrontier.Computability.Complexity.Classes.QMA.Amplification
import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Languages.Probabilistic.Iteration
import PaperLib.Computability.Quantum.CatalystGate
import PaperLib.Computability.Quantum.CircuitEncoding
import PaperLib.Computability.Quantum.ReversibleFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional `P^PP` Quantum-Advice Circuit Lower Bounds

This module proves Aaronson's unconditional fixed-polynomial circuit lower bound for `P^PP` against
nonuniform quantum circuits with arbitrary length-dependent quantum advice (Aaronson 2006, Theorem
4): for every fixed exponent `k : ℕ`, `P^PP` is not contained in
`QuantumAdviceSIZEEventually (fun n ↦ n ^ k)` (and hence not in
`QuantumAdviceSIZE (fun n ↦ n ^ k)`).

The proof is completely unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), combining:
1. Active-wire and Schmidt purification compression (`exists_compressed_advice_circuit`) to compress
   any `n ^ k`-gate quantum-advice circuit onto `n + 9 * S n` qubits and `6 * S n` advice qubits.
2. Parallel product-state amplification (`QMAAmplify.codes`,
   `measureProb_qmaAmplify_tensorPower_ge`, `measureProb_qmaAmplify_tensorPower_le`) to reduce error
   below `1 / (16 * (d n) ^ 2)` on `Q_amp n = 2 * R_amp n * (6 * S n)` advice qubits.
3. Sequential record-and-uncompute diagonalization (`recordAndUncomputeCodes`) evaluated on the
   maximally mixed advice state prepared via an EPR register (`eprPairCodes`), whose survival weight
   summed over all `2 ^ (L_c n)` compressed circuit encodings is a `GapP` function divided by a
   uniform power of two `2 ^ (H_tot n)`.
4. A `P^PP` greedy halving oracle machine that chooses `d n = L_c n + Q_amp n + 4` truth-table
   bits on `{0, 1} ^ n` to force the surviving total weight below `2 ^ (-Q_amp n - 4)`,
   contradicting the gentle-measurement survival lower bound `(1 / 2) * 2 ^ (-Q_amp n)` for any
   valid circuit and unit quantum advice state.

We also include the `0`-gate base cases and sharpness on arbitrary unary languages.

## Main results

* `PaperLib.Computability.Quantum.not_PWithClassOracle_PP_subset_QuantumAdviceSIZEEventually`:
  for every `k : ℕ`, `¬ (PWithClassOracle (PP encBits) encBits ⊆ QuantumAdviceSIZEEventually
  (fun n ↦ n ^ k))`.
* `PaperLib.Computability.Quantum.not_PWithClassOracle_PP_subset_QuantumAdviceSIZE`:
  for every `k : ℕ`, `¬ (PWithClassOracle (PP encBits) encBits ⊆ QuantumAdviceSIZE
  (fun n ↦ n ^ k))`.
* `PaperLib.Computability.Quantum.not_P_subset_QuantumAdviceSIZEEventually_zero`,
  `PaperLib.Computability.Quantum.not_PWithClassOracle_PP_subset_QuantumAdviceSIZEEventually_zero`:
  unconditional `0`-gate lower bounds.
* `PaperLib.Computability.Quantum.unaryLanguage_mem_QuantumAdviceSIZEEventually_pow_one`:
  sharpness showing every unary language lies in `QuantumAdviceSIZEEventually (fun n ↦ n ^ 1)`.

## References

* S. Aaronson, *QMA/qpoly ⊆ PSPACE/poly: De-Merlinizing Quantum Protocols* (2006), Proceedings of
  the 21st Annual IEEE Conference on Computational Complexity (CCC 2006), 340–354, Theorem 4,
  doi:10.1109/CCC.2006.32.

## Tags

circuit lower bounds, quantum advice, P^PP, diagonalization, gentle measurement
-/

public section

namespace PaperLib.Computability.Quantum

open Cslib Cslib.Complexity Cslib.Probability Cslib.Quantum Cslib.Quantum.GateCode Finset
open PaperLib.Computability
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime Decoder encBits encBool encList encNat encPair encUnary ofBits
    ofBits_lowBits)
open scoped InnerProductSpace

/-! ### 1. Base-case `0`-gate lower bounds and unary sharpness -/

/-- **Unconditional `0`-gate lower bound for `P`**: no `0`-gate quantum circuit family with
arbitrary length-dependent quantum advice can decide `{x | x[1] = 1}` on inputs of length `≥ N₀`,
since wire `0` is left untouched at `x[0]` for every `n ≥ 1`. -/
theorem not_P_subset_QuantumAdviceSIZEEventually_zero :
    ¬ (P encBits ⊆ QuantumAdviceSIZEEventually (fun _ ↦ 0)) := by
  intro hsub
  let L₁ : Set (List Bool) := {x | x.getD 1 false = true}
  have hL₁_P : L₁ ∈ P encBits := ⟨fun x ↦ x.getD 1 false, by fun_prop, fun _ ↦ Iff.rfl⟩
  obtain ⟨N₀, W, m, hW, gs, adv, hwf, hL⟩ := hsub hL₁_P
  let n := max 2 N₀
  have hn_ge2 : 2 ≤ n := le_max_left 2 N₀
  have hn_N₀ : N₀ ≤ n := le_max_right 2 N₀
  obtain ⟨hW_pos, -, -, hgs_len⟩ := hwf n hn_N₀
  have hgs_nil : gs n = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hgs_len)
  let x : List Bool := false :: true :: List.replicate (n - 2) false
  have hx_len : x.length = n := by simp [x]; omega
  have hx_mem : x ∈ L₁ := by simp [L₁, x]
  have hyes := (hL x (hx_len ▸ hn_N₀)).1 hx_mem
  have hprob_zero :
      rawVerifierAcceptProb (W x.length) (m x.length) (hW x.length)
        (gs x.length) x (adv x.length) = 0 := by
    have hgs_x : gs x.length = [] := hx_len ▸ hgs_nil
    have hW_pos_x : 0 < W x.length := hx_len ▸ hW_pos
    rw [hgs_x, rawVerifierAcceptProb_nil, measureProb]
    refine sum_eq_zero fun y hy ↦ ?_
    have hy0 : y ⟨0, hW_pos_x⟩ = true := (mem_accepting hW_pos_x).mp hy
    rw [embedState_apply]
    split_ifs with ha
    · exfalso
      have h0_off : ∀ i : Fin (m x.length),
          blockEmb x.length (hW x.length) i ≠ ⟨0, hW_pos_x⟩ := by
        intro i hi; have := congrArg Fin.val hi; simp [hx_len] at this; omega
      have h0_eq := ha ⟨0, hW_pos_x⟩ h0_off
      simp [inputState, x, hy0] at h0_eq
    · simp
  rw [hprob_zero] at hyes
  linarith

/-- **Unconditional `0`-gate lower bound for `P^PP`**. -/
theorem not_PWithClassOracle_PP_subset_QuantumAdviceSIZEEventually_zero :
    ¬ (PWithClassOracle (PP encBits) encBits ⊆ QuantumAdviceSIZEEventually (fun _ ↦ 0)) := by
  intro hsub
  refine not_P_subset_QuantumAdviceSIZEEventually_zero fun L hL ↦ hsub ?_
  exact ⟨∅, BPP_subset_PP (P_subset_BPP empty_mem_P), P_subset_PWithOracle ∅ encBits hL⟩

/-- **Hypothesis sharpness on unary languages**: replacing `P^PP` by any unary language
`{x | x.length ∈ S}` (even for undecidable `S : Set ℕ`) allows linear-size (`≤ n` for `n ≥ 3`,
i.e., `n ^ 1`) quantum circuits with 1 qubit of quantum advice to decide membership with certainty
via a 3-CNOT wire swap between wire `0` and advice wire `n`. -/
theorem unaryLanguage_mem_QuantumAdviceSIZEEventually_pow_one (S : Set ℕ) :
    {x : List Bool | x.length ∈ S} ∈ QuantumAdviceSIZEEventually (fun n ↦ n ^ 1) := by
  classical
  refine ⟨3, fun n ↦ n + 1, fun _ ↦ 1, fun _ ↦ le_rfl,
    fun n ↦ [(false, 0, [n]), (false, n, [0]), (false, 0, [n])],
    fun n ↦ ket (fun _ ↦ decide (n ∈ S)),
    fun n hn ↦ ?_, fun x hx ↦ ?_⟩
  · refine ⟨Nat.succ_pos n, norm_ket _, ?_, by simp; omega⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, WellFormed]
    exact ⟨⟨by simp, by simp; omega, by simp⟩,
      ⟨by simp, by simp; omega, by simp⟩,
      ⟨by simp, by simp; omega, by simp⟩⟩
  · let n := x.length
    have hcl : IsClassical (n + 1) [(false, 0, [n]), (false, n, [0]), (false, 0, [n])] := by
      simp only [IsClassical, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, WellFormed, true_and]
      exact ⟨⟨by simp, by simp; omega, by simp⟩,
        ⟨by simp, by simp; omega, by simp⟩,
        ⟨by simp, by simp; omega, by simp⟩⟩
    have hp : rawVerifierAcceptProb (n + 1) 1 le_rfl
        [(false, 0, [n]), (false, n, [0]), (false, 0, [n])] x
        (ket (fun _ ↦ decide (n ∈ S))) = if n ∈ S then 1 else 0 := by
      rw [rawVerifierAcceptProb_ket, Circuit.eval_ofCodes_ket hcl, measureProb_ket]
      refine if_congr ?_ rfl rfl
      rw [mem_accepting (Nat.succ_pos n)]
      set X := glue (blockEmb n le_rfl) (fun _ : Fin 1 ↦ decide (n ∈ S)) (inputState (n + 1) x)
      have hXn : readBit X n = decide (n ∈ S) := by
        rw [readBit_of_lt _ (Nat.lt_succ_self n)]
        have hn_emb : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = blockEmb n le_rfl 0 :=
          Fin.ext (by simp)
        rw [hn_emb]
        exact glue_apply_emb (blockEmb n le_rfl) _ _ (0 : Fin 1)
      have hswap : readBit (classicalRun [(false, 0, [n]), (false, n, [0]), (false, 0, [n])] X) 0 =
          decide (n ∈ S) := by
        rw [classicalRun_cons, classicalRun_cons, classicalRun_cons, classicalRun_nil]
        simp only [readBit_classicalStep, target_mk, Nat.succ_pos n, Nat.lt_succ_self n, and_self,
          decide_true, show 0 ≠ n by omega, show n ≠ 0 by omega, Bool.true_and, controls_mk,
          List.all_cons, List.all_nil, Bool.and_true, hXn]
        cases readBit X 0 <;> cases decide (n ∈ S) <;> rfl
      rw [← readBit_fin (classicalRun [(false, 0, [n]), (false, n, [0]), (false, 0, [n])] X)
        ⟨0, Nat.succ_pos n⟩]
      change readBit _ 0 = true ↔ _
      rw [hswap]
      exact Bool.decide_iff (n ∈ S)
    dsimp only
    rw [hp]
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · have hmn : n ∈ S := hm; simp [hmn]; norm_num
    · have hmn : n ∉ S := hm; simp [hmn]

/-! ### 2. Asymptotic bounds and greedy oracle-halving program -/

private lemma sixteen_mul_sq_le_two_pow (s : ℕ) :
    16 * (4 * s + 24) ^ 2 ≤ 2 ^ (2 * s + 24) := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    have h1 : 4 * (s + 1) + 24 ≤ 2 * (4 * s + 24) := by omega
    calc
      16 * (4 * (s + 1) + 24) ^ 2
        ≤ 16 * (2 * (4 * s + 24)) ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h1 2)
      _ = 4 * (16 * (4 * s + 24) ^ 2) := by ring
      _ ≤ 4 * 2 ^ (2 * s + 24) := Nat.mul_le_mul_left 4 ih
      _ = 2 ^ (2 * (s + 1) + 24) := by
        rw [show 2 * (s + 1) + 24 = (2 * s + 24) + 2 by omega, Nat.pow_add]
        ring

private lemma exists_poly_le_two_pow (p : Polynomial ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, p.eval n ≤ 2 ^ n := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ p.natDegree) / (2 : ℝ) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt p.natDegree (by norm_num : (1 : ℝ) < 2)
  set C : ℝ := (p.sum fun _ c ↦ (c : ℝ)) + 1
  have hC : 0 < C := by
    dsimp [C]
    have : (0 : ℝ) ≤ p.sum fun _ c ↦ (c : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  have hev := (hlim.eventually (gt_mem_nhds (inv_pos.mpr hC))).and (Filter.eventually_ge_atTop 1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hlt, hn1⟩ := hN n hn
  have hpeval : ((p.eval n : ℕ) : ℝ) ≤ C * (n : ℝ) ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum]
    push_cast
    calc
      ∑ i ∈ p.support, (p.coeff i : ℝ) * (n : ℝ) ^ i
        ≤ ∑ i ∈ p.support, (p.coeff i : ℝ) * (n : ℝ) ^ p.natDegree := by
          refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact pow_le_pow_right₀ (by exact_mod_cast hn1) (Polynomial.le_natDegree_of_mem_supp i hi)
      _ = (∑ i ∈ p.support, (p.coeff i : ℝ)) * (n : ℝ) ^ p.natDegree := (sum_mul ..).symm
      _ ≤ C * (n : ℝ) ^ p.natDegree := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [C, Polynomial.sum]; linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmul : (n : ℝ) ^ p.natDegree < C⁻¹ * (2 : ℝ) ^ n := (div_lt_iff₀ h2pos).mp hlt
  have hle_r : ((p.eval n : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    have : C * (n : ℝ) ^ p.natDegree ≤ (2 : ℝ) ^ n := by
      calc
        C * (n : ℝ) ^ p.natDegree ≤ C * (C⁻¹ * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hmul.le hC.le
        _ = (2 : ℝ) ^ n := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
    exact hpeval.trans this
  exact_mod_cast hle_r

/-- Greedy oracle-halving step: ask `O` whether `(n, s)` is accepted and append the answer bit. -/
private def diagStep (n : ℕ) (s : List Bool) : WordQueryComp Unit (List Bool) :=
  (fun b ↦ s ++ [b]) <$> queryBit (encPair encUnary encBits (n, s))

/-- Execute `count` greedy oracle-halving steps starting from `[]`. -/
private def diagProgram (n count : ℕ) : WordQueryComp Unit (List Bool) :=
  OracleComp.iterate count (diagStep n) []

/-- Deterministic recursion computing the greedy truth-table prefix against oracle `O`. -/
private noncomputable def greedyPrefs (O : Set (List Bool)) (n : ℕ) : ℕ → List Bool
  | 0 => []
  | j + 1 =>
    let s := greedyPrefs O n j
    s ++ [by classical exact decide (encPair encUnary encBits (n, s) ∈ O)]

private lemma length_greedyPrefs (O : Set (List Bool)) (n j : ℕ) :
    (greedyPrefs O n j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [greedyPrefs, ih]

private lemma greedyPrefs_succ_of_mem {O : Set (List Bool)} {n j : ℕ}
    (h : encPair encUnary encBits (n, greedyPrefs O n j) ∈ O) :
    greedyPrefs O n (j + 1) = greedyPrefs O n j ++ [true] := by
  dsimp only [greedyPrefs]
  exact congrArg (fun b ↦ greedyPrefs O n j ++ [b])
    (@decide_eq_true _ (Classical.propDecidable _) h)

private lemma greedyPrefs_succ_of_not_mem {O : Set (List Bool)} {n j : ℕ}
    (h : encPair encUnary encBits (n, greedyPrefs O n j) ∉ O) :
    greedyPrefs O n (j + 1) = greedyPrefs O n j ++ [false] := by
  dsimp only [greedyPrefs]
  exact congrArg (fun b ↦ greedyPrefs O n j ++ [b])
    (@decide_eq_false _ (Classical.propDecidable _) h)

private lemma interpret_diagProgram (O : Set (List Bool)) (n count : ℕ) :
    OracleComp.interpret (m := Id) (languageOracle O) (diagProgram n count) =
      greedyPrefs O n count := by
  classical
  induction count with
  | zero =>
    simp only [diagProgram, OracleComp.iterate, OracleComp.interpret_pure, greedyPrefs]
    rfl
  | succ m ih =>
    rw [diagProgram, OracleComp.iterate_succ, OracleComp.interpret_bind]
    change OracleComp.interpret (m := Id) (languageOracle O)
        (diagStep n (OracleComp.interpret (m := Id) (languageOracle O) (diagProgram n m))) =
      greedyPrefs O n (m + 1)
    rw [ih, diagStep, greedyPrefs]
    simp only [OracleComp.interpret_map, interpret_queryBit]
    rfl

/-! ### 3. Aaronson's unconditional `P^PP` quantum-advice circuit lower bound -/

private lemma target_lt_of_wellFormed {W : ℕ} {g : GateCode} (hg : WellFormed W g) :
    target g < W := by
  obtain ⟨_ | _, t, cs⟩ := g
  · exact hg.2.2 t (List.mem_cons_self ..)
  · exact hg.1

private lemma eval_seqQueryCodes {W_amp d W_tot : ℕ} (hsub : 0 + W_amp ≤ W_tot)
    (hWamp_pos : 0 < W_amp) (hWamp_d : W_amp + d ≤ W_tot)
    (stepSub : ℕ → List GateCode)
    (hstepSub_wf : ∀ t, ∀ g ∈ stepSub t, WellFormed W_amp g)
    (prefs : List Bool) (hplen : prefs.length ≤ d)
    (aux : Fin W_tot → Bool)
    (haux : ∀ t, (ht : t < prefs.length) → aux ⟨W_amp + t, by omega⟩ = false)
    (Φ : Qubits W_amp) :
    let eSub : Fin W_amp ↪ Fin W_tot := blockEmb 0 hsub
    let seqCodes : List GateCode :=
      (List.range prefs.length).flatMap fun t ↦ recordAndUncomputeCodes 0 (W_amp + t) (stepSub t)
    let ops : List (Qubits W_amp →ₗ[ℂ] Qubits W_amp) :=
      (List.range prefs.length).map fun t ↦
        uncomputeProj (Circuit.eval (Circuit.ofCodes W_amp (stepSub t)))
          (fun y ↦ y ⟨0, hWamp_pos⟩ = prefs.getD t false)
    let P_match : (Fin W_tot → Bool) → Prop :=
      fun Y ↦ ∀ t : Fin prefs.length, Y ⟨W_amp + t.val, by omega⟩ = prefs.getD t.val false
    let aux' : Fin W_tot → Bool := fun q ↦
      if W_amp ≤ q.val ∧ q.val < W_amp + prefs.length then
        prefs.getD (q.val - W_amp) false
      else aux q
    projOutcomes P_match
        (Circuit.eval (Circuit.ofCodes W_tot seqCodes) (embedState eSub aux Φ)) =
      embedState eSub aux' (applySeq ops Φ) := by
  induction prefs using List.reverseRecOn with
  | nil =>
    intro eSub seqCodes ops P_match aux'
    have hP_all : ∀ Y, P_match Y := fun _ t ↦ Fin.elim0 t
    have haux'_eq : aux' = aux := by
      funext q; dsimp [aux']; split_ifs with h <;> [omega; rfl]
    simp only [seqCodes, ops, List.length_nil, List.range_zero, List.flatMap_nil,
      Circuit.ofCodes_nil, Circuit.eval_nil, List.map_nil, applySeq_nil, haux'_eq]
    ext y; simp [projOutcomes_apply, hP_all]
  | append_singleton prefs bit ih =>
    intro eSub seqCodes ops P_match aux'
    set j := prefs.length
    have hj_lt : j < d := by simp only [List.length_append, List.length_singleton] at hplen; omega
    have hplen' : prefs.length ≤ d := by omega
    have haux' : ∀ t, (ht : t < prefs.length) → aux ⟨W_amp + t, by omega⟩ = false :=
      fun t ht ↦ haux t (by simp only [List.length_append, List.length_singleton]; omega)
    have hrec_len : (prefs ++ [bit]).length = j + 1 := by simp [j]
    let stepGs := recordAndUncomputeCodes 0 (W_amp + j) (stepSub j)
    have hstep_wf : ∀ g ∈ stepGs, WellFormed W_tot g :=
      wellFormed_recordAndUncomputeCodes (Wsub := W_amp) (Wtot := W_tot)
        (by omega) hWamp_pos (by omega) (by omega) (hstepSub_wf j)
    let P_pref : (Fin W_tot → Bool) → Prop :=
      fun Y ↦ ∀ t : Fin j, Y ⟨W_amp + t.val, by omega⟩ = prefs.getD t.val false
    let P_last : (Fin W_tot → Bool) → Prop :=
      fun Y ↦ Y ⟨W_amp + j, by omega⟩ = bit
    have hget_left (t : ℕ) (ht : t < prefs.length) :
        (prefs ++ [bit]).getD t false = prefs.getD t false := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left ht]
    have hget_last : (prefs ++ [bit]).getD j false = bit := by
      simp [List.getD_eq_getElem?_getD, j]
    have hP_split (Y : Fin W_tot → Bool) : P_match Y ↔ P_last Y ∧ P_pref Y := by
      constructor
      · intro h
        refine ⟨?_, fun t ↦ ?_⟩
        · have hlast := h ⟨j, by simp [j]⟩
          rwa [hget_last] at hlast
        · have ht := h ⟨t.val, by
            simp only [List.length_append, List.length_singleton]; have := t.2; omega⟩
          rwa [hget_left t.val t.2] at ht
      · rintro ⟨hl, hp⟩ ⟨t, ht⟩
        simp only [List.length_append, List.length_singleton] at ht
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
        · rw [hget_left t hlt]; exact hp ⟨t, hlt⟩
        · rw [hget_last]; exact hl
    have hproj_split (Ψ : Qubits W_tot) :
        projOutcomes P_match Ψ = projOutcomes P_last (projOutcomes P_pref Ψ) := by
      ext y
      simp only [projOutcomes_apply, hP_split]
      by_cases h1 : P_last y <;> by_cases h2 : P_pref y <;> simp [h1, h2]
    have hstep_comm :
        ∀ Ψ, projOutcomes P_pref (Circuit.eval (Circuit.ofCodes W_tot stepGs) Ψ) =
          Circuit.eval (Circuit.ofCodes W_tot stepGs) (projOutcomes P_pref Ψ) := by
      refine projOutcomes_eval_ofCodes_comm hstep_wf fun g hg y b ht ↦ ?_
      have hgt_ne : ∀ t : Fin j, target g ≠ W_amp + t.val := by
        intro t
        rcases mem_recordAndUncomputeCodes.mp hg with hg | rfl
        · have hlt := target_lt_of_wellFormed (hstepSub_wf j g hg); omega
        · dsimp; have := t.2; omega
      refine forall_congr' fun t ↦ ?_
      have hne : (⟨W_amp + t.val, by omega⟩ : Fin W_tot) ≠ ⟨target g, ht⟩ :=
        fun h ↦ hgt_ne t (congrArg Fin.val h).symm
      simp [Function.update_of_ne hne]
    have hseq_split :
        seqCodes =
          ((List.range prefs.length).flatMap fun t ↦
            recordAndUncomputeCodes 0 (W_amp + t) (stepSub t)) ++ stepGs := by
      simp only [seqCodes, hrec_len, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rfl
    have hproj_ops_split :
        ops =
          ((List.range prefs.length).map fun t ↦
            uncomputeProj (Circuit.eval (Circuit.ofCodes W_amp (stepSub t)))
              (fun y ↦ y ⟨0, hWamp_pos⟩ = prefs.getD t false)) ++
            [uncomputeProj (Circuit.eval (Circuit.ofCodes W_amp (stepSub j)))
              (fun y ↦ y ⟨0, hWamp_pos⟩ = bit)] := by
      simp only [ops, hrec_len, List.range_succ, List.map_append, List.map_singleton]
      congr 1
      · refine List.map_congr_left fun t ht ↦ ?_
        rw [hget_left t (List.mem_range.mp ht)]
      · rw [hget_last]
    rw [hseq_split, Circuit.ofCodes_append, Quantum.Circuit.eval_append, hproj_split,
      hstep_comm, ih hplen' haux']
    let aux_pref : Fin W_tot → Bool := fun q ↦
      if W_amp ≤ q.val ∧ q.val < W_amp + j then prefs.getD (q.val - W_amp) false else aux q
    have haux_pref_j : aux_pref ⟨W_amp + j, by omega⟩ = false := by
      dsimp only [aux_pref]
      rw [ite_eq_right (by omega)]
      exact haux j (by simp [j])
    rw [eval_recordAndUncomputeCodes hsub hWamp_pos (by omega) (by omega) (hstepSub_wf j)
        aux_pref haux_pref_j,
      map_add, hproj_ops_split, applySeq_append, applySeq_cons, applySeq_nil]
    have hproj_emb (b' : Bool) (a : Fin W_tot → Bool) (ha : a ⟨W_amp + j, by omega⟩ = b')
        (v : Qubits W_amp) :
        projOutcomes P_last (embedState eSub a v) =
          if b' = bit then embedState eSub a v else 0 := by
      ext y
      by_cases hbb : b' = bit
      · simp only [hbb, ↓reduceIte, projOutcomes_apply, embedState_apply]
        by_cases hy : AgreeOff eSub y a
        · have hyj : y ⟨W_amp + j, by omega⟩ = bit := by
            rw [hy _ (fun s hs ↦ by
              have := s.2; have := congrArg Fin.val hs; simp [eSub] at this; omega), ha, hbb]
          simp [P_last, hy, hyj]
        · simp [hy]
      · simp only [hbb, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply, projOutcomes_apply,
          embedState_apply]
        by_cases hy : AgreeOff eSub y a
        · have hyj : y ⟨W_amp + j, by omega⟩ = b' := by
            rw [hy _ (fun s hs ↦ by
              have := s.2; have := congrArg Fin.val hs; simp [eSub] at this; omega), ha]
          simp [P_last, hyj, hbb]
        · simp [hy]
    have haux'_eq : aux' = if bit then Function.update aux_pref ⟨W_amp + j, by omega⟩ true
        else aux_pref := by
      funext q
      dsimp only [aux', aux_pref]
      by_cases hqj : q.val = W_amp + j
      · have hq_eq : q = ⟨W_amp + j, by omega⟩ := Fin.ext hqj
        rw [hq_eq, ite_eq_left (by simp [j])]
        have hsub0 : W_amp + j - W_amp = j := by omega
        rw [hsub0, hget_last]
        cases bit
        · simp only [Bool.false_eq_true, ↓reduceIte, show ¬ (W_amp ≤ W_amp + j ∧
            W_amp + j < W_amp + j) by omega]
          exact (haux j (by simp [j])).symm
        · simp
      · have hne : q ≠ ⟨W_amp + j, by omega⟩ := fun h ↦ hqj (congrArg Fin.val h)
        by_cases hq1 : W_amp ≤ q.val ∧ q.val < W_amp + j
        · rw [ite_eq_left (by simp; omega), hget_left (q.val - W_amp) (by omega)]
          cases bit <;> simp [Function.update_of_ne hne, hq1]
        · rw [ite_eq_right (by simp; omega)]
          cases bit <;> simp [Function.update_of_ne hne, hq1]
    rw [hproj_emb true _ (Function.update_self ..), hproj_emb false _ haux_pref_j, haux'_eq]
    cases bit <;> simp

private lemma acceptProb_seqDiag {n W_amp Q_amp d purBase andBase accW W_tot : ℕ}
    (hsub : 0 + W_amp ≤ W_tot) (hWamp_pos : 0 < W_amp) (hQ_le_Wamp : n + Q_amp ≤ W_amp)
    (hpur_ge : W_amp + d ≤ purBase) (hand_ge : purBase + Q_amp ≤ andBase)
    (hacc_ge : andBase + d ≤ accW) (hacc_lt : accW < W_tot)
    (stepSub : ℕ → List GateCode)
    (hstepSub_wf : ∀ t, ∀ g ∈ stepSub t, WellFormed W_amp g)
    (prefs : List Bool) (hplen : prefs.length ≤ d) :
    let seqCodes : List GateCode :=
      (List.range prefs.length).flatMap fun t ↦ recordAndUncomputeCodes 0 (W_amp + t) (stepSub t)
    let ops : List (Qubits W_amp →ₗ[ℂ] Qubits W_amp) :=
      (List.range prefs.length).map fun t ↦
        uncomputeProj (Circuit.eval (Circuit.ofCodes W_amp (stepSub t)))
          (fun y ↦ y ⟨0, hWamp_pos⟩ = prefs.getD t false)
    Cslib.Quantum.acceptProb W_tot
        (eprPairCodes n purBase Q_amp ++ seqCodes ++ matchPrefsCodes W_amp andBase accW prefs) [] =
      ((2 : ℝ) ^ Q_amp)⁻¹ *
        ∑ z : Fin Q_amp → Bool,
          ‖applySeq ops
            (embedState (blockEmb n hQ_le_Wamp) (inputState W_amp []) (ket z))‖ ^ 2 := by
  intro seqCodes ops
  change measureProb
    (Circuit.eval (Circuit.ofCodes W_tot
        (eprPairCodes n purBase Q_amp ++ seqCodes ++ matchPrefsCodes W_amp andBase accW prefs))
      (ket (inputState W_tot [])))
    (accepting W_tot) = _
  have hcl_match : IsClassical W_tot (matchPrefsCodes W_amp andBase accW prefs) :=
    isClassical_matchPrefsCodes hWamp_pos (by omega) (by omega) (by omega)
  rw [Circuit.ofCodes_append, Quantum.Circuit.eval_append,
    Circuit.measureProb_eval_ofCodes hcl_match, Circuit.ofCodes_append,
    Quantum.Circuit.eval_append]
  have hinit0 : inputState W_tot [] = fun _ ↦ false := by funext i; simp [inputState]
  rw [hinit0, eval_eprPairCodes_zero hsub hQ_le_Wamp (by omega) (by omega)]
  set Ψ := Circuit.eval (Circuit.ofCodes W_tot seqCodes)
    (∑ z : Fin Q_amp → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ Q_amp •
      embedState (blockEmb 0 hsub)
        (glue (blockEmb purBase (by omega)) z fun _ ↦ false)
        (embedState (blockEmb n hQ_le_Wamp) (fun _ ↦ false) (ket z)))
  let P_match : (Fin W_tot → Bool) → Prop :=
    fun Y ↦ ∀ t : Fin prefs.length, Y ⟨W_amp + t.val, by omega⟩ = prefs.getD t.val false
  have hseq_wf : ∀ g ∈ seqCodes, WellFormed W_tot g := by
    intro g hg
    simp only [seqCodes, List.mem_flatMap, List.mem_range] at hg
    obtain ⟨t, ht, hg⟩ := hg
    exact wellFormed_recordAndUncomputeCodes (Wsub := W_amp) (Wtot := W_tot)
      (by omega) hWamp_pos (by omega) (by omega) (hstepSub_wf t) g hg
  have hscr_zero (Y : Fin W_tot → Bool)
      (hY : ∃ w, andBase ≤ w ∧ w ≤ accW ∧ readBit Y w = true) : Ψ.ofLp Y = 0 := by
    obtain ⟨w, hw1, hw2, hwtrue⟩ := hY
    have hw_lt : w < W_tot := by omega
    let P_w : (Fin W_tot → Bool) → Prop := fun Z ↦ Z ⟨w, hw_lt⟩ = true
    have hcomm_w := projOutcomes_eval_ofCodes_comm hseq_wf (P := P_w) (fun g hg z b ht ↦ by
      have hgt_lt : target g < andBase := by
        simp only [seqCodes, List.mem_flatMap, List.mem_range] at hg
        obtain ⟨t, ht_r, hg⟩ := hg
        rcases mem_recordAndUncomputeCodes.mp hg with hg | rfl
        · have := target_lt_of_wellFormed (hstepSub_wf t g hg); omega
        · dsimp; omega
      have hne : (⟨w, hw_lt⟩ : Fin W_tot) ≠ ⟨target g, ht⟩ :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [P_w, Function.update_of_ne hne])
    have hproj0 : projOutcomes P_w Ψ = 0 := by
      dsimp only [Ψ]
      rw [hcomm_w, map_sum, sum_eq_zero (fun z _ ↦ ?_), map_zero]
      rw [map_smul]
      suffices h : projOutcomes P_w (embedState (blockEmb 0 hsub)
          (glue (blockEmb purBase (by omega)) z fun _ ↦ false)
          (embedState (blockEmb n hQ_le_Wamp) (fun _ ↦ false) (ket z))) = 0 by
        rw [h, smul_zero]
      ext u
      simp only [projOutcomes_apply, embedState_apply, WithLp.ofLp_zero, Pi.zero_apply]
      split_ifs with h1 h2
      · exfalso
        have hnotSub : ∀ s : Fin W_amp, blockEmb 0 hsub s ≠ ⟨w, hw_lt⟩ := by
          intro s hs; have := s.2; have := congrArg Fin.val hs; simp at this; omega
        have hnotPur : ∀ s : Fin Q_amp, blockEmb purBase (by omega) s ≠ ⟨w, hw_lt⟩ := by
          intro s hs; have := s.2; have := congrArg Fin.val hs; simp at this; omega
        have huw := h2 ⟨w, hw_lt⟩ hnotSub
        rw [glue_of_not _ _ _ hnotPur] at huw
        exact Bool.false_ne_true (huw.symm.trans h1)
      · rfl
      · rfl
      · rfl
    have hY_w : P_w Y := by dsimp only [P_w]; rwa [readBit_of_lt Y hw_lt] at hwtrue
    have hval := congrArg (fun v : Qubits W_tot ↦ v.ofLp Y) hproj0
    simpa [projOutcomes_apply, hY_w] using hval
  have hmeas_eq :
      (∑ Y : Fin W_tot → Bool,
          if classicalRun (matchPrefsCodes W_amp andBase accW prefs) Y ∈ accepting W_tot then
            ‖Ψ.ofLp Y‖ ^ 2 else 0) =
        ‖projOutcomes P_match Ψ‖ ^ 2 := by
    rw [norm_projOutcomes_sq, measureProb, sum_filter]
    refine sum_congr rfl fun Y _ ↦ ?_
    by_cases hscr : ∀ w, andBase ≤ w → w ≤ accW → readBit Y w = false
    · have hiff := classicalRun_matchPrefsCodes_mem_accepting (W := W_tot) (prefs := prefs)
        hWamp_pos (by omega) (by omega) (by omega) hscr
      have hPiff :
          (∀ t : Fin prefs.length, Y ⟨W_amp + t.val, by omega⟩ = prefs.getD t.val false) ↔
            ∀ t < prefs.length, readBit Y (W_amp + t) = prefs.getD t false := by
        constructor
        · intro h t ht; rw [readBit_of_lt _ (by omega)]; exact h ⟨t, ht⟩
        · intro h ⟨t, ht⟩; have := h t ht; rwa [readBit_of_lt _ (by omega)] at this
      simp only [hiff, hPiff]
    · push Not at hscr
      obtain ⟨w, hw1, hw2, hne⟩ := hscr
      have htrue : readBit Y w = true := by cases h : readBit Y w <;> simp_all
      rw [hscr_zero Y ⟨w, hw1, hw2, htrue⟩]; simp
  rw [hmeas_eq]
  dsimp only [Ψ]
  rw [map_sum, map_sum]
  have hterm (z : Fin Q_amp → Bool) :
      projOutcomes P_match
        (Circuit.eval (Circuit.ofCodes W_tot seqCodes)
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ Q_amp •
            embedState (blockEmb 0 hsub)
              (glue (blockEmb purBase (by omega)) z fun _ ↦ false)
              (embedState (blockEmb n hQ_le_Wamp) (fun _ ↦ false) (ket z)))) =
        embedState (blockEmb 0 hsub)
          (fun q ↦
            if W_amp ≤ q.val ∧ q.val < W_amp + prefs.length then
              prefs.getD (q.val - W_amp) false
            else glue (blockEmb purBase (by omega)) z (fun _ ↦ false) q)
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ Q_amp •
            applySeq ops
              (embedState (blockEmb n hQ_le_Wamp) (inputState W_amp []) (ket z))) := by
    have h0 : (fun _ : Fin W_amp ↦ false) = inputState W_amp [] := by
      funext i; simp [inputState]
    rw [h0, map_smul, map_smul, eval_seqQueryCodes hsub hWamp_pos (by omega) stepSub hstepSub_wf
      prefs hplen _ (fun t ht ↦ by
        rw [glue_of_not _ _ _ fun s hs ↦ by
          have := congrArg Fin.val hs; simp at this; omega]), map_smul]
  simp_rw [hterm]
  rw [norm_sum_embedState_sq (fun z q ↦
      if W_amp ≤ q.val ∧ q.val < W_amp + prefs.length then
        prefs.getD (q.val - W_amp) false
      else glue (blockEmb purBase (by omega)) z (fun _ ↦ false) q)
    (fun {z₁ z₂} hne ↦ by
      have hex : ∃ i : Fin Q_amp, z₁ i ≠ z₂ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      let q : Fin W_tot := blockEmb purBase (by omega) i
      refine ⟨q, fun s hs ↦ by
        have := s.2; have := congrArg Fin.val hs; simp [q] at this; omega, ?_⟩
      have hnot : ¬ (W_amp ≤ q.val ∧ q.val < W_amp + prefs.length) := by simp [q]; omega
      rw [ite_eq_right hnot, ite_eq_right hnot]
      simpa [q, glue_apply_emb] using hi)]
  have hscale : ∀ z : Fin Q_amp → Bool,
      ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ Q_amp •
        applySeq ops
          (embedState (blockEmb n hQ_le_Wamp) (inputState W_amp []) (ket z))‖ ^ 2 =
        ((2 : ℝ) ^ Q_amp)⁻¹ *
          ‖applySeq ops
            (embedState (blockEmb n hQ_le_Wamp) (inputState W_amp []) (ket z))‖ ^ 2 := by
    intro z
    rw [norm_smul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg 2), ← pow_mul, mul_comm Q_amp 2, pow_mul, inv_pow,
      Real.sq_sqrt (by norm_num), inv_pow]
  simp_rw [hscale, ← mul_sum]

private def diagS (k n : ℕ) : ℕ := n ^ k + 1
private def diagWSim (k n : ℕ) : ℕ := n + 6 * diagS k n + 3 * diagS k n
private def diagPSim (k n : ℕ) : ℕ := 6 * diagS k n
private def diagG (k n : ℕ) : ℕ := (allValidGates (diagWSim k n)).length
private def diagB (k n : ℕ) : ℕ := (diagG k n + 1).size
private def diagLc (k n : ℕ) : ℕ := diagS k n * diagB k n
private def diagB0 (k n : ℕ) : ℕ := diagLc k n + 12 * diagPSim k n + 4
private def diagEAmp (k n : ℕ) : ℕ := 4 * (diagB0 k n).size + 24
private def diagRAmp (k n : ℕ) : ℕ := 6 * diagEAmp k n
private def diagQAmp (k n : ℕ) : ℕ := 2 * diagRAmp k n * diagPSim k n
private def diagWMid (k n : ℕ) : ℕ := diagWSim k n + diagQAmp k n
private def diagWAmp (k n : ℕ) : ℕ :=
  Amplify.width (diagWMid k n) (2 * diagRAmp k n) (diagRAmp k n)
private def diagD (k n : ℕ) : ℕ := diagLc k n + diagQAmp k n + 4
private def diagPurBase (k n : ℕ) : ℕ := diagWAmp k n + diagD k n
private def diagAndBase (k n : ℕ) : ℕ := diagPurBase k n + diagQAmp k n
private def diagAccW (k n : ℕ) : ℕ := diagAndBase k n + diagD k n
private def diagPadW (k n : ℕ) : ℕ := diagAccW k n + 1
private def diagWTot (k n : ℕ) : ℕ := diagPadW k n + 1
private def diagHTot (k n : ℕ) : ℕ := diagQAmp k n + 4 * diagD k n * diagRAmp k n * diagS k n

private def diagAmpGs (k n : ℕ) (c : List Bool) : List GateCode :=
  QMAAmplify.codes n (diagPSim k n) (diagWMid k n) (diagRAmp k n)
    (decodeCircuit (diagWSim k n) (diagS k n) (diagB k n) c)

private def diagSeqQueryCodes (k n : ℕ) (c prefs : List Bool) : List GateCode :=
  (List.range prefs.length).flatMap fun t ↦
    recordAndUncomputeCodes 0 (diagWAmp k n + t)
      (xorInputCodes (BitString.lowBits n t) ++ diagAmpGs k n c)

private def diagSeqDiagCodes (k n : ℕ) (c prefs : List Bool) : List GateCode :=
  let pr := prefs.take (diagD k n)
  eprPairCodes n (diagPurBase k n) (diagQAmp k n) ++ diagSeqQueryCodes k n c pr ++
    matchPrefsCodes (diagWAmp k n) (diagAndBase k n) (diagAccW k n) pr

private def diagPaddedCodes (k n : ℕ) (c prefs : List Bool) : List GateCode :=
  let gs := diagSeqDiagCodes k n c prefs
  gs ++ List.replicate (diagHTot k n - hadamardCount gs) (true, diagPadW k n, [])

private def diagWInt (k : ℕ) (p : ℕ × List Bool) : ℤ :=
  ∑ c : Fin (diagLc k p.1) → Bool,
    acceptGap (diagPaddedCodes k p.1 (List.ofFn c) p.2) (List.replicate (diagWTot k p.1) false)

private noncomputable def diagWReal (k n : ℕ) (prefs : List Bool) : ℝ :=
  ∑ c : Fin (diagLc k n) → Bool,
    Cslib.Quantum.acceptProb (diagWTot k n) (diagPaddedCodes k n (List.ofFn c) prefs) []

private lemma diagWAmp_pos (k n : ℕ) : 0 < diagWAmp k n :=
  QMAAmplify.lt_width_of_lt (by dsimp [diagWMid, diagWSim, diagS]; omega)

private lemma diagQAmp_le_WAmp (k n : ℕ) : n + diagQAmp k n ≤ diagWAmp k n :=
  QMAAmplify.witBlock_le (by dsimp [diagWMid, diagWSim, diagQAmp]; omega)

private lemma diag_poly_Wint (k : ℕ) :
    ComputableInPolyTime (diagD k) encUnary encUnary ∧
    diagWInt k ∈ GapP (encPair encUnary encBits) := by
  have add_poly {f g : ℕ → ℕ}
      (hf : ComputableInPolyTime f encUnary encUnary)
      (hg : ComputableInPolyTime g encUnary encUnary) :
      ComputableInPolyTime (fun n ↦ f n + g n) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (hf.prod hg)
  have mul_poly {f g : ℕ → ℕ}
      (hf : ComputableInPolyTime f encUnary encUnary)
      (hg : ComputableInPolyTime g encUnary encUnary) :
      ComputableInPolyTime (fun n ↦ f n * g n) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp (hf.prod hg)
  have hS_poly : ComputableInPolyTime (diagS k) encUnary encUnary := by
    have hpow : ComputableInPolyTime (fun n : ℕ ↦ n ^ k) encUnary encUnary := by
      clear * -
      induction k with
      | zero => simpa using ComputableInPolyTime.const 1
      | succ k ih =>
        have hid : ComputableInPolyTime (fun n : ℕ ↦ n) encUnary encUnary := by fun_prop
        simpa [pow_succ, Function.comp_def] using
          ComputableInPolyTime.unary_mul.comp (ih.prod hid)
    exact add_poly hpow (.const 1)
  have hWsim_poly : ComputableInPolyTime (diagWSim k) encUnary encUnary :=
    add_poly (add_poly (by fun_prop) (mul_poly (.const 6) hS_poly)) (mul_poly (.const 3) hS_poly)
  have hpsim_poly : ComputableInPolyTime (diagPSim k) encUnary encUnary :=
    mul_poly (.const 6) hS_poly
  have hG_poly : ComputableInPolyTime (diagG k) encUnary encUnary := by
    have := computableInPolyTime_allValidGates hWsim_poly; unfold diagG; fun_prop
  have hb_poly : ComputableInPolyTime (diagB k) encUnary encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp (add_poly hG_poly (.const 1)))
  have hLc_poly : ComputableInPolyTime (diagLc k) encUnary encUnary := mul_poly hS_poly hb_poly
  have hB0_poly : ComputableInPolyTime (diagB0 k) encUnary encUnary :=
    add_poly (add_poly hLc_poly (mul_poly (.const 12) hpsim_poly)) (.const 4)
  have heamp_poly : ComputableInPolyTime (diagEAmp k) encUnary encUnary :=
    add_poly (mul_poly (.const 4) (ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hB0_poly))) (.const 24)
  have hRamp_poly : ComputableInPolyTime (diagRAmp k) encUnary encUnary :=
    mul_poly (.const 6) heamp_poly
  have hQamp_poly : ComputableInPolyTime (diagQAmp k) encUnary encUnary :=
    mul_poly (mul_poly (.const 2) hRamp_poly) hpsim_poly
  have hWmid_poly : ComputableInPolyTime (diagWMid k) encUnary encUnary :=
    add_poly hWsim_poly hQamp_poly
  have hWamp_poly : ComputableInPolyTime (diagWAmp k) encUnary encUnary := by
    have hAmpW_fn {f g h : ℕ → ℕ}
        (hf : ComputableInPolyTime f encUnary encUnary)
        (hg : ComputableInPolyTime g encUnary encUnary)
        (hh : ComputableInPolyTime h encUnary encUnary) :
        ComputableInPolyTime (fun n ↦ Amplify.width (f n) (g n) (h n)) encUnary encUnary := by
      simp only [Amplify.width, Amplify.base]; fun_prop
    exact hAmpW_fn hWmid_poly (mul_poly (.const 2) hRamp_poly) hRamp_poly
  have hd_poly : ComputableInPolyTime (diagD k) encUnary encUnary :=
    add_poly (add_poly hLc_poly hQamp_poly) (.const 4)
  have hpur_poly := add_poly hWamp_poly hd_poly
  have hand_poly := add_poly hpur_poly hQamp_poly
  have haccW_poly := add_poly hand_poly hd_poly
  have hpadW_poly := add_poly haccW_poly (.const 1)
  have hWtot_poly : ComputableInPolyTime (diagWTot k) encUnary encUnary :=
    add_poly hpadW_poly (.const 1)
  have hHtot_poly : ComputableInPolyTime (diagHTot k) encUnary encUnary :=
    add_poly hQamp_poly (mul_poly (mul_poly (mul_poly (.const 4) hd_poly) hRamp_poly) hS_poly)
  refine ⟨hd_poly, ?_⟩
  let encQ := encPair (encPair encUnary encBits) encBits
  have hn_q : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool ↦ q.1.1) encQ encUnary :=
    (ComputableInPolyTime.fst _ _).fst'
  have hpadded_poly :
      ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool ↦
          diagPaddedCodes k q.1.1 q.2 q.1.2) encQ (encList encGateCode) := by
    have hdec_poly := computableInPolyTime_decodeCircuit
      (hWsim_poly.comp hn_q) (hS_poly.comp hn_q) (hb_poly.comp hn_q) (ComputableInPolyTime.snd _ _)
    have hamp_poly := QMAAmplify.computableInPolyTime_codes
      hn_q (hpsim_poly.comp hn_q) (hWmid_poly.comp hn_q) (hRamp_poly.comp hn_q) hdec_poly
    have hstep_poly : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List Bool) × ℕ ↦
          recordAndUncomputeCodes 0 (diagWAmp k r.1.1.1 + r.2)
            (xorInputCodes (BitString.lowBits r.1.1.1 r.2) ++ diagAmpGs k r.1.1.1 r.1.2))
        (encPair encQ encUnary) (encList encGateCode) := by
      have hlow := ComputableInPolyTime.bitsLow (hn_q.comp (.fst encQ encUnary))
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encQ encUnary))
      have hrecW := ComputableInPolyTime.unary_add.comp
        ((hWamp_poly.comp (hn_q.comp (.fst encQ encUnary))).prod (.snd encQ encUnary))
      exact computableInPolyTime_recordAndUncomputeCodes (.const 0) hrecW
        ((ComputableInPolyTime.listAppend encGateCode).comp
          ((computableInPolyTime_xorInputCodes hlow).prod (hamp_poly.comp (.fst encQ encUnary))))
    have hseq_poly : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool ↦
          diagSeqQueryCodes k q.1.1 q.2 (q.1.2.take (diagD k q.1.1)))
        encQ (encList encGateCode) := by
      have hlen : ComputableInPolyTime
          (fun q : (ℕ × List Bool) × List Bool ↦ (q.1.2.take (diagD k q.1.1)).length)
          encQ encUnary := by fun_prop
      unfold diagSeqQueryCodes
      exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hlen) hstep_poly
    have hepr_poly := computableInPolyTime_eprPairCodes hn_q (hpur_poly.comp hn_q)
      (hQamp_poly.comp hn_q)
    have hmatch_poly := computableInPolyTime_matchPrefsCodes
      (hWamp_poly.comp hn_q) (hand_poly.comp hn_q) (haccW_poly.comp hn_q)
      (by fun_prop : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool ↦ q.1.2.take (diagD k q.1.1)) encQ encBits)
    have hdiag_poly : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool ↦ diagSeqDiagCodes k q.1.1 q.2 q.1.2)
        encQ (encList encGateCode) :=
      (ComputableInPolyTime.listAppend encGateCode).comp
        (((ComputableInPolyTime.listAppend encGateCode).comp (hepr_poly.prod hseq_poly)).prod
          hmatch_poly)
    have hhc_poly : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool ↦
          hadamardCount (diagSeqDiagCodes k q.1.1 q.2 q.1.2)) encQ encUnary := by
      simp only [hadamardCount_eq_countP]; fun_prop
    have hcnt := ComputableInPolyTime.unary_sub.comp ((hHtot_poly.comp hn_q).prod hhc_poly)
    have hgate : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool ↦ ((true, diagPadW k q.1.1, []) : GateCode))
        encQ encGateCode :=
      (ComputableInPolyTime.const true).prod ((hpadW_poly.comp hn_q).prod (.const []))
    have hrep : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool ↦
          List.replicate (diagHTot k q.1.1 - hadamardCount (diagSeqDiagCodes k q.1.1 q.2 q.1.2))
            ((true, diagPadW k q.1.1, []) : GateCode)) encQ (encList encGateCode) := by
      have hgate' : ComputableInPolyTime
          (fun r : ((ℕ × List Bool) × List Bool) × ℕ ↦ ((true, diagPadW k r.1.1.1, []) : GateCode))
          (encPair encQ encUnary) encGateCode :=
        hgate.comp (ComputableInPolyTime.fst encQ encUnary)
      have hmap := ComputableInPolyTime.mapWithInput
        (f := fun (q : (ℕ × List Bool) × List Bool) (_ : ℕ) ↦
          ((true, diagPadW k q.1.1, []) : GateCode))
        (ComputableInPolyTime.range.comp hcnt) hgate'
      convert hmap using 1
      funext q
      apply List.ext_getElem (by simp)
      intro i _ _; simp
    exact (ComputableInPolyTime.listAppend encGateCode).comp (hdiag_poly.prod hrep)
  have hX_poly : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool ↦ List.replicate (diagWTot k q.1.1) false)
      encQ encBits := by fun_prop
  have hgap_inner := onesPairGap_zero_mem_GapP hpadded_poly hX_poly hX_poly
  have hsum := GapP.sum_bits_mem hgap_inner
    (r := fun p : ℕ × List Bool ↦ diagLc k p.1) (by fun_prop)
  convert hsum using 1
  funext p; unfold diagWInt
  refine sum_congr rfl fun c _ ↦ ?_
  rw [acceptGap, onesGap_eq_onesPairGap]

private lemma hadamardCount_append (gs₁ gs₂ : List GateCode) :
    hadamardCount (gs₁ ++ gs₂) = hadamardCount gs₁ + hadamardCount gs₂ := by
  simp [hadamardCount_eq_countP, List.countP_append]

private lemma diag_prob_and_halve (k : ℕ) :
    (∀ n c prefs, prefs.length ≤ diagD k n →
      Cslib.Quantum.acceptProb (diagWTot k n) (diagPaddedCodes k n c prefs) [] =
        ((2 : ℝ) ^ diagQAmp k n)⁻¹ *
          ∑ z : Fin (diagQAmp k n) → Bool,
            ‖applySeq ((List.range prefs.length).map fun t ↦
                uncomputeProj (Circuit.eval (Circuit.ofCodes (diagWAmp k n)
                    (xorInputCodes (BitString.lowBits n t) ++ diagAmpGs k n c)))
                  (fun y ↦ y ⟨0, diagWAmp_pos k n⟩ = prefs.getD t false))
              (embedState (blockEmb n (diagQAmp_le_WAmp k n))
                (inputState (diagWAmp k n) []) (ket z))‖ ^ 2) ∧
    (∀ n prefs, diagWReal k n prefs = (diagWInt k (n, prefs) : ℝ) / (2 : ℝ) ^ diagHTot k n) ∧
    (∀ n, diagWReal k n [] = (2 : ℝ) ^ diagLc k n) ∧
    (∀ n prefs, prefs.length < diagD k n →
      diagWReal k n (prefs ++ [false]) + diagWReal k n (prefs ++ [true]) =
        diagWReal k n prefs) := by
  have hWsim_pos (n : ℕ) : 0 < diagWSim k n := by dsimp [diagWSim, diagS]; omega
  have hWsim_le_mid (n : ℕ) : diagWSim k n ≤ diagWMid k n := Nat.le_add_right _ _
  have hQ_le_mid (n : ℕ) : n + diagQAmp k n ≤ diagWMid k n := by dsimp [diagWMid, diagWSim]; omega
  have hamp_wf (n : ℕ) (c : List Bool) : ∀ g ∈ diagAmpGs k n c, WellFormed (diagWAmp k n) g := by
    have hdec := wellFormed_decodeCircuit (W := diagWSim k n) (S := diagS k n) (b := diagB k n)
      (c := c)
    have hmono : ∀ g, WellFormed (diagWSim k n) g → WellFormed (diagWMid k n) g := by
      rintro ⟨_ | _, t, cs⟩ hg
      · exact ⟨hg.1, hg.2.1, fun i hi ↦ (hg.2.2 i hi).trans_le (hWsim_le_mid n)⟩
      · exact ⟨hg.1.trans_le (hWsim_le_mid n), hg.2⟩
    intro g hg
    unfold diagAmpGs at hg
    rw [QMAAmplify.codes_eq] at hg
    have hw_mid_pos : 0 < diagWMid k n := Nat.lt_of_lt_of_le (hWsim_pos n) (hWsim_le_mid n)
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact (QMAAmplify.isClassical_moveCodes (hQ_le_mid n) g hg).2
      · exact (Amplify.isClassical_copyCodes (by dsimp [diagWMid, diagWSim]; omega)
          hw_mid_pos g hg).2
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
        have := Amplify.block_le_width (w := diagWMid k n) (k := 2 * diagRAmp k n)
          (t := diagRAmp k n) (List.mem_range.mp hj)
        exact (hmono g₀ (hdec g₀ hg₀)).shift (by dsimp [diagWAmp]; omega)
      · exact (Amplify.isClassical_counter_swap hw_mid_pos g hg).2
  have hamp_hc (n : ℕ) (c : List Bool) :
      hadamardCount (diagAmpGs k n c) ≤ 2 * diagRAmp k n * diagS k n := by
    unfold diagAmpGs
    rw [QMAAmplify.codes_eq, hadamardCount_append, hadamardCount_append]
    have hcl0 {W : ℕ} {gs : List GateCode} (h : IsClassical W gs) : hadamardCount gs = 0 := by
      rw [hadamardCount_eq_countP, List.countP_eq_zero]
      intro g hg; simp [(h g hg).1]
    have hw_mid_pos : 0 < diagWMid k n := Nat.lt_of_lt_of_le (hWsim_pos n) (hWsim_le_mid n)
    rw [hcl0 (QMAAmplify.isClassical_moveCodes (hQ_le_mid n)),
      hcl0 (Amplify.isClassical_copyCodes (t := diagRAmp k n)
        (by dsimp [diagWMid, diagWSim]; omega) hw_mid_pos),
      hadamardCount_append,
      hcl0 (Amplify.isClassical_counter_swap (w := diagWMid k n) (k := 2 * diagRAmp k n)
        (t := diagRAmp k n) hw_mid_pos),
      Nat.zero_add, Nat.add_zero]
    have hcopies :
        hadamardCount (Amplify.copiesCodes (diagWMid k n) (2 * diagRAmp k n)
            (decodeCircuit (diagWSim k n) (diagS k n) (diagB k n) c)) =
          (2 * diagRAmp k n) *
            hadamardCount (decodeCircuit (diagWSim k n) (diagS k n) (diagB k n) c) := by
      unfold Amplify.copiesCodes
      have : ∀ m, hadamardCount ((List.range m).flatMap fun j ↦
          (decodeCircuit (diagWSim k n) (diagS k n) (diagB k n) c).map
            (shift ((j + 1) * diagWMid k n))) =
          m * hadamardCount (decodeCircuit (diagWSim k n) (diagS k n) (diagB k n) c) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hadamardCount_append,
            ih]
          have hsh : hadamardCount ((decodeCircuit (diagWSim k n) (diagS k n) (diagB k n) c).map
              (shift ((m + 1) * diagWMid k n))) =
              hadamardCount (decodeCircuit (diagWSim k n) (diagS k n) (diagB k n) c) := by
            simp only [hadamardCount_eq_countP, List.countP_map]
            congr 1
          rw [hsh]; ring
      exact this (2 * diagRAmp k n)
    rw [hcopies]
    have hdec_hc : hadamardCount (decodeCircuit (diagWSim k n) (diagS k n) (diagB k n) c) ≤
        diagS k n := by
      rw [hadamardCount_eq_countP]
      exact List.countP_le_length.trans (length_decodeCircuit_le _ _ _ _)
    exact Nat.mul_le_mul_left _ hdec_hc
  have hseqDiag_hc (n : ℕ) (c prefs : List Bool) :
      hadamardCount (diagSeqDiagCodes k n c prefs) ≤ diagHTot k n := by
    unfold diagSeqDiagCodes
    rw [hadamardCount_append, hadamardCount_append, hadamardCount_eprPairCodes,
      hadamardCount_matchPrefsCodes, Nat.add_zero]
    have hstep_hc (t : ℕ) :
        hadamardCount (recordAndUncomputeCodes 0 (diagWAmp k n + t)
            (xorInputCodes (BitString.lowBits n t) ++ diagAmpGs k n c)) ≤
          4 * diagRAmp k n * diagS k n := by
      rw [hadamardCount_eq_countP, countP_recordAndUncomputeCodes, ← hadamardCount_eq_countP,
        hadamardCount_append, hadamardCount_xorInputCodes, Nat.zero_add]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      calc
        2 * hadamardCount (diagAmpGs k n c) ≤ 2 * (2 * diagRAmp k n * diagS k n) :=
          Nat.mul_le_mul_left 2 (hamp_hc n c)
        _ = 4 * diagRAmp k n * diagS k n := by ring
    have hflat : ∀ m, hadamardCount ((List.range m).flatMap fun t ↦
        recordAndUncomputeCodes 0 (diagWAmp k n + t)
          (xorInputCodes (BitString.lowBits n t) ++ diagAmpGs k n c)) ≤
        m * (4 * diagRAmp k n * diagS k n) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hadamardCount_append]
        have := hstep_hc m
        nlinarith
    have hq_hc : hadamardCount (diagSeqQueryCodes k n c (prefs.take (diagD k n))) ≤
        4 * diagD k n * diagRAmp k n * diagS k n := by
      have hlen : (prefs.take (diagD k n)).length ≤ diagD k n := List.length_take_le _ _
      calc
        hadamardCount (diagSeqQueryCodes k n c (prefs.take (diagD k n)))
          ≤ (prefs.take (diagD k n)).length * (4 * diagRAmp k n * diagS k n) := hflat _
        _ ≤ diagD k n * (4 * diagRAmp k n * diagS k n) := Nat.mul_le_mul_right _ hlen
        _ = 4 * diagD k n * diagRAmp k n * diagS k n := by ring
    dsimp [diagHTot]; omega
  have hpadded_hc (n : ℕ) (c prefs : List Bool) :
      hadamardCount (diagPaddedCodes k n c prefs) = diagHTot k n := by
    unfold diagPaddedCodes
    rw [hadamardCount_append]
    have hrep : hadamardCount (List.replicate
        (diagHTot k n - hadamardCount (diagSeqDiagCodes k n c prefs))
        ((true, diagPadW k n, []) : GateCode)) =
        diagHTot k n - hadamardCount (diagSeqDiagCodes k n c prefs) := by
      rw [hadamardCount_eq_countP, List.countP_replicate]; simp
    rw [hrep]
    have := hseqDiag_hc n c prefs; omega
  have hstep_sub_wf_all (n : ℕ) (c : List Bool) (t : ℕ) :
      ∀ g ∈ xorInputCodes (BitString.lowBits n t) ++ diagAmpGs k n c,
        WellFormed (diagWAmp k n) g := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact (isClassical_xorInputCodes (W := diagWAmp k n)
        (by rw [BitString.length_lowBits]; have := diagQAmp_le_WAmp k n; omega) g hg).2
    · exact hamp_wf n c g hg
  have hpadded_wf (n : ℕ) (c prefs : List Bool) :
      ∀ g ∈ diagPaddedCodes k n c prefs, WellFormed (diagWTot k n) g := by
    intro g hg
    unfold diagPaddedCodes diagSeqDiagCodes at hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact wellFormed_eprPairCodes
            (by have := diagQAmp_le_WAmp k n
                dsimp [diagWTot, diagPadW, diagAccW, diagAndBase, diagPurBase]; omega)
            (by dsimp [diagWTot, diagPadW, diagAccW, diagAndBase, diagPurBase]; omega)
            (Or.inl (by dsimp [diagPurBase]; have := diagQAmp_le_WAmp k n; omega)) g hg
        · simp only [diagSeqQueryCodes, List.mem_flatMap, List.mem_range] at hg
          obtain ⟨t, ht, hg⟩ := hg
          have ht_lt : t < diagD k n := lt_of_lt_of_le ht (List.length_take_le _ _)
          exact wellFormed_recordAndUncomputeCodes (Wsub := diagWAmp k n) (Wtot := diagWTot k n)
            (by dsimp [diagWTot, diagPadW, diagAccW, diagAndBase, diagPurBase]; omega)
            (diagWAmp_pos k n) (by omega)
            (by dsimp [diagWTot, diagPadW, diagAccW, diagAndBase, diagPurBase]; omega)
            (hstep_sub_wf_all n c t) g hg
      · exact (isClassical_matchPrefsCodes (W := diagWTot k n) (diagWAmp_pos k n)
          (by have := List.length_take_le (diagD k n) prefs
              dsimp [diagAndBase, diagPurBase]; omega)
          (by have := List.length_take_le (diagD k n) prefs; dsimp [diagAccW]; omega)
          (by dsimp [diagWTot, diagPadW]; omega) g hg).2
    · rw [List.mem_replicate] at hg
      rcases hg with ⟨-, rfl⟩
      exact ⟨by dsimp [diagWTot]; omega, rfl⟩
  have hprob_padded (n : ℕ) (c prefs : List Bool) (hplen : prefs.length ≤ diagD k n) :
      Cslib.Quantum.acceptProb (diagWTot k n) (diagPaddedCodes k n c prefs) [] =
        ((2 : ℝ) ^ diagQAmp k n)⁻¹ *
          ∑ z : Fin (diagQAmp k n) → Bool,
            ‖applySeq ((List.range prefs.length).map fun t ↦
                uncomputeProj (Circuit.eval (Circuit.ofCodes (diagWAmp k n)
                    (xorInputCodes (BitString.lowBits n t) ++ diagAmpGs k n c)))
                  (fun y ↦ y ⟨0, diagWAmp_pos k n⟩ = prefs.getD t false))
              (embedState (blockEmb n (diagQAmp_le_WAmp k n))
                (inputState (diagWAmp k n) []) (ket z))‖ ^ 2 := by
    unfold diagPaddedCodes
    rw [acceptProb_append_hadamard_nonzero
      (by dsimp [diagPadW, diagAccW, diagAndBase, diagPurBase]; omega)
      (by dsimp [diagWTot]; omega)]
    unfold diagSeqDiagCodes
    rw [List.take_of_length_le hplen]
    exact acceptProb_seqDiag
      (by dsimp [diagWTot, diagPadW, diagAccW, diagAndBase, diagPurBase]; omega)
      (diagWAmp_pos k n) (diagQAmp_le_WAmp k n)
      (by dsimp [diagPurBase]; omega) (by dsimp [diagAndBase]; omega) (by dsimp [diagAccW]; omega)
      (by dsimp [diagWTot, diagPadW]; omega)
      (fun t ↦ xorInputCodes (BitString.lowBits n t) ++ diagAmpGs k n c)
      (hstep_sub_wf_all n c) prefs hplen
  refine ⟨hprob_padded, fun n prefs ↦ ?_, fun n ↦ ?_, fun n prefs hplen ↦ ?_⟩
  · unfold diagWReal diagWInt
    rw [Int.cast_sum, sum_div]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [acceptProb_eq_acceptGap (diagPaddedCodes k n (List.ofFn c) prefs)
      (hpadded_wf n (List.ofFn c) prefs) [], hpadded_hc]
    have hof : List.ofFn (inputState (diagWTot k n) []) = List.replicate (diagWTot k n) false := by
      apply List.ext_getElem (by rw [List.length_ofFn, List.length_replicate])
      intro i hi _
      rw [List.getElem_ofFn, List.getElem_replicate, inputState]; rfl
    rw [hof]
  · unfold diagWReal
    have h1 (c : Fin (diagLc k n) → Bool) :
        Cslib.Quantum.acceptProb (diagWTot k n) (diagPaddedCodes k n (List.ofFn c) []) [] = 1 := by
      rw [hprob_padded n (List.ofFn c) [] (Nat.zero_le _)]
      have hterm (z : Fin (diagQAmp k n) → Bool) :
          ‖applySeq ((List.range ([] : List Bool).length).map fun t ↦
              uncomputeProj (Circuit.eval (Circuit.ofCodes (diagWAmp k n)
                  (xorInputCodes (BitString.lowBits n t) ++ diagAmpGs k n (List.ofFn c))))
                (fun y ↦ y ⟨0, diagWAmp_pos k n⟩ = ([] : List Bool).getD t false))
            (embedState (blockEmb n (diagQAmp_le_WAmp k n))
              (inputState (diagWAmp k n) []) (ket z))‖ ^ 2 = 1 := by
        simp only [List.length_nil, List.range_zero, List.map_nil, applySeq_nil,
          LinearIsometry.norm_map, norm_ket, one_pow]
      simp_rw [hterm]
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (by positivity)]
    simp_rw [h1]
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · unfold diagWReal
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [hprob_padded n (List.ofFn c) (prefs ++ [false]) (by simp; omega),
      hprob_padded n (List.ofFn c) (prefs ++ [true]) (by simp; omega),
      hprob_padded n (List.ofFn c) prefs (by omega), ← mul_add, ← sum_add_distrib]
    refine congrArg (((2 : ℝ) ^ diagQAmp k n)⁻¹ * ·) (sum_congr rfl fun z _ ↦ ?_)
    let queryU (t : ℕ) :=
      Circuit.eval (Circuit.ofCodes (diagWAmp k n)
        (xorInputCodes (BitString.lowBits n t) ++ diagAmpGs k n (List.ofFn c)))
    have hsplit (b : Bool) :
        ((List.range (prefs ++ [b]).length).map fun t ↦
            uncomputeProj (queryU t)
              (fun y ↦ y ⟨0, diagWAmp_pos k n⟩ = (prefs ++ [b]).getD t false)) =
          ((List.range prefs.length).map fun t ↦
              uncomputeProj (queryU t) (fun y ↦ y ⟨0, diagWAmp_pos k n⟩ = prefs.getD t false)) ++
            [uncomputeProj (queryU prefs.length) (fun y ↦ y ⟨0, diagWAmp_pos k n⟩ = b)] := by
      rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
        List.map_singleton]
      refine congrArg₂ (· ++ ·) (List.map_congr_left fun t ht ↦ ?_) ?_
      · have ht' : t < prefs.length := List.mem_range.mp ht
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left ht']
      · simp [List.getD_eq_getElem?_getD]
    change ‖applySeq ((List.range (prefs ++ [false]).length).map fun t ↦
          uncomputeProj (queryU t) (fun y ↦ y ⟨0, diagWAmp_pos k n⟩ =
            (prefs ++ [false]).getD t false)) _‖ ^ 2 +
        ‖applySeq ((List.range (prefs ++ [true]).length).map fun t ↦
          uncomputeProj (queryU t) (fun y ↦ y ⟨0, diagWAmp_pos k n⟩ =
            (prefs ++ [true]).getD t false)) _‖ ^ 2 = _
    rw [hsplit false, hsplit true, applySeq_append, applySeq_append, applySeq_cons, applySeq_nil,
      applySeq_cons, applySeq_nil]
    set v := applySeq ((List.range prefs.length).map fun t ↦
        uncomputeProj (queryU t) (fun y ↦ y ⟨0, diagWAmp_pos k n⟩ = prefs.getD t false))
      (embedState (blockEmb n (diagQAmp_le_WAmp k n)) (inputState (diagWAmp k n) []) (ket z))
    set U := queryU prefs.length
    rw [norm_uncomputeProj_sq, norm_uncomputeProj_sq]
    have hcompl : (univ.filter fun y : Fin (diagWAmp k n) → Bool ↦
          y ⟨0, diagWAmp_pos k n⟩ = false) =
        (univ.filter fun y : Fin (diagWAmp k n) → Bool ↦
          y ⟨0, diagWAmp_pos k n⟩ = true)ᶜ := by
      ext y; simp
    rw [hcompl, measureProb_compl, LinearIsometryEquiv.norm_map]
    ring

/-- **Aaronson's unconditional `P^PP` quantum-advice circuit lower bound** (Aaronson 2006, Theorem
4): for every fixed exponent `k : ℕ`, `P^PP` is not contained in
`QuantumAdviceSIZEEventually (fun n ↦ n ^ k)`. -/
theorem not_PWithClassOracle_PP_subset_QuantumAdviceSIZEEventually (k : ℕ) :
    ¬ (PWithClassOracle (PP encBits) encBits ⊆ QuantumAdviceSIZEEventually (fun n ↦ n ^ k)) := by
  classical
  obtain ⟨hd_poly, hW_int_GapP⟩ := diag_poly_Wint k
  obtain ⟨hprob_padded, hW_real_eq, hW_real_nil, hW_real_halve⟩ := diag_prob_and_halve k
  have hS_pos (n : ℕ) : 0 < diagS k n := Nat.succ_pos _
  have hWsim_pos (n : ℕ) : 0 < diagWSim k n := by dsimp [diagWSim]; have := hS_pos n; omega
  have hnp_sim (n : ℕ) : n + diagPSim k n ≤ diagWSim k n := by dsimp [diagWSim, diagPSim]; omega
  have hWsim_le_mid (n : ℕ) : diagWSim k n ≤ diagWMid k n := Nat.le_add_right _ _
  have hQ_le_mid (n : ℕ) : n + diagQAmp k n ≤ diagWMid k n := by dsimp [diagWMid, diagWSim]; omega
  have hd_pos (n : ℕ) : 0 < diagD k n := by dsimp [diagD]; omega
  have he_sq_bound (n : ℕ) : 16 * (diagD k n) ^ 2 ≤ 2 ^ (diagEAmp k n) := by
    have hd_le : diagD k n ≤ diagB0 k n * diagEAmp k n := by
      have he1 : 1 ≤ diagEAmp k n := by dsimp [diagEAmp]; omega
      dsimp only [diagD, diagQAmp, diagRAmp, diagB0]
      have h1 : diagLc k n ≤ diagLc k n * diagEAmp k n := Nat.le_mul_of_pos_right _ he1
      have h2 : 4 ≤ 4 * diagEAmp k n := Nat.le_mul_of_pos_right _ he1
      nlinarith
    have hB_sq : (diagB0 k n) ^ 2 ≤ 2 ^ (2 * (diagB0 k n).size) := by
      rw [mul_comm 2, Nat.pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_size_self _).le 2
    calc
      16 * (diagD k n) ^ 2 ≤ 16 * (diagB0 k n * diagEAmp k n) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hd_le 2)
      _ = (diagB0 k n) ^ 2 * (16 * (diagEAmp k n) ^ 2) := by ring
      _ ≤ 2 ^ (2 * (diagB0 k n).size) * 2 ^ (2 * (diagB0 k n).size + 24) :=
        Nat.mul_le_mul hB_sq (sixteen_mul_sq_le_two_pow (diagB0 k n).size)
      _ = 2 ^ (diagEAmp k n) := by rw [← Nat.pow_add]; dsimp [diagEAmp]; congr 1; omega
  let decPair := Decoder.pair Decoder.unary Decoder.bits
  let O_PP : Set (List Bool) :=
    {w | 0 < diagWInt k ((decPair.decode w).1, (decPair.decode w).2 ++ [false]) -
      diagWInt k ((decPair.decode w).1, (decPair.decode w).2 ++ [true])}
  have hO_PP_mem : O_PP ∈ PP encBits := by
    have hdec := decPair.computableInPolyTime
    have hf0 : ComputableInPolyTime
        (fun w : List Bool ↦ ((decPair.decode w).1, (decPair.decode w).2 ++ [false]))
        encBits (encPair encUnary encBits) :=
      hdec.fst'.prod (ComputableInPolyTime.bitsAppend hdec.snd' (.const [false]))
    have hf1 : ComputableInPolyTime
        (fun w : List Bool ↦ ((decPair.decode w).1, (decPair.decode w).2 ++ [true]))
        encBits (encPair encUnary encBits) :=
      hdec.fst'.prod (ComputableInPolyTime.bitsAppend hdec.snd' (.const [true]))
    have hg0 : (diagWInt k ∘ fun w : List Bool ↦
        ((decPair.decode w).1, (decPair.decode w).2 ++ [false])) ∈ GapP encBits :=
      GapP.comp_mem hW_int_GapP hf0
    have hg1 : (diagWInt k ∘ fun w : List Bool ↦
        ((decPair.decode w).1, (decPair.decode w).2 ++ [true])) ∈ GapP encBits :=
      GapP.comp_mem hW_int_GapP hf1
    exact mem_PP_iff_exists_GapP.mpr ⟨_, GapP.sub_mem' hg0 hg1, fun _ ↦ Iff.rfl⟩
  -- Define the diagonalizing language `L ∈ P^{O_PP} ⊆ P^PP`.
  let lookupPrefix (n : ℕ) (prefs x : List Bool) : Bool :=
    (List.range prefs.length).any fun t ↦ decide (x = BitString.lowBits n t) && prefs.getD t false
  let decideL (x : List Bool) : Bool :=
    lookupPrefix x.length (greedyPrefs O_PP x.length (diagD k x.length)) x
  let L : Set (List Bool) := {x | decideL x = true}
  have hL_in_PO : L ∈ PWithOracle O_PP encBits := by
    refine ⟨decideL, ?_, fun _ ↦ Iff.rfl⟩
    have hstep_ppt : IsOraclePPTOn (encPair encBits encBits) encBits
        (fun pair : List Bool × List Bool ↦
          OracleComp.interpret ProbOracleComp.query (diagStep pair.1.length pair.2)) := by
      have hreq : ComputableInPolyTime
          (fun pair : List Bool × List Bool ↦ encPair encUnary encBits (pair.1.length, pair.2))
          (encPair encBits encBits) encBits :=
        (ComputableInPolyTime.of_eq (f := encPair encUnary encBits) (encOut := encBits)
          fun _ ↦ rfl).comp
          ((ComputableInPolyTime.length_bits.comp (.fst encBits encBits)).prod
            (.snd encBits encBits))
      have happ : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × Bool ↦ q.1.2 ++ [q.2])
          (encPair (encPair encBits encBits) encBool) encBits :=
        ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.fst (encPair encBits encBits) encBool).snd'
          ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
            (fun b ↦ [b])).comp (.snd (encPair encBits encBits) encBool))
      exact ((isOraclePPTOn_queryBit hreq).map_with
        (f := fun (pair : List Bool × List Bool) (b : Bool) ↦ pair.2 ++ [b]) happ).congr
        fun _ _ _ _ ↦ by
        simp only [diagStep, OracleComp.interpret_map]
    have hcount_poly : ComputableInPolyTime (fun x : List Bool ↦ diagD k x.length)
        encBits encUnary :=
      hd_poly.comp ComputableInPolyTime.length_bits
    have hit := IsOraclePPTOn.iterateWith_spec (input := encBits) (stateEncoding := encBits)
      (count := fun x : List Bool ↦ diagD k x.length) (initial := fun _ ↦ [])
      (step := fun x s ↦ OracleComp.interpret ProbOracleComp.query (diagStep x.length s))
      hcount_poly (ComputableInPolyTime.const []) hstep_ppt
      (fun _ i s ↦ s.length = i) (fun _ ↦ rfl)
      (fun _ _ _ _ hs _ hnext ↦ by
        simp only [diagStep, OracleComp.interpret_map] at hnext
        obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        simp [hs])
      hcount_poly.polyBounded fun _ _ _ hi hs ↦ by simpa [hs] using hi
    have hpost : ComputableInPolyTime
        (fun pair : List Bool × List Bool ↦ lookupPrefix pair.1.length pair.2 pair.1)
        (encPair encBits encBits) encBool := by
      have hpred : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × ℕ ↦
            decide (r.1.1 = BitString.lowBits r.1.1.length r.2) && r.1.2.getD r.2 false)
          (encPair (encPair encBits encBits) encUnary) encBool := by
        have hlow : ComputableInPolyTime
            (fun r : (List Bool × List Bool) × ℕ ↦ BitString.lowBits r.1.1.length r.2)
            (encPair (encPair encBits encBits) encUnary) encBits :=
          ComputableInPolyTime.bitsLow (by fun_prop)
            (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
        fun_prop
      dsimp only [lookupPrefix]
      exact ComputableInPolyTime.anyWithInput (by fun_prop) hpred
    have hprog_ppt : IsOraclePPTOn encBits encBits fun x : List Bool ↦
        OracleComp.interpret ProbOracleComp.query (diagProgram x.length (diagD k x.length)) := by
      simpa only [diagProgram, OracleComp.interpret_iterate] using hit.1
    refine ⟨fun x ↦ (fun prefs ↦ lookupPrefix x.length prefs x) <$>
        diagProgram x.length (diagD k x.length),
      (hprog_ppt.map_with (f := fun x prefs ↦ lookupPrefix x.length prefs x) hpost).congr
        fun _ _ _ _ ↦ by simp only [OracleComp.interpret_map],
      fun x ↦ by rw [OracleComp.interpret_map, interpret_diagProgram]; rfl⟩
  have hL_in_PPP : L ∈ PWithClassOracle (PP encBits) encBits := ⟨O_PP, hO_PP_mem, hL_in_PO⟩
  -- Halving upper bound on `diagWReal k n (greedyPrefs O_PP n j)`.
  have hgreedy_ub (n : ℕ) : ∀ j ≤ diagD k n,
      diagWReal k n (greedyPrefs O_PP n j) ≤ (2 : ℝ) ^ diagLc k n / (2 : ℝ) ^ j := by
    intro j hj
    induction j with
    | zero => rw [greedyPrefs, hW_real_nil, pow_zero, div_one]
    | succ j ih =>
      set s := greedyPrefs O_PP n j
      have hs_len : s.length = j := length_greedyPrefs O_PP n j
      have hhalve := hW_real_halve n s (by omega)
      have hposH : (0 : ℝ) < (2 : ℝ) ^ diagHTot k n := by positivity
      have hmem_iff : encPair encUnary encBits (n, s) ∈ O_PP ↔
          diagWReal k n (s ++ [true]) < diagWReal k n (s ++ [false]) := by
        simp only [O_PP, Set.mem_ofPred_eq, decPair.decode_enc, sub_pos]
        rw [hW_real_eq, hW_real_eq, div_lt_div_iff_of_pos_right hposH]
        exact_mod_cast Iff.rfl
      have hstep_le : diagWReal k n (greedyPrefs O_PP n (j + 1)) ≤ diagWReal k n s / 2 := by
        by_cases hmem : encPair encUnary encBits (n, s) ∈ O_PP
        · rw [greedyPrefs_succ_of_mem hmem]
          have hlt := hmem_iff.mp hmem
          linarith
        · rw [greedyPrefs_succ_of_not_mem hmem]
          have hle : diagWReal k n (s ++ [false]) ≤ diagWReal k n (s ++ [true]) :=
            not_lt.mp (mt hmem_iff.mpr hmem)
          linarith
      calc
        diagWReal k n (greedyPrefs O_PP n (j + 1))
          ≤ diagWReal k n s / 2 := hstep_le
        _ ≤ ((2 : ℝ) ^ diagLc k n / (2 : ℝ) ^ j) / 2 := by linarith [ih (by omega)]
        _ = (2 : ℝ) ^ diagLc k n / (2 : ℝ) ^ (j + 1) := by rw [pow_succ, div_div]
  -- Derive contradiction from `P^PP ⊆ QuantumAdviceSIZEEventually (fun n ↦ n ^ k)`.
  intro hsub
  obtain ⟨N₀, W_raw, m_raw, hW_raw, gs_raw, adv_raw, hwf_raw, hL_raw⟩ := hsub hL_in_PPP
  obtain ⟨c_d, deg_d, hp_d⟩ := hd_poly.polyBounded.exists_le
  let p_d : Polynomial ℕ := Polynomial.C c_d * (Polynomial.X + 1) ^ deg_d
  obtain ⟨N₁, hN₁⟩ := exists_poly_le_two_pow p_d
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = max (max N₀ N₁) 1 := ⟨_, rfl⟩
  have hn_N₀ : N₀ ≤ n := hn_def ▸ (le_max_left N₀ N₁).trans (le_max_left _ 1)
  have hn_N₁ : N₁ ≤ n := hn_def ▸ (le_max_right N₀ N₁).trans (le_max_left _ 1)
  have hn_pos : 0 < n := hn_def ▸ Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ 1)
  have h1 : diagD k n ≤ p_d.eval n := by
    have := hp_d n
    rw [show (encUnary n).length = n from List.length_replicate] at this
    simpa [p_d] using this
  have hd_le_2n : diagD k n ≤ 2 ^ n := h1.trans (hN₁ n hn_N₁)
  obtain ⟨-, hnorm_raw, hgs_wf_raw, hgs_len_raw⟩ := hwf_raw n hn_N₀
  have hlen_S : (gs_raw n).length ≤ diagS k n := hgs_len_raw.trans (Nat.le_succ _)
  obtain ⟨gs', ψ', hgs'_len, hgs'_wf_raw, hψ'_norm, hgs'_eq_raw⟩ :=
    exists_compressed_advice_circuit (S := diagS k n) hn_pos (hW_raw n) hgs_wf_raw hlen_S hnorm_raw
  have hgs'_wf : ∀ g ∈ gs', WellFormed (diagWSim k n) g := hgs'_wf_raw
  have hcStar_ex : ∃ c : Fin (diagLc k n) → Bool,
      decodeCircuit (diagWSim k n) (diagS k n) (diagB k n) (List.ofFn c) = gs' :=
    exists_code_decodeCircuit (W := diagWSim k n) (S := diagS k n) hgs'_wf hgs'_len
  obtain ⟨cStar, hcStar⟩ := hcStar_ex
  obtain ⟨prefs, hprefs_def⟩ : ∃ p, p = greedyPrefs O_PP n (diagD k n) := ⟨_, rfl⟩
  have hprefs_len : prefs.length = diagD k n := by
    rw [hprefs_def]; exact length_greedyPrefs O_PP n (diagD k n)
  let Ψ : Qubits (diagQAmp k n) := tensorPowerQubits (2 * diagRAmp k n) (diagPSim k n) ψ'
  have hΨ_norm : ‖Ψ‖ = 1 := norm_tensorPowerQubits hψ'_norm
  let Φ_Ψ : Qubits (diagWAmp k n) :=
    embedState (blockEmb n (diagQAmp_le_WAmp k n)) (inputState (diagWAmp k n) []) Ψ
  have hΦΨ_norm : ‖Φ_Ψ‖ = 1 := by rw [LinearIsometry.norm_map, hΨ_norm]
  let queryU (t : ℕ) : Qubits (diagWAmp k n) ≃ₗᵢ[ℂ] Qubits (diagWAmp k n) :=
    Circuit.eval (Circuit.ofCodes (diagWAmp k n)
      (xorInputCodes (BitString.lowBits n t) ++ diagAmpGs k n (List.ofFn cStar)))
  let opsStar : List (Qubits (diagWAmp k n) →ₗ[ℂ] Qubits (diagWAmp k n)) :=
    (List.range prefs.length).map fun t ↦
      uncomputeProj (queryU t) (fun y ↦ y ⟨0, diagWAmp_pos k n⟩ = prefs.getD t false)
  have hL_raw_n : ∀ (m : ℕ) (x : List Bool) (hx : x.length = m), N₀ ≤ m →
      (x ∈ L → 2 / 3 ≤ rawVerifierAcceptProb (W_raw m) (m_raw m)
          ((by rw [hx]; exact hW_raw m) : x.length + m_raw m ≤ W_raw m)
          (gs_raw m) x (adv_raw m)) ∧
      (x ∉ L → rawVerifierAcceptProb (W_raw m) (m_raw m)
          ((by rw [hx]; exact hW_raw m) : x.length + m_raw m ≤ W_raw m)
          (gs_raw m) x (adv_raw m) ≤ 1 / 3) := by
    intro m x hx hm; subst hx; exact hL_raw x hm
  have hstep_disp (t : ℕ) (ht : t < diagD k n) :
      ‖uncomputeProj (queryU t) (fun y ↦ y ⟨0, diagWAmp_pos k n⟩ = prefs.getD t false) Φ_Ψ - Φ_Ψ‖ ≤
        (4 * (diagD k n : ℝ))⁻¹ := by
    let x_t : List Bool := BitString.lowBits n t
    have hxt_len : x_t.length = n := BitString.length_lowBits n t
    have hxt_in_L : x_t ∈ L ↔ prefs.getD t false = true := by
      simp only [L, Set.mem_ofPred_eq, decideL, hxt_len, ← hprefs_def, lookupPrefix, hprefs_len,
        List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨t', ht', heq, hbit⟩
        have ht_eq : t = t' := by
          have h1 := ofBits_lowBits (lt_of_lt_of_le ht hd_le_2n)
          have h2 := ofBits_lowBits (lt_of_lt_of_le ht' hd_le_2n)
          rw [← h1, ← h2]; exact congrArg ofBits heq
        rw [← ht_eq] at hbit; exact hbit
      · intro hbit
        exact ⟨t, ht, rfl, hbit⟩
    have hxor_eval :
        Circuit.eval (Circuit.ofCodes (diagWAmp k n) (xorInputCodes x_t)) Φ_Ψ =
          embedState (blockEmb n (diagQAmp_le_WAmp k n)) (inputState (diagWAmp k n) x_t) Ψ := by
      have hcl_x : IsClassical (diagWAmp k n) (xorInputCodes x_t) :=
        isClassical_xorInputCodes (by have := diagQAmp_le_WAmp k n; omega)
      dsimp only [Φ_Ψ]
      rw [← sum_smul_ket Ψ]
      simp only [map_sum, map_smul, embedState_ket, Circuit.eval_ofCodes_ket hcl_x,
        classicalRun_xorInputCodes_embedState (diagQAmp_le_WAmp k n) hxt_len]
    have hU_eval :
        queryU t Φ_Ψ =
          Circuit.eval (Circuit.ofCodes (diagWAmp k n)
              (QMAAmplify.codes n (diagPSim k n) (diagWMid k n) (diagRAmp k n) gs'))
            (embedState (blockEmb n (diagQAmp_le_WAmp k n)) (inputState (diagWAmp k n) x_t) Ψ) := by
      dsimp only [queryU, diagAmpGs]
      rw [hcStar, Circuit.ofCodes_append, Quantum.Circuit.eval_append, hxor_eval]
    have hraw_eq :
        measureProb
            (Circuit.eval (Circuit.ofCodes (diagWSim k n) gs')
              (embedState (blockEmb n (hnp_sim n)) (inputState (diagWSim k n) x_t) ψ'))
            (accepting (diagWSim k n)) =
          rawVerifierAcceptProb (W_raw n) (m_raw n)
            ((by rw [hxt_len]; exact hW_raw n) : x_t.length + m_raw n ≤ W_raw n) (gs_raw n)
            x_t (adv_raw n) := by
      have h2 := norm_restrictOutcomes_sq_eq_rawVerifierAcceptProb (diagWSim k n) (diagPSim k n)
        x_t (by rw [hxt_len]; exact hnp_sim n) gs' ψ'
      rw [norm_restrictOutcomes_sq] at h2
      have hblk : blockEmb n (hnp_sim n) =
          blockEmb x_t.length (by rw [hxt_len]; exact hnp_sim n) := by
        ext i; simp [hxt_len]
      rw [hblk, h2]
      exact hgs'_eq_raw x_t hxt_len
    have hfail_le :
        measureProb (queryU t Φ_Ψ)
            (univ.filter fun y ↦ ¬ (y ⟨0, diagWAmp_pos k n⟩ = prefs.getD t false)) ≤
          ((2 : ℝ) ^ diagEAmp k n)⁻¹ := by
      have hacc_raw := hL_raw_n n x_t hxt_len hn_N₀
      rw [hU_eval]
      have he_le : ((8 : ℝ) / 9) ^ diagRAmp k n ≤ ((2 : ℝ) ^ diagEAmp k n)⁻¹ :=
        eight_ninths_pow_six_mul_le (diagEAmp k n)
      cases hbit : prefs.getD t false
      · have hnot : x_t ∉ L := fun h ↦ Bool.false_ne_true (hbit.symm.trans (hxt_in_L.mp h))
        have hrej_raw :
            measureProb
              (Circuit.eval (Circuit.ofCodes (diagWSim k n) gs')
                (embedState (blockEmb n (hnp_sim n)) (inputState (diagWSim k n) x_t) ψ'))
              (accepting (diagWSim k n)) ≤ 1 / 3 := by
          rw [hraw_eq]; exact hacc_raw.2 hnot
        have hamp_le := measureProb_qmaAmplify_tensorPower_le (hnp_sim n) (hWsim_le_mid n)
          (hQ_le_mid n) (hWsim_pos n) hgs'_wf hxt_len hψ'_norm hrej_raw
        have hfilt : (univ.filter fun y : Fin (diagWAmp k n) → Bool ↦
              ¬ (y ⟨0, diagWAmp_pos k n⟩ = false)) =
            accepting (diagWAmp k n) := by
          ext y; simp [mem_accepting (diagWAmp_pos k n)]
        rw [hfilt]
        exact hamp_le.trans he_le
      · have hyes : x_t ∈ L := hxt_in_L.mpr hbit
        have hacc_c :
            2 / 3 ≤
              measureProb
                (Circuit.eval (Circuit.ofCodes (diagWSim k n) gs')
                  (embedState (blockEmb n (hnp_sim n)) (inputState (diagWSim k n) x_t) ψ'))
                (accepting (diagWSim k n)) := by
          rw [hraw_eq]; exact hacc_raw.1 hyes
        have hamp_ge :
            1 - ((8 : ℝ) / 9) ^ diagRAmp k n ≤
              measureProb
                (Circuit.eval (Circuit.ofCodes (diagWAmp k n)
                    (QMAAmplify.codes n (diagPSim k n) (diagWMid k n) (diagRAmp k n) gs'))
                  (embedState (blockEmb n (diagQAmp_le_WAmp k n))
                    (inputState (diagWAmp k n) x_t) Ψ))
                (accepting (diagWAmp k n)) :=
          measureProb_qmaAmplify_tensorPower_ge (hnp_sim n) (hWsim_le_mid n)
            (hQ_le_mid n) (hWsim_pos n) hgs'_wf hxt_len hψ'_norm hacc_c
        have hfilt : (univ.filter fun y : Fin (diagWAmp k n) → Bool ↦
              ¬ (y ⟨0, diagWAmp_pos k n⟩ = true)) =
            (accepting (diagWAmp k n))ᶜ := by
          ext y; simp [mem_accepting (diagWAmp_pos k n)]
        rw [hfilt, measureProb_compl, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map,
          hΨ_norm, one_pow]
        linarith
    have hsq_le :
        ‖uncomputeProj (queryU t)
            (fun y ↦ y ⟨0, diagWAmp_pos k n⟩ = prefs.getD t false) Φ_Ψ - Φ_Ψ‖ ^ 2 ≤
          ((4 * (diagD k n : ℝ))⁻¹) ^ 2 := by
      rw [norm_uncomputeProj_sub_sq]
      refine hfail_le.trans ?_
      rw [inv_pow]
      have hpos1 : (0 : ℝ) < (4 * (diagD k n : ℝ)) ^ 2 := by
        have : (0 : ℝ) < diagD k n := by exact_mod_cast hd_pos n
        positivity
      rw [inv_le_inv₀ (by positivity) hpos1]
      have h16 : (16 : ℝ) * (diagD k n : ℝ) ^ 2 ≤ (2 : ℝ) ^ diagEAmp k n := by
        exact_mod_cast he_sq_bound n
      linarith
    have hpos_rhs : (0 : ℝ) ≤ (4 * (diagD k n : ℝ))⁻¹ := by positivity
    exact (sq_le_sq₀ (norm_nonneg _) hpos_rhs).mp hsq_le
  have hcon : ∀ M ∈ opsStar, ∀ w, ‖M w‖ ≤ ‖w‖ := by
    intro M hM w
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hM
    exact norm_uncomputeProj_le _ _ w
  have hsum_disp : (opsStar.map fun M ↦ ‖M Φ_Ψ - Φ_Ψ‖).sum ≤ 1 / 4 := by
    dsimp only [opsStar]
    rw [List.map_map]
    have hle : ∀ m ≤ diagD k n,
        ((List.range m).map fun t ↦
          ‖uncomputeProj (queryU t)
            (fun y ↦ y ⟨0, diagWAmp_pos k n⟩ = prefs.getD t false) Φ_Ψ - Φ_Ψ‖).sum ≤
          (m : ℝ) * (4 * (diagD k n : ℝ))⁻¹ := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        push_cast
        linarith [ih (by omega), hstep_disp m (by omega)]
    rw [hprefs_len]
    have hdn_ne : (diagD k n : ℝ) ≠ 0 := by exact_mod_cast (hd_pos n).ne'
    calc
      _ ≤ (diagD k n : ℝ) * (4 * (diagD k n : ℝ))⁻¹ := hle (diagD k n) le_rfl
      _ = 1 / 4 := by field_simp
  have hsurv : (1 : ℝ) / 2 ≤ ‖applySeq opsStar Φ_Ψ‖ ^ 2 := by
    have h1 := one_sub_two_mul_le_norm_sq_applySeq opsStar hcon hΦΨ_norm
    linarith
  have hlin_applySeq : ∀ (ops : List (Qubits (diagWAmp k n) →ₗ[ℂ] Qubits (diagWAmp k n))),
      ∃ A : Qubits (diagWAmp k n) →ₗ[ℂ] Qubits (diagWAmp k n), ∀ v, A v = applySeq ops v := by
    intro ops; induction ops with
    | nil => exact ⟨LinearMap.id, fun _ ↦ rfl⟩
    | cons M ops ih => obtain ⟨A, hA⟩ := ih; exact ⟨A ∘ₗ M, fun v ↦ hA (M v)⟩
  obtain ⟨A_seq, hA_seq⟩ := hlin_applySeq opsStar
  let A_wit : Qubits (diagQAmp k n) →ₗ[ℂ] Qubits (diagWAmp k n) :=
    A_seq ∘ₗ (embedState (blockEmb n (diagQAmp_le_WAmp k n))
      (inputState (diagWAmp k n) [])).toLinearMap
  have hcs_lb :
      (1 : ℝ) / 2 ≤
        ∑ z : Fin (diagQAmp k n) → Bool,
          ‖applySeq opsStar
            (embedState (blockEmb n (diagQAmp_le_WAmp k n))
              (inputState (diagWAmp k n) []) (ket z))‖ ^ 2 := by
    have h := norm_apply_sq_le_sum_ket A_wit hΨ_norm
    have h1 : A_wit Ψ = applySeq opsStar Φ_Ψ := hA_seq Φ_Ψ
    have h2 (z : Fin (diagQAmp k n) → Bool) :
        A_wit (ket z) = applySeq opsStar
          (embedState (blockEmb n (diagQAmp_le_WAmp k n))
            (inputState (diagWAmp k n) []) (ket z)) := by
      dsimp only [A_wit]; rw [LinearMap.comp_apply]; exact hA_seq _
    simp_rw [h1, h2] at h; exact hsurv.trans h
  have hW_lb : ((2 : ℝ) ^ diagQAmp k n)⁻¹ * (1 / 2) ≤ diagWReal k n prefs := by
    unfold diagWReal
    have hsingle :
        Cslib.Quantum.acceptProb (diagWTot k n) (diagPaddedCodes k n (List.ofFn cStar) prefs) [] ≤
          ∑ c : Fin (diagLc k n) → Bool,
            Cslib.Quantum.acceptProb (diagWTot k n) (diagPaddedCodes k n (List.ofFn c) prefs) [] :=
      Finset.single_le_sum (f := fun c : Fin (diagLc k n) → Bool ↦
          Cslib.Quantum.acceptProb (diagWTot k n) (diagPaddedCodes k n (List.ofFn c) prefs) [])
        (fun c _ ↦ acceptProb_nonneg _ _ _) (mem_univ cStar)
    refine le_trans ?_ hsingle
    rw [hprob_padded n (List.ofFn cStar) prefs hprefs_len.le]
    exact mul_le_mul_of_nonneg_left hcs_lb (by positivity)
  have hW_ub : diagWReal k n prefs ≤ ((2 : ℝ) ^ diagQAmp k n)⁻¹ * (1 / 16) := by
    rw [hprefs_def]
    have h := hgreedy_ub n (diagD k n) le_rfl
    have hpow : (2 : ℝ) ^ diagLc k n / (2 : ℝ) ^ diagD k n =
        ((2 : ℝ) ^ diagQAmp k n)⁻¹ * (1 / 16) := by
      dsimp only [diagD]; rw [pow_add, pow_add]; norm_num; field_simp
    rwa [hpow] at h
  have h2Q_pos : (0 : ℝ) < ((2 : ℝ) ^ diagQAmp k n)⁻¹ := by positivity
  nlinarith

/-- **Unconditional `P^PP` lower bound against `QuantumAdviceSIZE (fun n ↦ n ^ k)`**. -/
theorem not_PWithClassOracle_PP_subset_QuantumAdviceSIZE (k : ℕ) :
    ¬ (PWithClassOracle (PP encBits) encBits ⊆ QuantumAdviceSIZE (fun n ↦ n ^ k)) :=
  fun hsub ↦ not_PWithClassOracle_PP_subset_QuantumAdviceSIZEEventually k
    (hsub.trans (QuantumAdviceSIZE_subset_QuantumAdviceSIZEEventually _))

-- Non-vacuity check: `not_PWithClassOracle_PP_subset_QuantumAdviceSIZE 2` and unary sharpness.
example :
    ¬ (PWithClassOracle (PP encBits) encBits ⊆ QuantumAdviceSIZE (fun n ↦ n ^ 2)) ∧
    {x : List Bool | x.length ∈ ({0, 3} : Set ℕ)} ∈ QuantumAdviceSIZEEventually (fun n ↦ n ^ 1) :=
  ⟨not_PWithClassOracle_PP_subset_QuantumAdviceSIZE 2,
    unaryLanguage_mem_QuantumAdviceSIZEEventually_pow_one {0, 3}⟩

end PaperLib.Computability.Quantum
