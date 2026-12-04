/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.BooleanCircuitSAT
public import PaperLib.Computability.Complexity.EncodedWitnessIOP
public import PaperLib.InformationTheory.Coding.SpielmanCode

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.HyperPlonkIOP

/-!
# HyperPlonk Encoded-Witness IOP for Boolean Circuits

Under standard Lean axioms, this module formalizes the information-theoretic HyperPlonk
encoded-witness interactive oracle proof (EW-IOP) for De Morgan Boolean circuit satisfiability
and pairs it with TensorSwitch interactive local decoding over Spielman square-tensor codes:

1. **Unconditional HyperPlonk EW-IOP (`hyperplonk_circuit_ewiop`)**: compiles `2 ^ (2 * μ)`-row
   reindexed PLONK arithmetization (`PlonkTable.reindex (rowPerm2D hs)`) into `29` committed
   `s × s` square-tensor matrices and `77` batched bilinear evaluations verified via
   `tsBatchIOPTree`, amplified by sequential repetition (`EncodedWitnessIOP.repeatSeq`) to achieve
   perfect completeness, arbitrary soundness error `ε > 0` at proximity `δ ∈ (0, δ₀ ^ 2 / 4)`,
   `O(log N' + 1)` rounds, batches, queries, and verifier messages, and `O(N')` total proof length
   over odd-characteristic finite fields of size `cField * (N' + 2) ^ 2`.
2. **Modular Spielman & TensorSwitch instantiations (`padded_tensorswitch_decoder`,
   `exists_circuit_ewiop_spielman`, `exists_circuit_ewiop_with_decoder`)**: instantiates
   `spielman_linear_encodable_code` and `tensorswitch_interactive_local_decoder` on the shared
   linear-size padded square-tensor code `E_code := (E₀.tensor E₀).padRestrict ...` with field
   size `cField * (N' + 2) ^ dField ≤ |F|` and arbitrary error `ε > 0`.

## Main results

* `PaperLib.Complexity.hyperplonk_circuit_ewiop`: unconditional HyperPlonk encoded-witness IOP for
  Boolean circuit satisfiability over square-tensor codes with arbitrary `ε > 0`.
* `PaperLib.Complexity.padded_tensorswitch_decoder`: padded TensorSwitch interactive local decoder
  over `cField * (N' + 2) ^ dField` fields with arbitrary decoding error `ε > 0`.
* `PaperLib.Complexity.exists_circuit_ewiop_spielman`: standalone linear-size Spielman-based
  HyperPlonk EW-IOP for Boolean circuits.
* `PaperLib.Complexity.exists_circuit_ewiop_with_decoder`: combined circuit EW-IOP and interactive
  local decoder sharing a single linear-size square-tensor code.

## References

* E. Ben-Sasson, A. Chiesa, and N. Spooner, *Interactive oracle proofs*, Proceedings of the 14th
  International Conference on Theory of Cryptography (TCC 2016-B), Part II, LNCS **9986**,
  Springer, 31–60, `doi:10.1007/978-3-662-53644-5_2`.
* B. Chen, B. Bünz, D. Boneh, and Z. Zhang, *HyperPlonk: Plonk with linear-time prover and
  high-degree custom gates*, Advances in Cryptology – EUROCRYPT 2023, Part II, LNCS **14005**,
  Springer, 499–530, `doi:10.1007/978-3-031-30617-4_17`.
* A. Chiesa, Y. Hu, M. Maller, P. Mishra, N. Vesely, and N. Ward, *Marlin: Preprocessing zkSNARKs
  with universal and updatable SRS*, Advances in Cryptology – EUROCRYPT 2020, Part I, LNCS
  **12105**, Springer, 738–768, `doi:10.1007/978-3-030-45721-1_26`.
* B. Bünz, G. Fenzi, R. D. Rothblum, and W. Wang, *TensorSwitch: Nearly Optimal Polynomial
  Commitments from Tensor Codes*, Advances in Cryptology – CRYPTO 2026, Lecture Notes in Computer
  Science, Springer, 297–329, `doi:10.1007/978-3-032-35424-2_11`.
* D. A. Spielman, *Linear-time encodable and decodable error-correcting codes*, IEEE Transactions
  on Information Theory **42** (1996), no. 6, 1723–1731, `doi:10.1109/18.556668`.

## Tags

HyperPlonk, encoded-witness IOP, TensorSwitch, Boolean circuits, PLONK, interactive oracle proofs
-/

public section

open scoped BigOperators ENNReal
open Cslib.Circuits Cslib.Probability PaperLib.Coding

namespace PaperLib.Complexity

universe u

/-! ### 1. Unconditional HyperPlonk Encoded-Witness IOP Theorem -/

private lemma log_sq_squareSide_le {N' : ℕ} (hN' : 1 ≤ N') :
    Nat.log 2 (squareSide N' * squareSide N') + 1 ≤ 3 * (Nat.log 2 N' + 1) := by
  have h1 : Nat.log 2 (squareSide N' * squareSide N') ≤ Nat.log 2 (4 * N') :=
    Nat.log_mono_right (squareSide_mul_self_le_four_mul hN')
  have hmul : ∀ q ≠ 0, Nat.log 2 (q * 2) = Nat.log 2 q + 1 := fun q hq ↦
    Nat.log_mul_base (by omega) hq
  have h2 : Nat.log 2 (4 * N') = Nat.log 2 N' + 2 :=
    calc Nat.log 2 (4 * N') = Nat.log 2 ((N' * 2) * 2) := by ring_nf
      _ = Nat.log 2 (N' * 2) + 1 := hmul (N' * 2) (by omega)
      _ = Nat.log 2 N' + 2 := by rw [hmul N' (by omega)]
  omega

private lemma exists_repCount_pow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ tRep : ℕ, 1 ≤ tRep ∧ ((1 : ℝ) / 12) ^ tRep ≤ ε := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 : ℝ) / 12 < 1)
  refine ⟨m + 1, by omega, ?_⟩
  have hle : ((1 : ℝ) / 12) ^ (m + 1) ≤ ((1 : ℝ) / 12) ^ m := by
    rw [pow_succ']
    exact mul_le_of_le_one_left (pow_nonneg (by norm_num) m) (by norm_num)
  exact hle.trans hm.le

/-- **Unconditional HyperPlonk encoded-witness IOP for Boolean circuits**
(Chen–Bünz–Boneh–Zhang, EUROCRYPT 2023; Chiesa–Hu–Maller–Mishra–Vesely–Ward, EUROCRYPT 2020;
Bünz–Fenzi–Rothblum–Wang, CRYPTO 2026): proved under standard Lean axioms by compiling
`compileBoolCircuitPlonk` reindexed by `rowPerm2D` with `plonk_polyIOP_soundness`,
`tsBatchIOPTree_soundness`, and `tRep`-fold sequential repetition to achieve arbitrary soundness
error `ε > 0`. -/
theorem hyperplonk_circuit_ewiop
    {cLen : ℕ} {δ₀ : ℝ}
    (hcLen : 2 ≤ cLen) (hδ₀ : 0 < δ₀)
    {δ ε : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀ ^ 2 / 4) (hε : 0 < ε) :
    ∃ (cField dField cParam : ℕ),
      1 ≤ cField ∧ 1 ≤ dField ∧ 2 ≤ cParam ∧
      ∀ (n m S kOut : ℕ),
        let N' := S + n + m + kOut
        1 ≤ N' →
        let s := squareSide N'
        ∀ (F : Type u) [Field F] [DecidableEq F] [Fintype F],
          (2 : F) ≠ 0 →
          cField * (N' + 2) ^ dField ≤ Fintype.card F →
          ∀ (E₀ : LinearEncodableCode F s (cLen * s)),
            δ₀ ≤ encodingRelDist E₀.encode →
            ∃ E : EncodedWitnessIOP F
                (BooleanCircuitSatRel (n := n) (m := m) (S := S) (kOut := kOut))
                (encodeBoolSatWitness F (S + n + m + kOut))
                ((E₀.tensor E₀).padRestrict (le_squareSide_mul_self N')).encode,
              E.PerfectCompleteness ∧
              E.HasSoundnessAt δ ε ∧
              ∀ inst : BooleanCircuitSatInst n m S kOut,
                E.auxRounds inst ≤ cParam * (Nat.log 2 N' + 1) ∧
                (cLen * s) * (cLen * s) + (∑ j : Fin (E.auxRounds inst), E.auxLen inst j) ≤
                  cParam * N' ∧
                ∀ t ∈ (E.verifier inst).support,
                  ∀ P : CausalIOPProver (E.auxRounds inst + 1)
                      (Fin.cons ((cLen * s) * (cLen * s)) (E.auxLen inst)) (List F) F,
                    t.batchesMade (fun _ ↦ PUnit.unit) P Fin.elim0 ≤
                      cParam * (Nat.log 2 N' + 1) ∧
                    t.proofQueriesMade (fun _ ↦ PUnit.unit) P Fin.elim0 ≤
                      cParam * (Nat.log 2 N' + 1) ∧
                    t.verMsgCostMade List.length (fun _ ↦ PUnit.unit) P Fin.elim0 ≤
                      cParam * (Nat.log 2 N' + 1) := by
  obtain ⟨tRep, htRep1, htRep_err⟩ := exists_repCount_pow_le hε
  obtain ⟨q, hq1, hq_miss⟩ := exists_sample_count_miss_prob_le (p := δ / 4) (B := (1 : ℝ) / 200)
    (by linarith) (by norm_num)
  let R_vec := tsNumVecs 29 77 q
  let L_eq := tsNumEqs 29 77 q q
  let cField : ℕ := max 9600 (40 * (1000 + 20 * cLen + L_eq))
  let cLenTot : ℕ := 116 * cLen ^ 2 + 128 * (R_vec + 1) + R_vec + 221
  let cBase : ℕ := max cLenTot (max 40 (29 * q * q + 160 * R_vec + 800 + 2 * q))
  let cParam : ℕ := tRep * cBase
  refine ⟨cField, 2, cParam, by dsimp [cField]; omega, by omega, by
    have : 40 ≤ cBase := le_trans (le_max_left _ _) (le_max_right _ _)
    dsimp [cParam]; nlinarith, ?_⟩
  intro n m S kOut N' hN' s F _ _ _ h2 hcard E₀ hδ₀_dist
  classical
  have hs1 : 1 ≤ s := one_le_squareSide N'
  have hN'_ss : N' ≤ s * s := le_squareSide_mul_self N'
  have hss4 : s * s ≤ 4 * N' := squareSide_mul_self_le_four_mul hN'
  have hs2 : s ≤ 2 * N' := by
    by_contra h
    have h1 : 2 * N' + 1 ≤ s := by omega
    have h2' : (2 * N' + 1) * (2 * N' + 1) ≤ s * s := Nat.mul_le_mul h1 h1
    have h3' : 4 * N' < (2 * N' + 1) * (2 * N' + 1) := by
      have : (2 * N' + 1) * (2 * N' + 1) = 4 * N' * N' + 4 * N' + 1 := by ring
      omega
    omega
  let ℓ : ℕ := cLen * s
  have hℓ1 : 1 ≤ ℓ := Nat.mul_pos (by omega) hs1
  have : NeZero ℓ := ⟨by omega⟩
  let μ : ℕ := Nat.clog 2 s
  have hs : s ≤ 2 ^ μ := Nat.le_pow_clog (by omega : 1 < 2) s
  have h2s : 2 ^ μ ≤ 2 * s := pow_clog_le_two_mul hs1
  have hμ1_le : μ + 1 ≤ 2 * s := clog_add_one_le_two_mul hs1
  have hμ_log : μ ≤ 3 * (Nat.log 2 N' + 1) :=
    (clog_le_log_sq_add_one hs1).trans (log_sq_squareSide_le hN')
  have h2ν_eq : 2 ^ (2 * μ) = 2 ^ μ * 2 ^ μ := by rw [two_mul, pow_add]
  have hss_2ν : s * s ≤ 2 ^ (2 * μ) := by rw [h2ν_eq]; exact Nat.mul_le_mul hs hs
  have hN_2ν : N' ≤ 2 ^ (2 * μ) := hN'_ss.trans hss_2ν
  have h2ν_le : 2 ^ (2 * μ) ≤ 16 * N' := by
    have : 2 ^ (2 * μ) ≤ (2 * s) * (2 * s) := h2ν_eq ▸ Nat.mul_le_mul h2s h2s
    nlinarith
  let c : ℕ := 8 * (μ + 1)
  have hc8 : 8 ≤ c := by dsimp [c]; omega
  have hc1 : 1 ≤ c := by omega
  have : NeZero c := ⟨by omega⟩
  have hc2μ_le : c * 2 ^ μ ≤ 128 * N' := by
    have : c * 2 ^ μ ≤ 8 * (2 * s) * (2 * s) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 8 hμ1_le) h2s
    nlinarith
  have hμ_le_N : μ ≤ 8 * N' := by omega
  have hsqN : N' + 2 ≤ (N' + 2) ^ 2 := Nat.le_self_pow (by omega) _
  have hcard_fc : 600 * (μ + 1) ^ 2 ≤ Fintype.card F := by
    have h1 : μ + 1 ≤ 4 * (N' + 2) := by omega
    have h2' : (μ + 1) ^ 2 ≤ 16 * (N' + 2) ^ 2 := by nlinarith
    have h3' : 600 * (μ + 1) ^ 2 ≤ 9600 * (N' + 2) ^ 2 := by omega
    exact h3'.trans ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hcard)
  have hℓ_card : ℓ ≤ Fintype.card F := by
    have h1 : ℓ ≤ 4 * cLen * (N' + 2) ^ 2 := by
      calc ℓ = cLen * s := rfl
        _ ≤ cLen * (4 * (N' + 2) ^ 2) := Nat.mul_le_mul_left cLen (by omega)
        _ = 4 * cLen * (N' + 2) ^ 2 := by ring
    exact h1.trans ((Nat.mul_le_mul_right _ (by dsimp [cField]; omega)).trans hcard)
  have h4ν_card : 4 * 2 ^ (2 * μ) ≤ Fintype.card F := by
    have h1 : 4 * 2 ^ (2 * μ) ≤ 64 * (N' + 2) ^ 2 := by nlinarith
    exact h1.trans ((Nat.mul_le_mul_right _ (by dsimp [cField]; omega)).trans hcard)
  obtain ⟨fc, hfc_good⟩ := exists_good_foldableCode h2 μ hcard_fc
  have hsum_len : ℓ * ℓ + (∑ j : Fin (hpAuxR μ), hpAuxLen ℓ c μ q j) ≤ cLenTot * N' :=
    hpAuxLen_sum_le hN' rfl hss4 hc2μ_le hμ_le_N
  let E₁ : EncodedWitnessIOP F
      (BooleanCircuitSatRel (n := n) (m := m) (S := S) (kOut := kOut))
      (encodeBoolSatWitness F (S + n + m + kOut))
      ((E₀.tensor E₀).padRestrict hN'_ss).encode :=
    { auxRounds := fun _ ↦ hpAuxR μ
      auxLen := fun _ ↦ hpAuxLen ℓ c μ q
      verifier := fun inst ↦ (PMF.uniformOfFintype (HpCoins F ℓ c μ q)).map
        (hpTree hc1 hs hN_2ν hℓ_card h4ν_card E₀ fc inst)
      honestProver := hpHonestP q hℓ1 hs hN'_ss hN_2ν h4ν_card E₀ fc
      honest_first_msg := fun inst wit _ ↦
        hpHonestP_zero q hℓ1 hs hN'_ss hN_2ν h4ν_card E₀ fc inst wit }
  have hE₁_comp : E₁.PerfectCompleteness := by
    intro inst wit hrel
    rw [EncodedWitnessIOP.runDist_eq]; dsimp only [E₁]; rw [PMF.map_comp, PMF.map_apply]
    simp only [Function.comp_apply,
      hpTree_complete h2 hc1 hs h2s hℓ1 hN'_ss hN_2ν hℓ_card h4ν_card E₀ fc inst wit hrel,
      ↓reduceIte]
    exact (PMF.uniformOfFintype (HpCoins F ℓ c μ q)).tsum_coe
  have hE₁_snd : E₁.HasSoundnessAt δ ((1 : ℝ) / 12) := by
    intro inst P hfar0
    have hrun_eq : E₁.runDist inst P true =
        (PMF.uniformOfFintype (HpCoins F ℓ c μ q)).toOuterMeasure
          {hc | (hpTree hc1 hs hN_2ν hℓ_card h4ν_card E₀ fc inst hc).eval (fun _ ↦ PUnit.unit) P
            Fin.elim0 = true} := by
      rw [EncodedWitnessIOP.runDist_eq]; dsimp only [E₁]
      rw [PMF.map_comp, PMF.toOuterMeasure_apply, PMF.map_apply]
      refine tsum_congr fun hc ↦ ?_
      by_cases ha : (hpTree hc1 hs hN_2ν hℓ_card h4ν_card E₀ fc inst hc).eval
          (fun _ ↦ PUnit.unit) P Fin.elim0 = true
      · simp only [Function.comp_apply, Set.indicator, Set.mem_ofPred_eq, ha, ↓reduceIte]
      · simp only [Function.comp_apply, Set.indicator, Set.mem_ofPred_eq, eq_comm (a := true), ha]
    rw [hrun_eq]
    have hcardF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
    have hplonk_num : 40 * (8 * 2 ^ (2 * μ) + 6 * (2 * μ) + 7) ≤ Fintype.card F := by
      have h1 : 40 * (8 * 2 ^ (2 * μ) + 6 * (2 * μ) + 7) ≤ (40 * 1000) * (N' + 2) ^ 2 := by omega
      exact h1.trans ((Nat.mul_le_mul_right _ (by dsimp [cField]; omega)).trans hcard)
    have hts_num : 40 * (μ * (ℓ + 1) + L_eq + 4 * μ + 2 * (c * 2 ^ μ) + 2) ≤ Fintype.card F := by
      have h1 : μ * (ℓ + 1) ≤ 20 * cLen * (N' + 2) ^ 2 := by
        have hμN : μ ≤ 4 * (N' + 2) := by omega
        have hℓN : ℓ + 1 ≤ 5 * cLen * (N' + 2) :=
          calc ℓ + 1 = cLen * s + 1 := rfl
            _ ≤ cLen * (2 * N') + cLen := Nat.add_le_add (Nat.mul_le_mul_left cLen hs2) (by omega)
            _ = cLen * (2 * N' + 1) := by ring
            _ ≤ cLen * (5 * (N' + 2)) := Nat.mul_le_mul_left cLen (by omega)
            _ = 5 * cLen * (N' + 2) := by ring
        calc μ * (ℓ + 1) ≤ (4 * (N' + 2)) * (5 * cLen * (N' + 2)) := Nat.mul_le_mul hμN hℓN
          _ = 20 * cLen * (N' + 2) ^ 2 := by ring
      have hL : L_eq ≤ L_eq * (N' + 2) ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
      have hrest : 4 * μ + 2 * (c * 2 ^ μ) + 2 ≤ 1000 * (N' + 2) ^ 2 := by omega
      have hsum : μ * (ℓ + 1) + L_eq + 4 * μ + 2 * (c * 2 ^ μ) + 2 ≤
          (1000 + 20 * cLen + L_eq) * (N' + 2) ^ 2 := by
        calc μ * (ℓ + 1) + L_eq + 4 * μ + 2 * (c * 2 ^ μ) + 2
            = μ * (ℓ + 1) + L_eq + (4 * μ + 2 * (c * 2 ^ μ) + 2) := by ring
          _ ≤ 20 * cLen * (N' + 2) ^ 2 + L_eq * (N' + 2) ^ 2 + 1000 * (N' + 2) ^ 2 :=
              Nat.add_le_add (Nat.add_le_add h1 hL) hrest
          _ = (1000 + 20 * cLen + L_eq) * (N' + 2) ^ 2 := by ring
      calc 40 * (μ * (ℓ + 1) + L_eq + 4 * μ + 2 * (c * 2 ^ μ) + 2)
          ≤ 40 * ((1000 + 20 * cLen + L_eq) * (N' + 2) ^ 2) := Nat.mul_le_mul_left 40 hsum
        _ = (40 * (1000 + 20 * cLen + L_eq)) * (N' + 2) ^ 2 := by ring
        _ ≤ cField * (N' + 2) ^ 2 := Nat.mul_le_mul_right _ (le_max_right _ _)
        _ ≤ Fintype.card F := hcard
    have hdiv_le_1_40 : ∀ a : ℕ, 40 * a ≤ Fintype.card F →
        (a : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ≤ ENNReal.ofReal ((1 : ℝ) / 40) := fun a ha ↦ by
      rw [← ENNReal.ofReal_natCast a, ← ENNReal.ofReal_natCast (Fintype.card F),
        ← ENNReal.ofReal_div_of_pos hcardF_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_div_iff₀ hcardF_pos (by norm_num : (0 : ℝ) < 40)]
      have : (40 : ℝ) * (a : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast ha
      linarith
    refine (hpTree_sound h2 hs1 hℓ1 hc8 hc1 hs h2s hN'_ss hss_2ν hN_2ν hℓ_card h4ν_card E₀ hδ₀
      hδ₀_dist hδ_pos hδ_lt (fun T hT ↦ hq_miss T hT) fc hfc_good inst P hfar0).trans ?_
    have hstep :
        (((8 * 2 ^ (2 * μ) + 6 * (2 * μ) + 7 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
        ((((μ * (ℓ + 1) + L_eq + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) /
          (Fintype.card F : ℝ≥0∞)) + ENNReal.ofReal (2 * ((1 : ℝ) / 200)) +
          ENNReal.ofReal ((1 : ℝ) / 1000)) ≤
        ENNReal.ofReal ((1 : ℝ) / 40) +
          (ENNReal.ofReal ((1 : ℝ) / 40) + ENNReal.ofReal (2 * ((1 : ℝ) / 200)) +
            ENNReal.ofReal ((1 : ℝ) / 1000)) :=
      add_le_add (hdiv_le_1_40 _ hplonk_num)
        (add_le_add (add_le_add (hdiv_le_1_40 _ hts_num) le_rfl) le_rfl)
    refine hstep.trans ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  let E := E₁.repeatSeq tRep
  refine ⟨E, E₁.perfectCompleteness_repeatSeq hE₁_comp, fun inst P hfar0 ↦
    (E₁.hasSoundnessAt_repeatSeq (by norm_num) hE₁_snd inst P hfar0).trans
      (ENNReal.ofReal_le_ofReal htRep_err), fun inst ↦ ?_⟩
  have hcB_ge1 : cLenTot ≤ cBase := le_max_left _ _
  have hcB_ge2 : 40 ≤ cBase := le_trans (le_max_left _ _) (le_max_right _ _)
  have hcB_ge3 : 29 * q * q + 160 * R_vec + 800 + 2 * q ≤ cBase :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · rw [EncodedWitnessIOP.auxRounds_repeatSeq]; dsimp only [E₁]
    have haux : hpAuxR μ = 7 + 4 * μ := by rw [hpAuxR_eq, tsExtraRounds_eq]; omega
    have h1 : hpAuxR μ ≤ cBase * (Nat.log 2 N' + 1) := by
      have : 7 + 4 * μ ≤ 40 * (Nat.log 2 N' + 1) := by omega
      exact (haux ▸ this).trans (Nat.mul_le_mul_right _ hcB_ge2)
    calc tRep * hpAuxR μ ≤ tRep * (cBase * (Nat.log 2 N' + 1)) := Nat.mul_le_mul_left _ h1
      _ = cParam * (Nat.log 2 N' + 1) := by dsimp [cParam]; ring
  · rw [EncodedWitnessIOP.sum_auxLen_repeatSeq]; dsimp only [E₁]
    calc ℓ * ℓ + tRep * (∑ j : Fin (hpAuxR μ), hpAuxLen ℓ c μ q j)
        ≤ tRep * (ℓ * ℓ) + tRep * (∑ j : Fin (hpAuxR μ), hpAuxLen ℓ c μ q j) :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_left (ℓ * ℓ) htRep1) _
      _ = tRep * (ℓ * ℓ + ∑ j : Fin (hpAuxR μ), hpAuxLen ℓ c μ q j) := by ring
      _ ≤ tRep * (cLenTot * N') := Nat.mul_le_mul_left _ hsum_len
      _ ≤ tRep * (cBase * N') := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcB_ge1)
      _ = cParam * N' := by dsimp [cParam]; ring
  · have hq₁ : ∀ t₀ ∈ (E₁.verifier inst).support,
        ∀ P₀ : CausalIOPProver (E₁.auxRounds inst + 1)
            (Fin.cons (ℓ * ℓ) (E₁.auxLen inst)) (List F) F,
          t₀.batchesMade (fun _ ↦ PUnit.unit) P₀ Fin.elim0 ≤ cBase * (Nat.log 2 N' + 1) ∧
          t₀.proofQueriesMade (fun _ ↦ PUnit.unit) P₀ Fin.elim0 ≤ cBase * (Nat.log 2 N' + 1) ∧
          t₀.verMsgCostMade List.length (fun _ ↦ PUnit.unit) P₀ Fin.elim0 ≤
            cBase * (Nat.log 2 N' + 1) := by
      intro t₀ ht₀ P₀; dsimp only [E₁] at ht₀ P₀ ⊢
      rw [PMF.mem_support_map_iff] at ht₀; obtain ⟨hc, -, rfl⟩ := ht₀
      exact hpTree_queries hc1 rfl hs hN_2ν hℓ_card h4ν_card hμ_log hcB_ge3 E₀ fc inst hc P₀
    intro t ht P
    obtain ⟨hb, hq, hm⟩ := E₁.support_verifier_repeatSeq_bounds tRep inst hq₁ t ht P
    refine ⟨hb.trans_eq ?_, hq.trans_eq ?_, hm.trans_eq ?_⟩ <;> (dsimp [cParam]; ring)

/-! ### 2. Modular Padded TensorSwitch Decoder and Shared-Code Circuit EW-IOP -/

private lemma padRestrict_tensor_size_dist {F : Type u} [Field F] [DecidableEq F]
    {cLen cBaseSize N' : ℕ} {δ₀ : ℝ} (hcLen : 2 ≤ cLen) (hδ₀ : 0 < δ₀) (hN' : 1 ≤ N')
    (E₀ : LinearEncodableCode F (squareSide N') (cLen * squareSide N'))
    (hE₀_size : E₀.circuit.size ≤ cBaseSize * squareSide N')
    (hE₀_dist : δ₀ ≤ encodingRelDist E₀.encode) :
    let E_code := (E₀.tensor E₀).padRestrict (le_squareSide_mul_self N')
    E_code.circuit.size ≤ (4 * cBaseSize * (1 + cLen) + 1) * N' ∧
    δ₀ ^ 2 ≤ encodingRelDist E_code.encode := by
  have hs1 : 1 ≤ squareSide N' := one_le_squareSide N'
  have hss4 : squareSide N' * squareSide N' ≤ 4 * N' := squareSide_mul_self_le_four_mul hN'
  refine ⟨?_, ?_⟩
  · have hpad := LinearEncodableCode.size_padRestrict_le (le_squareSide_mul_self N') (E₀.tensor E₀)
    have hten := LinearEncodableCode.size_tensor_le E₀ E₀
    have hten2 : (E₀.tensor E₀).circuit.size ≤
        cBaseSize * (1 + cLen) * (squareSide N' * squareSide N') :=
      calc (E₀.tensor E₀).circuit.size
          ≤ squareSide N' * E₀.circuit.size + (cLen * squareSide N') * E₀.circuit.size := hten
        _ ≤ squareSide N' * (cBaseSize * squareSide N') +
              (cLen * squareSide N') * (cBaseSize * squareSide N') := by gcongr
        _ = cBaseSize * (1 + cLen) * (squareSide N' * squareSide N') := by ring
    calc ((E₀.tensor E₀).padRestrict (le_squareSide_mul_self N')).circuit.size
        ≤ (E₀.tensor E₀).circuit.size + 1 := hpad
      _ ≤ cBaseSize * (1 + cLen) * (squareSide N' * squareSide N') + 1 :=
          Nat.add_le_add_right hten2 1
      _ ≤ cBaseSize * (1 + cLen) * (4 * N') + 1 := by gcongr
      _ ≤ (4 * cBaseSize * (1 + cLen) + 1) * N' := by nlinarith
  · have hcs_pos : 0 < cLen * squareSide N' := Nat.mul_pos (by omega) hs1
    have hmul := LinearEncodableCode.mul_le_encodingRelDist_tensor hcs_pos hcs_pos E₀ E₀
    have hpad_dist :=
      LinearEncodableCode.encodingRelDist_le_padRestrict (le_squareSide_mul_self N') (E₀.tensor E₀)
    have hsq : δ₀ ^ 2 ≤ encodingRelDist E₀.encode * encodingRelDist E₀.encode := by
      rw [sq]; exact mul_le_mul hE₀_dist hE₀_dist hδ₀.le (codeMinRelDist_nonneg _)
    exact (hsq.trans hmul).trans hpad_dist

/-- **Padded TensorSwitch interactive local decoder with arbitrary error `ε > 0`**: combines
`tensorswitch_interactive_local_decoder`, `pullbackPad`, and `InteractiveLocalDecoder.repeatSeq`
on `E_code := (E₀.tensor E₀).padRestrict (le_squareSide_mul_self N')` over finite fields of size
`cField * (N' + 2) ^ dField ≤ |F|`. -/
theorem padded_tensorswitch_decoder
    {cLen cBaseSize : ℕ} {δ₀ : ℝ}
    (hcLen : 2 ≤ cLen) (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
    {δ ε : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀ ^ 2 / 4) (hε : 0 < ε) :
    ∃ (cField dField cParam : ℕ),
      1 ≤ cField ∧ 1 ≤ dField ∧ 2 ≤ cParam ∧
      ∀ (N' : ℕ), 1 ≤ N' →
        let s := squareSide N'
        ∀ (F : Type u) [Field F] [DecidableEq F] [Fintype F],
          (2 : F) ≠ 0 →
          cField * (N' + 2) ^ dField ≤ Fintype.card F →
          ∀ (E₀ : LinearEncodableCode F s (cLen * s)),
            E₀.circuit.size ≤ cBaseSize * s →
            δ₀ ≤ encodingRelDist E₀.encode →
            let E_code := (E₀.tensor E₀).padRestrict (le_squareSide_mul_self N')
            E_code.circuit.size ≤ cParam * N' ∧
            δ₀ ^ 2 ≤ encodingRelDist E_code.encode ∧
            ∃ D : InteractiveLocalDecoder F E_code.encode,
              D.PerfectCompleteness ∧
              D.HasDecodingErrorAt δ (fun _ ↦ ε) ∧
              D.auxRounds ≤ cParam * (Nat.log 2 N' + 1) ∧
              (∑ j : Fin D.auxRounds, D.auxLen j) ≤ cParam * N' ∧
              ∀ I : List (Fin N'),
                ∀ t ∈ (D.decoder I).support,
                  ∀ (π : Fin ((cLen * s) * (cLen * s)) → F)
                    (P_aux : (j : Fin D.auxRounds) →
                      (Fin (j.val + 1) → List F) → Fin (D.auxLen j) → F),
                    t.batchesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
                      Fin.elim0 ≤ cParam * (Nat.log 2 N' + 1) ∧
                    t.proofQueriesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
                      Fin.elim0 ≤ cParam * (I.length + Nat.log 2 N' + 1) ∧
                    t.verMsgCostMade List.length (fun _ ↦ PUnit.unit)
                      (withOracleString π P_aux) Fin.elim0 ≤
                      cParam * (I.length + Nat.log 2 N' + 1) := by
  obtain ⟨tRep, htRep1, htRep_err⟩ := exists_repCount_pow_le hε
  obtain ⟨cF1, dF1, cP1, _, hcF1, hdF1, hcP1, hTS⟩ :=
    tensorswitch_interactive_local_decoder.{u} (cBaseSize := cBaseSize) hcLen hδ₀ hδ₀_lt
      hδ_pos hδ_lt
  let cField : ℕ := cF1 * 4 ^ dF1
  let cParam : ℕ := max (4 * cBaseSize * (1 + cLen) + 1) (4 * tRep * cP1)
  refine ⟨cField, dF1, cParam, Nat.mul_pos hcF1 (Nat.one_le_pow _ _ (by omega)), hdF1,
    le_trans (by nlinarith : 2 ≤ 4 * tRep * cP1) (le_max_right _ _), ?_⟩
  intro N' hN' s F _ _ _ hchar hcard E₀ hE₀_size hE₀_dist
  have hs1 : 1 ≤ s := one_le_squareSide N'
  have hss4 : s * s ≤ 4 * N' := squareSide_mul_self_le_four_mul hN'
  have hlog : Nat.log 2 (s * s) + 1 ≤ 3 * (Nat.log 2 N' + 1) := log_sq_squareSide_le hN'
  have hcard1 : cF1 * (s * s + 2) ^ dF1 ≤ Fintype.card F := by
    refine le_trans ?_ hcard
    calc cF1 * (s * s + 2) ^ dF1 ≤ cF1 * (4 * (N' + 2)) ^ dF1 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = cField * (N' + 2) ^ dF1 := by dsimp [cField]; rw [mul_pow]; ring
  obtain ⟨D₀, hD₀_comp, hD₀_err, hD₀_R, hD₀_L, _, hD₀_I⟩ :=
    hTS s hs1 F hchar hcard1 E₀ hE₀_size hE₀_dist
  obtain ⟨hsz0, hdist_ge⟩ := padRestrict_tensor_size_dist hcLen hδ₀ hN' E₀ hE₀_size hE₀_dist
  let E_code := (E₀.tensor E₀).padRestrict (le_squareSide_mul_self N')
  have henc_eq : ⇑E_code.encode =
      ⇑(E₀.tensor E₀).encode ∘
        LinearEncodableCode.zeroPadLinear F (le_squareSide_mul_self N') := by
    rw [LinearEncodableCode.padRestrict_encode, LinearMap.coe_comp]
  let D_it : InteractiveLocalDecoder F (E₀.tensor E₀).encode := D₀.toInteractiveLocalDecoder
  let D_pad := D_it.pullbackPad (le_squareSide_mul_self N')
  let D_rep := D_pad.repeatSeq tRep
  have hDrep_comp : D_rep.PerfectCompleteness :=
    D_pad.perfectCompleteness_repeatSeq htRep1
      (D_it.perfectCompleteness_pullbackPad _ (D₀.perfectCompleteness_toInteractiveLocalDecoder
        hD₀_comp))
  have hDrep_err : D_rep.HasDecodingErrorAt δ (fun _ ↦ ε) := fun I w π P_aux hdist ↦
    (D_pad.hasDecodingErrorAt_repeatSeq (by norm_num)
      (D_it.hasDecodingErrorAt_pullbackPad _ (D₀.hasDecodingErrorAt_toInteractiveLocalDecoder
        hD₀_err)) I w π P_aux hdist).trans (ENNReal.ofReal_le_ofReal htRep_err)
  have hc4t : 4 * tRep * cP1 ≤ cParam := le_max_right _ _
  have hc3t : 3 * tRep * cP1 ≤ cParam := le_trans (by nlinarith) hc4t
  have ht_le : tRep ≤ cParam := le_trans (by nlinarith) hc4t
  have hD_pkg : ∀ (Enc_target : (Fin N' → F) → (Fin ((cLen * s) * (cLen * s)) → F)),
      Enc_target = ⇑(E₀.tensor E₀).encode ∘
        LinearEncodableCode.zeroPadLinear F (le_squareSide_mul_self N') →
      ∃ D : InteractiveLocalDecoder F Enc_target,
        D.PerfectCompleteness ∧
        D.HasDecodingErrorAt δ (fun _ ↦ ε) ∧
        D.auxRounds ≤ cParam * (Nat.log 2 N' + 1) ∧
        (∑ j : Fin D.auxRounds, D.auxLen j) ≤ cParam * N' ∧
        ∀ I : List (Fin N'),
          ∀ t ∈ (D.decoder I).support,
            ∀ (π : Fin ((cLen * s) * (cLen * s)) → F)
              (P_aux : (j : Fin D.auxRounds) →
                (Fin (j.val + 1) → List F) → Fin (D.auxLen j) → F),
              t.batchesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
                Fin.elim0 ≤ cParam * (Nat.log 2 N' + 1) ∧
              t.proofQueriesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
                Fin.elim0 ≤ cParam * (I.length + Nat.log 2 N' + 1) ∧
              t.verMsgCostMade List.length (fun _ ↦ PUnit.unit)
                (withOracleString π P_aux) Fin.elim0 ≤
                cParam * (I.length + Nat.log 2 N' + 1) := by
    rintro _ rfl
    refine ⟨D_rep, hDrep_comp, hDrep_err, ?_, ?_, ?_⟩
    · rw [InteractiveLocalDecoder.auxRounds_repeatSeq]
      calc tRep * D_pad.auxRounds = tRep * D₀.auxRounds := rfl
        _ ≤ tRep * (cP1 * (Nat.log 2 (s * s) + 1)) := Nat.mul_le_mul_left _ hD₀_R
        _ ≤ tRep * (cP1 * (3 * (Nat.log 2 N' + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlog)
        _ = (3 * tRep * cP1) * (Nat.log 2 N' + 1) := by ring
        _ ≤ cParam * (Nat.log 2 N' + 1) := Nat.mul_le_mul_right _ hc3t
    · rw [InteractiveLocalDecoder.sum_auxLen_repeatSeq]
      calc tRep * (∑ j : Fin D_pad.auxRounds, D_pad.auxLen j)
          = tRep * (∑ j : Fin D₀.auxRounds, D₀.auxLen j) := rfl
        _ ≤ tRep * (cP1 * (s * s)) := Nat.mul_le_mul_left _ hD₀_L
        _ ≤ tRep * (cP1 * (4 * N')) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hss4)
        _ = (4 * tRep * cP1) * N' := by ring
        _ ≤ cParam * N' := Nat.mul_le_mul_right _ hc4t
    · intro I t ht π P_aux
      have hB : ∀ t₀ ∈ (D_pad.decoder I).support,
          ∀ (π₀ : Fin ((cLen * s) * (cLen * s)) → F)
            (P_aux₀ : (j : Fin D_pad.auxRounds) →
              (Fin (j.val + 1) → List F) → Fin (D_pad.auxLen j) → F),
            t₀.batchesMade (fun _ ↦ PUnit.unit) (withOracleString π₀ P_aux₀) Fin.elim0 ≤
              3 * cP1 * (Nat.log 2 N' + 1) ∧
            t₀.proofQueriesMade (fun _ ↦ PUnit.unit) (withOracleString π₀ P_aux₀) Fin.elim0 ≤
              I.length + 3 * cP1 * (Nat.log 2 N' + 1) ∧
            t₀.verMsgCostMade List.length (fun _ ↦ PUnit.unit)
              (withOracleString π₀ P_aux₀) Fin.elim0 ≤
              I.length + 3 * cP1 * (Nat.log 2 N' + 1) := by
        intro t₀ ht₀ π₀ P_aux₀
        obtain ⟨_, _, hQ⟩ := hD₀_I (I.map (Fin.castLE (le_squareSide_mul_self N')))
        obtain ⟨hb, hq, hm⟩ := hQ t₀ ht₀ π₀ P_aux₀
        simp only [List.length_map] at hq hm
        refine ⟨?_, ?_, ?_⟩
        · calc t₀.batchesMade _ _ Fin.elim0 ≤ cP1 * (Nat.log 2 (s * s) + 1) := hb
            _ ≤ cP1 * (3 * (Nat.log 2 N' + 1)) := Nat.mul_le_mul_left _ hlog
            _ = 3 * cP1 * (Nat.log 2 N' + 1) := by ring
        · calc t₀.proofQueriesMade _ _ Fin.elim0 ≤ I.length + cP1 * (Nat.log 2 (s * s) + 1) := hq
            _ ≤ I.length + cP1 * (3 * (Nat.log 2 N' + 1)) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ hlog) _
            _ = I.length + 3 * cP1 * (Nat.log 2 N' + 1) := by ring
        · calc t₀.verMsgCostMade _ _ _ Fin.elim0 ≤ I.length + cP1 * (Nat.log 2 (s * s) + 1) := hm
            _ ≤ I.length + cP1 * (3 * (Nat.log 2 N' + 1)) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ hlog) _
            _ = I.length + 3 * cP1 * (Nat.log 2 N' + 1) := by ring
      obtain ⟨hb, hq, hm⟩ := D_pad.support_decoder_repeatSeq_bounds tRep I hB t ht π P_aux
      refine ⟨?_, ?_, ?_⟩
      · calc t.batchesMade _ _ Fin.elim0 ≤ tRep * (3 * cP1 * (Nat.log 2 N' + 1)) := hb
          _ = (3 * tRep * cP1) * (Nat.log 2 N' + 1) := by ring
          _ ≤ cParam * (Nat.log 2 N' + 1) := Nat.mul_le_mul_right _ hc3t
      · calc t.proofQueriesMade _ _ Fin.elim0
            ≤ tRep * (I.length + 3 * cP1 * (Nat.log 2 N' + 1)) := hq
          _ = tRep * I.length + (3 * tRep * cP1) * (Nat.log 2 N' + 1) := by ring
          _ ≤ cParam * I.length + cParam * (Nat.log 2 N' + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ ht_le) (Nat.mul_le_mul_right _ hc3t)
          _ = cParam * (I.length + Nat.log 2 N' + 1) := by ring
      · calc t.verMsgCostMade _ _ _ Fin.elim0
            ≤ tRep * (I.length + 3 * cP1 * (Nat.log 2 N' + 1)) := hm
          _ = tRep * I.length + (3 * tRep * cP1) * (Nat.log 2 N' + 1) := by ring
          _ ≤ cParam * I.length + cParam * (Nat.log 2 N' + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ ht_le) (Nat.mul_le_mul_right _ hc3t)
          _ = cParam * (I.length + Nat.log 2 N' + 1) := by ring
  exact ⟨hsz0.trans (Nat.mul_le_mul_right _ (le_max_left _ _)), hdist_ge,
    hD_pkg (⇑E_code.encode) henc_eq⟩

/-- **Spielman-code HyperPlonk circuit EW-IOP**: instantiates `spielman_linear_encodable_code`
and `hyperplonk_circuit_ewiop` on a linear-size padded square-tensor code over finite fields of
size `cField * (N' + 2) ^ dField ≤ |F|` for arbitrary `δ ∈ (0, δTensor / 4)` and `ε > 0`. -/
theorem exists_circuit_ewiop_spielman :
    ∃ (cTensorSize : ℕ) (δTensor : ℝ),
      0 < δTensor ∧ δTensor < 1 ∧
      ∀ {δ ε : ℝ}, 0 < δ → δ < δTensor / 4 → 0 < ε →
        ∃ (cField dField cParam : ℕ),
          1 ≤ cField ∧ 1 ≤ dField ∧ 2 ≤ cParam ∧
          ∀ (n m S kOut : ℕ),
            let N' := S + n + m + kOut
            1 ≤ N' →
            ∀ (F : Type u) [Field F] [DecidableEq F] [Fintype F],
              (2 : F) ≠ 0 →
              cField * (N' + 2) ^ dField ≤ Fintype.card F →
              ∃ (ℓ₀ : ℕ) (E_code : LinearEncodableCode F N' ℓ₀)
                (E : EncodedWitnessIOP F
                  (BooleanCircuitSatRel (n := n) (m := m) (S := S) (kOut := kOut))
                  (encodeBoolSatWitness F (S + n + m + kOut))
                  E_code.encode),
                1 ≤ ℓ₀ ∧ ℓ₀ ≤ cParam * N' ∧ E_code.circuit.size ≤ cTensorSize * N' ∧
                δTensor ≤ encodingRelDist E_code.encode ∧
                E.PerfectCompleteness ∧
                E.HasSoundnessAt δ ε ∧
                ∀ inst : BooleanCircuitSatInst n m S kOut,
                  E.auxRounds inst ≤ cParam * (Nat.log 2 N' + 1) ∧
                  ℓ₀ + (∑ j : Fin (E.auxRounds inst), E.auxLen inst j) ≤ cParam * N' ∧
                  ∀ t ∈ (E.verifier inst).support,
                    ∀ P : CausalIOPProver (E.auxRounds inst + 1)
                        (Fin.cons ℓ₀ (E.auxLen inst)) (List F) F,
                      t.batchesMade (fun _ ↦ PUnit.unit) P Fin.elim0 ≤
                        cParam * (Nat.log 2 N' + 1) ∧
                      t.proofQueriesMade (fun _ ↦ PUnit.unit) P Fin.elim0 ≤
                        cParam * (Nat.log 2 N' + 1) ∧
                      t.verMsgCostMade List.length (fun _ ↦ PUnit.unit) P Fin.elim0 ≤
                        cParam * (Nat.log 2 N' + 1) := by
  obtain ⟨cLen, cSize, δ₀, hcLen, hδ₀_pos, hδ₀_lt, hcode⟩ := spielman_linear_encodable_code.{u}
  refine ⟨4 * cSize * (1 + cLen) + 1, δ₀ ^ 2, pow_pos hδ₀_pos 2,
    pow_lt_one₀ hδ₀_pos.le hδ₀_lt (by omega), ?_⟩
  intro δ ε hδ_pos hδ_lt hε
  obtain ⟨cField, dField, cParam, hcF, hdF, hcP, hHP⟩ :=
    hyperplonk_circuit_ewiop.{u} hcLen hδ₀_pos hδ_pos hδ_lt hε
  refine ⟨cField, dField, max cParam (4 * cLen ^ 2), hcF, hdF, le_trans hcP (le_max_left _ _), ?_⟩
  intro n m S kOut N' hN' F _ _ _ hchar hcard
  set s := squareSide N'
  have hs1 : 1 ≤ s := one_le_squareSide N'
  have hss4 : s * s ≤ 4 * N' := squareSide_mul_self_le_four_mul hN'
  obtain ⟨E₀, hE₀_size, hE₀_dist⟩ := hcode F s hs1
  obtain ⟨hsz, hdist⟩ := padRestrict_tensor_size_dist hcLen hδ₀_pos hN' E₀ hE₀_size hE₀_dist
  obtain ⟨E, hE_comp, hE_snd, hE_inst⟩ := hHP n m S kOut hN' F hchar hcard E₀ hE₀_dist
  let ℓ₀ : ℕ := (cLen * s) * (cLen * s)
  let E_code := (E₀.tensor E₀).padRestrict (le_squareSide_mul_self N')
  have hcB_P : cParam ≤ max cParam (4 * cLen ^ 2) := le_max_left _ _
  have hcB_L : 4 * cLen ^ 2 ≤ max cParam (4 * cLen ^ 2) := le_max_right _ _
  refine ⟨ℓ₀, E_code, E,
    Nat.mul_pos (Nat.mul_pos (by omega) hs1) (Nat.mul_pos (by omega) hs1),
    ?_, hsz, hdist, hE_comp, hE_snd, fun inst ↦ ?_⟩
  · calc ℓ₀ = cLen ^ 2 * (s * s) := by dsimp [ℓ₀]; ring
      _ ≤ cLen ^ 2 * (4 * N') := Nat.mul_le_mul_left _ hss4
      _ = (4 * cLen ^ 2) * N' := by ring
      _ ≤ max cParam (4 * cLen ^ 2) * N' := Nat.mul_le_mul_right _ hcB_L
  · obtain ⟨hR, hL, hQ⟩ := hE_inst inst
    refine ⟨hR.trans (Nat.mul_le_mul_right _ hcB_P),
      hL.trans (Nat.mul_le_mul_right _ hcB_P), fun t ht P ↦ ?_⟩
    obtain ⟨hb, hq, hm⟩ := hQ t ht P
    exact ⟨hb.trans (Nat.mul_le_mul_right _ hcB_P), hq.trans (Nat.mul_le_mul_right _ hcB_P),
      hm.trans (Nat.mul_le_mul_right _ hcB_P)⟩

/-- **Combined circuit encoded-witness IOP and interactive local decoder on a shared code**:
instantiates `spielman_linear_encodable_code`, `padded_tensorswitch_decoder`, and
`hyperplonk_circuit_ewiop` on the exact same square-tensor code
`E_code := (E₀.tensor E₀).padRestrict (le_squareSide_mul_self N')` for arbitrary proximity
`δ ∈ (0, δTensor / 4)` and arbitrary error `ε > 0`, over finite fields of size
`cField * (N' + 2) ^ dField ≤ |F|`. -/
theorem exists_circuit_ewiop_with_decoder :
    ∃ (δTensor : ℝ),
      0 < δTensor ∧ δTensor < 1 ∧
      ∀ {δ ε : ℝ}, 0 < δ → δ < δTensor / 4 → 0 < ε →
        ∃ (cField dField cBound : ℕ),
          1 ≤ cField ∧ 1 ≤ dField ∧ 2 ≤ cBound ∧
          ∀ (n m S kOut : ℕ),
            let N' := S + n + m + kOut
            1 ≤ N' →
            ∀ (F : Type u) [Field F] [DecidableEq F] [Fintype F],
              (2 : F) ≠ 0 →
              cField * (N' + 2) ^ dField ≤ Fintype.card F →
              ∃ (ℓ₀ : ℕ) (E_code : LinearEncodableCode F N' ℓ₀)
                (D : InteractiveLocalDecoder F E_code.encode)
                (E : EncodedWitnessIOP F
                  (BooleanCircuitSatRel (n := n) (m := m) (S := S) (kOut := kOut))
                  (encodeBoolSatWitness F (S + n + m + kOut))
                  E_code.encode),
                1 ≤ ℓ₀ ∧ ℓ₀ ≤ cBound * N' ∧ E_code.circuit.size ≤ cBound * N' ∧
                δTensor ≤ encodingRelDist E_code.encode ∧
                D.PerfectCompleteness ∧
                D.HasDecodingErrorAt δ (fun _ ↦ ε) ∧
                D.auxRounds ≤ cBound * (Nat.log 2 N' + 1) ∧
                (∑ j : Fin D.auxRounds, D.auxLen j) ≤ cBound * N' ∧
                (∀ I : List (Fin N'),
                  ∀ t ∈ (D.decoder I).support,
                    ∀ (π : Fin ℓ₀ → F)
                      (P_aux : (j : Fin D.auxRounds) →
                        (Fin (j.val + 1) → List F) → Fin (D.auxLen j) → F),
                      t.batchesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux) Fin.elim0 ≤
                        cBound * (Nat.log 2 N' + 1) ∧
                      t.proofQueriesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
                        Fin.elim0 ≤ cBound * (I.length + Nat.log 2 N' + 1) ∧
                      t.verMsgCostMade List.length (fun _ ↦ PUnit.unit)
                        (withOracleString π P_aux) Fin.elim0 ≤
                        cBound * (I.length + Nat.log 2 N' + 1)) ∧
                E.PerfectCompleteness ∧
                E.HasSoundnessAt δ ε ∧
                (∀ inst : BooleanCircuitSatInst n m S kOut,
                  E.auxRounds inst ≤ cBound * (Nat.log 2 N' + 1) ∧
                  ℓ₀ + (∑ j : Fin (E.auxRounds inst), E.auxLen inst j) ≤ cBound * N' ∧
                  ∀ t ∈ (E.verifier inst).support,
                    ∀ P : CausalIOPProver (E.auxRounds inst + 1)
                        (Fin.cons ℓ₀ (E.auxLen inst)) (List F) F,
                      t.batchesMade (fun _ ↦ PUnit.unit) P Fin.elim0 ≤
                        cBound * (Nat.log 2 N' + 1) ∧
                      t.proofQueriesMade (fun _ ↦ PUnit.unit) P Fin.elim0 ≤
                        cBound * (Nat.log 2 N' + 1) ∧
                      t.verMsgCostMade List.length (fun _ ↦ PUnit.unit) P Fin.elim0 ≤
                        cBound * (Nat.log 2 N' + 1)) := by
  obtain ⟨cLen, cSize, δ₀, hcLen, hδ₀_pos, hδ₀_lt, hcode⟩ := spielman_linear_encodable_code.{u}
  refine ⟨δ₀ ^ 2, pow_pos hδ₀_pos 2, pow_lt_one₀ hδ₀_pos.le hδ₀_lt (by omega), ?_⟩
  intro δ ε hδ_pos hδ_lt hε
  obtain ⟨cF1, dF1, cP1, hcF1, hdF1, hcP1, hDec⟩ :=
    padded_tensorswitch_decoder.{u} (cBaseSize := cSize) hcLen hδ₀_pos hδ₀_lt hδ_pos hδ_lt hε
  obtain ⟨cF2, dF2, cP2, hcF2, hdF2, hcP2, hHP⟩ :=
    hyperplonk_circuit_ewiop.{u} hcLen hδ₀_pos hδ_pos hδ_lt hε
  let cField : ℕ := max cF1 cF2
  let dField : ℕ := max dF1 dF2
  let cBound : ℕ := max (4 * cLen ^ 2) (max cP1 cP2)
  refine ⟨cField, dField, cBound,
    le_trans hcF1 (le_max_left _ _), le_trans hdF1 (le_max_left _ _),
    le_trans hcP1 (le_trans (le_max_left _ _) (le_max_right _ _)), ?_⟩
  intro n m S kOut N' hN' F _ _ _ hchar hcard
  set s := squareSide N'
  have hs1 : 1 ≤ s := one_le_squareSide N'
  have hss4 : s * s ≤ 4 * N' := squareSide_mul_self_le_four_mul hN'
  have hcard1 : cF1 * (N' + 2) ^ dF1 ≤ Fintype.card F :=
    (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))).trans
      hcard
  have hcard2 : cF2 * (N' + 2) ^ dF2 ≤ Fintype.card F :=
    (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))).trans
      hcard
  obtain ⟨E₀, hE₀_size, hE₀_dist⟩ := hcode F s hs1
  obtain ⟨hsz, hdist, D, hD_comp, hD_err, hD_R, hD_L, hD_I⟩ :=
    hDec N' hN' F hchar hcard1 E₀ hE₀_size hE₀_dist
  obtain ⟨E, hE_comp, hE_snd, hE_inst⟩ := hHP n m S kOut hN' F hchar hcard2 E₀ hE₀_dist
  let ℓ₀ : ℕ := (cLen * s) * (cLen * s)
  let E_code := (E₀.tensor E₀).padRestrict (le_squareSide_mul_self N')
  have hcB_len : 4 * cLen ^ 2 ≤ cBound := le_max_left _ _
  have hcB1 : cP1 ≤ cBound := le_trans (le_max_left _ _) (le_max_right _ _)
  have hcB2 : cP2 ≤ cBound := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨ℓ₀, E_code, D, E,
    Nat.mul_pos (Nat.mul_pos (by omega) hs1) (Nat.mul_pos (by omega) hs1),
    ?_, hsz.trans (Nat.mul_le_mul_right _ hcB1), hdist, hD_comp, hD_err,
    hD_R.trans (Nat.mul_le_mul_right _ hcB1), hD_L.trans (Nat.mul_le_mul_right _ hcB1),
    fun I t ht π P_aux ↦ ?_, hE_comp, hE_snd, fun inst ↦ ?_⟩
  · calc ℓ₀ = cLen ^ 2 * (s * s) := by dsimp [ℓ₀]; ring
      _ ≤ cLen ^ 2 * (4 * N') := Nat.mul_le_mul_left _ hss4
      _ = (4 * cLen ^ 2) * N' := by ring
      _ ≤ cBound * N' := Nat.mul_le_mul_right _ hcB_len
  · obtain ⟨hb, hq, hm⟩ := hD_I I t ht π P_aux
    exact ⟨hb.trans (Nat.mul_le_mul_right _ hcB1), hq.trans (Nat.mul_le_mul_right _ hcB1),
      hm.trans (Nat.mul_le_mul_right _ hcB1)⟩
  · obtain ⟨hR, hL, hQ⟩ := hE_inst inst
    refine ⟨hR.trans (Nat.mul_le_mul_right _ hcB2),
      hL.trans (Nat.mul_le_mul_right _ hcB2), fun t ht P ↦ ?_⟩
    obtain ⟨hb, hq, hm⟩ := hQ t ht P
    exact ⟨hb.trans (Nat.mul_le_mul_right _ hcB2), hq.trans (Nat.mul_le_mul_right _ hcB2),
      hm.trans (Nat.mul_le_mul_right _ hcB2)⟩

end PaperLib.Complexity
