/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.IOPTreeCombinators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reusable Batched TensorSwitch IOP Compiler

Under standard Lean axioms, this module compiles any batched TensorSwitch instance
(`PaperLib.Complexity.tsBatchAccepts` on `M_cnt` committed tensor-square codewords and `E_cnt`
bilinear evaluation claims) into a causal `(4 + 2 * μ)`-round `IOPTree` with `1` parallel query
batch, `O(μ + 1)` proof queries and verifier message cost, `O((μ + 1) * 2 ^ μ)` auxiliary proof
length, exact evaluation (`tsBatchIOPTree_eval`), perfect completeness (`tsBatchIOPTree_complete`),
and soundness (`tsBatchIOPTree_soundness`).

## Main definitions

* `PaperLib.Complexity.tsExtraRounds`, `PaperLib.Complexity.tsRoundLen`,
  `PaperLib.Complexity.TsCoins`, `PaperLib.Complexity.tsBatchAddrs`,
  `PaperLib.Complexity.tsBatchIOPTree`, `PaperLib.Complexity.tsBatchHonestRound`: causal `IOPTree`
  verifier and honest prover for batched TensorSwitch.
* `PaperLib.Complexity.tsExtractMs`, `PaperLib.Complexity.tsExtractPiProx`,
  `PaperLib.Complexity.tsExtractPiEval`, `PaperLib.Complexity.tsExtractPiCol`,
  `PaperLib.Complexity.tsExtractHsc`, `PaperLib.Complexity.tsExtractYsc`,
  `PaperLib.Complexity.tsExtractHbf`, `PaperLib.Complexity.tsExtractPiBf`: causal prover extractors.

## Main results

* `PaperLib.Complexity.sum_tsRoundLen_le`, `PaperLib.Complexity.tsBatchAddrs_length_le`:
  auxiliary proof-length and query-complexity bounds.
* `PaperLib.Complexity.tsBatchIOPTree_eval`, `PaperLib.Complexity.tsBatchIOPTree_batchesMade`,
  `PaperLib.Complexity.tsBatchIOPTree_proofQueriesMade`,
  `PaperLib.Complexity.tsBatchIOPTree_verMsgCostMade`: exact evaluation and complexity bounds.
* `PaperLib.Complexity.tsBatchIOPTree_complete`, `PaperLib.Complexity.tsBatchIOPTree_soundness`:
  perfect completeness and soundness lifting `tsBatchAccepts_honest` and `tsBatch_soundness`.

## References

* B. Bünz, B. Chen, H. Corrigan-Gibbs, and D. Boneh, *TensorSwitch: Linear-Time-Encodable
  Polynomial Commitments from Tensor Codes*, Advances in Cryptology – CRYPTO 2026, Lecture Notes in
  Computer Science, Springer, `doi:10.1007/978-3-032-35424-2_11`.
* E. Ben-Sasson, A. Chiesa, and N. Spooner, *Interactive oracle proofs*, Proceedings of TCC 2016-B,
  Part II, LNCS **9986**, Springer, 31–60, `doi:10.1007/978-3-662-53644-5_2`.

## Tags

TensorSwitch, interactive oracle proofs, polynomial commitments, BaseFold, sumcheck
-/

public section

open scoped BigOperators ENNReal
open Cslib.Probability PaperLib.Coding

namespace PaperLib.Complexity

universe u v

/-! ### 1. Round Schedule and Proof-Length Bounds -/

/-- Number of extra IOP rounds consumed by batched TensorSwitch (`4 + 2 * μ`). -/
@[expose] def tsExtraRounds (μ : ℕ) : ℕ := 4 + 2 * μ

theorem tsExtraRounds_eq (μ : ℕ) : tsExtraRounds μ = 4 + 2 * μ := rfl

/-- Proof-string length of each of the `tsExtraRounds μ = 4 + 2 * μ` TensorSwitch rounds. -/
@[expose] def tsRoundLen (c μ M_cnt E_cnt qCol : ℕ) (idx : Fin (tsExtraRounds μ)) : ℕ :=
  if idx.val = 0 then (M_cnt + E_cnt) * (c * 2 ^ μ)
  else if idx.val = 1 then (M_cnt * qCol) * (c * 2 ^ μ)
  else if idx.val < 2 + μ then 3
  else if idx.val = 2 + μ then tsNumVecs M_cnt E_cnt qCol
  else if idx.val = 3 + μ then if 0 < μ then 3 else 0
  else
    let k := idx.val - (4 + μ)
    c * 2 ^ (μ - 1 - k) + if k + 1 < μ then 3 else 0

private lemma sum_pow_rev_le : ∀ μ : ℕ, (∑ k : Fin μ, 2 ^ (μ - 1 - k.val)) ≤ 2 ^ μ
  | 0 => by simp
  | μ + 1 => by
    rw [Fin.sum_univ_succ]
    have h0 : 2 ^ (μ + 1 - 1 - (0 : Fin (μ + 1)).val) = 2 ^ μ := by simp
    have hrest : (∑ x : Fin μ, 2 ^ (μ + 1 - 1 - x.succ.val)) =
        ∑ x : Fin μ, 2 ^ (μ - 1 - x.val) :=
      Finset.sum_congr rfl fun x _ ↦ by congr 1; simp; omega
    rw [h0, hrest, pow_succ]
    have ih := sum_pow_rev_le μ; omega

/-- Total auxiliary proof length across all `tsExtraRounds μ` rounds of batched TensorSwitch. -/
theorem sum_tsRoundLen_le (c μ M_cnt E_cnt qCol : ℕ) :
    (∑ idx : Fin (tsExtraRounds μ), tsRoundLen c μ M_cnt E_cnt qCol idx) ≤
      (tsNumVecs M_cnt E_cnt qCol + 1) * (c * 2 ^ μ) + 6 * μ + tsNumVecs M_cnt E_cnt qCol := by
  have hsplit : ∀ (f : Fin (tsExtraRounds μ) → ℕ),
      (∑ i : Fin (tsExtraRounds μ), f i) =
        f ⟨0, by dsimp [tsExtraRounds]; omega⟩ + f ⟨1, by dsimp [tsExtraRounds]; omega⟩ +
        (∑ k : Fin μ, f ⟨2 + k.val, by dsimp [tsExtraRounds]; omega⟩) +
        f ⟨2 + μ, by dsimp [tsExtraRounds]; omega⟩ + f ⟨3 + μ, by dsimp [tsExtraRounds]; omega⟩ +
        (∑ k : Fin μ, f ⟨4 + μ + k.val, by dsimp [tsExtraRounds]; omega⟩) := by
    intro f
    have h1 : ∀ a b (g : Fin (a + b) → ℕ), (∑ i : Fin (a + b), g i) =
        (∑ i : Fin a, g ⟨i.val, by omega⟩) + (∑ j : Fin b, g ⟨a + j.val, by omega⟩) :=
      fun _ _ g ↦ Fin.sum_univ_add g
    have hcard : tsExtraRounds μ = 2 + (μ + (2 + μ)) := by dsimp [tsExtraRounds]; omega
    have htot : (∑ i : Fin (tsExtraRounds μ), f i) =
        ∑ i : Fin (2 + (μ + (2 + μ))), f (i.cast hcard.symm) :=
      Fintype.sum_equiv (Fin.castOrderIso hcard).toEquiv _ _ fun _ ↦ rfl
    rw [htot, h1 2 _, Fin.sum_univ_two, h1 μ _, h1 2 _, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    have hmk : ∀ (n : ℕ) (h : n < 2 + (μ + (2 + μ))) (m : ℕ) (hm : m < tsExtraRounds μ), n = m →
        f (Fin.cast hcard.symm ⟨n, h⟩) = f ⟨m, hm⟩ := fun _ _ _ _ hnm ↦ congrArg f (Fin.ext hnm)
    have hS2 : (∑ k : Fin μ, f (Fin.cast hcard.symm ⟨2 + (μ + (2 + k.val)), by omega⟩)) =
        ∑ k : Fin μ, f ⟨4 + μ + k.val, by dsimp [tsExtraRounds]; omega⟩ :=
      Finset.sum_congr rfl fun _ _ ↦ congrArg f (Fin.ext (by dsimp; omega))
    rw [hmk _ _ 0 (by dsimp [tsExtraRounds]; omega) rfl,
      hmk _ _ 1 (by dsimp [tsExtraRounds]; omega) rfl,
      Finset.sum_congr rfl fun k _ ↦ hmk _ _ (2 + k.val) (by dsimp [tsExtraRounds]; omega) rfl,
      hmk _ _ (2 + μ) (by dsimp [tsExtraRounds]; omega) (by omega),
      hmk _ _ (3 + μ) (by dsimp [tsExtraRounds]; omega) (by omega), hS2]
    ring
  rw [hsplit]
  have h0 : tsRoundLen c μ M_cnt E_cnt qCol ⟨0, by dsimp [tsExtraRounds]; omega⟩ =
      (M_cnt + E_cnt) * (c * 2 ^ μ) := by simp [tsRoundLen]
  have h1 : tsRoundLen c μ M_cnt E_cnt qCol ⟨1, by dsimp [tsExtraRounds]; omega⟩ =
      (M_cnt * qCol) * (c * 2 ^ μ) := by simp [tsRoundLen]
  have h2 : (∑ k : Fin μ,
      tsRoundLen c μ M_cnt E_cnt qCol ⟨2 + k.val, by dsimp [tsExtraRounds]; omega⟩) = 3 * μ := by
    have : ∀ k : Fin μ,
        tsRoundLen c μ M_cnt E_cnt qCol ⟨2 + k.val, by dsimp [tsExtraRounds]; omega⟩ = 3 :=
      fun k ↦ by
        simp [tsRoundLen, show 2 + k.val ≠ 1 by omega, show 2 + k.val < 2 + μ by omega]
    simp [this, mul_comm]
  have h3 : tsRoundLen c μ M_cnt E_cnt qCol ⟨2 + μ, by dsimp [tsExtraRounds]; omega⟩ =
      tsNumVecs M_cnt E_cnt qCol := by
    simp [tsRoundLen, show 2 + μ ≠ 1 by omega]
  have h4 : tsRoundLen c μ M_cnt E_cnt qCol ⟨3 + μ, by dsimp [tsExtraRounds]; omega⟩ =
      if 0 < μ then 3 else 0 := by
    simp [tsRoundLen, show 3 + μ ≠ 1 by omega, show ¬ (3 + μ < 2 + μ) by omega]
  have h5 : (∑ k : Fin μ,
      tsRoundLen c μ M_cnt E_cnt qCol ⟨4 + μ + k.val, by dsimp [tsExtraRounds]; omega⟩) ≤
      c * 2 ^ μ + 3 * μ - (if 0 < μ then 3 else 0) := by
    have hterm : ∀ k : Fin μ,
        tsRoundLen c μ M_cnt E_cnt qCol ⟨4 + μ + k.val, by dsimp [tsExtraRounds]; omega⟩ =
        c * 2 ^ (μ - 1 - k.val) + if k.val + 1 < μ then 3 else 0 := fun k ↦ by
      simp only [tsRoundLen, show 4 + μ + k.val ≠ 0 by omega, show 4 + μ + k.val ≠ 1 by omega,
        show ¬ (4 + μ + k.val < 2 + μ) by omega, show 4 + μ + k.val ≠ 2 + μ by omega,
        show 4 + μ + k.val ≠ 3 + μ by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hp := Nat.mul_le_mul_left c (sum_pow_rev_le μ)
    have h3s : (∑ k : Fin μ, if k.val + 1 < μ then 3 else 0) ≤
        3 * μ - if 0 < μ then 3 else 0 := by
      rcases Nat.eq_zero_or_pos μ with rfl | hμ
      · simp
      · have hfilt : (∑ k : Fin μ, if k.val + 1 < μ then 3 else 0) + 3 =
            ∑ _k : Fin μ, (3 : ℕ) := by
          have he : (∑ k ∈ Finset.univ.erase (⟨μ - 1, by omega⟩ : Fin μ), (3 : ℕ)) =
              ∑ k : Fin μ, if k.val + 1 < μ then 3 else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext k; simp [Fin.ext_iff]; omega) fun _ _ ↦ rfl
          have hadd := Finset.add_sum_erase Finset.univ (fun _ : Fin μ ↦ (3 : ℕ))
            (Finset.mem_univ (⟨μ - 1, by omega⟩ : Fin μ))
          rw [he] at hadd; omega
        simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hfilt
        simp only [hμ, ↓reduceIte]; omega
    have h3le' : (if 0 < μ then 3 else 0) ≤ 3 * μ := by split_ifs <;> omega
    have := Nat.add_le_add hp h3s; omega
  rw [h0, h1, h2, h3, h4, tsNumVecs_eq]
  have hmul : (M_cnt + E_cnt) * (c * 2 ^ μ) + M_cnt * qCol * (c * 2 ^ μ) + c * 2 ^ μ =
      (M_cnt + E_cnt + M_cnt * qCol + 1) * (c * 2 ^ μ) := by ring
  have h3le : (if 0 < μ then 3 else 0) ≤ 3 * μ := by split_ifs <;> omega
  omega

/-- Coin tuple type for batched TensorSwitch (matching `tsBatch_soundness` identically). -/
abbrev TsCoins (F : Type u) (ℓ c μ M_cnt E_cnt qCol qRow : ℕ) : Type u :=
  (Fin μ → F) × (Fin qCol → Fin ℓ) × (Fin qCol → Fin qRow → Fin ℓ) × F ×
  (Fin μ → F) × (Fin (tsNumVecs M_cnt E_cnt qCol) → F) × (Fin μ → F) ×
  ((k : Fin μ) → Fin 64 → Fin (c * 2 ^ (μ - 1 - k.val)))

/-! ### 2. Factored Query-Address Lists and Bounds -/

section TsAddrs

variable {totR cur0 ℓ c μ M_cnt E_cnt qCol qRow : ℕ} {proofLen : Fin totR → ℕ}

private def tsAddrMs (matRound : Fin M_cnt → Fin totR) (matOffset : Fin M_cnt → ℕ)
    (hmat_fit : ∀ m, matOffset m + ℓ * ℓ ≤ proofLen (matRound m))
    (m : Fin M_cnt) (idx : Fin (ℓ * ℓ)) : Σ j : Fin totR, Fin (proofLen j) :=
  ⟨matRound m, ⟨matOffset m + idx.val,
    lt_of_lt_of_le (Nat.add_lt_add_left idx.isLt _) (hmat_fit m)⟩⟩

private def tsAddrHsc (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (k : Fin μ) (j : Fin 3) : Σ j : Fin totR, Fin (proofLen j) :=
  let i : Fin (tsExtraRounds μ) := ⟨2 + k.val, by dsimp [tsExtraRounds]; omega⟩
  ⟨⟨cur0 + 1 + i.val, by omega⟩, ⟨j.val, lt_of_lt_of_le (by
    simp [tsRoundLen, i, show 2 + k.val ≠ 1 by omega, show 2 + k.val < 2 + μ by omega])
    (hfit i)⟩⟩

private def tsAddrYsc (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (v : Fin (tsNumVecs M_cnt E_cnt qCol)) : Σ j : Fin totR, Fin (proofLen j) :=
  let i : Fin (tsExtraRounds μ) := ⟨2 + μ, by dsimp [tsExtraRounds]; omega⟩
  ⟨⟨cur0 + 1 + i.val, by omega⟩, ⟨v.val, lt_of_lt_of_le (by
    simp [tsRoundLen, i, show 2 + μ ≠ 1 by omega]) (hfit i)⟩⟩

private def tsAddrHbf (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (k : Fin μ) (j : Fin 3) : Σ j : Fin totR, Fin (proofLen j) :=
  if hk0 : k.val = 0 then
    let i : Fin (tsExtraRounds μ) := ⟨3 + μ, by dsimp [tsExtraRounds]; omega⟩
    ⟨⟨cur0 + 1 + i.val, by omega⟩, ⟨j.val, lt_of_lt_of_le (by
      have hμ : 0 < μ := by omega
      simp [tsRoundLen, i, hμ, show 3 + μ ≠ 1 by omega, show ¬ (3 + μ < 2 + μ) by omega])
      (hfit i)⟩⟩
  else
    let i : Fin (tsExtraRounds μ) := ⟨4 + μ + (k.val - 1), by dsimp [tsExtraRounds]; omega⟩
    ⟨⟨cur0 + 1 + i.val, by omega⟩, ⟨c * 2 ^ (μ - 1 - (k.val - 1)) + j.val, lt_of_lt_of_le (by
      simp only [tsRoundLen, i, show 4 + μ + (k.val - 1) ≠ 0 by omega,
        show 4 + μ + (k.val - 1) ≠ 1 by omega, show ¬ (4 + μ + (k.val - 1) < 2 + μ) by omega,
        show 4 + μ + (k.val - 1) ≠ 2 + μ by omega, show 4 + μ + (k.val - 1) ≠ 3 + μ by omega,
        ↓reduceIte, Nat.add_sub_cancel_left, show (k.val - 1) + 1 < μ by omega]; omega) (hfit i)⟩⟩

private def tsAddrPiTop (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (v : Fin (tsNumVecs M_cnt E_cnt qCol)) (idx : Fin (c * 2 ^ μ)) :
    Σ j : Fin totR, Fin (proofLen j) :=
  if hv : v.val < M_cnt + E_cnt then
    let i : Fin (tsExtraRounds μ) := ⟨0, by dsimp [tsExtraRounds]; omega⟩
    ⟨⟨cur0 + 1 + i.val, by omega⟩, ⟨v.val * (c * 2 ^ μ) + idx.val, lt_of_lt_of_le (by
      simp only [tsRoundLen, i, ↓reduceIte]
      have h1 : v.val + 1 ≤ M_cnt + E_cnt := hv; have h2 := idx.isLt; nlinarith) (hfit i)⟩⟩
  else
    let i : Fin (tsExtraRounds μ) := ⟨1, by dsimp [tsExtraRounds]; omega⟩
    ⟨⟨cur0 + 1 + i.val, by omega⟩, ⟨(v.val - (M_cnt + E_cnt)) * (c * 2 ^ μ) + idx.val,
      lt_of_lt_of_le (by
        simp only [tsRoundLen, i, Nat.one_ne_zero, ↓reduceIte]
        have h1 : v.val - (M_cnt + E_cnt) + 1 ≤ M_cnt * qCol := by
          have := lt_of_lt_of_eq v.isLt (tsNumVecs_eq _ _ _); omega
        have h2 := idx.isLt; nlinarith) (hfit i)⟩⟩

private def tsAddrPiBf (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (k : Fin μ) (pos : Fin (c * 2 ^ (μ - 1 - k.val))) : Σ j : Fin totR, Fin (proofLen j) :=
  let i : Fin (tsExtraRounds μ) := ⟨4 + μ + k.val, by dsimp [tsExtraRounds]; omega⟩
  ⟨⟨cur0 + 1 + i.val, by omega⟩, ⟨pos.val, lt_of_lt_of_le (by
    simp only [tsRoundLen, i, show 4 + μ + k.val ≠ 0 by omega, show 4 + μ + k.val ≠ 1 by omega,
      show ¬ (4 + μ + k.val < 2 + μ) by omega, show 4 + μ + k.val ≠ 2 + μ by omega,
      show 4 + μ + k.val ≠ 3 + μ by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    have := pos.isLt; omega) (hfit i)⟩⟩

private def tsPiTopIdxs
    (J_bf : (k : Fin μ) → Fin 64 → Fin (c * 2 ^ (μ - 1 - k.val))) :
    List (Fin (c * 2 ^ μ)) :=
  if hμ : 0 < μ then
    (List.finRange 64).flatMap fun t ↦
      let pos := J_bf ⟨0, hμ⟩ t
      have hpos : pos.val < c * 2 ^ (μ - 1 - 0) := pos.isLt
      have hpow : c * 2 ^ μ = c * 2 ^ (μ - 1 - 0) + c * 2 ^ (μ - 1 - 0) := by
        have h1 : μ = (μ - 1 - 0) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
        ring
      [⟨pos.val, by omega⟩, ⟨c * 2 ^ (μ - 1 - 0) + pos.val, by omega⟩]
  else
    (List.finRange c).map fun j ↦ j.cast (by rw [show μ = 0 by omega, pow_zero, mul_one])

private def tsAddrsMs (matRound : Fin M_cnt → Fin totR) (matOffset : Fin M_cnt → ℕ)
    (hmat_fit : ∀ m, matOffset m + ℓ * ℓ ≤ proofLen (matRound m))
    (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ) :
    List (Σ j : Fin totR, Fin (proofLen j)) :=
  (List.finRange M_cnt).flatMap fun m ↦ (List.finRange qCol).flatMap fun r ↦
    (List.finRange qRow).map fun t ↦
      tsAddrMs matRound matOffset hmat_fit m (finProdFinEquiv (iRow r t, jCol r))

private def tsAddrsHsc (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩) :
    List (Σ j : Fin totR, Fin (proofLen j)) :=
  (List.finRange μ).flatMap fun k ↦ (List.finRange 3).map fun j ↦ tsAddrHsc htot hfit k j

private def tsAddrsYsc (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩) :
    List (Σ j : Fin totR, Fin (proofLen j)) :=
  (List.finRange (tsNumVecs M_cnt E_cnt qCol)).map fun v ↦ tsAddrYsc htot hfit v

private def tsAddrsHbf (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩) :
    List (Σ j : Fin totR, Fin (proofLen j)) :=
  (List.finRange μ).flatMap fun k ↦ (List.finRange 3).map fun j ↦ tsAddrHbf htot hfit k j

private def tsAddrsPiTop (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (J_bf : (k : Fin μ) → Fin 64 → Fin (c * 2 ^ (μ - 1 - k.val))) :
    List (Σ j : Fin totR, Fin (proofLen j)) :=
  (tsPiTopIdxs J_bf).flatMap fun idx ↦
    (List.finRange (tsNumVecs M_cnt E_cnt qCol)).map fun v ↦ tsAddrPiTop htot hfit v idx

private def tsAddrsPiBfCur (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (J_bf : (k : Fin μ) → Fin 64 → Fin (c * 2 ^ (μ - 1 - k.val))) :
    List (Σ j : Fin totR, Fin (proofLen j)) :=
  (List.finRange μ).flatMap fun k ↦
    (List.finRange 64).map fun t ↦ tsAddrPiBf htot hfit k (J_bf k t)

private def tsAddrsPiBfPrev (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (J_bf : (k : Fin μ) → Fin 64 → Fin (c * 2 ^ (μ - 1 - k.val))) :
    List (Σ j : Fin totR, Fin (proofLen j)) :=
  (List.finRange μ).flatMap fun k : Fin μ ↦
    if hk : k.val + 1 < μ then
      (List.finRange 64).flatMap fun t ↦
        let pos := J_bf ⟨k.val + 1, hk⟩ t
        have hpos : pos.val < c * 2 ^ (μ - 1 - (k.val + 1)) := pos.isLt
        have hpow : c * 2 ^ (μ - 1 - k.val) =
            c * 2 ^ (μ - 1 - (k.val + 1)) + c * 2 ^ (μ - 1 - (k.val + 1)) := by
          have h1 : μ - 1 - k.val = (μ - 1 - (k.val + 1)) + 1 := by omega
          conv_lhs => rw [h1, pow_succ]
          ring
        [tsAddrPiBf htot hfit k ⟨pos.val, by omega⟩,
         tsAddrPiBf htot hfit k ⟨c * 2 ^ (μ - 1 - (k.val + 1)) + pos.val, by omega⟩]
    else []

private def tsAddrsPiBfBase (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩) :
    List (Σ j : Fin totR, Fin (proofLen j)) :=
  if hμ : 0 < μ then
    (List.finRange c).map fun j ↦
      tsAddrPiBf htot hfit ⟨μ - 1, by omega⟩
        (j.cast (by rw [show μ - 1 - (μ - 1) = 0 by omega, pow_zero, mul_one]))
  else []

/-- Query address list issued in the single final `queryProofBatch` of `tsBatchIOPTree`. -/
def tsBatchAddrs (htot : cur0 + tsExtraRounds μ < totR)
    (matRound : Fin M_cnt → Fin totR) (matOffset : Fin M_cnt → ℕ)
    (hmat_fit : ∀ m, matOffset m + ℓ * ℓ ≤ proofLen (matRound m))
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ)
    (J_bf : (k : Fin μ) → Fin 64 → Fin (c * 2 ^ (μ - 1 - k.val))) :
    List (Σ j : Fin totR, Fin (proofLen j)) :=
  tsAddrsMs matRound matOffset hmat_fit jCol iRow ++
  tsAddrsHsc htot hfit ++ tsAddrsYsc htot hfit ++ tsAddrsHbf htot hfit ++
  tsAddrsPiTop htot hfit J_bf ++ tsAddrsPiBfCur htot hfit J_bf ++
  tsAddrsPiBfPrev htot hfit J_bf ++ tsAddrsPiBfBase htot hfit

private lemma tsBatchAddrs_causal (htot : cur0 + tsExtraRounds μ < totR)
    (matRound : Fin M_cnt → Fin totR) (matOffset : Fin M_cnt → ℕ)
    (hmat_causal : ∀ m, (matRound m).val ≤ cur0)
    (hmat_fit : ∀ m, matOffset m + ℓ * ℓ ≤ proofLen (matRound m))
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ)
    (J_bf : (k : Fin μ) → Fin 64 → Fin (c * 2 ^ (μ - 1 - k.val))) :
    ∀ a ∈ tsBatchAddrs htot matRound matOffset hmat_fit hfit jCol iRow J_bf,
      a.1.val ≤ cur0 + tsExtraRounds μ := by
  intro a ha
  unfold tsBatchAddrs at ha
  simp only [List.mem_append] at ha
  rcases ha with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · simp only [tsAddrsMs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h
    rcases h with ⟨m, _, _, rfl⟩; exact (hmat_causal m).trans (by omega)
  · simp only [tsAddrsHsc, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h
    rcases h with ⟨k, j, rfl⟩; dsimp [tsAddrHsc, tsExtraRounds]; omega
  · simp only [tsAddrsYsc, List.mem_map, List.mem_finRange, true_and] at h
    rcases h with ⟨v, rfl⟩; dsimp [tsAddrYsc, tsExtraRounds]; omega
  · simp only [tsAddrsHbf, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h
    rcases h with ⟨k, j, rfl⟩; dsimp [tsAddrHbf]; split_ifs <;> (dsimp [tsExtraRounds]; omega)
  · simp only [tsAddrsPiTop, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h
    rcases h with ⟨_, _, v, rfl⟩; dsimp [tsAddrPiTop]; split_ifs <;> (dsimp [tsExtraRounds]; omega)
  · simp only [tsAddrsPiBfCur, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h
    rcases h with ⟨k, t, rfl⟩; dsimp [tsAddrPiBf, tsExtraRounds]; omega
  · simp only [tsAddrsPiBfPrev, List.mem_flatMap, List.mem_finRange, true_and] at h
    rcases h with ⟨k, hk⟩; split_ifs at hk with hlt
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at hk
      rcases hk with ⟨t, rfl | rfl⟩ <;> (dsimp [tsAddrPiBf, tsExtraRounds]; omega)
    · simp at hk
  · dsimp [tsAddrsPiBfBase] at h; split_ifs at h with hμ
    · simp only [List.mem_map, List.mem_finRange, true_and] at h
      rcases h with ⟨j, rfl⟩; dsimp [tsAddrPiBf, tsExtraRounds]; omega
    · simp at h

/-- Upper bound on the number of proof-symbol queries made by `tsBatchIOPTree`. -/
theorem tsBatchAddrs_length_le (htot : cur0 + tsExtraRounds μ < totR)
    (matRound : Fin M_cnt → Fin totR) (matOffset : Fin M_cnt → ℕ)
    (hmat_fit : ∀ m, matOffset m + ℓ * ℓ ≤ proofLen (matRound m))
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ)
    (J_bf : (k : Fin μ) → Fin 64 → Fin (c * 2 ^ (μ - 1 - k.val))) :
    (tsBatchAddrs htot matRound matOffset hmat_fit hfit jCol iRow J_bf).length ≤
      M_cnt * qCol * qRow + 6 * μ + tsNumVecs M_cnt E_cnt qCol +
        (if 0 < μ then 128 else c) * tsNumVecs M_cnt E_cnt qCol + 192 * μ + c := by
  unfold tsBatchAddrs; simp only [List.length_append]
  have h1 : (tsAddrsMs matRound matOffset hmat_fit jCol iRow).length ≤ M_cnt * (qCol * qRow) := by
    unfold tsAddrsMs
    refine (length_flatMap_le _ _ (qCol * qRow) fun _ _ ↦ ?_).trans (by simp)
    exact (length_flatMap_le _ _ qRow fun _ _ ↦ by simp).trans (by simp)
  have h2 : (tsAddrsHsc htot hfit).length ≤ 3 * μ :=
    (length_flatMap_le _ _ 3 fun _ _ ↦ by simp).trans (by simp [mul_comm])
  have h3 : (tsAddrsYsc htot hfit).length = tsNumVecs M_cnt E_cnt qCol := by simp [tsAddrsYsc]
  have h4 : (tsAddrsHbf htot hfit).length ≤ 3 * μ :=
    (length_flatMap_le _ _ 3 fun _ _ ↦ by simp).trans (by simp [mul_comm])
  have hpi : (tsPiTopIdxs J_bf).length ≤ if 0 < μ then 128 else c := by
    unfold tsPiTopIdxs; split_ifs with hμ
    · exact (length_flatMap_le _ _ 2 fun _ _ ↦ by simp).trans (by simp)
    · simp
  have h5 : (tsAddrsPiTop htot hfit J_bf).length ≤
      (if 0 < μ then 128 else c) * tsNumVecs M_cnt E_cnt qCol :=
    (length_flatMap_le _ _ (tsNumVecs M_cnt E_cnt qCol) fun _ _ ↦ by simp).trans
      (Nat.mul_le_mul_right _ hpi)
  have h6 : (tsAddrsPiBfCur htot hfit J_bf).length ≤ 64 * μ :=
    (length_flatMap_le _ _ 64 fun _ _ ↦ by simp).trans (by simp [mul_comm])
  have h7 : (tsAddrsPiBfPrev htot hfit J_bf).length ≤ 128 * μ := by
    unfold tsAddrsPiBfPrev
    refine (length_flatMap_le _ _ 128 fun k _ ↦ ?_).trans (by simp [mul_comm])
    split_ifs with hk
    · exact (length_flatMap_le _ _ 2 fun _ _ ↦ by simp).trans (by simp)
    · simp
  have h8 : (tsAddrsPiBfBase htot hfit).length ≤ c := by unfold tsAddrsPiBfBase; split_ifs <;> simp
  have hassoc : M_cnt * (qCol * qRow) = M_cnt * qCol * qRow := (mul_assoc _ _ _).symm
  omega

end TsAddrs

/-! ### 3. `tsBatchIOPTree`, Causal Extractors, Completeness, and Soundness -/

/-- Reusable `IOPTree` compiler for batched TensorSwitch (`M_cnt` matrices, `E_cnt` bilinear
evaluations) starting at round `cur0` and wrapping the Boolean verdict with `retFn`. -/
noncomputable def tsBatchIOPTree {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {Out : Type v} {totR cur0 s ℓ c μ M_cnt E_cnt qCol qRow : ℕ}
    {proofLen : Fin totR → ℕ}
    (hc : 1 ≤ c) (hs : s ≤ 2 ^ μ) (hℓ : ℓ ≤ Fintype.card F)
    (htot : cur0 + tsExtraRounds μ < totR)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (matRound : Fin M_cnt → Fin totR) (matOffset : Fin M_cnt → ℕ)
    (hmat_causal : ∀ m, (matRound m).val ≤ cur0)
    (hmat_fit : ∀ m, matOffset m + ℓ * ℓ ≤ proofLen (matRound m))
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (matIdx : Fin E_cnt → Fin M_cnt) (aVec bVec : Fin E_cnt → Fin s → F)
    (vals : Fin E_cnt → F) (coins : TsCoins F ℓ c μ M_cnt E_cnt qCol qRow)
    (retFn : Bool → Out) :
    IOPTree totR proofLen (List F) F Unit Unit Out cur0 :=
  let (zProx, jCol, iRow, γ, z_sc, η, β_bf, J_bf) := coins
  let addrs := tsBatchAddrs htot matRound matOffset hmat_fit hfit jCol iRow J_bf
  let hcausal :=
    tsBatchAddrs_causal htot matRound matOffset hmat_causal hmat_fit hfit jCol iRow J_bf
  let leaf : IOPTree totR proofLen (List F) F Unit Unit Out (cur0 + 3 + μ + 1 + μ) :=
    IOPTree.queryProofBatch addrs
      (fun a ha ↦ by have := hcausal a ha; dsimp [tsExtraRounds] at this; omega)
      fun ans ↦
        let rd := lookupBatch addrs ans
        let Ms_q : Fin M_cnt → Fin (ℓ * ℓ) → F := fun m idx ↦
          rd (tsAddrMs matRound matOffset hmat_fit m idx)
        let πProx_q : Fin M_cnt → Fin (c * 2 ^ μ) → F := fun m idx ↦
          rd (tsAddrPiTop htot hfit (tsIdxProx m) idx)
        let πEval_q : Fin E_cnt → Fin (c * 2 ^ μ) → F := fun p idx ↦
          rd (tsAddrPiTop htot hfit (tsIdxEval p) idx)
        let πCol_q : Fin M_cnt → Fin qCol → Fin (c * 2 ^ μ) → F := fun m r idx ↦
          rd (tsAddrPiTop htot hfit (tsIdxCol m r) idx)
        let H_sc_q : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F := fun k _ j ↦
          rd (tsAddrHsc htot hfit k j)
        let y_sc_q : Fin (tsNumVecs M_cnt E_cnt qCol) → F := fun v ↦
          rd (tsAddrYsc htot hfit v)
        let H_bf_q : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F := fun k _ j ↦
          rd (tsAddrHbf htot hfit k j)
        let Pi_bf_q : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F :=
          fun k _ pos ↦ rd (tsAddrPiBf htot hfit k pos)
        IOPTree.ret (retFn (tsBatchAccepts hc E₀ hs fc Ms_q matIdx aVec bVec vals
          zProx πProx_q πEval_q jCol πCol_q iRow γ H_sc_q z_sc y_sc_q η H_bf_q Pi_bf_q β_bf J_bf))
  IOPTree.sendMsg (by dsimp [tsExtraRounds] at htot; omega) (List.ofFn zProx)
    (IOPTree.sendMsg (by dsimp [tsExtraRounds] at htot; omega)
      (List.ofFn fun r ↦ encFin hℓ (jCol r))
      (IOPTree.sendMsg (by dsimp [tsExtraRounds] at htot; omega)
        (γ :: List.ofFn fun p : Fin (qCol * qRow) ↦
          encFin hℓ (iRow (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2))
        (sendScalars μ (by dsimp [tsExtraRounds] at htot; omega) z_sc
          (IOPTree.sendMsg (by dsimp [tsExtraRounds] at htot; omega) (List.ofFn η)
            (sendScalars μ (by dsimp [tsExtraRounds] at htot; omega) β_bf leaf)))))

section TsHist

variable {F : Type u} {cur0 ℓ μ M_cnt E_cnt qCol qRow : ℕ}

private def tsHist1 (msgs₀ : Fin cur0 → List F) (zProx : Fin μ → F) :
    Fin (cur0 + 1) → List F :=
  Fin.snoc (α := fun _ ↦ List F) msgs₀ (List.ofFn zProx)

private noncomputable def tsHist2 [Fintype F] (hℓ : ℓ ≤ Fintype.card F)
    (msgs₀ : Fin cur0 → List F) (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ) :
    Fin (cur0 + 2) → List F :=
  Fin.snoc (α := fun _ ↦ List F) (tsHist1 msgs₀ zProx) (List.ofFn fun r ↦ encFin hℓ (jCol r))

private noncomputable def tsHist3 [Fintype F] (hℓ : ℓ ≤ Fintype.card F)
    (msgs₀ : Fin cur0 → List F) (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ)
    (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F) :
    Fin (cur0 + 3) → List F :=
  Fin.snoc (α := fun _ ↦ List F) (tsHist2 hℓ msgs₀ zProx jCol)
    (γ :: List.ofFn fun p : Fin (qCol * qRow) ↦
      encFin hℓ (iRow (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2))

private noncomputable def tsHistSc [Fintype F] (hℓ : ℓ ≤ Fintype.card F)
    (msgs₀ : Fin cur0 → List F) (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ)
    (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F)
    {k : ℕ} (zPref : Fin k → F) : Fin (cur0 + 3 + k) → List F :=
  appendMsgs (tsHist3 hℓ msgs₀ zProx jCol iRow γ) fun t ↦ [zPref t]

private noncomputable def tsHistEta [Fintype F] (hℓ : ℓ ≤ Fintype.card F)
    (msgs₀ : Fin cur0 → List F) (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ)
    (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F)
    (z_sc : Fin μ → F) (η : Fin (tsNumVecs M_cnt E_cnt qCol) → F) :
    Fin (cur0 + 3 + μ + 1) → List F :=
  Fin.snoc (α := fun _ ↦ List F) (tsHistSc hℓ msgs₀ zProx jCol iRow γ z_sc) (List.ofFn η)

private noncomputable def tsHistBf [Fintype F] (hℓ : ℓ ≤ Fintype.card F)
    (msgs₀ : Fin cur0 → List F) (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ)
    (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F)
    (z_sc : Fin μ → F) (η : Fin (tsNumVecs M_cnt E_cnt qCol) → F)
    {k : ℕ} (βPref : Fin k → F) : Fin (cur0 + 3 + μ + 1 + k) → List F :=
  appendMsgs (tsHistEta hℓ msgs₀ zProx jCol iRow γ z_sc η) fun t ↦ [βPref t]

private lemma snoc_lt {a : ℕ} {α : Type u} (f : Fin a → α) (x : α) {t : ℕ} (ht : t < a) :
    Fin.snoc (α := fun _ ↦ α) f x ⟨t, by omega⟩ = f ⟨t, ht⟩ := by
  have h : (⟨t, by omega⟩ : Fin (a + 1)) = (⟨t, ht⟩ : Fin a).castSucc := rfl
  rw [h, Fin.snoc_castSucc]

private lemma snoc_eq {a : ℕ} {α : Type u} (f : Fin a → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) f x ⟨a, by omega⟩ = x := by
  simp [Fin.snoc]

private lemma tsHist1_lt (msgs₀ : Fin cur0 → List F) (zProx : Fin μ → F) {t : ℕ} (ht : t < cur0) :
    tsHist1 msgs₀ zProx ⟨t, by omega⟩ = msgs₀ ⟨t, ht⟩ := snoc_lt _ _ ht

private lemma tsHist2_lt [Fintype F] (hℓ : ℓ ≤ Fintype.card F) (msgs₀ : Fin cur0 → List F)
    (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ) {t : ℕ} (ht : t < cur0 + 1) :
    tsHist2 hℓ msgs₀ zProx jCol ⟨t, by omega⟩ = tsHist1 msgs₀ zProx ⟨t, ht⟩ := snoc_lt _ _ ht

private lemma tsHist3_lt [Fintype F] (hℓ : ℓ ≤ Fintype.card F) (msgs₀ : Fin cur0 → List F)
    (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F)
    {t : ℕ} (ht : t < cur0 + 2) :
    tsHist3 hℓ msgs₀ zProx jCol iRow γ ⟨t, by omega⟩ = tsHist2 hℓ msgs₀ zProx jCol ⟨t, ht⟩ :=
  snoc_lt _ _ ht

private lemma tsHistSc_lt [Fintype F] (hℓ : ℓ ≤ Fintype.card F) (msgs₀ : Fin cur0 → List F)
    (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F)
    {k : ℕ} (zPref : Fin k → F) {t : ℕ} (ht : t < cur0 + 3) :
    tsHistSc hℓ msgs₀ zProx jCol iRow γ zPref ⟨t, by omega⟩ =
      tsHist3 hℓ msgs₀ zProx jCol iRow γ ⟨t, ht⟩ := by simp [tsHistSc, ht]

private lemma tsHistEta_lt [Fintype F] (hℓ : ℓ ≤ Fintype.card F) (msgs₀ : Fin cur0 → List F)
    (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F)
    (z_sc : Fin μ → F) (η : Fin (tsNumVecs M_cnt E_cnt qCol) → F) {t : ℕ} (ht : t < cur0 + 3 + μ) :
    tsHistEta hℓ msgs₀ zProx jCol iRow γ z_sc η ⟨t, by omega⟩ =
      tsHistSc hℓ msgs₀ zProx jCol iRow γ z_sc ⟨t, ht⟩ := snoc_lt _ _ ht

private lemma tsHistBf_lt [Fintype F] (hℓ : ℓ ≤ Fintype.card F) (msgs₀ : Fin cur0 → List F)
    (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F)
    (z_sc : Fin μ → F) (η : Fin (tsNumVecs M_cnt E_cnt qCol) → F)
    {k : ℕ} (βPref : Fin k → F) {t : ℕ} (ht : t < cur0 + 3 + μ + 1) :
    tsHistBf hℓ msgs₀ zProx jCol iRow γ z_sc η βPref ⟨t, by omega⟩ =
      tsHistEta hℓ msgs₀ zProx jCol iRow γ z_sc η ⟨t, ht⟩ := by simp [tsHistBf, ht]

private lemma tsHistBf_agree_hist1 [Fintype F] (hℓ : ℓ ≤ Fintype.card F)
    (msgs₀ : Fin cur0 → List F) (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ)
    (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F) (z_sc : Fin μ → F)
    (η : Fin (tsNumVecs M_cnt E_cnt qCol) → F) (β_bf : Fin μ → F) {t : ℕ} (ht : t < cur0 + 1) :
    tsHistBf hℓ msgs₀ zProx jCol iRow γ z_sc η β_bf ⟨t, by omega⟩ =
      tsHist1 msgs₀ zProx ⟨t, ht⟩ := by
  rw [tsHistBf_lt _ _ _ _ _ _ _ _ _ (by omega), tsHistEta_lt _ _ _ _ _ _ _ _ (by omega),
    tsHistSc_lt _ _ _ _ _ _ _ (by omega), tsHist3_lt _ _ _ _ _ _ (by omega), tsHist2_lt _ _ _ _ ht]

private lemma tsHistBf_agree_hist2 [Fintype F] (hℓ : ℓ ≤ Fintype.card F)
    (msgs₀ : Fin cur0 → List F) (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ)
    (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F) (z_sc : Fin μ → F)
    (η : Fin (tsNumVecs M_cnt E_cnt qCol) → F) (β_bf : Fin μ → F) {t : ℕ} (ht : t < cur0 + 2) :
    tsHistBf hℓ msgs₀ zProx jCol iRow γ z_sc η β_bf ⟨t, by omega⟩ =
      tsHist2 hℓ msgs₀ zProx jCol ⟨t, ht⟩ := by
  rw [tsHistBf_lt _ _ _ _ _ _ _ _ _ (by omega), tsHistEta_lt _ _ _ _ _ _ _ _ (by omega),
    tsHistSc_lt _ _ _ _ _ _ _ (by omega), tsHist3_lt _ _ _ _ _ _ ht]

private lemma tsHistBf_agree_sc [Fintype F] (hℓ : ℓ ≤ Fintype.card F)
    (msgs₀ : Fin cur0 → List F) (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ)
    (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F) (z_sc : Fin μ → F)
    (η : Fin (tsNumVecs M_cnt E_cnt qCol) → F) (β_bf : Fin μ → F)
    {k : ℕ} (hk : k ≤ μ) {t : ℕ} (ht : t < cur0 + 3 + k) :
    tsHistBf hℓ msgs₀ zProx jCol iRow γ z_sc η β_bf ⟨t, by omega⟩ =
      tsHistSc hℓ msgs₀ zProx jCol iRow γ (prefixVec hk z_sc) ⟨t, ht⟩ := by
  rw [tsHistBf_lt _ _ _ _ _ _ _ _ _ (by omega), tsHistEta_lt _ _ _ _ _ _ _ _ (by omega)]
  rfl

private lemma tsHistBf_agree_bf [Fintype F] (hℓ : ℓ ≤ Fintype.card F)
    (msgs₀ : Fin cur0 → List F) (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ)
    (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F) (z_sc : Fin μ → F)
    (η : Fin (tsNumVecs M_cnt E_cnt qCol) → F) (β_bf : Fin μ → F)
    {k : ℕ} (hk : k ≤ μ) {t : ℕ} (ht : t < cur0 + 3 + μ + 1 + k) :
    tsHistBf hℓ msgs₀ zProx jCol iRow γ z_sc η β_bf ⟨t, by omega⟩ =
      tsHistBf hℓ msgs₀ zProx jCol iRow γ z_sc η (prefixVec hk β_bf) ⟨t, ht⟩ := rfl

private lemma tsHist_decode_z [Zero F] {k : ℕ} (hk : cur0 < k) (ms : Fin k → List F)
    (zProx : Fin μ → F) (h : ms ⟨cur0, hk⟩ = List.ofFn zProx) :
    decVec μ (ms ⟨cur0, hk⟩) = zProx := by rw [h, decVec_ofFn]

private lemma tsHist_decode_j [Zero F] [Fintype F] (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ Fintype.card F) {k : ℕ}
    (hk : cur0 + 1 < k) (ms : Fin k → List F) (jCol : Fin qCol → Fin ℓ)
    (h : ms ⟨cur0 + 1, hk⟩ = List.ofFn (fun r ↦ encFin hℓ (jCol r))) (r : Fin qCol) :
    decFin hℓ1 (((ms ⟨cur0 + 1, hk⟩)[r.val]?).getD 0) = jCol r := by
  rw [h]; simp [r.isLt, decFin_encFin]

private lemma tsHist_decode_gi [Zero F] [Fintype F] (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ Fintype.card F)
    {k : ℕ} (hk : cur0 + 2 < k) (ms : Fin k → List F) (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F)
    (h : ms ⟨cur0 + 2, hk⟩ = (γ :: List.ofFn fun p : Fin (qCol * qRow) ↦
      encFin hℓ (iRow (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2))) :
    ((ms ⟨cur0 + 2, hk⟩)[0]?).getD 0 = γ ∧
    ∀ r t, decFin hℓ1 (((ms ⟨cur0 + 2, hk⟩)[1 + (finProdFinEquiv (r, t)).val]?).getD 0) =
      iRow r t := by
  refine ⟨by rw [h]; rfl, fun r t ↦ ?_⟩
  let p : Fin (qCol * qRow) := finProdFinEquiv (r, t)
  have h1 : 1 + p.val = p.val + 1 := Nat.add_comm 1 _
  change decFin hℓ1 (((ms ⟨cur0 + 2, hk⟩)[1 + p.val]?).getD 0) = iRow r t
  rw [h, h1, List.getElem?_cons_succ, List.getElem?_ofFn]
  simp only [p.isLt, ↓reduceDIte, Option.getD_some, decFin_encFin]
  have hp : (⟨p.val, p.isLt⟩ : Fin (qCol * qRow)) = finProdFinEquiv (r, t) := rfl
  rw [hp, Equiv.symm_apply_apply]

end TsHist

section TsExtract

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]
  {totR cur0 s ℓ c μ M_cnt E_cnt qCol qRow : ℕ} {proofLen : Fin totR → ℕ}

/-- Extract the committed `M_cnt` matrices from `P` at `(matRound, matOffset)`. -/
@[expose] def tsExtractMs (P : CausalIOPProver totR proofLen (List F) F)
    (msgs₀ : Fin cur0 → List F)
    (matRound : Fin M_cnt → Fin totR) (matOffset : Fin M_cnt → ℕ)
    (hmat_causal : ∀ m, (matRound m).val ≤ cur0)
    (hmat_fit : ∀ m, matOffset m + ℓ * ℓ ≤ proofLen (matRound m)) :
    Fin M_cnt → Fin (ℓ * ℓ) → F :=
  fun m idx ↦
    P (matRound m) (fun t ↦ msgs₀ ⟨t.val, lt_of_lt_of_le t.isLt (hmat_causal m)⟩)
      ⟨matOffset m + idx.val, lt_of_lt_of_le (Nat.add_lt_add_left idx.isLt _) (hmat_fit m)⟩

omit [Field F] [Fintype F] [DecidableEq F] in
theorem tsExtractMs_apply (P : CausalIOPProver totR proofLen (List F) F)
    (msgs₀ : Fin cur0 → List F) (matRound : Fin M_cnt → Fin totR) (matOffset : Fin M_cnt → ℕ)
    (hmat_causal : ∀ m, (matRound m).val ≤ cur0)
    (hmat_fit : ∀ m, matOffset m + ℓ * ℓ ≤ proofLen (matRound m))
    (m : Fin M_cnt) (idx : Fin (ℓ * ℓ)) :
    tsExtractMs P msgs₀ matRound matOffset hmat_causal hmat_fit m idx =
      P (matRound m) (fun t ↦ msgs₀ ⟨t.val, lt_of_lt_of_le t.isLt (hmat_causal m)⟩)
        ⟨matOffset m + idx.val, lt_of_lt_of_le (Nat.add_lt_add_left idx.isLt _) (hmat_fit m)⟩ :=
  rfl

/-- Extract `πProx` (causal in `zProx`) from `P`. -/
noncomputable def tsExtractPiProx (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (P : CausalIOPProver totR proofLen (List F) F) (msgs₀ : Fin cur0 → List F)
    (zProx : Fin μ → F) (m : Fin M_cnt) (idx : Fin (c * 2 ^ μ)) : F :=
  let i : Fin (tsExtraRounds μ) := ⟨0, by dsimp [tsExtraRounds]; omega⟩
  P ⟨cur0 + 1 + i.val, by omega⟩ (tsHist1 msgs₀ zProx)
    ⟨m.val * (c * 2 ^ μ) + idx.val, lt_of_lt_of_le (by
      simp only [tsRoundLen, i, ↓reduceIte]
      have h1 : m.val + 1 ≤ M_cnt + E_cnt := by have := m.isLt; omega
      have h2 := idx.isLt; nlinarith) (hfit i)⟩

/-- Extract `πEval` (causal in `zProx`) from `P`. -/
noncomputable def tsExtractPiEval (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (P : CausalIOPProver totR proofLen (List F) F) (msgs₀ : Fin cur0 → List F)
    (zProx : Fin μ → F) (p : Fin E_cnt) (idx : Fin (c * 2 ^ μ)) : F :=
  let i : Fin (tsExtraRounds μ) := ⟨0, by dsimp [tsExtraRounds]; omega⟩
  P ⟨cur0 + 1 + i.val, by omega⟩ (tsHist1 msgs₀ zProx)
    ⟨(M_cnt + p.val) * (c * 2 ^ μ) + idx.val, lt_of_lt_of_le (by
      simp only [tsRoundLen, i, ↓reduceIte]
      have h1 : M_cnt + p.val + 1 ≤ M_cnt + E_cnt := by have := p.isLt; omega
      have h2 := idx.isLt; nlinarith) (hfit i)⟩

/-- Extract `πCol` (causal in `(zProx, jCol)`) from `P`. -/
noncomputable def tsExtractPiCol (hℓ : ℓ ≤ Fintype.card F)
    (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (P : CausalIOPProver totR proofLen (List F) F) (msgs₀ : Fin cur0 → List F)
    (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ)
    (m : Fin M_cnt) (r : Fin qCol) (idx : Fin (c * 2 ^ μ)) : F :=
  let i : Fin (tsExtraRounds μ) := ⟨1, by dsimp [tsExtraRounds]; omega⟩
  P ⟨cur0 + 1 + i.val, by omega⟩ (tsHist2 hℓ msgs₀ zProx jCol)
    ⟨(m.val * qCol + r.val) * (c * 2 ^ μ) + idx.val, lt_of_lt_of_le (by
      simp only [tsRoundLen, i, Nat.one_ne_zero, ↓reduceIte]
      have hmr : m.val * qCol + r.val + 1 ≤ M_cnt * qCol := by
        have hm : m.val + 1 ≤ M_cnt := m.isLt; have hr := r.isLt; nlinarith
      have h2 := idx.isLt; nlinarith) (hfit i)⟩

/-- Extract `H_sc` (causal in `(zProx, jCol, iRow, γ, z_sc[0..k-1])`) from `P`. -/
noncomputable def tsExtractHsc (hℓ : ℓ ≤ Fintype.card F)
    (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (P : CausalIOPProver totR proofLen (List F) F) (msgs₀ : Fin cur0 → List F)
    (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F)
    (k : Fin μ) (zPref : Fin k.val → F) (j : Fin 3) : F :=
  let a := tsAddrHsc htot hfit k j
  P a.1 (fun t ↦ tsHistSc hℓ msgs₀ zProx jCol iRow γ zPref
    (t.cast (by dsimp [a, tsAddrHsc]; omega))) a.2

/-- Extract `y_sc` (causal in `(zProx, jCol, iRow, γ, z_sc)`) from `P`. -/
noncomputable def tsExtractYsc (hℓ : ℓ ≤ Fintype.card F)
    (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (P : CausalIOPProver totR proofLen (List F) F) (msgs₀ : Fin cur0 → List F)
    (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F)
    (z_sc : Fin μ → F) (v : Fin (tsNumVecs M_cnt E_cnt qCol)) : F :=
  let a := tsAddrYsc htot hfit v
  P a.1 (fun t ↦ tsHistSc hℓ msgs₀ zProx jCol iRow γ z_sc
    (t.cast (by dsimp [a, tsAddrYsc]; omega))) a.2

/-- Extract `H_bf` (causal in `(zProx, jCol, iRow, γ, z_sc, η, β_bf[0..k-1])`) from `P`. -/
noncomputable def tsExtractHbf (hℓ : ℓ ≤ Fintype.card F)
    (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (P : CausalIOPProver totR proofLen (List F) F) (msgs₀ : Fin cur0 → List F)
    (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F)
    (z_sc : Fin μ → F) (η : Fin (tsNumVecs M_cnt E_cnt qCol) → F)
    (k : Fin μ) (βPref : Fin k.val → F) (j : Fin 3) : F :=
  if hk0 : k.val = 0 then
    let i : Fin (tsExtraRounds μ) := ⟨3 + μ, by dsimp [tsExtraRounds]; omega⟩
    P ⟨cur0 + 1 + i.val, by omega⟩
      (fun t ↦ tsHistBf hℓ msgs₀ zProx jCol iRow γ z_sc η βPref (t.cast (by dsimp [i]; omega)))
      ⟨j.val, lt_of_lt_of_le (by
        have hμ : 0 < μ := by omega
        simp [tsRoundLen, i, hμ, show 3 + μ ≠ 1 by omega, show ¬ (3 + μ < 2 + μ) by omega])
        (hfit i)⟩
  else
    let i : Fin (tsExtraRounds μ) := ⟨4 + μ + (k.val - 1), by dsimp [tsExtraRounds]; omega⟩
    P ⟨cur0 + 1 + i.val, by omega⟩
      (fun t ↦ tsHistBf hℓ msgs₀ zProx jCol iRow γ z_sc η βPref (t.cast (by dsimp [i]; omega)))
      ⟨c * 2 ^ (μ - 1 - (k.val - 1)) + j.val, lt_of_lt_of_le (by
        simp only [tsRoundLen, i, show 4 + μ + (k.val - 1) ≠ 0 by omega,
          show 4 + μ + (k.val - 1) ≠ 1 by omega, show ¬ (4 + μ + (k.val - 1) < 2 + μ) by omega,
          show 4 + μ + (k.val - 1) ≠ 2 + μ by omega, show 4 + μ + (k.val - 1) ≠ 3 + μ by omega,
          ↓reduceIte, Nat.add_sub_cancel_left, show (k.val - 1) + 1 < μ by omega]; omega) (hfit i)⟩

/-- Extract `Pi_bf` (causal in `(zProx, jCol, iRow, γ, z_sc, η, β_bf[0..k])`) from `P`. -/
noncomputable def tsExtractPiBf (hℓ : ℓ ≤ Fintype.card F)
    (htot : cur0 + tsExtraRounds μ < totR)
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (P : CausalIOPProver totR proofLen (List F) F) (msgs₀ : Fin cur0 → List F)
    (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F)
    (z_sc : Fin μ → F) (η : Fin (tsNumVecs M_cnt E_cnt qCol) → F)
    (k : Fin μ) (βPref : Fin (k.val + 1) → F) (pos : Fin (c * 2 ^ (μ - 1 - k.val))) : F :=
  let a := tsAddrPiBf htot hfit k pos
  P a.1 (fun t ↦ tsHistBf hℓ msgs₀ zProx jCol iRow γ z_sc η βPref
    (t.cast (by dsimp [a, tsAddrPiBf]; omega))) a.2

/-- **Exact evaluation identity for `tsBatchIOPTree`**: evaluating `tsBatchIOPTree` on any causal
prover `P` equals `retFn (tsBatchAccepts ...)` applied to the causally extracted prover funcs. -/
theorem tsBatchIOPTree_eval {Out : Type v} (hc : 1 ≤ c) (hs : s ≤ 2 ^ μ)
    (hℓ : ℓ ≤ Fintype.card F) (htot : cur0 + tsExtraRounds μ < totR)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (matRound : Fin M_cnt → Fin totR) (matOffset : Fin M_cnt → ℕ)
    (hmat_causal : ∀ m, (matRound m).val ≤ cur0)
    (hmat_fit : ∀ m, matOffset m + ℓ * ℓ ≤ proofLen (matRound m))
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (matIdx : Fin E_cnt → Fin M_cnt) (aVec bVec : Fin E_cnt → Fin s → F)
    (vals : Fin E_cnt → F) (coins : TsCoins F ℓ c μ M_cnt E_cnt qCol qRow)
    (retFn : Bool → Out) (P : CausalIOPProver totR proofLen (List F) F)
    (msgs₀ : Fin cur0 → List F) :
    (tsBatchIOPTree hc hs hℓ htot E₀ fc matRound matOffset hmat_causal hmat_fit hfit
      matIdx aVec bVec vals coins retFn).eval (fun _ ↦ PUnit.unit) P msgs₀ =
      let (zProx, jCol, iRow, γ, z_sc, η, β_bf, J_bf) := coins
      retFn (tsBatchAccepts hc E₀ hs fc
        (tsExtractMs P msgs₀ matRound matOffset hmat_causal hmat_fit) matIdx aVec bVec vals
        zProx
        (tsExtractPiProx htot hfit P msgs₀ zProx)
        (tsExtractPiEval htot hfit P msgs₀ zProx)
        jCol
        (tsExtractPiCol hℓ htot hfit P msgs₀ zProx jCol)
        iRow γ
        (tsExtractHsc hℓ htot hfit P msgs₀ zProx jCol iRow γ)
        z_sc
        (tsExtractYsc hℓ htot hfit P msgs₀ zProx jCol iRow γ z_sc)
        η
        (tsExtractHbf hℓ htot hfit P msgs₀ zProx jCol iRow γ z_sc η)
        (tsExtractPiBf hℓ htot hfit P msgs₀ zProx jCol iRow γ z_sc η)
        β_bf J_bf) := by
  rcases coins with ⟨zProx, jCol, iRow, γ, z_sc, η, β_bf, J_bf⟩
  simp only [tsBatchIOPTree, IOPTree.eval_sendMsg, eval_sendScalars, IOPTree.eval_queryProofBatch,
    IOPTree.eval_ret]
  refine congrArg retFn ?_
  let finalMsgs := tsHistBf hℓ msgs₀ zProx jCol iRow γ z_sc η β_bf
  let addrs := tsBatchAddrs htot matRound matOffset hmat_fit hfit jCol iRow J_bf
  let hcausal : ∀ a ∈ addrs, a.1.val ≤ cur0 + 3 + μ + 1 + μ := fun a ha ↦ by
    have :=
      tsBatchAddrs_causal htot matRound matOffset hmat_causal hmat_fit hfit jCol iRow J_bf a ha
    dsimp [tsExtraRounds] at this; omega
  let rd := lookupBatch addrs (IOPTree.readBatch P finalMsgs addrs hcausal)
  have hrd : ∀ (a : Σ j : Fin totR, Fin (proofLen j)) (ha : a ∈ addrs),
      rd a = P a.1 (fun t ↦ finalMsgs ⟨t.val, lt_of_lt_of_le t.isLt (hcausal a ha)⟩) a.2 :=
    fun a ha ↦ lookupBatch_readBatch P finalMsgs addrs hcausal a ha
  have hMs_eq : ∀ m r t,
      rd (tsAddrMs matRound matOffset hmat_fit m (finProdFinEquiv (iRow r t, jCol r))) =
      tsExtractMs P msgs₀ matRound matOffset hmat_causal hmat_fit m
        (finProdFinEquiv (iRow r t, jCol r)) := by
    intro m r t
    have hmem :
        tsAddrMs matRound matOffset hmat_fit m (finProdFinEquiv (iRow r t, jCol r)) ∈ addrs := by
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ ?_))))))
      simp only [tsAddrsMs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨m, r, t, rfl⟩
    rw [hrd _ hmem]; dsimp only [tsExtractMs, tsAddrMs]
    refine congrArg (fun ms ↦ P _ ms _) (funext fun u ↦ ?_)
    exact (tsHistBf_agree_hist1 hℓ msgs₀ zProx jCol iRow γ z_sc η β_bf
      (lt_of_lt_of_le u.isLt ((hmat_causal m).trans (Nat.le_succ cur0)))).trans
      (tsHist1_lt msgs₀ zProx (lt_of_lt_of_le u.isLt (hmat_causal m)))
  have hHsc_eq : ∀ k : Fin μ,
      (fun j ↦ rd (tsAddrHsc htot hfit k j)) =
      tsExtractHsc hℓ htot hfit P msgs₀ zProx jCol iRow γ k
        (prefixVec (Nat.le_of_lt k.isLt) z_sc) := by
    intro k; funext j
    have hmem : tsAddrHsc htot hfit k j ∈ addrs := by
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ ?_))))))
      simp only [tsAddrsHsc, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨k, j, rfl⟩
    rw [hrd _ hmem]; dsimp only [tsExtractHsc]
    refine congrArg (fun ms ↦ P _ ms _) (funext fun u ↦ ?_)
    exact tsHistBf_agree_sc hℓ msgs₀ zProx jCol iRow γ z_sc η β_bf
      (Nat.le_of_lt k.isLt) (by have := u.isLt; dsimp [tsAddrHsc] at this; omega)
  have hYsc_eq : (fun v ↦ rd (tsAddrYsc htot hfit v)) =
      tsExtractYsc hℓ htot hfit P msgs₀ zProx jCol iRow γ z_sc := by
    funext v
    have hmem : tsAddrYsc htot hfit v ∈ addrs := by
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))))
      simp only [tsAddrsYsc, List.mem_map, List.mem_finRange, true_and]; exact ⟨v, rfl⟩
    rw [hrd _ hmem]; dsimp only [tsExtractYsc]
    refine congrArg (fun ms ↦ P _ ms _) (funext fun u ↦ ?_)
    exact tsHistBf_agree_sc hℓ msgs₀ zProx jCol iRow γ z_sc η β_bf
      le_rfl (by have := u.isLt; dsimp [tsAddrYsc] at this; omega)
  have hP_sig : ∀ {a : Σ j : Fin totR, Fin (proofLen j)} {j₂ : Fin totR} {p₂ : Fin (proofLen j₂)}
      (ha : a = ⟨j₂, p₂⟩) (ms₁ : Fin a.1.val → List F) (ms₂ : Fin j₂.val → List F),
      (∀ u : Fin a.1.val, ms₁ u = ms₂ (u.cast (by rw [ha]))) → P a.1 ms₁ a.2 = P j₂ ms₂ p₂ := by
    intro a j₂ p₂ ha ms₁ ms₂ h; subst ha; exact congrArg (fun ms ↦ P j₂ ms p₂) (funext h)
  have hHbf_eq : ∀ k : Fin μ,
      (fun j ↦ rd (tsAddrHbf htot hfit k j)) =
      tsExtractHbf hℓ htot hfit P msgs₀ zProx jCol iRow γ z_sc η k
        (prefixVec (Nat.le_of_lt k.isLt) β_bf) := by
    intro k; funext j
    have hmem : tsAddrHbf htot hfit k j ∈ addrs := by
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ ?_))))
      simp only [tsAddrsHbf, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨k, j, rfl⟩
    rw [hrd _ hmem]
    by_cases hk0 : k.val = 0
    · simp only [tsExtractHbf, hk0, ↓reduceDIte]
      refine hP_sig (by simp only [tsAddrHbf, hk0, ↓reduceDIte]) _ _ fun u ↦
        tsHistBf_agree_bf hℓ msgs₀ zProx jCol iRow γ z_sc η β_bf (Nat.le_of_lt k.isLt)
          (by have := u.isLt; simp [tsAddrHbf, hk0] at this; omega)
    · simp only [tsExtractHbf, hk0, ↓reduceDIte]
      refine hP_sig (by simp only [tsAddrHbf, hk0, ↓reduceDIte]) _ _ fun u ↦
        tsHistBf_agree_bf hℓ msgs₀ zProx jCol iRow γ z_sc η β_bf (Nat.le_of_lt k.isLt)
          (by have := u.isLt; simp [tsAddrHbf, hk0] at this; omega)
  have hPiTop_eq : ∀ (idx : Fin (c * 2 ^ μ)), idx ∈ tsPiTopIdxs J_bf →
      ∀ v : Fin (tsNumVecs M_cnt E_cnt qCol),
        tsPackVecs
          (fun m i ↦ rd (tsAddrPiTop htot hfit (tsIdxProx m) i))
          (fun p i ↦ rd (tsAddrPiTop htot hfit (tsIdxEval p) i))
          (fun m r i ↦ rd (tsAddrPiTop htot hfit (tsIdxCol m r) i)) v idx =
        tsPackVecs (tsExtractPiProx htot hfit P msgs₀ zProx)
          (tsExtractPiEval htot hfit P msgs₀ zProx)
          (tsExtractPiCol hℓ htot hfit P msgs₀ zProx jCol) v idx := by
    intro idx hidx v
    have hmemV : ∀ v' : Fin (tsNumVecs M_cnt E_cnt qCol), tsAddrPiTop htot hfit v' idx ∈ addrs :=
      fun v' ↦ by
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ ?_)))
        simp only [tsAddrsPiTop, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨idx, hidx, v', rfl⟩
    rw [tsPackVecs_apply, tsPackVecs_apply]
    split_ifs with hv1 hv2
    · dsimp only; rw [hrd _ (hmemV _)]; dsimp only [tsExtractPiProx]
      have hlt : v.val < M_cnt + E_cnt := by omega
      refine hP_sig (by simp only [tsAddrPiTop, tsIdxProx_val, hlt, ↓reduceDIte]) _ _ fun u ↦
        tsHistBf_agree_hist1 hℓ msgs₀ zProx jCol iRow γ z_sc η β_bf
          (by have := u.isLt; simp [tsAddrPiTop, tsIdxProx_val, hlt] at this; omega)
    · dsimp only; rw [hrd _ (hmemV _)]; dsimp only [tsExtractPiEval]
      have hlt : M_cnt + (v.val - M_cnt) < M_cnt + E_cnt := by omega
      refine hP_sig (by simp only [tsAddrPiTop, tsIdxEval_val, hlt, ↓reduceDIte]) _ _ fun u ↦
        tsHistBf_agree_hist1 hℓ msgs₀ zProx jCol iRow γ z_sc η β_bf
          (by have := u.isLt; simp [tsAddrPiTop, tsIdxEval_val, hlt] at this; omega)
    · dsimp only; rw [hrd _ (hmemV _)]; dsimp only [tsExtractPiCol]
      have hge : ¬ M_cnt + E_cnt + ((v.val - (M_cnt + E_cnt)) / qCol * qCol +
          (v.val - (M_cnt + E_cnt)) % qCol) < M_cnt + E_cnt := by omega
      refine hP_sig (by
        simp only [tsAddrPiTop, tsIdxCol_val, hge, ↓reduceDIte]
        exact congrArg (Sigma.mk _) (Fin.ext (by simp))) _ _ fun u ↦
        tsHistBf_agree_hist2 hℓ msgs₀ zProx jCol iRow γ z_sc η β_bf
          (by have := u.isLt; simp [tsAddrPiTop, tsIdxCol_val, hge] at this; omega)
  have hPiBf_eq : ∀ (k : Fin μ) (pos : Fin (c * 2 ^ (μ - 1 - k.val))),
      tsAddrPiBf htot hfit k pos ∈ addrs →
      rd (tsAddrPiBf htot hfit k pos) =
      tsExtractPiBf hℓ htot hfit P msgs₀ zProx jCol iRow γ z_sc η k
        (prefixVec (Nat.succ_le_of_lt k.isLt) β_bf) pos := by
    intro k pos hmem
    rw [hrd _ hmem]; dsimp only [tsExtractPiBf]
    refine congrArg (fun ms ↦ P _ ms _) (funext fun u ↦ ?_)
    exact tsHistBf_agree_bf hℓ msgs₀ zProx jCol iRow γ z_sc η β_bf
      (Nat.succ_le_of_lt k.isLt) (by have := u.isLt; dsimp [tsAddrPiBf] at this; omega)
  have hCombRhs : tsCombRhs (fun m idx ↦ rd (tsAddrMs matRound matOffset hmat_fit m idx)) vals
      jCol iRow γ =
      tsCombRhs (tsExtractMs P msgs₀ matRound matOffset hmat_causal hmat_fit) vals jCol iRow γ :=
    tsCombRhs_congr vals jCol iRow γ hMs_eq
  refine tsBatchAccepts_congr hc E₀ hs fc matIdx aVec bVec vals zProx jCol iRow γ z_sc η β_bf J_bf
    hCombRhs hYsc_eq hHsc_eq hHbf_eq ?_ ?_ ?_
  · intro j; by_cases hμ : 0 < μ
    · rw [baseFoldBaseWord_of_pos hμ, baseFoldBaseWord_of_pos hμ]
      refine hPiBf_eq ⟨μ - 1, by omega⟩ _ (List.mem_append_right _ ?_)
      simp only [tsAddrsPiBfBase, hμ, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and]
      exact ⟨j, rfl⟩
    · rw [baseFoldBaseWord_of_zero hμ, baseFoldBaseWord_of_zero hμ]
      refine Finset.sum_congr rfl fun v _ ↦ congrArg (η v * ·) (hPiTop_eq _ ?_ v)
      simp only [tsPiTopIdxs, hμ, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and]
      exact ⟨j, rfl⟩
  · intro k t
    refine hPiBf_eq k (J_bf k t) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ?_)))
    simp only [tsAddrsPiBfCur, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨k, t, rfl⟩
  · intro k t; by_cases hk0 : k.val = 0
    · rw [baseFoldPrevOracle_of_zero _ _ _ hk0, baseFoldPrevOracle_of_zero _ _ _ hk0]
      have hμ : 0 < μ := by omega
      have hk_eq : k = ⟨0, hμ⟩ := Fin.ext hk0; subst hk_eq
      constructor
      · refine Finset.sum_congr rfl fun v _ ↦ congrArg (η v * ·) (hPiTop_eq _ ?_ v)
        simp only [tsPiTopIdxs, hμ, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false]; exact ⟨t, Or.inl (Fin.ext rfl)⟩
      · refine Finset.sum_congr rfl fun v _ ↦ congrArg (η v * ·) (hPiTop_eq _ ?_ v)
        simp only [tsPiTopIdxs, hμ, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false]; exact ⟨t, Or.inr (Fin.ext rfl)⟩
    · rw [baseFoldPrevOracle_of_ne_zero _ _ _ hk0, baseFoldPrevOracle_of_ne_zero _ _ _ hk0]
      let k' : Fin μ := ⟨k.val - 1, by omega⟩
      have hk'lt : k'.val + 1 < μ := by dsimp [k']; omega
      have hk'_eq : (⟨k'.val + 1, hk'lt⟩ : Fin μ) = k := Fin.ext (by dsimp [k']; omega)
      have hJ : ∀ k₁ k₂ (h : k₁ = k₂), (J_bf k₁ t).val = (J_bf k₂ t).val := by
        rintro _ _ rfl; rfl
      have hJk : (J_bf ⟨k'.val + 1, hk'lt⟩ t).val = (J_bf k t).val := hJ _ _ hk'_eq
      constructor
      · refine hPiBf_eq k' _ (List.mem_append_left _ (List.mem_append_right _ ?_))
        simp only [tsAddrsPiBfPrev, List.mem_flatMap, List.mem_finRange, true_and]
        refine ⟨k', ?_⟩
        simp only [hk'lt, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨t, Or.inl (congrArg (tsAddrPiBf htot hfit k')
          (Fin.ext (by dsimp only; exact hJk.symm)))⟩
      · refine hPiBf_eq k' _ (List.mem_append_left _ (List.mem_append_right _ ?_))
        simp only [tsAddrsPiBfPrev, List.mem_flatMap, List.mem_finRange, true_and]
        refine ⟨k', ?_⟩
        simp only [hk'lt, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨t, Or.inr (congrArg (tsAddrPiBf htot hfit k') (Fin.ext (by
          dsimp only [Fin.val_cast]
          rw [hJk.symm, show μ - 1 - k.val = μ - 1 - (k'.val + 1) by dsimp [k']; omega])))⟩

theorem tsBatchIOPTree_batchesMade {Out : Type v} (hc : 1 ≤ c) (hs : s ≤ 2 ^ μ)
    (hℓ : ℓ ≤ Fintype.card F) (htot : cur0 + tsExtraRounds μ < totR)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (matRound : Fin M_cnt → Fin totR) (matOffset : Fin M_cnt → ℕ)
    (hmat_causal : ∀ m, (matRound m).val ≤ cur0)
    (hmat_fit : ∀ m, matOffset m + ℓ * ℓ ≤ proofLen (matRound m))
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (matIdx : Fin E_cnt → Fin M_cnt) (aVec bVec : Fin E_cnt → Fin s → F)
    (vals : Fin E_cnt → F) (coins : TsCoins F ℓ c μ M_cnt E_cnt qCol qRow)
    (retFn : Bool → Out) (P : CausalIOPProver totR proofLen (List F) F)
    (msgs₀ : Fin cur0 → List F) :
    (tsBatchIOPTree hc hs hℓ htot E₀ fc matRound matOffset hmat_causal hmat_fit hfit
      matIdx aVec bVec vals coins retFn).batchesMade (fun _ ↦ PUnit.unit) P msgs₀ = 1 := by
  rcases coins with ⟨zProx, jCol, iRow, γ, z_sc, η, β_bf, J_bf⟩
  simp [tsBatchIOPTree, batchesMade_sendScalars]

theorem tsBatchIOPTree_proofQueriesMade {Out : Type v} (hc : 1 ≤ c) (hs : s ≤ 2 ^ μ)
    (hℓ : ℓ ≤ Fintype.card F) (htot : cur0 + tsExtraRounds μ < totR)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (matRound : Fin M_cnt → Fin totR) (matOffset : Fin M_cnt → ℕ)
    (hmat_causal : ∀ m, (matRound m).val ≤ cur0)
    (hmat_fit : ∀ m, matOffset m + ℓ * ℓ ≤ proofLen (matRound m))
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (matIdx : Fin E_cnt → Fin M_cnt) (aVec bVec : Fin E_cnt → Fin s → F)
    (vals : Fin E_cnt → F) (coins : TsCoins F ℓ c μ M_cnt E_cnt qCol qRow)
    (retFn : Bool → Out) (P : CausalIOPProver totR proofLen (List F) F)
    (msgs₀ : Fin cur0 → List F) :
    (tsBatchIOPTree hc hs hℓ htot E₀ fc matRound matOffset hmat_causal hmat_fit hfit
      matIdx aVec bVec vals coins retFn).proofQueriesMade (fun _ ↦ PUnit.unit) P msgs₀ ≤
      M_cnt * qCol * qRow + 6 * μ + tsNumVecs M_cnt E_cnt qCol +
        (if 0 < μ then 128 else c) * tsNumVecs M_cnt E_cnt qCol + 192 * μ + c := by
  rcases coins with ⟨zProx, jCol, iRow, γ, z_sc, η, β_bf, J_bf⟩
  simpa [tsBatchIOPTree, proofQueriesMade_sendScalars] using
    tsBatchAddrs_length_le htot matRound matOffset hmat_fit hfit jCol iRow J_bf

@[simp] theorem tsBatchIOPTree_verMsgCostMade {Out : Type v} (hc : 1 ≤ c) (hs : s ≤ 2 ^ μ)
    (hℓ : ℓ ≤ Fintype.card F) (htot : cur0 + tsExtraRounds μ < totR)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (matRound : Fin M_cnt → Fin totR) (matOffset : Fin M_cnt → ℕ)
    (hmat_causal : ∀ m, (matRound m).val ≤ cur0)
    (hmat_fit : ∀ m, matOffset m + ℓ * ℓ ≤ proofLen (matRound m))
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (matIdx : Fin E_cnt → Fin M_cnt) (aVec bVec : Fin E_cnt → Fin s → F)
    (vals : Fin E_cnt → F) (coins : TsCoins F ℓ c μ M_cnt E_cnt qCol qRow)
    (retFn : Bool → Out) (P : CausalIOPProver totR proofLen (List F) F)
    (msgs₀ : Fin cur0 → List F) :
    (tsBatchIOPTree hc hs hℓ htot E₀ fc matRound matOffset hmat_causal hmat_fit hfit
      matIdx aVec bVec vals coins retFn).verMsgCostMade List.length (fun _ ↦ PUnit.unit) P msgs₀ =
      3 * μ + qCol + 1 + qCol * qRow + tsNumVecs M_cnt E_cnt qCol := by
  rcases coins with ⟨zProx, jCol, iRow, γ, z_sc, η, β_bf, J_bf⟩
  simp only [tsBatchIOPTree, IOPTree.verMsgCostMade_sendMsg, verMsgCostMade_sendScalars,
    IOPTree.verMsgCostMade_queryProofBatch, IOPTree.verMsgCostMade_ret, List.length_ofFn,
    List.length_cons]; omega

/-- Honest causal prover proof-string generator for round `idx : Fin (tsExtraRounds μ)` of
batched TensorSwitch, decoding verifier coins from `msgs`. -/
@[expose] noncomputable def tsBatchHonestRound
    (hℓ1 : 1 ≤ ℓ) (hs : s ≤ 2 ^ μ) (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (Ws : Fin M_cnt → Fin (s * s) → F)
    (matIdx : Fin E_cnt → Fin M_cnt) (aVec bVec : Fin E_cnt → Fin s → F)
    (idx : Fin (tsExtraRounds μ)) (msgs : Fin (cur0 + 1 + idx.val) → List F)
    (pos : Fin (tsRoundLen c μ M_cnt E_cnt qCol idx)) : F :=
  let R := tsNumVecs M_cnt E_cnt qCol
  let zProx : Fin μ → F := decVec μ (msgs ⟨cur0, by omega⟩)
  let uProx : Fin M_cnt → Fin (2 ^ μ) → F := fun m ↦
    tsPadVec hs fun k ↦ ∑ r : Fin s,
      eqVec zProx ⟨r.val, lt_of_lt_of_le r.isLt hs⟩ * Ws m (finProdFinEquiv (r, k))
  let uEval : Fin E_cnt → Fin (2 ^ μ) → F := fun p ↦
    tsPadVec hs fun k ↦ ∑ r : Fin s, aVec p r * Ws (matIdx p) (finProdFinEquiv (r, k))
  if h0 : idx.val = 0 then
    let b := pos.val / (c * 2 ^ μ); let off := pos.val % (c * 2 ^ μ)
    if hc_pos : 0 < c * 2 ^ μ then
      if hm : b < M_cnt then fc.encode μ le_rfl (uProx ⟨b, hm⟩) ⟨off, Nat.mod_lt _ hc_pos⟩
      else if hp : b - M_cnt < E_cnt then
        fc.encode μ le_rfl (uEval ⟨b - M_cnt, hp⟩) ⟨off, Nat.mod_lt _ hc_pos⟩
      else 0
    else 0
  else
    let jCol : Fin qCol → Fin ℓ := fun r ↦
      decFin hℓ1 (((msgs ⟨cur0 + 1, by omega⟩)[r.val]?).getD 0)
    let cCol : Fin M_cnt → Fin qCol → Fin (2 ^ μ) → F := fun m r ↦
      tsPadVec hs (tsRowEncode E₀ (Ws m) (jCol r))
    if h1 : idx.val = 1 then
      let b := pos.val / (c * 2 ^ μ); let off := pos.val % (c * 2 ^ μ)
      if hc_pos : 0 < c * 2 ^ μ then
        if hq : 0 < qCol then
          if hm : b / qCol < M_cnt then
            fc.encode μ le_rfl (cCol ⟨b / qCol, hm⟩ ⟨b % qCol, Nat.mod_lt _ hq⟩)
              ⟨off, Nat.mod_lt _ hc_pos⟩
          else 0
        else 0
      else 0
    else
      let msg2 := msgs ⟨cur0 + 2, by omega⟩
      let γ : F := (msg2[0]?).getD 0
      let iRow : Fin qCol → Fin qRow → Fin ℓ := fun r t ↦
        decFin hℓ1 ((msg2[1 + (finProdFinEquiv (r, t)).val]?).getD 0)
      let vecs : Fin R → Fin (2 ^ μ) → F := tsPackVecs uProx uEval cCol
      let scTables : Fin (R + R) → Fin (2 ^ μ) → F :=
        Fin.addCases (tsCombCoeff E₀ hs matIdx aVec bVec zProx jCol iRow γ) vecs
      if h2 : idx.val < 2 + μ then
        let k : Fin μ := ⟨idx.val - 2, by omega⟩
        let zPref : Fin k.val → F := fun t ↦
          ((msgs ⟨cur0 + 3 + t.val, by have ht : t.val < idx.val - 2 := t.isLt; omega⟩)[0]?).getD 0
        if hj : pos.val < 3 then
          polySumcheckHonestH (d := 2) (tsInnerGatePoly R) scTables k zPref ⟨pos.val, hj⟩
        else 0
      else
        let z_sc : Fin μ → F := fun t ↦ ((msgs ⟨cur0 + 3 + t.val, by omega⟩)[0]?).getD 0
        if h3 : idx.val = 2 + μ then
          if hv : pos.val < R then mleEval (vecs ⟨pos.val, hv⟩) z_sc else 0
        else
          let η : Fin R → F := decVec R (msgs ⟨cur0 + 3 + μ, by omega⟩)
          let mComb : Fin (2 ^ μ) → F := fun k ↦ ∑ v : Fin R, η v * vecs v k
          if h4 : idx.val = 3 + μ then
            if hμ : 0 < μ then
              if hj : pos.val < 3 then
                baseFoldHonestH mComb z_sc ⟨0, hμ⟩ Fin.elim0 ⟨pos.val, hj⟩
              else 0
            else 0
          else
            let kVal := idx.val - (4 + μ)
            if hk : kVal < μ then
              let k : Fin μ := ⟨kVal, hk⟩
              let βUpto : Fin (k.val + 1) → F := fun t ↦
                ((msgs ⟨cur0 + 4 + μ + t.val, by
                  have ht : t.val < kVal + 1 := t.isLt; dsimp [kVal] at ht; omega⟩)[0]?).getD 0
              if hpos : pos.val < c * 2 ^ (μ - 1 - k.val) then
                baseFoldHonestPi fc mComb k βUpto ⟨pos.val, hpos⟩
              else if hk1 : k.val + 1 < μ then
                if hj : pos.val - c * 2 ^ (μ - 1 - k.val) < 3 then
                  baseFoldHonestH mComb z_sc ⟨k.val + 1, hk1⟩ βUpto
                    ⟨pos.val - c * 2 ^ (μ - 1 - k.val), hj⟩
                else 0
              else 0
            else 0

/-- **Perfect completeness of `tsBatchIOPTree`**: when `P` matches `(E₀.tensor E₀).encode (Ws m)`
on the `M_cnt` matrix slots and `tsBatchHonestRound` on histories extending `msgs₀`,
`tsBatchIOPTree` returns `retFn true` on every coin tuple. -/
theorem tsBatchIOPTree_complete {Out : Type v} (h2 : (2 : F) ≠ 0) (hc : 1 ≤ c) (hs : s ≤ 2 ^ μ)
    (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ Fintype.card F) (htot : cur0 + tsExtraRounds μ < totR)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (matRound : Fin M_cnt → Fin totR) (matOffset : Fin M_cnt → ℕ)
    (hmat_causal : ∀ m, (matRound m).val ≤ cur0)
    (hmat_fit : ∀ m, matOffset m + ℓ * ℓ ≤ proofLen (matRound m))
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (Ws : Fin M_cnt → Fin (s * s) → F)
    (matIdx : Fin E_cnt → Fin M_cnt) (aVec bVec : Fin E_cnt → Fin s → F)
    (vals : Fin E_cnt → F)
    (hvals : ∀ p : Fin E_cnt, vals p = tsBilinearEval (Ws (matIdx p)) (aVec p) (bVec p))
    (P : CausalIOPProver totR proofLen (List F) F) (msgs₀ : Fin cur0 → List F)
    (hP_ms : ∀ m : Fin M_cnt,
      tsExtractMs P msgs₀ matRound matOffset hmat_causal hmat_fit m = (E₀.tensor E₀).encode (Ws m))
    (hP_ts : ∀ (idx : Fin (tsExtraRounds μ)) (ms : Fin (cur0 + 1 + idx.val) → List F)
      (pos : Fin (tsRoundLen c μ M_cnt E_cnt qCol idx)),
      (∀ t : Fin cur0, ms ⟨t.val, by omega⟩ = msgs₀ t) →
      P ⟨cur0 + 1 + idx.val, by omega⟩ ms ⟨pos.val, lt_of_lt_of_le pos.isLt (hfit idx)⟩ =
        tsBatchHonestRound (qRow := qRow) hℓ1 hs E₀ fc Ws matIdx aVec bVec idx ms pos)
    (coins : TsCoins F ℓ c μ M_cnt E_cnt qCol qRow) (retFn : Bool → Out) :
    (tsBatchIOPTree hc hs hℓ htot E₀ fc matRound matOffset hmat_causal hmat_fit hfit
      matIdx aVec bVec vals coins retFn).eval (fun _ ↦ PUnit.unit) P msgs₀ = retFn true := by
  rw [tsBatchIOPTree_eval]
  rcases coins with ⟨zProx, jCol, iRow, γ, z_sc, η, β_bf, J_bf⟩
  dsimp only
  congr 1
  have hMs : tsExtractMs P msgs₀ matRound matOffset hmat_causal hmat_fit =
      fun m ↦ (E₀.tensor E₀).encode (Ws m) := funext hP_ms
  have hval_fn : vals = fun p ↦ tsBilinearEval (Ws (matIdx p)) (aVec p) (bVec p) := funext hvals
  have h1_z : tsHist1 msgs₀ zProx ⟨cur0, by omega⟩ = List.ofFn zProx := snoc_eq _ _
  have h2_z : tsHist2 hℓ msgs₀ zProx jCol ⟨cur0, by omega⟩ = List.ofFn zProx := by
    rw [tsHist2_lt _ _ _ _ (by omega), h1_z]
  have h2_j : tsHist2 hℓ msgs₀ zProx jCol ⟨cur0 + 1, by omega⟩ =
      List.ofFn (fun r ↦ encFin hℓ (jCol r)) := snoc_eq _ _
  have h3_z : tsHist3 hℓ msgs₀ zProx jCol iRow γ ⟨cur0, by omega⟩ = List.ofFn zProx := by
    rw [tsHist3_lt _ _ _ _ _ _ (by omega), h2_z]
  have h3_j : tsHist3 hℓ msgs₀ zProx jCol iRow γ ⟨cur0 + 1, by omega⟩ =
      List.ofFn (fun r ↦ encFin hℓ (jCol r)) := by rw [tsHist3_lt _ _ _ _ _ _ (by omega), h2_j]
  have h3_gi : tsHist3 hℓ msgs₀ zProx jCol iRow γ ⟨cur0 + 2, by omega⟩ =
      (γ :: List.ofFn fun p : Fin (qCol * qRow) ↦
        encFin hℓ (iRow (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)) := snoc_eq _ _
  have h3_pre : ∀ t : Fin cur0, tsHist3 hℓ msgs₀ zProx jCol iRow γ ⟨t.val, by omega⟩ = msgs₀ t :=
    fun t ↦ by
      rw [tsHist3_lt _ _ _ _ _ _ (by omega), tsHist2_lt _ _ _ _ (by omega), tsHist1_lt _ _ t.isLt]
  let uProx : Fin M_cnt → Fin (2 ^ μ) → F := fun m ↦
    tsPadVec hs fun k ↦ ∑ r : Fin s,
      eqVec zProx ⟨r.val, lt_of_lt_of_le r.isLt hs⟩ * Ws m (finProdFinEquiv (r, k))
  let uEval : Fin E_cnt → Fin (2 ^ μ) → F := fun p ↦
    tsPadVec hs fun k ↦ ∑ r : Fin s, aVec p r * Ws (matIdx p) (finProdFinEquiv (r, k))
  let cCol : Fin M_cnt → Fin qCol → Fin (2 ^ μ) → F := fun m r ↦
    tsPadVec hs (tsRowEncode E₀ (Ws m) (jCol r))
  let R := tsNumVecs M_cnt E_cnt qCol
  let vecs : Fin R → Fin (2 ^ μ) → F := tsPackVecs uProx uEval cCol
  let scTables : Fin (R + R) → Fin (2 ^ μ) → F :=
    Fin.addCases (tsCombCoeff E₀ hs matIdx aVec bVec zProx jCol iRow γ) vecs
  let mComb : Fin (2 ^ μ) → F := fun k ↦ ∑ v : Fin R, η v * vecs v k
  have hc_pos : 0 < c * 2 ^ μ := Nat.mul_pos (by omega) (by positivity)
  have hdm : ∀ {d : ℕ} (hd : 0 < d) (q r : ℕ), r < d →
      (q * d + r) / d = q ∧ (q * d + r) % d = r := fun hd q r hr ↦
    ⟨by rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero],
      by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
  have hPiProx : tsExtractPiProx htot hfit P msgs₀ zProx =
      fun m ↦ fc.encode μ le_rfl (uProx m) := by
    funext m idx
    let i : Fin (tsExtraRounds μ) := ⟨0, by dsimp [tsExtraRounds]; omega⟩
    let pos : Fin (tsRoundLen c μ M_cnt E_cnt qCol i) := ⟨m.val * (c * 2 ^ μ) + idx.val, by
      simp only [tsRoundLen, i, ↓reduceIte]; have := m.isLt; have := idx.isLt; nlinarith⟩
    obtain ⟨hdiv, hmod⟩ := hdm hc_pos m.val idx.val idx.isLt
    change P ⟨cur0 + 1 + i.val, by omega⟩ (tsHist1 msgs₀ zProx)
      ⟨pos.val, lt_of_lt_of_le pos.isLt (hfit i)⟩ = _
    rw [hP_ts i (tsHist1 msgs₀ zProx) pos fun t ↦ tsHist1_lt _ _ t.isLt]
    simp only [tsBatchHonestRound, i, pos, ↓reduceDIte, hdiv, hmod, hc_pos, m.isLt,
      tsHist_decode_z (by omega) _ zProx h1_z]; rfl
  have hPiEval : tsExtractPiEval htot hfit P msgs₀ zProx =
      fun p ↦ fc.encode μ le_rfl (uEval p) := by
    funext p idx
    let i : Fin (tsExtraRounds μ) := ⟨0, by dsimp [tsExtraRounds]; omega⟩
    let pos : Fin (tsRoundLen c μ M_cnt E_cnt qCol i) :=
      ⟨(M_cnt + p.val) * (c * 2 ^ μ) + idx.val, by
        simp only [tsRoundLen, i, ↓reduceIte]; have := p.isLt; have := idx.isLt; nlinarith⟩
    obtain ⟨hdiv, hmod⟩ := hdm hc_pos (M_cnt + p.val) idx.val idx.isLt
    change P ⟨cur0 + 1 + i.val, by omega⟩ (tsHist1 msgs₀ zProx)
      ⟨pos.val, lt_of_lt_of_le pos.isLt (hfit i)⟩ = _
    rw [hP_ts i (tsHist1 msgs₀ zProx) pos fun t ↦ tsHist1_lt _ _ t.isLt]
    simp only [tsBatchHonestRound, i, pos, ↓reduceDIte, hdiv, hmod, hc_pos,
      show ¬ M_cnt + p.val < M_cnt by omega, Nat.add_sub_cancel_left, p.isLt]; rfl
  have hPiCol : tsExtractPiCol hℓ htot hfit P msgs₀ zProx jCol =
      fun m r ↦ fc.encode μ le_rfl (cCol m r) := by
    funext m r idx
    have hq : 0 < qCol := Nat.pos_of_ne_zero (by have := r.isLt; omega)
    let i : Fin (tsExtraRounds μ) := ⟨1, by dsimp [tsExtraRounds]; omega⟩
    let pos : Fin (tsRoundLen c μ M_cnt E_cnt qCol i) :=
      ⟨(m.val * qCol + r.val) * (c * 2 ^ μ) + idx.val, by
        simp only [tsRoundLen, i, Nat.one_ne_zero, ↓reduceIte]
        have hmr : m.val * qCol + r.val + 1 ≤ M_cnt * qCol := by
          have := m.isLt; have := r.isLt; nlinarith
        have := idx.isLt; nlinarith⟩
    obtain ⟨hdiv, hmod⟩ := hdm hc_pos (m.val * qCol + r.val) idx.val idx.isLt
    obtain ⟨hdiv2, hmod2⟩ := hdm hq m.val r.val r.isLt
    change P ⟨cur0 + 1 + i.val, by omega⟩ (tsHist2 hℓ msgs₀ zProx jCol)
      ⟨pos.val, lt_of_lt_of_le pos.isLt (hfit i)⟩ = _
    rw [hP_ts i (tsHist2 hℓ msgs₀ zProx jCol) pos fun t ↦ by
      rw [tsHist2_lt _ _ _ _ (by omega), tsHist1_lt _ _ t.isLt]]
    simp only [tsBatchHonestRound, i, pos, Nat.one_ne_zero, ↓reduceDIte, hdiv, hmod, hdiv2, hmod2,
      hc_pos, hq, m.isLt, tsHist_decode_j hℓ1 hℓ (by omega) _ jCol h2_j]; rfl
  have hHsc : ∀ k : Fin μ,
      tsExtractHsc hℓ htot hfit P msgs₀ zProx jCol iRow γ k (prefixVec (Nat.le_of_lt k.isLt) z_sc) =
      polySumcheckHonestH (d := 2) (tsInnerGatePoly R) scTables k
        (prefixVec (Nat.le_of_lt k.isLt) z_sc) := by
    intro k; funext j
    let i : Fin (tsExtraRounds μ) := ⟨2 + k.val, by dsimp [tsExtraRounds]; omega⟩
    let ms : Fin (cur0 + 1 + i.val) → List F := fun t ↦
      tsHistSc hℓ msgs₀ zProx jCol iRow γ (prefixVec (Nat.le_of_lt k.isLt) z_sc)
        (t.cast (by dsimp [i]; omega))
    let pos : Fin (tsRoundLen c μ M_cnt E_cnt qCol i) := ⟨j.val, by
      simp [tsRoundLen, i, show 2 + k.val ≠ 1 by omega, show 2 + k.val < 2 + μ by omega]⟩
    have hz : ms ⟨cur0, by dsimp [i]; omega⟩ = List.ofFn zProx := by
      dsimp [ms]; rw [tsHistSc_lt _ _ _ _ _ _ _ (by omega), h3_z]
    have hj : ms ⟨cur0 + 1, by dsimp [i]; omega⟩ = List.ofFn (fun r' ↦ encFin hℓ (jCol r')) := by
      dsimp [ms]; rw [tsHistSc_lt _ _ _ _ _ _ _ (by omega), h3_j]
    have hgi : ms ⟨cur0 + 2, by dsimp [i]; omega⟩ = (γ :: List.ofFn fun p : Fin (qCol * qRow) ↦
        encFin hℓ (iRow (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)) := by
      dsimp [ms]; rw [tsHistSc_lt _ _ _ _ _ _ _ (by omega), h3_gi]
    have hzp : ∀ (t : ℕ) (ht : t < k.val), ((ms ⟨cur0 + 3 + t, by dsimp [i]; omega⟩)[0]?).getD 0 =
        prefixVec (Nat.le_of_lt k.isLt) z_sc ⟨t, ht⟩ := fun t ht ↦ by
      dsimp only [ms, tsHistSc]; rw [appendMsgs_of_ge _ _ _ (by dsimp; omega)]
      refine congrArg (prefixVec (Nat.le_of_lt k.isLt) z_sc) (Fin.ext ?_)
      simp only [Fin.val_cast]; omega
    change P ⟨cur0 + 1 + i.val, by omega⟩ ms ⟨pos.val, lt_of_lt_of_le pos.isLt (hfit i)⟩ = _
    rw [hP_ts i ms pos fun t ↦ by dsimp [ms]; rw [tsHistSc_lt _ _ _ _ _ _ _ (by omega), h3_pre t]]
    obtain ⟨hg, hi⟩ := tsHist_decode_gi hℓ1 hℓ (by dsimp [i]; omega) ms iRow γ hgi
    simp only [tsBatchHonestRound, i, show 2 + k.val ≠ 0 by omega, show 2 + k.val ≠ 1 by omega,
      show 2 + k.val < 2 + μ by omega, ↓reduceDIte,
      tsHist_decode_z (by dsimp [i]; omega) ms zProx hz,
      tsHist_decode_j hℓ1 hℓ (by dsimp [i]; omega) ms jCol hj, hg, hi, pos, j.isLt]
    have hsc_eq : ∀ (k₁ k₂ : Fin μ) (hk : k₁ = k₂) (z₁ : Fin k₁.val → F) (z₂ : Fin k₂.val → F),
        (∀ t : Fin k₁.val, z₁ t = z₂ (t.cast (congrArg Fin.val hk))) →
        polySumcheckHonestH (d := 2) (tsInnerGatePoly R) scTables k₁ z₁ j =
          polySumcheckHonestH (d := 2) (tsInnerGatePoly R) scTables k₂ z₂ j := by
      rintro k₁ _ rfl z₁ z₂ hz'; congr 1; exact funext hz'
    exact hsc_eq ⟨2 + k.val - 2, by omega⟩ k (Fin.ext (by dsimp; omega)) _ _ fun t ↦
      hzp t.val (by have := t.isLt; dsimp at this; omega)
  have hYsc : tsExtractYsc hℓ htot hfit P msgs₀ zProx jCol iRow γ z_sc =
      fun v ↦ mleEval (vecs v) z_sc := by
    funext v
    let i : Fin (tsExtraRounds μ) := ⟨2 + μ, by dsimp [tsExtraRounds]; omega⟩
    let ms : Fin (cur0 + 1 + i.val) → List F := fun t ↦
      tsHistSc hℓ msgs₀ zProx jCol iRow γ z_sc (t.cast (by dsimp [i]; omega))
    let pos : Fin (tsRoundLen c μ M_cnt E_cnt qCol i) := ⟨v.val, by
      simp [tsRoundLen, i, show 2 + μ ≠ 1 by omega]⟩
    have hz : ms ⟨cur0, by dsimp [i]; omega⟩ = List.ofFn zProx := by
      dsimp [ms]; rw [tsHistSc_lt _ _ _ _ _ _ _ (by omega), h3_z]
    have hj : ms ⟨cur0 + 1, by dsimp [i]; omega⟩ = List.ofFn (fun r' ↦ encFin hℓ (jCol r')) := by
      dsimp [ms]; rw [tsHistSc_lt _ _ _ _ _ _ _ (by omega), h3_j]
    have hzsc : ∀ t : Fin μ, ((ms ⟨cur0 + 3 + t.val, by dsimp [i]; omega⟩)[0]?).getD 0 = z_sc t :=
      fun t ↦ by
        dsimp only [ms, tsHistSc]; rw [appendMsgs_of_ge _ _ _ (by dsimp; omega)]
        exact congrArg z_sc (Fin.ext (by simp only [Fin.val_cast]; omega))
    change P ⟨cur0 + 1 + i.val, by omega⟩ ms ⟨pos.val, lt_of_lt_of_le pos.isLt (hfit i)⟩ = _
    rw [hP_ts i ms pos fun t ↦ by dsimp [ms]; rw [tsHistSc_lt _ _ _ _ _ _ _ (by omega), h3_pre t]]
    simp only [tsBatchHonestRound, i, show 2 + μ ≠ 0 by omega, show 2 + μ ≠ 1 by omega,
      lt_irrefl, eq_self, ↓reduceDIte, tsHist_decode_z (by dsimp [i]; omega) ms zProx hz,
      tsHist_decode_j hℓ1 hℓ (by dsimp [i]; omega) ms jCol hj, hzsc, pos, v.isLt]; rfl
  have hbf_hist : ∀ {m n : ℕ} (βP : Fin m → F) (hn : n = cur0 + 3 + μ + 1 + m)
      (ms : Fin n → List F),
      ms = (fun t ↦ tsHistBf hℓ msgs₀ zProx jCol iRow γ z_sc η βP (t.cast hn)) →
      (∀ t : Fin cur0, ms ⟨t.val, by omega⟩ = msgs₀ t) ∧
      ms ⟨cur0, by omega⟩ = List.ofFn zProx ∧
      ms ⟨cur0 + 1, by omega⟩ = List.ofFn (fun r' ↦ encFin hℓ (jCol r')) ∧
      (∀ t : Fin μ, ((ms ⟨cur0 + 3 + t.val, by omega⟩)[0]?).getD 0 = z_sc t) ∧
      decVec (tsNumVecs M_cnt E_cnt qCol) (ms ⟨cur0 + 3 + μ, by omega⟩) = η ∧
      (∀ (t : ℕ) (ht : t < m), ((ms ⟨cur0 + 4 + μ + t, by omega⟩)[0]?).getD 0 = βP ⟨t, ht⟩) := by
    intro m n βP hn ms hms; subst hms; subst hn; simp only [Fin.cast_refl, id_eq]
    refine ⟨fun t ↦ by
      rw [tsHistBf_lt _ _ _ _ _ _ _ _ _ (by omega), tsHistEta_lt _ _ _ _ _ _ _ _ (by omega),
        tsHistSc_lt _ _ _ _ _ _ _ (by omega), h3_pre t], by
      rw [tsHistBf_lt _ _ _ _ _ _ _ _ _ (by omega), tsHistEta_lt _ _ _ _ _ _ _ _ (by omega),
        tsHistSc_lt _ _ _ _ _ _ _ (by omega), h3_z], by
      rw [tsHistBf_lt _ _ _ _ _ _ _ _ _ (by omega), tsHistEta_lt _ _ _ _ _ _ _ _ (by omega),
        tsHistSc_lt _ _ _ _ _ _ _ (by omega), h3_j], fun t ↦ by
      rw [tsHistBf_lt _ _ _ _ _ _ _ _ _ (by omega), tsHistEta_lt _ _ _ _ _ _ _ _ (by omega)]
      dsimp only [tsHistSc]; rw [appendMsgs_of_ge _ _ _ (by dsimp; omega)]
      exact congrArg z_sc (Fin.ext (by dsimp only; omega)), by
      rw [tsHistBf_lt _ _ _ _ _ _ _ _ _ (by omega)]
      have he : tsHistEta hℓ msgs₀ zProx jCol iRow γ z_sc η ⟨cur0 + 3 + μ, by omega⟩ =
          List.ofFn η := snoc_eq _ _
      rw [he, decVec_ofFn], fun t ht ↦ by
      dsimp only [tsHistBf]; rw [appendMsgs_of_ge _ _ _ (by dsimp; omega)]
      exact congrArg βP (Fin.ext (by dsimp only; omega))⟩
  have hHbf : ∀ k : Fin μ,
      tsExtractHbf hℓ htot hfit P msgs₀ zProx jCol iRow γ z_sc η k
        (prefixVec (Nat.le_of_lt k.isLt) β_bf) =
      baseFoldHonestH mComb z_sc k (prefixVec (Nat.le_of_lt k.isLt) β_bf) := by
    intro k; funext j; dsimp only [tsExtractHbf]
    split_ifs with hk0
    · have hμ : 0 < μ := by have := k.isLt; omega
      have hk_eq : k = ⟨0, hμ⟩ := Fin.ext hk0; subst hk_eq
      let i : Fin (tsExtraRounds μ) := ⟨3 + μ, by dsimp [tsExtraRounds]; omega⟩
      let ms : Fin (cur0 + 1 + i.val) → List F := fun t ↦
        tsHistBf hℓ msgs₀ zProx jCol iRow γ z_sc η (prefixVec (Nat.le_of_lt hμ) β_bf)
          (t.cast (by dsimp [i]; omega))
      obtain ⟨hpre, hz, hj, hzsc, heta, _⟩ :=
        hbf_hist (n := cur0 + 1 + i.val) (prefixVec (Nat.le_of_lt hμ) β_bf) (by dsimp [i]; omega)
          ms rfl
      let pos : Fin (tsRoundLen c μ M_cnt E_cnt qCol i) := ⟨j.val, by
        simp [tsRoundLen, i, hμ, show 3 + μ ≠ 1 by omega, show ¬ (3 + μ < 2 + μ) by omega]⟩
      change P ⟨cur0 + 1 + i.val, by omega⟩ ms ⟨pos.val, lt_of_lt_of_le pos.isLt (hfit i)⟩ = _
      rw [hP_ts i ms pos hpre]
      simp only [tsBatchHonestRound, i, show 3 + μ ≠ 0 by omega, show 3 + μ ≠ 1 by omega,
        show ¬ 3 + μ < 2 + μ by omega, show 3 + μ ≠ 2 + μ by omega, eq_self, ↓reduceDIte,
        tsHist_decode_z (by dsimp [i]; omega) ms zProx hz,
        tsHist_decode_j hℓ1 hℓ (by dsimp [i]; omega) ms jCol hj, hzsc, heta, hμ, pos, j.isLt]
      exact congrArg (fun f ↦ baseFoldHonestH mComb z_sc ⟨0, hμ⟩ f j) (funext fun x ↦ x.elim0)
    · let i : Fin (tsExtraRounds μ) := ⟨4 + μ + (k.val - 1), by dsimp [tsExtraRounds]; omega⟩
      let ms : Fin (cur0 + 1 + i.val) → List F := fun t ↦
        tsHistBf hℓ msgs₀ zProx jCol iRow γ z_sc η (prefixVec (Nat.le_of_lt k.isLt) β_bf)
          (t.cast (by dsimp [i]; omega))
      obtain ⟨hpre, hz, hj, hzsc, heta, hbp⟩ :=
        hbf_hist (n := cur0 + 1 + i.val) (prefixVec (Nat.le_of_lt k.isLt) β_bf)
          (by dsimp [i]; omega) ms rfl
      let pos : Fin (tsRoundLen c μ M_cnt E_cnt qCol i) :=
        ⟨c * 2 ^ (μ - 1 - (k.val - 1)) + j.val, by
          simp only [tsRoundLen, i, show 4 + μ + (k.val - 1) ≠ 0 by omega,
            show 4 + μ + (k.val - 1) ≠ 1 by omega, show ¬ (4 + μ + (k.val - 1) < 2 + μ) by omega,
            show 4 + μ + (k.val - 1) ≠ 2 + μ by omega, show 4 + μ + (k.val - 1) ≠ 3 + μ by omega,
            ↓reduceIte, Nat.add_sub_cancel_left, show (k.val - 1) + 1 < μ by omega]; omega⟩
      change P ⟨cur0 + 1 + i.val, by omega⟩ ms ⟨pos.val, lt_of_lt_of_le pos.isLt (hfit i)⟩ = _
      rw [hP_ts i ms pos hpre]
      have hnotp : ¬ (c * 2 ^ (μ - 1 - (k.val - 1)) + j.val < c * 2 ^ (μ - 1 - (k.val - 1))) :=
        by omega
      simp only [tsBatchHonestRound, i, show 4 + μ + (k.val - 1) ≠ 0 by omega,
        show 4 + μ + (k.val - 1) ≠ 1 by omega, show ¬ 4 + μ + (k.val - 1) < 2 + μ by omega,
        show 4 + μ + (k.val - 1) ≠ 2 + μ by omega, show 4 + μ + (k.val - 1) ≠ 3 + μ by omega,
        ↓reduceDIte, show 4 + μ + (k.val - 1) - (4 + μ) = k.val - 1 by omega,
        tsHist_decode_z (by dsimp [i]; omega) ms zProx hz,
        tsHist_decode_j hℓ1 hℓ (by dsimp [i]; omega) ms jCol hj, hzsc, heta,
        show k.val - 1 < μ by omega, pos, hnotp, show (k.val - 1) + 1 < μ by omega,
        Nat.add_sub_cancel_left, j.isLt]
      have hgen : ∀ (k₁ k₂ : Fin μ) (h : k₁ = k₂) (b₁ : Fin k₁.val → F) (b₂ : Fin k₂.val → F),
          (∀ t : Fin k₁.val, b₁ t = b₂ (t.cast (congrArg Fin.val h))) →
          baseFoldHonestH mComb z_sc k₁ b₁ j = baseFoldHonestH mComb z_sc k₂ b₂ j := by
        rintro k₁ _ rfl b₁ b₂ hb; congr 1; exact funext hb
      exact hgen ⟨4 + μ + (k.val - 1) - (4 + μ) + 1, by omega⟩ k (Fin.ext (by dsimp; omega)) _ _
        fun t ↦ hbp t.val (by have := t.isLt; dsimp at this; omega)
  have hPiBf : ∀ (k : Fin μ) (pos : Fin (c * 2 ^ (μ - 1 - k.val))),
      tsExtractPiBf hℓ htot hfit P msgs₀ zProx jCol iRow γ z_sc η k
        (prefixVec (Nat.succ_le_of_lt k.isLt) β_bf) pos =
      baseFoldHonestPi fc mComb k (prefixVec (Nat.succ_le_of_lt k.isLt) β_bf) pos := by
    intro k pos
    let i : Fin (tsExtraRounds μ) := ⟨4 + μ + k.val, by dsimp [tsExtraRounds]; omega⟩
    let ms : Fin (cur0 + 1 + i.val) → List F := fun t ↦
      tsHistBf hℓ msgs₀ zProx jCol iRow γ z_sc η (prefixVec (Nat.succ_le_of_lt k.isLt) β_bf)
        (t.cast (by dsimp [i]; omega))
    obtain ⟨hpre, hz, hj, _, heta, hbp⟩ :=
      hbf_hist (n := cur0 + 1 + i.val) (prefixVec (Nat.succ_le_of_lt k.isLt) β_bf)
        (by dsimp [i]; omega) ms rfl
    let pos' : Fin (tsRoundLen c μ M_cnt E_cnt qCol i) := ⟨pos.val, by
      simp only [tsRoundLen, i, show 4 + μ + k.val ≠ 0 by omega,
        show 4 + μ + k.val ≠ 1 by omega, show ¬ (4 + μ + k.val < 2 + μ) by omega,
        show 4 + μ + k.val ≠ 2 + μ by omega, show 4 + μ + k.val ≠ 3 + μ by omega,
        ↓reduceIte, Nat.add_sub_cancel_left]
      have := pos.isLt; omega⟩
    change P ⟨cur0 + 1 + i.val, by omega⟩ ms ⟨pos'.val, lt_of_lt_of_le pos'.isLt (hfit i)⟩ = _
    rw [hP_ts i ms pos' hpre]
    simp only [tsBatchHonestRound, i, show 4 + μ + k.val ≠ 0 by omega,
      show 4 + μ + k.val ≠ 1 by omega, show ¬ 4 + μ + k.val < 2 + μ by omega,
      show 4 + μ + k.val ≠ 2 + μ by omega, show 4 + μ + k.val ≠ 3 + μ by omega,
      ↓reduceDIte, tsHist_decode_z (by dsimp [i]; omega) ms zProx hz,
      tsHist_decode_j hℓ1 hℓ (by dsimp [i]; omega) ms jCol hj, heta,
      show 4 + μ + k.val - (4 + μ) < μ by omega, pos',
      show pos.val < c * 2 ^ (μ - 1 - (4 + μ + k.val - (4 + μ))) by
        have := pos.isLt; rw [Nat.add_sub_cancel_left]; exact this]
    have hbfPi_eq : ∀ (k₁ k₂ : Fin μ) (hk : k₁ = k₂)
        (b₁ : Fin (k₁.val + 1) → F) (b₂ : Fin (k₂.val + 1) → F)
        (p₁ : Fin (c * 2 ^ (μ - 1 - k₁.val))) (p₂ : Fin (c * 2 ^ (μ - 1 - k₂.val))),
        (∀ t : Fin (k₁.val + 1), b₁ t = b₂ (t.cast (by rw [hk]))) → p₁.val = p₂.val →
        baseFoldHonestPi fc mComb k₁ b₁ p₁ = baseFoldHonestPi fc mComb k₂ b₂ p₂ := by
      rintro k₁ _ rfl b₁ b₂ p₁ p₂ hb hp; rw [Fin.ext hp]; congr 1; exact funext hb
    exact hbfPi_eq ⟨4 + μ + k.val - (4 + μ), by omega⟩ k (Fin.ext (by dsimp; omega)) _ _ _ _
      (fun t ↦ hbp t.val (by have := t.isLt; dsimp at this; omega)) rfl
  rw [hMs, hval_fn, hPiProx, hPiEval, hPiCol, hYsc]
  rw [tsBatchAccepts_congr hc E₀ hs fc matIdx aVec bVec
    (fun p ↦ tsBilinearEval (Ws (matIdx p)) (aVec p) (bVec p)) zProx jCol iRow γ z_sc η β_bf J_bf
    rfl rfl hHsc hHbf
    (fun j ↦ by
      by_cases hμ : 0 < μ
      · rw [baseFoldBaseWord_of_pos hμ, baseFoldBaseWord_of_pos hμ]
        exact hPiBf ⟨μ - 1, by omega⟩ _
      · rw [baseFoldBaseWord_of_zero hμ, baseFoldBaseWord_of_zero hμ])
    (fun k t ↦ hPiBf k (J_bf k t))
    (fun k t ↦ by
      by_cases hk0 : k.val = 0
      · rw [baseFoldPrevOracle_of_zero _ _ _ hk0, baseFoldPrevOracle_of_zero _ _ _ hk0]
        exact ⟨rfl, rfl⟩
      · rw [baseFoldPrevOracle_of_ne_zero _ _ _ hk0, baseFoldPrevOracle_of_ne_zero _ _ _ hk0]
        exact ⟨hPiBf ⟨k.val - 1, by omega⟩ _, hPiBf ⟨k.val - 1, by omega⟩ _⟩)]
  exact tsBatchAccepts_honest h2 hc E₀ hs fc Ws matIdx aVec bVec zProx jCol iRow γ z_sc η β_bf J_bf

/-- **Soundness of `tsBatchIOPTree`**: directly lifts `tsBatch_soundness` to `tsBatchIOPTree`. -/
theorem tsBatchIOPTree_soundness (h2 : (2 : F) ≠ 0) [NeZero ℓ] [NeZero c]
    (hs1 : 1 ≤ s) (hℓ1 : 1 ≤ ℓ) (hc : 8 ≤ c) (hs : s ≤ 2 ^ μ) (hℓ : ℓ ≤ Fintype.card F)
    (htot : cur0 + tsExtraRounds μ < totR)
    (E₀ : LinearEncodableCode F s ℓ) {δ₀ δ εq : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀_dist : δ₀ ≤ encodingRelDist E₀.encode)
    (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀ ^ 2 / 4) (hεq_nn : 0 ≤ εq)
    (hqCol : ∀ S : Finset (Fin ℓ), (δ / 4) * (ℓ : ℝ) ≤ (S.card : ℝ) →
      (PMF.uniformOfFintype (Fin qCol → Fin ℓ)).toOuterMeasure {J | ∀ r : Fin qCol, J r ∉ S} ≤
        ENNReal.ofReal εq)
    (hqRow : ∀ S : Finset (Fin ℓ), (δ / 4) * (ℓ : ℝ) ≤ (S.card : ℝ) →
      (PMF.uniformOfFintype (Fin qRow → Fin ℓ)).toOuterMeasure {I | ∀ t : Fin qRow, I t ∉ S} ≤
        ENNReal.ofReal εq)
    (fc : FoldableCode F c μ)
    (hgood : ∀ (j : ℕ) (hj : j ≤ μ) (m : Fin (2 ^ j) → F), m ≠ 0 →
      3 * (c * 2 ^ j) ≤ 4 * hammingNorm (fc.encode j hj m))
    (matRound : Fin M_cnt → Fin totR) (matOffset : Fin M_cnt → ℕ)
    (hmat_causal : ∀ m, (matRound m).val ≤ cur0)
    (hmat_fit : ∀ m, matOffset m + ℓ * ℓ ≤ proofLen (matRound m))
    (hfit : ∀ i : Fin (tsExtraRounds μ),
      tsRoundLen c μ M_cnt E_cnt qCol i ≤ proofLen ⟨cur0 + 1 + i.val, by omega⟩)
    (matIdx : Fin E_cnt → Fin M_cnt) (aVec bVec : Fin E_cnt → Fin s → F)
    (vals : Fin E_cnt → F) (P : CausalIOPProver totR proofLen (List F) F)
    (msgs₀ : Fin cur0 → List F)
    (hfalse :
      (∃ m₀ : Fin M_cnt, δ < relHammingDistSet
          (tsExtractMs P msgs₀ matRound matOffset hmat_causal hmat_fit m₀)
          (Set.range (E₀.tensor E₀).encode)) ∨
      (∃ Ws : Fin M_cnt → Fin (s * s) → F,
        (∀ m : Fin M_cnt, finRelHammingDist
          (tsExtractMs P msgs₀ matRound matOffset hmat_causal hmat_fit m)
          ((E₀.tensor E₀).encode (Ws m)) ≤ δ) ∧
        ∃ p₀ : Fin E_cnt, tsBilinearEval (Ws (matIdx p₀)) (aVec p₀) (bVec p₀) ≠ vals p₀)) :
    (PMF.uniformOfFintype (TsCoins F ℓ c μ M_cnt E_cnt qCol qRow)).toOuterMeasure
      {coins | (tsBatchIOPTree (by omega) hs hℓ htot E₀ fc matRound matOffset hmat_causal hmat_fit
          hfit matIdx aVec bVec vals coins id).eval (fun _ ↦ PUnit.unit) P msgs₀ = true} ≤
      (((μ * (ℓ + 1) + tsNumEqs M_cnt E_cnt qCol qRow + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞)) + ENNReal.ofReal (2 * εq) + ENNReal.ofReal ((1 : ℝ) / 1000) := by
  have hset : {coins : TsCoins F ℓ c μ M_cnt E_cnt qCol qRow |
      (tsBatchIOPTree (by omega) hs hℓ htot E₀ fc matRound matOffset hmat_causal hmat_fit hfit
        matIdx aVec bVec vals coins id).eval (fun _ ↦ PUnit.unit) P msgs₀ = true} =
      {q |
        let zProx := q.1; let jCol := q.2.1; let iRow := q.2.2.1; let γ := q.2.2.2.1
        let z_sc := q.2.2.2.2.1; let η := q.2.2.2.2.2.1; let β_bf := q.2.2.2.2.2.2.1
        let J_bf := q.2.2.2.2.2.2.2
        tsBatchAccepts (by omega) E₀ hs fc
          (tsExtractMs P msgs₀ matRound matOffset hmat_causal hmat_fit) matIdx aVec bVec vals
          zProx (tsExtractPiProx htot hfit P msgs₀ zProx) (tsExtractPiEval htot hfit P msgs₀ zProx)
          jCol (tsExtractPiCol hℓ htot hfit P msgs₀ zProx jCol) iRow γ
          (tsExtractHsc hℓ htot hfit P msgs₀ zProx jCol iRow γ) z_sc
          (tsExtractYsc hℓ htot hfit P msgs₀ zProx jCol iRow γ z_sc) η
          (tsExtractHbf hℓ htot hfit P msgs₀ zProx jCol iRow γ z_sc η)
          (tsExtractPiBf hℓ htot hfit P msgs₀ zProx jCol iRow γ z_sc η) β_bf J_bf = true} := by
    ext coins; simp only [Set.mem_ofPred_eq, tsBatchIOPTree_eval, id_eq]
  rw [hset]
  exact tsBatch_soundness h2 hs1 hℓ1 hc hs E₀ hδ₀ hδ₀_dist hδ_pos hδ_lt hεq_nn hqCol hqRow fc hgood
    (tsExtractMs P msgs₀ matRound matOffset hmat_causal hmat_fit) matIdx aVec bVec vals
    (tsExtractPiProx htot hfit P msgs₀) (tsExtractPiEval htot hfit P msgs₀)
    (tsExtractPiCol hℓ htot hfit P msgs₀) (tsExtractHsc hℓ htot hfit P msgs₀)
    (tsExtractYsc hℓ htot hfit P msgs₀) (tsExtractHbf hℓ htot hfit P msgs₀)
    (tsExtractPiBf hℓ htot hfit P msgs₀) hfalse

end TsExtract

end PaperLib.Complexity
