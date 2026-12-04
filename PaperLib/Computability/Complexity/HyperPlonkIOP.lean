/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import PaperLib.Computability.Complexity.PlonkQuadrants
public import PaperLib.Computability.Complexity.TensorSwitchDecoder

import CslibFrontier.Probability.PMF.UniformBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HyperPlonk Interactive Oracle Proof Tree and Soundness

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module defines the
concrete HyperPlonk interactive oracle proof tree (`hpTree`), honest prover (`hpHonestP`), and
proof-length layout (`hpAuxLen`) compiling a `2 ^ (2 * μ)`-row reindexed PLONK arithmetization into
`29` committed `s × s` square-tensor codewords and `77` batched bilinear evaluations verified via
TensorSwitch (`tsBatchIOPTree`).

## Main definitions

* `PaperLib.Complexity.hpCellId`: injective encoding of `Fin 4 × Fin (2 ^ (2 * μ))` into `F`.
* `PaperLib.Complexity.hpAuxLen`: per-round auxiliary proof lengths for the HyperPlonk IOP.
* `PaperLib.Complexity.hpTree`: HyperPlonk verifier interaction tree.
* `PaperLib.Complexity.hpHonestWs`: honest `29`-matrix witness decomposition.
* `PaperLib.Complexity.hpHonestP`: honest causal prover for `hpTree`.

## Main results

* `PaperLib.Complexity.hpCellId_inj`: injectivity of `hpCellId`.
* `PaperLib.Complexity.hpAuxLen_sum_le`: linear bound on total proof length.
* `PaperLib.Complexity.hpTree_eval`: algebraic characterization of `hpTree` evaluation.
* `PaperLib.Complexity.hpTree_complete`: perfect completeness of `hpTree` with `hpHonestP`.
* `PaperLib.Complexity.hpTree_sound`: soundness bound combining `plonk_polyIOP_soundness` and
  `tsBatchIOPTree_soundness`.
* `PaperLib.Complexity.hpTree_queries`: batch, query, and verifier-message bounds for `hpTree`.

## References

* B. Chen, B. Bünz, D. Boneh, and Z. Zhang, *HyperPlonk: Plonk with linear-time prover and
  high-degree custom gates*, Advances in Cryptology – EUROCRYPT 2023, Part II, LNCS **14005**,
  Springer, 499–530, `doi:10.1007/978-3-031-30617-4_17`.
* B. Bünz, G. Fenzi, R. D. Rothblum, and W. Wang, *TensorSwitch: Nearly Optimal Polynomial
  Commitments from Tensor Codes*, Advances in Cryptology – CRYPTO 2026, Lecture Notes in Computer
  Science, Springer, 297–329, `doi:10.1007/978-3-032-35424-2_11`.

## Tags

HyperPlonk, interactive oracle proofs, TensorSwitch, PLONK, multilinear sumcheck
-/

public section

open scoped BigOperators ENNReal
open Cslib.Circuits Cslib.Probability PaperLib.Coding

namespace PaperLib.Complexity

universe u

/-! ### 1. Cell Identifiers and Proof-Length Layout -/

/-- Injective field encoding of PLONK table cell coordinates `Fin 4 × Fin (2 ^ (2 * μ))`. -/
@[expose] noncomputable def hpCellId {F : Type u} [Fintype F] {μ : ℕ}
    (h4 : 4 * 2 ^ (2 * μ) ≤ Fintype.card F) (p : Fin 4 × Fin (2 ^ (2 * μ))) : F :=
  encFin h4 ⟨p.1.val * 2 ^ (2 * μ) + p.2.val, by
    have h1 : p.1.val + 1 ≤ 4 := p.1.isLt
    have h2 : p.2.val < 2 ^ (2 * μ) := p.2.isLt
    have h3 : (p.1.val + 1) * 2 ^ (2 * μ) ≤ 4 * 2 ^ (2 * μ) := Nat.mul_le_mul_right _ h1
    linarith⟩

/-- `hpCellId` is injective whenever `4 * 2 ^ (2 * μ) ≤ Fintype.card F`. -/
theorem hpCellId_inj {F : Type u} [Fintype F] {μ : ℕ}
    (h4 : 4 * 2 ^ (2 * μ) ≤ Fintype.card F) : Function.Injective (hpCellId h4) := by
  intro a b hab
  have hpos : 0 < 2 ^ (2 * μ) := by positivity
  have h4pos : 1 ≤ 4 * 2 ^ (2 * μ) := by omega
  have hdec := congrArg (decFin h4pos) hab
  simp only [hpCellId, decFin_encFin] at hdec
  have hval : a.1.val * 2 ^ (2 * μ) + a.2.val = b.1.val * 2 ^ (2 * μ) + b.2.val :=
    congrArg Fin.val hdec
  have h1 : a.1.val = b.1.val := by
    have ha : (a.1.val * 2 ^ (2 * μ) + a.2.val) / 2 ^ (2 * μ) = a.1.val := by
      rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt a.2.isLt, add_zero]
    have hb : (b.1.val * 2 ^ (2 * μ) + b.2.val) / 2 ^ (2 * μ) = b.1.val := by
      rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt b.2.isLt, add_zero]
    rw [← ha, ← hb, hval]
  have h2 : a.2.val = b.2.val := by
    have ha : (a.1.val * 2 ^ (2 * μ) + a.2.val) % 2 ^ (2 * μ) = a.2.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2.isLt]
    have hb : (b.1.val * 2 ^ (2 * μ) + b.2.val) % 2 ^ (2 * μ) = b.2.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2.isLt]
    rw [← ha, ← hb, hval]
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- Number of auxiliary proof rounds in the HyperPlonk IOP. -/
abbrev hpAuxR (μ : ℕ) : ℕ := (3 + 2 * μ) + tsExtraRounds μ

theorem hpAuxR_eq (μ : ℕ) : hpAuxR μ = (3 + 2 * μ) + tsExtraRounds μ := rfl

/-- Total proof rounds (`1` encoded-witness round plus `hpAuxR μ` auxiliary rounds). -/
abbrev hpTotR (μ : ℕ) : ℕ := hpAuxR μ + 1

theorem hpTotR_eq (μ : ℕ) : hpTotR μ = hpAuxR μ + 1 := rfl

/-- Per-round auxiliary proof string lengths: `12 * ℓ^2` (round 1), `16 * ℓ^2` (round 2),
`6` per HyperPlonk sumcheck round, `77` claimed bilinear evaluations, and TensorSwitch rounds. -/
@[expose] def hpAuxLen (ℓ c μ q : ℕ) (j : Fin (hpAuxR μ)) : ℕ :=
  if _h0 : j.val = 0 then 12 * (ℓ * ℓ)
  else if _h1 : j.val = 1 then 16 * (ℓ * ℓ)
  else if _h2 : j.val < 2 + 2 * μ then 6
  else if _h3 : j.val = 2 + 2 * μ then 77
  else tsRoundLen c μ 29 77 q
    ⟨j.val - (3 + 2 * μ), by have := j.isLt; dsimp [hpAuxR] at this; omega⟩

/-- Full proof-string length vector including round `0` (`ℓ * ℓ`). -/
abbrev hpProofLen (ℓ c μ q : ℕ) : Fin (hpTotR μ) → ℕ := Fin.cons (ℓ * ℓ) (hpAuxLen ℓ c μ q)

theorem hpProofLen_zero (ℓ c μ q : ℕ) : hpProofLen ℓ c μ q 0 = ℓ * ℓ := rfl

theorem hpProofLen_succ (ℓ c μ q : ℕ) (j : Fin (hpAuxR μ)) :
    hpProofLen ℓ c μ q j.succ = hpAuxLen ℓ c μ q j := rfl

/-- Proof length at round `1` is `12 * (ℓ * ℓ)`. -/
theorem hpProofLen_1 (ℓ c μ q : ℕ) :
    hpProofLen ℓ c μ q ⟨1, by dsimp [hpTotR, hpAuxR]; omega⟩ = 12 * (ℓ * ℓ) := by
  have hidx : (⟨1, by dsimp [hpTotR, hpAuxR]; omega⟩ : Fin (hpTotR μ)) =
      (⟨0, by dsimp [hpAuxR]; omega⟩ : Fin (hpAuxR μ)).succ := rfl
  rw [hidx]; simp only [hpProofLen, Fin.cons_succ, hpAuxLen, ↓reduceDIte]

/-- Proof length at round `2` is `16 * (ℓ * ℓ)`. -/
theorem hpProofLen_2 (ℓ c μ q : ℕ) :
    hpProofLen ℓ c μ q ⟨2, by dsimp [hpTotR, hpAuxR]; omega⟩ = 16 * (ℓ * ℓ) := by
  have hidx : (⟨2, by dsimp [hpTotR, hpAuxR]; omega⟩ : Fin (hpTotR μ)) =
      (⟨1, by dsimp [hpAuxR]; omega⟩ : Fin (hpAuxR μ)).succ := rfl
  rw [hidx]; simp only [hpProofLen, Fin.cons_succ, hpAuxLen, Nat.one_ne_zero, ↓reduceDIte]

/-- Proof length at HyperPlonk sumcheck round `3 + k` is `6`. -/
theorem hpProofLen_H (ℓ c μ q : ℕ) (k : Fin (2 * μ)) :
    hpProofLen ℓ c μ q ⟨3 + k.val, by dsimp [hpTotR, hpAuxR]; omega⟩ = 6 := by
  have hidx : (⟨3 + k.val, by dsimp [hpTotR, hpAuxR]; omega⟩ : Fin (hpTotR μ)) =
      (⟨2 + k.val, by dsimp [hpAuxR]; omega⟩ : Fin (hpAuxR μ)).succ := Fin.ext (by dsimp; omega)
  rw [hidx]; simp only [hpProofLen, Fin.cons_succ, hpAuxLen, show 2 + k.val ≠ 0 by omega,
    show 2 + k.val ≠ 1 by omega, show 2 + k.val < 2 + 2 * μ by omega, ↓reduceDIte]

/-- Proof length at evaluation round `3 + 2 * μ` is `77`. -/
theorem hpProofLen_V (ℓ c μ q : ℕ) :
    hpProofLen ℓ c μ q ⟨3 + 2 * μ, by dsimp [hpTotR, hpAuxR]; omega⟩ = 77 := by
  have hidx : (⟨3 + 2 * μ, by dsimp [hpTotR, hpAuxR]; omega⟩ : Fin (hpTotR μ)) =
      (⟨2 + 2 * μ, by dsimp [hpAuxR]; omega⟩ : Fin (hpAuxR μ)).succ := Fin.ext (by dsimp; omega)
  rw [hidx]; simp only [hpProofLen, Fin.cons_succ, hpAuxLen, show 2 + 2 * μ ≠ 0 by omega,
    show 2 + 2 * μ ≠ 1 by omega, lt_irrefl, eq_self, ↓reduceDIte]

/-- Round index storing each of the `29` committed matrices (`0`, `1`, or `2`). -/
@[expose] def hpMatRound (μ : ℕ) (m : Fin 29) : Fin (hpTotR μ) :=
  if m.val = 0 then ⟨0, by dsimp [hpTotR, hpAuxR]; omega⟩
  else if m.val < 13 then ⟨1, by dsimp [hpTotR, hpAuxR]; omega⟩
  else ⟨2, by dsimp [hpTotR, hpAuxR]; omega⟩

/-- Starting offset of each of the `29` committed matrices within its round. -/
@[expose] def hpMatOffset (ℓ : ℕ) (m : Fin 29) : ℕ :=
  if m.val = 0 then 0
  else if m.val < 13 then (m.val - 1) * (ℓ * ℓ)
  else (m.val - 13) * (ℓ * ℓ)

/-- Every matrix commitment round precedes round `3 + 2 * μ`. -/
theorem hpMatCausal (μ : ℕ) (m : Fin 29) : (hpMatRound μ m).val ≤ 3 + 2 * μ := by
  dsimp only [hpMatRound]; split_ifs <;> dsimp only <;> omega

/-- Every matrix slice `[hpMatOffset ℓ m, hpMatOffset ℓ m + ℓ^2)` fits in `hpProofLen`. -/
theorem hpMatFit (ℓ c μ q : ℕ) (m : Fin 29) :
    hpMatOffset ℓ m + ℓ * ℓ ≤ hpProofLen ℓ c μ q (hpMatRound μ m) := by
  dsimp only [hpMatRound, hpMatOffset]; split_ifs with h0 h13
  · simp [hpProofLen]
  · rw [hpProofLen_1]
    have hle : (m.val - 1) + 1 ≤ 12 := by omega
    have hmul := Nat.mul_le_mul_right (ℓ * ℓ) hle
    simpa [Nat.add_mul] using hmul
  · rw [hpProofLen_2]
    have hle : (m.val - 13) + 1 ≤ 16 := by have := m.isLt; omega
    have hmul := Nat.mul_le_mul_right (ℓ * ℓ) hle
    simpa [Nat.add_mul] using hmul

/-- TensorSwitch round lengths fit inside `hpProofLen` after round `3 + 2 * μ`. -/
theorem hpTsFit (ℓ c μ q : ℕ) (i : Fin (tsExtraRounds μ)) :
    tsRoundLen c μ 29 77 q i ≤
      hpProofLen ℓ c μ q ⟨(3 + 2 * μ) + 1 + i.val, by dsimp [hpTotR, hpAuxR]; omega⟩ := by
  have hidx : (⟨(3 + 2 * μ) + 1 + i.val, by dsimp [hpTotR, hpAuxR]; omega⟩ : Fin (hpTotR μ)) =
      (⟨(3 + 2 * μ) + i.val, by dsimp [hpAuxR]; omega⟩ : Fin (hpAuxR μ)).succ :=
    Fin.ext (by dsimp; omega)
  rw [hidx]; simp only [hpProofLen, Fin.cons_succ, hpAuxLen,
    show (3 + 2 * μ) + i.val ≠ 0 by omega, show (3 + 2 * μ) + i.val ≠ 1 by omega,
    show ¬ (3 + 2 * μ) + i.val < 2 + 2 * μ by omega,
    show (3 + 2 * μ) + i.val ≠ 2 + 2 * μ by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
  exact le_rfl

/-- Query address for the `j`-th coefficient of HyperPlonk sumcheck round `k`. -/
@[expose] def hpAddrH (ℓ c μ q : ℕ) (k : Fin (2 * μ)) (j : Fin 6) :
    Σ r : Fin (hpTotR μ), Fin (hpProofLen ℓ c μ q r) :=
  ⟨⟨3 + k.val, by dsimp [hpTotR, hpAuxR]; omega⟩, ⟨j.val, by rw [hpProofLen_H]; exact j.isLt⟩⟩

/-- Query address for the `p`-th claimed bilinear evaluation. -/
@[expose] def hpAddrV (ℓ c μ q : ℕ) (p : Fin 77) :
    Σ r : Fin (hpTotR μ), Fin (hpProofLen ℓ c μ q r) :=
  ⟨⟨3 + 2 * μ, by dsimp [hpTotR, hpAuxR]; omega⟩, ⟨p.val, by rw [hpProofLen_V]; exact p.isLt⟩⟩

/-- Batch query list reading all `6 * (2 * μ)` sumcheck coefficients and `77` evaluations. -/
@[expose] def hpAddrs (ℓ c μ q : ℕ) : List (Σ r : Fin (hpTotR μ), Fin (hpProofLen ℓ c μ q r)) :=
  ((List.finRange (2 * μ)).flatMap fun k ↦ (List.finRange 6).map fun j ↦ hpAddrH ℓ c μ q k j) ++
  (List.finRange 77).map (hpAddrV ℓ c μ q)

/-- All addresses in `hpAddrs` are causal at round `3 + 2 * μ`. -/
theorem hpAddrs_causal (ℓ c μ q : ℕ) : ∀ a ∈ hpAddrs ℓ c μ q, a.1.val ≤ 3 + 2 * μ := by
  intro a ha
  simp only [hpAddrs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
    true_and] at ha
  rcases ha with ⟨k, j, rfl⟩ | ⟨p, rfl⟩
  · dsimp [hpAddrH]; omega
  · dsimp [hpAddrV]; omega

/-- `hpAddrs` has length at most `12 * μ + 77`. -/
theorem hpAddrs_len (ℓ c μ q : ℕ) : (hpAddrs ℓ c μ q).length ≤ 12 * μ + 77 := by
  simp only [hpAddrs, List.length_append, List.length_map, List.length_finRange]
  have h1 : ((List.finRange (2 * μ)).flatMap fun k ↦
      (List.finRange 6).map fun j ↦ hpAddrH ℓ c μ q k j).length ≤ 12 * μ :=
    (length_flatMap_le _ _ 6 fun _ _ ↦ by simp).trans (by simp; ring_nf; omega)
  omega

/-- Linear upper bound on the total proof length `ℓ^2 + ∑ hpAuxLen`. -/
theorem hpAuxLen_sum_le {cLen N' s ℓ c μ q : ℕ}
    (hN' : 1 ≤ N') (hℓ : ℓ = cLen * s) (hss4 : s * s ≤ 4 * N')
    (hc2μ_le : c * 2 ^ μ ≤ 128 * N') (hμ_le_N : μ ≤ 8 * N') :
    ℓ * ℓ + (∑ j : Fin (hpAuxR μ), hpAuxLen ℓ c μ q j) ≤
      (116 * cLen ^ 2 + 128 * (tsNumVecs 29 77 q + 1) + tsNumVecs 29 77 q + 221) * N' := by
  have hsplit : ∀ f : Fin (hpAuxR μ) → ℕ,
      (∑ j : Fin (hpAuxR μ), f j) =
        f ⟨0, by dsimp [hpAuxR]; omega⟩ + f ⟨1, by dsimp [hpAuxR]; omega⟩ +
        (∑ k : Fin (2 * μ), f ⟨2 + k.val, by dsimp [hpAuxR]; omega⟩) +
        f ⟨2 + 2 * μ, by dsimp [hpAuxR]; omega⟩ +
        (∑ i : Fin (tsExtraRounds μ), f ⟨(3 + 2 * μ) + i.val, by dsimp [hpAuxR]; omega⟩) := by
    intro f
    have hcard' : hpAuxR μ = 1 + (1 + (2 * μ + (1 + tsExtraRounds μ))) := by dsimp [hpAuxR]; omega
    let g : Fin (1 + (1 + (2 * μ + (1 + tsExtraRounds μ)))) → ℕ := fun i ↦ f (i.cast hcard'.symm)
    have htot' : (∑ j : Fin (hpAuxR μ), f j) =
        ∑ i : Fin (1 + (1 + (2 * μ + (1 + tsExtraRounds μ)))), g i :=
      Fintype.sum_equiv (Fin.castOrderIso hcard').toEquiv _ _ fun _ ↦ rfl
    have hadd : ∀ a b (h : Fin (a + b) → ℕ), (∑ i : Fin (a + b), h i) =
        (∑ i : Fin a, h ⟨i.val, by omega⟩) + (∑ j : Fin b, h ⟨a + j.val, by omega⟩) := by
      intro a b h; rw [Fin.sum_univ_add]; rfl
    rw [htot', hadd 1 _, Fin.sum_univ_one, hadd 1 _, Fin.sum_univ_one, hadd (2 * μ) _, hadd 1 _,
      Fin.sum_univ_one]
    simp only [Fin.val_zero]; dsimp only [g]
    have hc' : ∀ {a b : Fin (hpAuxR μ)}, a.val = b.val → f a = f b :=
      fun h ↦ congrArg f (Fin.ext h)
    have hA : f (Fin.cast hcard'.symm ⟨0, by omega⟩) = f ⟨0, by dsimp [hpAuxR]; omega⟩ := hc' rfl
    have hB : f (Fin.cast hcard'.symm ⟨1 + 0, by omega⟩) =
        f ⟨1, by dsimp [hpAuxR]; omega⟩ := hc' rfl
    have hC : (∑ k : Fin (2 * μ), f (Fin.cast hcard'.symm ⟨1 + (1 + k.val), by omega⟩)) =
        ∑ k : Fin (2 * μ), f ⟨2 + k.val, by dsimp [hpAuxR]; omega⟩ :=
      Finset.sum_congr rfl fun _ _ ↦ hc' (by dsimp; omega)
    have hD : f (Fin.cast hcard'.symm ⟨1 + (1 + (2 * μ + 0)), by omega⟩) =
        f ⟨2 + 2 * μ, by dsimp [hpAuxR]; omega⟩ := hc' (by dsimp; omega)
    have hE : (∑ i : Fin (tsExtraRounds μ),
        f (Fin.cast hcard'.symm ⟨1 + (1 + (2 * μ + (1 + i.val))), by omega⟩)) =
        ∑ i : Fin (tsExtraRounds μ), f ⟨(3 + 2 * μ) + i.val, by dsimp [hpAuxR]; omega⟩ :=
      Finset.sum_congr rfl fun _ _ ↦ hc' (by simp; omega)
    rw [hA, hB, hC, hD, hE]; ring
  rw [hsplit]
  have h0 : hpAuxLen ℓ c μ q ⟨0, by dsimp [hpAuxR]; omega⟩ = 12 * (ℓ * ℓ) := by simp [hpAuxLen]
  have h1 : hpAuxLen ℓ c μ q ⟨1, by dsimp [hpAuxR]; omega⟩ = 16 * (ℓ * ℓ) := by simp [hpAuxLen]
  have h2' : (∑ k : Fin (2 * μ), hpAuxLen ℓ c μ q ⟨2 + k.val, by dsimp [hpAuxR]; omega⟩) =
      12 * μ := by
    have : ∀ k : Fin (2 * μ), hpAuxLen ℓ c μ q ⟨2 + k.val, by dsimp [hpAuxR]; omega⟩ = 6 :=
      fun k ↦ by
      simp [hpAuxLen, show 2 + k.val ≠ 1 by omega, show 2 + k.val < 2 + 2 * μ by omega]
    simp [this]; ring
  have h3 : hpAuxLen ℓ c μ q ⟨2 + 2 * μ, by dsimp [hpAuxR]; omega⟩ = 77 := by
    simp [hpAuxLen, show 2 + 2 * μ ≠ 1 by omega]
  have h4 : (∑ i : Fin (tsExtraRounds μ),
        hpAuxLen ℓ c μ q ⟨(3 + 2 * μ) + i.val, by dsimp [hpAuxR]; omega⟩) ≤
      (tsNumVecs 29 77 q + 1) * (c * 2 ^ μ) + 6 * μ + tsNumVecs 29 77 q := by
    have hterm : ∀ i : Fin (tsExtraRounds μ),
        hpAuxLen ℓ c μ q ⟨(3 + 2 * μ) + i.val, by dsimp [hpAuxR]; omega⟩ =
          tsRoundLen c μ 29 77 q i := fun i ↦ by
      simp only [hpAuxLen, show (3 + 2 * μ) + i.val ≠ 0 by omega,
        show (3 + 2 * μ) + i.val ≠ 1 by omega,
        show ¬ (3 + 2 * μ) + i.val < 2 + 2 * μ by omega,
        show (3 + 2 * μ) + i.val ≠ 2 + 2 * μ by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    simp_rw [hterm]
    exact sum_tsRoundLen_le c μ 29 77 q
  rw [h0, h1, h2', h3]
  have hℓ2_le : 29 * (ℓ * ℓ) ≤ 116 * cLen ^ 2 * N' := by
    calc 29 * (ℓ * ℓ) = 29 * cLen ^ 2 * (s * s) := by rw [hℓ]; ring
      _ ≤ 29 * cLen ^ 2 * (4 * N') := Nat.mul_le_mul_left _ hss4
      _ = 116 * cLen ^ 2 * N' := by ring
  have hR_le : (tsNumVecs 29 77 q + 1) * (c * 2 ^ μ) ≤ 128 * (tsNumVecs 29 77 q + 1) * N' :=
    calc (tsNumVecs 29 77 q + 1) * (c * 2 ^ μ)
        ≤ (tsNumVecs 29 77 q + 1) * (128 * N') := Nat.mul_le_mul_left _ hc2μ_le
      _ = 128 * (tsNumVecs 29 77 q + 1) * N' := by ring
  have hlin : 12 * μ + 77 + 6 * μ + tsNumVecs 29 77 q ≤ (tsNumVecs 29 77 q + 221) * N' := by
    have hR1 : tsNumVecs 29 77 q ≤ tsNumVecs 29 77 q * N' := Nat.le_mul_of_pos_right _ hN'
    have h18 : 18 * μ + 77 ≤ 221 * N' := by omega
    calc 12 * μ + 77 + 6 * μ + tsNumVecs 29 77 q = (18 * μ + 77) + tsNumVecs 29 77 q := by ring
      _ ≤ 221 * N' + tsNumVecs 29 77 q * N' := Nat.add_le_add h18 hR1
      _ = (tsNumVecs 29 77 q + 221) * N' := by ring
  calc ℓ * ℓ + (12 * (ℓ * ℓ) + 16 * (ℓ * ℓ) + 12 * μ + 77 +
        ∑ i : Fin (tsExtraRounds μ),
          hpAuxLen ℓ c μ q ⟨3 + 2 * μ + i.val, by dsimp [hpAuxR]; omega⟩)
      ≤ 29 * (ℓ * ℓ) + ((tsNumVecs 29 77 q + 1) * (c * 2 ^ μ) +
        (12 * μ + 77 + 6 * μ + tsNumVecs 29 77 q)) := by omega
    _ ≤ 116 * cLen ^ 2 * N' + (128 * (tsNumVecs 29 77 q + 1) * N' +
        (tsNumVecs 29 77 q + 221) * N') := Nat.add_le_add hℓ2_le (Nat.add_le_add hR_le hlin)
    _ = (116 * cLen ^ 2 + 128 * (tsNumVecs 29 77 q + 1) + tsNumVecs 29 77 q + 221) * N' := by ring

/-! ### 2. Verifier Interaction Tree and Honest Prover -/

/-- HyperPlonk polynomial-IOP verifier coins `((β, γ), λ, z, r)`. -/
abbrev HpPlonkCoins (F : Type u) (μ : ℕ) : Type u :=
  (F × F) × F × (Fin (2 * μ) → F) × (Fin (2 * μ) → F)

/-- Combined HyperPlonk + TensorSwitch verifier coins. -/
abbrev HpCoins (F : Type u) (ℓ c μ q : ℕ) : Type u :=
  HpPlonkCoins F μ × TsCoins F ℓ c μ 29 77 q q

/-- HyperPlonk interactive oracle proof verifier tree on a Boolean circuit instance. -/
noncomputable def hpTree {F : Type u} [Field F] [DecidableEq F] [Fintype F]
    {n m S kOut s ℓ c μ q : ℕ}
    (hc1 : 1 ≤ c) (hs : s ≤ 2 ^ μ) (hN_2ν : S + n + m + kOut ≤ 2 ^ (2 * μ))
    (hℓ_card : ℓ ≤ Fintype.card F) (h4 : 4 * 2 ^ (2 * μ) ≤ Fintype.card F)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (inst : BooleanCircuitSatInst n m S kOut) (hc : HpCoins F ℓ c μ q) :
    IOPTree (hpTotR μ) (hpProofLen ℓ c μ q) (List F) F Unit Unit Bool 0 :=
  let T' := (compileBoolCircuitPlonk F hN_2ν inst).reindex (rowPerm2D hs)
  let β := hc.1.1.1; let γ := hc.1.1.2; let lam := hc.1.2.1
  let z := hc.1.2.2.1; let r := hc.1.2.2.2; let tsC := hc.2
  let addrs := hpAddrs ℓ c μ q
  let afterSC : IOPTree (hpTotR μ) (hpProofLen ℓ c μ q) (List F) F Unit Unit Bool (3 + 2 * μ) :=
    IOPTree.queryProofBatch addrs (hpAddrs_causal ℓ c μ q) fun ans ↦
      let rd := lookupBatch addrs ans
      let H_hp : (k : Fin (2 * μ)) → (Fin k.val → F) → Fin 6 → F :=
        fun k _ j ↦ rd (hpAddrH ℓ c μ q k j)
      let vals : Fin 77 → F := fun p ↦ rd (hpAddrV ℓ c μ q p)
      let hpOk : Bool := hpCheckAccepts T' (hpCellId h4) β γ lam z r H_hp vals
      tsBatchIOPTree (cur0 := 3 + 2 * μ) hc1 hs hℓ_card (by dsimp [hpTotR, hpAuxR]; omega)
        E₀ fc (hpMatRound μ) (hpMatOffset ℓ) (hpMatCausal μ) (hpMatFit ℓ c μ q) (hpTsFit ℓ c μ q)
        hpMatIdx (hpAVec hs r) (hpBVec hs r) vals tsC (fun tsOk ↦ hpOk && tsOk)
  IOPTree.sendMsg (by dsimp [hpTotR, hpAuxR]; omega) []
    (IOPTree.sendMsg (by dsimp [hpTotR, hpAuxR]; omega) [β, γ]
      (IOPTree.sendMsg (by dsimp [hpTotR, hpAuxR]; omega) (lam :: List.ofFn z)
        (sendScalars (2 * μ) (by dsimp [hpTotR, hpAuxR]; omega) r afterSC)))

/-- Honest `29`-matrix decomposition (`W₀` plus `12` column quadrants plus `16` tree quadrants). -/
noncomputable def hpHonestWs {F : Type u} [Field F] [Fintype F]
    {n m S kOut s μ : ℕ}
    (hs : s ≤ 2 ^ μ) (hN'_ss : S + n + m + kOut ≤ s * s)
    (hN_2ν : S + n + m + kOut ≤ 2 ^ (2 * μ)) (h4 : 4 * 2 ^ (2 * μ) ≤ Fintype.card F)
    (inst : BooleanCircuitSatInst n m S kOut) (wit : BooleanCircuitSatWit m S)
    (β γ : F) : Fin 29 → Fin (s * s) → F :=
  let T' := (compileBoolCircuitPlonk F hN_2ν inst).reindex (rowPerm2D hs)
  let cols' : Fin 4 → Fin (2 ^ (2 * μ)) → F :=
    fun c y ↦ honestPlonkCols F hN_2ν inst wit c ((rowPerm2D hs).symm y)
  let TL := honestGrandProdL (hpCellId h4) cols' β γ
  let TR := honestGrandProdR T' (hpCellId h4) cols' β γ
  fun m' ↦
    if _hm0 : m'.val = 0 then
      LinearEncodableCode.zeroPadLinear F hN'_ss (encodeBoolSatWitness F (S + n + m + kOut) wit)
    else if _hm13 : m'.val < 13 then
      let c' : Fin 4 := ⟨1 + (m'.val - 1) / 4, by omega⟩
      let q₁ : Fin 2 := ⟨((m'.val - 1) % 4) / 2, by omega⟩
      let q₂ : Fin 2 := ⟨(m'.val - 1) % 2, by omega⟩
      quadDecomp hs (cols' c') q₁ q₂
    else
      let t : Fin 4 := ⟨(m'.val - 13) / 4, by omega⟩
      let q₁ : Fin 2 := ⟨((m'.val - 13) % 4) / 2, by omega⟩
      let q₂ : Fin 2 := ⟨(m'.val - 13) % 2, by omega⟩
      let tbl : Fin (2 ^ (2 * μ)) → F :=
        match t.val with
        | 0 => treeTop TL
        | 1 => treeBot TL
        | 2 => treeTop TR
        | _ => treeBot TR
      quadDecomp hs tbl q₁ q₂

private lemma hpHonestWs_reconstruct {F : Type u} [Field F] [Fintype F]
    {n m S kOut s μ : ℕ}
    (hs : s ≤ 2 ^ μ) (h2s : 2 ^ μ ≤ 2 * s) (hN'_ss : S + n + m + kOut ≤ s * s)
    (hN_2ν : S + n + m + kOut ≤ 2 ^ (2 * μ)) (h4 : 4 * 2 ^ (2 * μ) ≤ Fintype.card F)
    (inst : BooleanCircuitSatInst n m S kOut) (wit : BooleanCircuitSatWit m S) (β γ : F) :
    let T' := (compileBoolCircuitPlonk F hN_2ν inst).reindex (rowPerm2D hs)
    let cols' : Fin 4 → Fin (2 ^ (2 * μ)) → F :=
      fun c y ↦ honestPlonkCols F hN_2ν inst wit c ((rowPerm2D hs).symm y)
    hpColsFromWs hs h2s (hpHonestWs hs hN'_ss hN_2ν h4 inst wit β γ) = cols' ∧
    hpTreeFromWs hs h2s (hpHonestWs hs hN'_ss hN_2ν h4 inst wit β γ) 0 =
      honestGrandProdL (hpCellId h4) cols' β γ ∧
    hpTreeFromWs hs h2s (hpHonestWs hs hN'_ss hN_2ν h4 inst wit β γ) 1 =
      honestGrandProdR T' (hpCellId h4) cols' β γ := by
  dsimp only
  let T' := (compileBoolCircuitPlonk F hN_2ν inst).reindex (rowPerm2D hs)
  let cols' : Fin 4 → Fin (2 ^ (2 * μ)) → F :=
    fun c y ↦ honestPlonkCols F hN_2ν inst wit c ((rowPerm2D hs).symm y)
  refine ⟨?_, ?_, ?_⟩
  · funext c y
    by_cases hc0 : c.val = 0
    · have hce : c = 0 := Fin.ext hc0; subst hce
      simp only [hpColsFromWs_zero, hpHonestWs, Fin.val_zero, ↓reduceDIte]
      exact (honestPlonkCols_zero_rowPerm2D_symm hN'_ss hs hN_2ν inst wit y).symm
    · rw [hpColsFromWs_of_ne_zero hs h2s _ hc0]
      have hqd : (fun q₁ q₂ : Fin 2 ↦ hpHonestWs hs hN'_ss hN_2ν h4 inst wit β γ
            ⟨1 + 4 * (c.val - 1) + 2 * q₁.val + q₂.val, by omega⟩) =
          quadDecomp hs (cols' c) := by
        funext q₁ q₂
        have hne0 : 1 + 4 * (c.val - 1) + 2 * q₁.val + q₂.val ≠ 0 := by omega
        have hlt13 : 1 + 4 * (c.val - 1) + 2 * q₁.val + q₂.val < 13 := by omega
        simp only [hpHonestWs, hne0, hlt13, ↓reduceDIte]
        congr 1
        · exact congrArg cols' (Fin.ext (by dsimp; omega))
        · exact Fin.ext (by dsimp; omega)
        · exact Fin.ext (by dsimp; omega)
      rw [hqd, quadReconstruct_quadDecomp hs h2s]
  · rw [hpTreeFromWs_eq]
    have htop : (fun q₁ q₂ : Fin 2 ↦ hpHonestWs hs hN'_ss hN_2ν h4 inst wit β γ
          ⟨13 + 8 * (0 : Fin 2).val + 2 * q₁.val + q₂.val, by omega⟩) =
        quadDecomp hs (treeTop (honestGrandProdL (hpCellId h4) cols' β γ)) := by
      funext q₁ q₂
      have hne0 : 13 + 8 * 0 + 2 * q₁.val + q₂.val ≠ 0 := by omega
      have hge13 : ¬ 13 + 8 * 0 + 2 * q₁.val + q₂.val < 13 := by omega
      have ht0 : (13 + 8 * 0 + 2 * q₁.val + q₂.val - 13) / 4 = 0 := by omega
      simp only [hpHonestWs, Fin.val_zero, hne0, hge13, ↓reduceDIte, ht0]
      congr 1
      · exact Fin.ext (by dsimp; omega)
      · exact Fin.ext (by dsimp; omega)
    have hbot : (fun q₁ q₂ : Fin 2 ↦ hpHonestWs hs hN'_ss hN_2ν h4 inst wit β γ
          ⟨17 + 8 * (0 : Fin 2).val + 2 * q₁.val + q₂.val, by omega⟩) =
        quadDecomp hs (treeBot (honestGrandProdL (hpCellId h4) cols' β γ)) := by
      funext q₁ q₂
      have hne0 : 17 + 8 * 0 + 2 * q₁.val + q₂.val ≠ 0 := by omega
      have hge13 : ¬ 17 + 8 * 0 + 2 * q₁.val + q₂.val < 13 := by omega
      have ht1 : (17 + 8 * 0 + 2 * q₁.val + q₂.val - 13) / 4 = 1 := by omega
      simp only [hpHonestWs, Fin.val_zero, hne0, hge13, ↓reduceDIte, ht1]
      congr 1
      · exact Fin.ext (by dsimp; omega)
      · exact Fin.ext (by dsimp; omega)
    rw [htop, hbot, quadReconstruct_quadDecomp hs h2s, quadReconstruct_quadDecomp hs h2s,
      mergeTree_treeTop_treeBot]
  · rw [hpTreeFromWs_eq]
    have htop : (fun q₁ q₂ : Fin 2 ↦ hpHonestWs hs hN'_ss hN_2ν h4 inst wit β γ
          ⟨13 + 8 * (1 : Fin 2).val + 2 * q₁.val + q₂.val, by omega⟩) =
        quadDecomp hs (treeTop (honestGrandProdR T' (hpCellId h4) cols' β γ)) := by
      funext q₁ q₂
      have hne0 : 13 + 8 * 1 + 2 * q₁.val + q₂.val ≠ 0 := by omega
      have hge13 : ¬ 13 + 8 * 1 + 2 * q₁.val + q₂.val < 13 := by omega
      have ht2 : (13 + 8 * 1 + 2 * q₁.val + q₂.val - 13) / 4 = 2 := by omega
      simp only [hpHonestWs, Fin.val_one, hne0, hge13, ↓reduceDIte, ht2]
      congr 1
      · exact Fin.ext (by dsimp; omega)
      · exact Fin.ext (by dsimp; omega)
    have hbot : (fun q₁ q₂ : Fin 2 ↦ hpHonestWs hs hN'_ss hN_2ν h4 inst wit β γ
          ⟨17 + 8 * (1 : Fin 2).val + 2 * q₁.val + q₂.val, by omega⟩) =
        quadDecomp hs (treeBot (honestGrandProdR T' (hpCellId h4) cols' β γ)) := by
      funext q₁ q₂
      have hne0 : 17 + 8 * 1 + 2 * q₁.val + q₂.val ≠ 0 := by omega
      have hge13 : ¬ 17 + 8 * 1 + 2 * q₁.val + q₂.val < 13 := by omega
      have ht3 : (17 + 8 * 1 + 2 * q₁.val + q₂.val - 13) / 4 = 3 := by omega
      simp only [hpHonestWs, Fin.val_one, hne0, hge13, ↓reduceDIte, ht3]
      congr 1
      · exact Fin.ext (by dsimp; omega)
      · exact Fin.ext (by dsimp; omega)
    rw [htop, hbot, quadReconstruct_quadDecomp hs h2s, quadReconstruct_quadDecomp hs h2s,
      mergeTree_treeTop_treeBot]

/-- Honest causal prover for the HyperPlonk IOP. -/
noncomputable def hpHonestP {F : Type u} [Field F] [Fintype F]
    {n m S kOut s ℓ c μ : ℕ} (q : ℕ)
    (hℓ1 : 1 ≤ ℓ) (hs : s ≤ 2 ^ μ) (hN'_ss : S + n + m + kOut ≤ s * s)
    (hN_2ν : S + n + m + kOut ≤ 2 ^ (2 * μ)) (h4 : 4 * 2 ^ (2 * μ) ≤ Fintype.card F)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (inst : BooleanCircuitSatInst n m S kOut) (wit : BooleanCircuitSatWit m S) :
    CausalIOPProver (hpTotR μ) (hpProofLen ℓ c μ q) (List F) F := fun j msgs pos ↦
  let hℓ2_pos : 0 < ℓ * ℓ := Nat.mul_pos hℓ1 hℓ1
  let T' := (compileBoolCircuitPlonk F hN_2ν inst).reindex (rowPerm2D hs)
  let cols' : Fin 4 → Fin (2 ^ (2 * μ)) → F :=
    fun c y ↦ honestPlonkCols F hN_2ν inst wit c ((rowPerm2D hs).symm y)
  if hj0 : j.val = 0 then
    ((E₀.tensor E₀).padRestrict hN'_ss).encode (encodeBoolSatWitness F (S + n + m + kOut) wit)
      (pos.cast (by have : j = 0 := Fin.ext hj0; subst this; rfl))
  else if hj1 : j.val = 1 then
    let b := pos.val / (ℓ * ℓ); let off := pos.val % (ℓ * ℓ)
    if hb : b < 12 then
      (E₀.tensor E₀).encode (hpHonestWs hs hN'_ss hN_2ν h4 inst wit 0 0 ⟨1 + b, by omega⟩)
        ⟨off, Nat.mod_lt _ hℓ2_pos⟩
    else 0
  else
    let bgMsg := msgs ⟨1, by omega⟩
    let β := (bgMsg[0]?).getD 0; let γ := (bgMsg[1]?).getD 0
    if hj2 : j.val = 2 then
      let b := pos.val / (ℓ * ℓ); let off := pos.val % (ℓ * ℓ)
      if hb : b < 16 then
        (E₀.tensor E₀).encode (hpHonestWs hs hN'_ss hN_2ν h4 inst wit β γ ⟨13 + b, by omega⟩)
          ⟨off, Nat.mod_lt _ hℓ2_pos⟩
      else 0
    else
      let lzMsg := msgs ⟨2, by omega⟩
      let lam := (lzMsg[0]?).getD 0
      let z : Fin (2 * μ) → F := fun i ↦ (lzMsg[1 + i.val]?).getD 0
      let TL := honestGrandProdL (hpCellId h4) cols' β γ
      let TR := honestGrandProdR T' (hpCellId h4) cols' β γ
      if hjH : j.val < 3 + 2 * μ then
        let k : Fin (2 * μ) := ⟨j.val - 3, by omega⟩
        let rPref : Fin k.val → F := fun t ↦
          ((msgs ⟨3 + t.val, by have ht : t.val < j.val - 3 := t.isLt; omega⟩)[0]?).getD 0
        if hp6 : pos.val < 6 then
          polySumcheckHonestH (d := 5) (hyperPlonkGatePoly β γ lam)
            (hyperPlonkTables T' (hpCellId h4) z cols' TL TR) k rPref ⟨pos.val, hp6⟩
        else 0
      else
        let r : Fin (2 * μ) → F := fun t ↦ ((msgs ⟨3 + t.val, by omega⟩)[0]?).getD 0
        if hjV : j.val = 3 + 2 * μ then
          if hp77 : pos.val < 77 then
            let p : Fin 77 := ⟨pos.val, hp77⟩
            tsBilinearEval (hpHonestWs hs hN'_ss hN_2ν h4 inst wit β γ (hpMatIdx p))
              (hpAVec hs r p) (hpBVec hs r p)
          else 0
        else
          let idx : Fin (tsExtraRounds μ) := ⟨j.val - (3 + 2 * μ + 1), by
            have := j.isLt; dsimp [hpTotR, hpAuxR] at this ⊢; omega⟩
          if hpos : pos.val < tsRoundLen c μ 29 77 q idx then
            tsBatchHonestRound (cur0 := 3 + 2 * μ) (M_cnt := 29) (E_cnt := 77) (qCol := q)
              (qRow := q) hℓ1 hs E₀ fc (hpHonestWs hs hN'_ss hN_2ν h4 inst wit β γ)
              hpMatIdx (hpAVec hs r) (hpBVec hs r) idx
              (fun t ↦ msgs (t.cast (by dsimp [idx]; omega))) ⟨pos.val, hpos⟩
          else 0

/-- Round-`0` output of `hpHonestP` is the padded square-tensor encoding of the witness. -/
@[simp] theorem hpHonestP_zero {F : Type u} [Field F] [Fintype F]
    {n m S kOut s ℓ c μ : ℕ} (q : ℕ)
    (hℓ1 : 1 ≤ ℓ) (hs : s ≤ 2 ^ μ) (hN'_ss : S + n + m + kOut ≤ s * s)
    (hN_2ν : S + n + m + kOut ≤ 2 ^ (2 * μ)) (h4 : 4 * 2 ^ (2 * μ) ≤ Fintype.card F)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (inst : BooleanCircuitSatInst n m S kOut) (wit : BooleanCircuitSatWit m S) :
    hpHonestP q hℓ1 hs hN'_ss hN_2ν h4 E₀ fc inst wit 0 Fin.elim0 =
      ((E₀.tensor E₀).padRestrict hN'_ss).encode
        (encodeBoolSatWitness F (S + n + m + kOut) wit) := by
  funext pos; simp only [hpHonestP, Fin.val_zero, ↓reduceDIte]; exact congrArg _ (Fin.ext rfl)

/-! ### 3. Evaluation, Completeness, Soundness, and Query Bounds -/

/-- Exact algebraic characterization of evaluating `hpTree` against any causal prover `P`. -/
theorem hpTree_eval {F : Type u} [Field F] [DecidableEq F] [Fintype F]
    {n m S kOut s ℓ c μ q : ℕ}
    (hc1 : 1 ≤ c) (hs : s ≤ 2 ^ μ) (hN_2ν : S + n + m + kOut ≤ 2 ^ (2 * μ))
    (hℓ_card : ℓ ≤ Fintype.card F) (h4 : 4 * 2 ^ (2 * μ) ≤ Fintype.card F)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (inst : BooleanCircuitSatInst n m S kOut)
    (P : CausalIOPProver (hpTotR μ) (hpProofLen ℓ c μ q) (List F) F)
    (hc : HpCoins F ℓ c μ q) :
    let T' := (compileBoolCircuitPlonk F hN_2ν inst).reindex (rowPerm2D hs)
    let β := hc.1.1.1; let γ := hc.1.1.2; let lam := hc.1.2.1
    let z := hc.1.2.2.1; let r := hc.1.2.2.2; let tsC := hc.2
    let H_ex : (k : Fin (2 * μ)) → (Fin k.val → F) → Fin 6 → F := fun k rPref j ↦
      P ⟨3 + k.val, by dsimp [hpTotR, hpAuxR]; omega⟩
        (hpHistR β γ lam z rPref) ⟨j.val, by rw [hpProofLen_H]; exact j.isLt⟩
    let vals_ex : Fin 77 → F := fun p ↦
      P ⟨3 + 2 * μ, by dsimp [hpTotR, hpAuxR]; omega⟩
        (hpHistR β γ lam z r) ⟨p.val, by rw [hpProofLen_V]; exact p.isLt⟩
    (hpTree hc1 hs hN_2ν hℓ_card h4 E₀ fc inst hc).eval (fun _ ↦ PUnit.unit) P Fin.elim0 =
      (hpCheckAccepts T' (hpCellId h4) β γ lam z r H_ex vals_ex &&
        (tsBatchIOPTree (cur0 := 3 + 2 * μ) hc1 hs hℓ_card (by dsimp [hpTotR, hpAuxR]; omega)
          E₀ fc (hpMatRound μ) (hpMatOffset ℓ) (hpMatCausal μ) (hpMatFit ℓ c μ q) (hpTsFit ℓ c μ q)
          hpMatIdx (hpAVec hs r) (hpBVec hs r) vals_ex tsC id).eval
          (fun _ ↦ PUnit.unit) P (hpHistR β γ lam z r)) := by
  rcases hc with ⟨⟨⟨β, γ⟩, lam, z, r⟩, tsC⟩
  dsimp only [hpTree]
  simp only [IOPTree.eval_sendMsg, eval_sendScalars, IOPTree.eval_queryProofBatch]
  have hhist_eq : appendMsgs (Fin.snoc (α := fun _ ↦ List F)
      (Fin.snoc (α := fun _ ↦ List F) (Fin.snoc (α := fun _ ↦ List F) Fin.elim0 []) [β, γ])
      (lam :: List.ofFn z)) (fun t ↦ [r t]) = hpHistR β γ lam z r := by
    have h1 : Fin.snoc (α := fun _ ↦ List F) Fin.elim0 [] = hpHist1 := by
      funext i; have : i = 0 := Fin.ext (by omega); subst this; rfl
    rw [h1]; rfl
  rw [hhist_eq]
  let addrs := hpAddrs ℓ c μ q
  let rd := lookupBatch addrs (IOPTree.readBatch P (hpHistR β γ lam z r) addrs
    (hpAddrs_causal ℓ c μ q))
  have hH_eq : ∀ k : Fin (2 * μ),
      (fun j ↦ rd (hpAddrH ℓ c μ q k j)) = fun j ↦
        P ⟨3 + k.val, by dsimp [hpTotR, hpAuxR]; omega⟩
          (hpHistR β γ lam z (prefixVec (Nat.le_of_lt k.isLt) r))
          ⟨j.val, by rw [hpProofLen_H]; exact j.isLt⟩ := fun k ↦ by
    funext j
    have hmem : hpAddrH ℓ c μ q k j ∈ addrs := by
      refine List.mem_append_left _ ?_
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]; exact ⟨k, j, rfl⟩
    dsimp only [rd]
    rw [lookupBatch_readBatch P (hpHistR β γ lam z r) addrs (hpAddrs_causal ℓ c μ q) _ hmem]
    refine congrArg (fun ms ↦ P _ ms _) (funext fun u ↦ ?_)
    exact hpHistR_agree (Nat.le_of_lt k.isLt) β γ lam z r
      (by have := u.isLt; dsimp [hpAddrH] at this; omega)
  have hV_eq : (fun p ↦ rd (hpAddrV ℓ c μ q p)) = fun p ↦
      P ⟨3 + 2 * μ, by dsimp [hpTotR, hpAuxR]; omega⟩
        (hpHistR β γ lam z r) ⟨p.val, by rw [hpProofLen_V]; exact p.isLt⟩ := by
    funext p
    have hmem : hpAddrV ℓ c μ q p ∈ addrs := by
      refine List.mem_append_right _ ?_
      simp only [List.mem_map, List.mem_finRange, true_and]; exact ⟨p, rfl⟩
    dsimp only [rd]
    rw [lookupBatch_readBatch P (hpHistR β γ lam z r) addrs (hpAddrs_causal ℓ c μ q) _ hmem]
    refine congrArg (fun ms ↦ P _ ms _) (funext fun _ ↦ rfl)
  have hSC : sumcheckVerify 5 (2 * μ) 0 (fun k _ j ↦ rd (hpAddrH ℓ c μ q k j)) r
        (hyperPlonkGate β γ lam (hpXVec ((compileBoolCircuitPlonk F hN_2ν inst).reindex
          (rowPerm2D hs)) (hpCellId h4) z r (fun p ↦ rd (hpAddrV ℓ c μ q p)))) =
      sumcheckVerify 5 (2 * μ) 0 (fun k rPref j ↦
        P ⟨3 + k.val, by dsimp [hpTotR, hpAuxR]; omega⟩ (hpHistR β γ lam z rPref)
          ⟨j.val, by rw [hpProofLen_H]; exact j.isLt⟩) r
        (hyperPlonkGate β γ lam (hpXVec ((compileBoolCircuitPlonk F hN_2ν inst).reindex
          (rowPerm2D hs)) (hpCellId h4) z r (fun p ↦
            P ⟨3 + 2 * μ, by dsimp [hpTotR, hpAuxR]; omega⟩ (hpHistR β γ lam z r)
              ⟨p.val, by rw [hpProofLen_V]; exact p.isLt⟩))) := by
    rw [hV_eq]; exact sumcheckVerify_congr hH_eq
  have hCheck : hpCheckAccepts ((compileBoolCircuitPlonk F hN_2ν inst).reindex (rowPerm2D hs))
        (hpCellId h4) β γ lam z r (fun k _ j ↦ rd (hpAddrH ℓ c μ q k j))
        (fun p ↦ rd (hpAddrV ℓ c μ q p)) =
      hpCheckAccepts ((compileBoolCircuitPlonk F hN_2ν inst).reindex (rowPerm2D hs))
        (hpCellId h4) β γ lam z r (fun k rPref j ↦
          P ⟨3 + k.val, by dsimp [hpTotR, hpAuxR]; omega⟩ (hpHistR β γ lam z rPref)
            ⟨j.val, by rw [hpProofLen_H]; exact j.isLt⟩)
        (fun p ↦ P ⟨3 + 2 * μ, by dsimp [hpTotR, hpAuxR]; omega⟩ (hpHistR β γ lam z r)
          ⟨p.val, by rw [hpProofLen_V]; exact p.isLt⟩) := by
    rw [hpCheckAccepts_eq, hpCheckAccepts_eq, hSC, hV_eq]
  rw [tsBatchIOPTree_eval, tsBatchIOPTree_eval]; dsimp only [id_eq]
  dsimp only [rd, addrs] at hCheck hV_eq
  rw [hCheck, hV_eq]

/-- Perfect completeness of `hpTree` with `hpHonestP` on every satisfying circuit witness. -/
theorem hpTree_complete {F : Type u} [Field F] [DecidableEq F] [Fintype F]
    {n m S kOut s ℓ c μ q : ℕ}
    (h2 : (2 : F) ≠ 0) (hc1 : 1 ≤ c) (hs : s ≤ 2 ^ μ) (h2s : 2 ^ μ ≤ 2 * s) (hℓ1 : 1 ≤ ℓ)
    (hN'_ss : S + n + m + kOut ≤ s * s) (hN_2ν : S + n + m + kOut ≤ 2 ^ (2 * μ))
    (hℓ_card : ℓ ≤ Fintype.card F) (h4 : 4 * 2 ^ (2 * μ) ≤ Fintype.card F)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (inst : BooleanCircuitSatInst n m S kOut) (wit : BooleanCircuitSatWit m S)
    (hrel : BooleanCircuitSatRel inst wit) (hc : HpCoins F ℓ c μ q) :
    (hpTree hc1 hs hN_2ν hℓ_card h4 E₀ fc inst hc).eval (fun _ ↦ PUnit.unit)
      (hpHonestP q hℓ1 hs hN'_ss hN_2ν h4 E₀ fc inst wit) Fin.elim0 = true := by
  have hℓ2_pos : 0 < ℓ * ℓ := Nat.mul_pos hℓ1 hℓ1
  rcases hc with ⟨⟨⟨β, γ⟩, lam, z, r⟩, tsC⟩
  rw [hpTree_eval]
  dsimp only
  let T' := (compileBoolCircuitPlonk F hN_2ν inst).reindex (rowPerm2D hs)
  let cols' : Fin 4 → Fin (2 ^ (2 * μ)) → F :=
    fun c y ↦ honestPlonkCols F hN_2ν inst wit c ((rowPerm2D hs).symm y)
  let Ws := hpHonestWs hs hN'_ss hN_2ν h4 inst wit β γ
  have hdm : ∀ (q' r' : ℕ), r' < ℓ * ℓ →
      (q' * (ℓ * ℓ) + r') / (ℓ * ℓ) = q' ∧ (q' * (ℓ * ℓ) + r') % (ℓ * ℓ) = r' := fun q' r' hr ↦
    ⟨by rw [mul_comm, Nat.mul_add_div hℓ2_pos, Nat.div_eq_of_lt hr, add_zero],
      by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
  have hP_ms : ∀ m' : Fin 29,
      tsExtractMs (hpHonestP q hℓ1 hs hN'_ss hN_2ν h4 E₀ fc inst wit) (hpHistR β γ lam z r)
        (hpMatRound μ) (hpMatOffset ℓ) (hpMatCausal μ) (hpMatFit ℓ c μ q) m' =
        (E₀.tensor E₀).encode (Ws m') := by
    intro m'; funext idx
    rw [tsExtractMs_apply]
    by_cases hm0 : m'.val = 0
    · have hm0' : m' = 0 := Fin.ext hm0; subst hm0'
      simp only [hpMatRound, hpMatOffset, Fin.val_zero, ↓reduceIte, hpHonestP, ↓reduceDIte]
      rw [LinearEncodableCode.padRestrict_encode]
      simp only [Ws, hpHonestWs, Fin.val_zero, ↓reduceDIte, LinearMap.coe_comp, Function.comp_apply]
      exact congrArg ((E₀.tensor E₀).encode _) (Fin.ext (zero_add idx.val))
    · by_cases hm13 : m'.val < 13
      · obtain ⟨hdiv, hmod⟩ := hdm (m'.val - 1) idx.val idx.isLt
        simp only [hpMatRound, hpMatOffset, hm0, hm13, ↓reduceIte, hpHonestP, Nat.one_ne_zero,
          ↓reduceDIte, hdiv, hmod, show m'.val - 1 < 12 by omega]
        simp only [Ws, hpHonestWs, show 1 + (m'.val - 1) ≠ 0 by omega,
          show 1 + (m'.val - 1) < 13 by omega, ↓reduceDIte, hm0, hm13]
        have hsub : (1 + (m'.val - 1) - 1) = m'.val - 1 := by omega
        simp only [hsub]
      · obtain ⟨hdiv, hmod⟩ := hdm (m'.val - 13) idx.val idx.isLt
        have h1 : (fun t : Fin 2 ↦ hpHistR β γ lam z r ⟨t.val, by omega⟩) ⟨1, by omega⟩ =
            [β, γ] := hpHistR_one β γ lam z r
        simp only [hpMatRound, hpMatOffset, hm0, hm13, ↓reduceIte, hpHonestP,
          show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte, h1, hdiv, hmod,
          show m'.val - 13 < 16 by have := m'.isLt; omega]
        have hbg0 : (([β, γ] : List F)[0]?).getD 0 = β := rfl
        have hbg1 : (([β, γ] : List F)[1]?).getD 0 = γ := rfl
        simp only [hbg0, hbg1]
        exact congrArg (fun x ↦ (E₀.tensor E₀).encode (Ws x) idx) (Fin.ext (by dsimp; omega))
  have hvals : ∀ p : Fin 77,
      hpHonestP q hℓ1 hs hN'_ss hN_2ν h4 E₀ fc inst wit
        ⟨3 + 2 * μ, by dsimp [hpTotR, hpAuxR]; omega⟩
        (hpHistR β γ lam z r) ⟨p.val, by rw [hpProofLen_V]; exact p.isLt⟩ =
      tsBilinearEval (Ws (hpMatIdx p)) (hpAVec hs r p) (hpBVec hs r p) := by
    intro p
    have h1 := hpHistR_one β γ lam z r
    have hr_dec : ∀ t : Fin (2 * μ),
        ((hpHistR β γ lam z r ⟨3 + t.val, by omega⟩)[0]?).getD 0 = r t :=
      fun t ↦ by rw [hpHistR_ge β γ lam z r t.isLt]; rfl
    simp only [hpHonestP, show 3 + 2 * μ ≠ 0 by omega, show 3 + 2 * μ ≠ 1 by omega,
      show 3 + 2 * μ ≠ 2 by omega, lt_irrefl, eq_self, ↓reduceDIte, h1, hr_dec, p.isLt]
    rfl
  have hts_ok : (tsBatchIOPTree (cur0 := 3 + 2 * μ) hc1 hs hℓ_card
        (by dsimp [hpTotR, hpAuxR]; omega) E₀ fc (hpMatRound μ) (hpMatOffset ℓ) (hpMatCausal μ)
        (hpMatFit ℓ c μ q) (hpTsFit ℓ c μ q) hpMatIdx (hpAVec hs r) (hpBVec hs r)
        (fun p ↦ hpHonestP q hℓ1 hs hN'_ss hN_2ν h4 E₀ fc inst wit
          ⟨3 + 2 * μ, by dsimp [hpTotR, hpAuxR]; omega⟩
          (hpHistR β γ lam z r) ⟨p.val, by rw [hpProofLen_V]; exact p.isLt⟩) tsC id).eval
        (fun _ ↦ PUnit.unit) (hpHonestP q hℓ1 hs hN'_ss hN_2ν h4 E₀ fc inst wit)
        (hpHistR β γ lam z r) = true := by
    refine tsBatchIOPTree_complete h2 hc1 hs hℓ1 hℓ_card (by dsimp [hpTotR, hpAuxR]; omega)
      E₀ fc (hpMatRound μ) (hpMatOffset ℓ) (hpMatCausal μ) (hpMatFit ℓ c μ q) (hpTsFit ℓ c μ q)
      Ws hpMatIdx (hpAVec hs r) (hpBVec hs r) _ hvals
      (hpHonestP q hℓ1 hs hN'_ss hN_2ν h4 E₀ fc inst wit) (hpHistR β γ lam z r) hP_ms ?_ tsC id
    intro idx ms pos hpre
    have h1 : ms ⟨1, by omega⟩ = [β, γ] := by
      simpa using (hpre ⟨1, by omega⟩).trans (hpHistR_one β γ lam z r)
    have hr_dec : ∀ t : Fin (2 * μ), ((ms ⟨3 + t.val, by omega⟩)[0]?).getD 0 = r t := fun t ↦ by
      have := (hpre ⟨3 + t.val, by omega⟩).trans (hpHistR_ge β γ lam z r t.isLt)
      rw [this]; rfl
    simp only [hpHonestP, show (3 + 2 * μ) + 1 + idx.val ≠ 0 by omega,
      show (3 + 2 * μ) + 1 + idx.val ≠ 1 by omega, show (3 + 2 * μ) + 1 + idx.val ≠ 2 by omega,
      show ¬ (3 + 2 * μ) + 1 + idx.val < 3 + 2 * μ by omega,
      show (3 + 2 * μ) + 1 + idx.val ≠ 3 + 2 * μ by omega, ↓reduceDIte, h1, hr_dec]
    have hidx_eq : (⟨(3 + 2 * μ) + 1 + idx.val - (3 + 2 * μ + 1), by
        have := idx.isLt; dsimp [hpTotR, hpAuxR] at *; omega⟩ : Fin (tsExtraRounds μ)) =
        idx := Fin.ext (by dsimp; omega)
    have hpos_lt : pos.val < tsRoundLen c μ 29 77 q
        ⟨(3 + 2 * μ) + 1 + idx.val - (3 + 2 * μ + 1), by
          have := idx.isLt; dsimp [hpTotR, hpAuxR] at *; omega⟩ := by
      rw [hidx_eq]; exact pos.isLt
    simp only [hpos_lt, ↓reduceDIte]
    have hcongr : ∀ (i₁ i₂ : Fin (tsExtraRounds μ)) (hi : i₁ = i₂)
        (ms₁ : Fin ((3 + 2 * μ) + 1 + i₁.val) → List F)
        (ms₂ : Fin ((3 + 2 * μ) + 1 + i₂.val) → List F)
        (p₁ : Fin (tsRoundLen c μ 29 77 q i₁)) (p₂ : Fin (tsRoundLen c μ 29 77 q i₂)),
        (∀ u : Fin ((3 + 2 * μ) + 1 + i₁.val), ms₁ u = ms₂ (u.cast (by rw [hi]))) →
        p₁.val = p₂.val →
        tsBatchHonestRound (cur0 := 3 + 2 * μ) (M_cnt := 29) (E_cnt := 77) (qCol := q) (qRow := q)
          hℓ1 hs E₀ fc Ws hpMatIdx (hpAVec hs r) (hpBVec hs r) i₁ ms₁ p₁ =
        tsBatchHonestRound (cur0 := 3 + 2 * μ) (M_cnt := 29) (E_cnt := 77) (qCol := q) (qRow := q)
          hℓ1 hs E₀ fc Ws hpMatIdx (hpAVec hs r) (hpBVec hs r) i₂ ms₂ p₂ := by
      rintro i₁ _ rfl ms₁ ms₂ p₁ p₂ hm hp
      have hms : ms₁ = ms₂ := funext fun u ↦ (hm u).trans (by simp)
      rw [hms, Fin.ext hp]
    exact hcongr _ idx hidx_eq _ ms _ pos (fun _ ↦ congrArg ms (Fin.ext rfl)) rfl
  have hhp_ok : hpCheckAccepts T' (hpCellId h4) β γ lam z r
      (fun k rPref j ↦ hpHonestP q hℓ1 hs hN'_ss hN_2ν h4 E₀ fc inst wit
        ⟨3 + k.val, by dsimp [hpTotR, hpAuxR]; omega⟩
        (hpHistR β γ lam z rPref) ⟨j.val, by rw [hpProofLen_H]; exact j.isLt⟩)
      (fun p ↦ hpHonestP q hℓ1 hs hN'_ss hN_2ν h4 E₀ fc inst wit
        ⟨3 + 2 * μ, by dsimp [hpTotR, hpAuxR]; omega⟩
        (hpHistR β γ lam z r) ⟨p.val, by rw [hpProofLen_V]; exact p.isLt⟩) = true := by
    rw [hpCheckAccepts_eq_plonkPolyIOPAccepts hs h2s T' (hpCellId h4) Ws β γ lam z r _ _ hvals]
    obtain ⟨hC, hL, hR⟩ := hpHonestWs_reconstruct hs h2s hN'_ss hN_2ν h4 inst wit β γ
    rw [hC, hL, hR]
    have hH_match : ∀ k : Fin (2 * μ),
        (fun j : Fin 6 ↦ hpHonestP q hℓ1 hs hN'_ss hN_2ν h4 E₀ fc inst wit
          ⟨3 + k.val, by dsimp [hpTotR, hpAuxR]; omega⟩
          (hpHistR β γ lam z (prefixVec (Nat.le_of_lt k.isLt) r))
          ⟨j.val, by rw [hpProofLen_H]; exact j.isLt⟩) =
        polySumcheckHonestH (d := 5) (hyperPlonkGatePoly β γ lam)
          (hyperPlonkTables T' (hpCellId h4) z cols' (honestGrandProdL (hpCellId h4) cols' β γ)
            (honestGrandProdR T' (hpCellId h4) cols' β γ))
          k (prefixVec (Nat.le_of_lt k.isLt) r) := fun k ↦ by
      funext j
      have h1 := hpHistR_one β γ lam z (prefixVec (Nat.le_of_lt k.isLt) r)
      have h2' := hpHistR_two β γ lam z (prefixVec (Nat.le_of_lt k.isLt) r)
      have hz_dec : ∀ i : Fin (2 * μ), (((lam :: List.ofFn z)[1 + i.val]?).getD 0) = z i :=
        fun i ↦ by
        have hadd : 1 + i.val = i.val + 1 := Nat.add_comm 1 _
        rw [hadd, List.getElem?_cons_succ, List.getElem?_ofFn]
        simp [i.isLt]
      have hrp : ∀ (t : ℕ) (ht : t < k.val),
          ((hpHistR β γ lam z (prefixVec (Nat.le_of_lt k.isLt) r)
            ⟨3 + t, by omega⟩)[0]?).getD 0 =
          prefixVec (Nat.le_of_lt k.isLt) r ⟨t, ht⟩ := fun t ht ↦ by
        rw [hpHistR_ge β γ lam z _ ht]; rfl
      simp only [hpHonestP, show 3 + k.val ≠ 0 by omega, show 3 + k.val ≠ 1 by omega,
        show 3 + k.val ≠ 2 by omega, show 3 + k.val < 3 + 2 * μ by omega, ↓reduceDIte,
        h1, h2', hz_dec, j.isLt]
      have hsc : ∀ (k₁ k₂ : Fin (2 * μ)) (hk : k₁ = k₂)
          (r₁ : Fin k₁.val → F) (r₂ : Fin k₂.val → F),
          (∀ t : Fin k₁.val, r₁ t = r₂ (t.cast (congrArg Fin.val hk))) →
          polySumcheckHonestH (d := 5) (hyperPlonkGatePoly β γ lam)
            (hyperPlonkTables T' (hpCellId h4) z cols' (honestGrandProdL (hpCellId h4) cols' β γ)
              (honestGrandProdR T' (hpCellId h4) cols' β γ)) k₁ r₁ j =
          polySumcheckHonestH (d := 5) (hyperPlonkGatePoly β γ lam)
            (hyperPlonkTables T' (hpCellId h4) z cols' (honestGrandProdL (hpCellId h4) cols' β γ)
              (honestGrandProdR T' (hpCellId h4) cols' β γ)) k₂ r₂ j := by
        rintro k₁ _ rfl r₁ r₂ hr'; congr 1; exact funext hr'
      exact hsc ⟨3 + k.val - 3, by omega⟩ k (Fin.ext (by dsimp; omega)) _ _ fun t ↦
        hrp t.val (by have := t.isLt; dsimp at this; omega)
    have hsat' : T'.Satisfied cols' := by
      rw [PlonkTable.satisfied_reindex_iff]
      simpa [cols'] using compileBoolCircuitPlonk_complete (F := F) hN_2ν inst wit hrel
    have hcomp := plonk_polyIOP_complete T' (hpCellId h4) cols' hsat' β γ lam z r
    dsimp only at hcomp; rw [plonkPolyIOPAccepts_eq] at hcomp ⊢
    rw [sumcheckVerify_congr hH_match]
    exact hcomp
  exact Bool.and_eq_true_iff.mpr ⟨hhp_ok, hts_ok⟩

private lemma hpColsFromWs_congr_lt13 {F : Type u} [Field F] {s μ : ℕ}
    (hs : s ≤ 2 ^ μ) (h2s : 2 ^ μ ≤ 2 * s)
    (W₁ W₂ : Fin 29 → Fin (s * s) → F)
    (h : ∀ m : Fin 29, m.val < 13 → W₁ m = W₂ m) :
    hpColsFromWs hs h2s W₁ = hpColsFromWs hs h2s W₂ := by
  funext c y
  by_cases hc0 : c.val = 0
  · have : c = 0 := Fin.ext hc0; subst this
    rw [hpColsFromWs_zero, hpColsFromWs_zero, h 0 (by omega)]
  · rw [hpColsFromWs_of_ne_zero hs h2s _ hc0, hpColsFromWs_of_ne_zero hs h2s _ hc0]
    congr 1; funext q₁ q₂
    exact h _ (by dsimp only; omega)

private lemma hpTree_sound_unsat {F : Type u} [Field F] [DecidableEq F]
    {n m S kOut s ℓ c μ q : ℕ} {δ : ℝ}
    (hs : s ≤ 2 ^ μ) (h2s : 2 ^ μ ≤ 2 * s) (hN'_ss : S + n + m + kOut ≤ s * s)
    (hss_2ν : s * s ≤ 2 ^ (2 * μ)) (hN_2ν : S + n + m + kOut ≤ 2 ^ (2 * μ))
    (E₀ : LinearEncodableCode F s ℓ) (inst : BooleanCircuitSatInst n m S kOut)
    (P : CausalIOPProver (hpTotR μ) (hpProofLen ℓ c μ q) (List F) F)
    (hfar0 : δ < relHammingDistSet (P 0 Fin.elim0)
      (AlgEncodedWitnessIOP.validCodewords
        (BooleanCircuitSatRel (n := n) (m := m) (S := S) (kOut := kOut))
        (encodeBoolSatWitness F (S + n + m + kOut))
        ((E₀.tensor E₀).padRestrict hN'_ss).encode inst))
    (Ws : Fin 29 → Fin (s * s) → F)
    (hW0_close : finRelHammingDist (ℓ := ℓ * ℓ) (P 0 Fin.elim0)
      ((E₀.tensor E₀).encode (Ws 0)) ≤ δ) :
    ¬ ((compileBoolCircuitPlonk F hN_2ν inst).reindex (rowPerm2D hs)).Satisfied
        (hpColsFromWs hs h2s Ws) := by
  intro hsat'
  have hsat : (compileBoolCircuitPlonk F hN_2ν inst).Satisfied
      (fun c r ↦ hpColsFromWs hs h2s Ws c (rowPerm2D hs r)) :=
    (PlonkTable.satisfied_reindex_iff _ (rowPerm2D hs) _).mp hsat'
  obtain ⟨wit, hrel, hw0⟩ := compileBoolCircuitPlonk_sound hN_2ν inst _ hsat
  have hW0_eq : Ws 0 = LinearEncodableCode.zeroPadLinear F hN'_ss
      (encodeBoolSatWitness F (S + n + m + kOut) wit) := by
    funext idx
    let r0 : Fin (2 ^ (2 * μ)) := ⟨idx.val, lt_of_lt_of_le idx.isLt hss_2ν⟩
    have h1 := hw0 r0
    have hpad := pad2D_eq_rowPerm2D_symm hs (Ws 0) (rowPerm2D hs r0)
    simp only [Equiv.symm_apply_apply, r0, idx.isLt, ↓reduceDIte] at hpad
    have hc0 : hpColsFromWs hs h2s Ws 0 (rowPerm2D hs r0) = Ws 0 idx := by
      simpa using hpad
    rw [hc0] at h1
    by_cases hNlt : idx.val < S + n + m + kOut
    · rw [LinearEncodableCode.zeroPadLinear_apply_of_lt hN'_ss _ _ hNlt]
      simpa [r0, hNlt] using h1
    · rw [LinearEncodableCode.zeroPadLinear_apply_of_ge hN'_ss _ _ hNlt]
      simpa [r0, hNlt] using h1
  have hmem : (E₀.tensor E₀).encode (Ws 0) ∈
      AlgEncodedWitnessIOP.validCodewords
        (BooleanCircuitSatRel (n := n) (m := m) (S := S) (kOut := kOut))
        (encodeBoolSatWitness F (S + n + m + kOut))
        ((E₀.tensor E₀).padRestrict hN'_ss).encode inst := by
    refine ⟨wit, hrel, ?_⟩
    rw [LinearEncodableCode.padRestrict_encode, LinearMap.coe_comp, Function.comp_apply, ← hW0_eq]
  have hle := (relHammingDistSet_le_of_mem (u := P 0 Fin.elim0) hmem).trans hW0_close
  exact not_lt.mpr hle hfar0

private lemma hpTree_sound_A2 {F : Type u} [Field F] [DecidableEq F] [Fintype F]
    {s ℓ c μ q : ℕ} [NeZero ℓ] [NeZero c] {δ₀ δ : ℝ}
    (h2 : (2 : F) ≠ 0) (hs1 : 1 ≤ s) (hℓ1 : 1 ≤ ℓ) (hc8 : 8 ≤ c) (hc1 : 1 ≤ c)
    (hs : s ≤ 2 ^ μ) (hℓ_card : ℓ ≤ Fintype.card F)
    (E₀ : LinearEncodableCode F s ℓ)
    (hδ₀ : 0 < δ₀) (hδ₀_dist : δ₀ ≤ encodingRelDist E₀.encode)
    (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀ ^ 2 / 4)
    (hq_miss : ∀ (T : Finset (Fin ℓ)), δ / 4 * (ℓ : ℝ) ≤ (T.card : ℝ) →
      (PMF.uniformOfFintype (Fin q → Fin ℓ)).toOuterMeasure {J | ∀ r : Fin q, J r ∉ T} ≤
        ENNReal.ofReal ((1 : ℝ) / 200))
    (fc : FoldableCode F c μ)
    (hfc_good : ∀ (i : ℕ) (hi : i ≤ μ) (v : Fin (2 ^ i) → F),
      v ≠ 0 → 3 * (c * 2 ^ i) ≤ 4 * hammingNorm (fc.encode i hi v))
    (P : CausalIOPProver (hpTotR μ) (hpProofLen ℓ c μ q) (List F) F)
    (M01 : Fin 13 → Fin (ℓ * ℓ) → F)
    (M2 : F × F → Fin 16 → Fin (ℓ * ℓ) → F)
    (hM01_eq : ∀ (β γ lam : F) (z r : Fin (2 * μ) → F) (m' : Fin 13),
      tsExtractMs P (hpHistR β γ lam z r) (hpMatRound μ) (hpMatOffset ℓ) (hpMatCausal μ)
        (hpMatFit ℓ c μ q) ⟨m'.val, by omega⟩ = M01 m')
    (hM2_eq : ∀ (bg : F × F) (lam : F) (z r : Fin (2 * μ) → F) (m' : Fin 16),
      tsExtractMs P (hpHistR bg.1 bg.2 lam z r) (hpMatRound μ) (hpMatOffset ℓ) (hpMatCausal μ)
        (hpMatFit ℓ c μ q) ⟨13 + m'.val, by omega⟩ = M2 bg m')
    (Ws01 : Fin 13 → Fin (s * s) → F)
    (hWs01 : ∀ m' : Fin 13, finRelHammingDist (M01 m') ((E₀.tensor E₀).encode (Ws01 m')) ≤ δ)
    (GoodTree : F × F → Prop)
    (hGood_def : ∀ bg, GoodTree bg ↔
      ∀ m' : Fin 16, ∃ W : Fin (s * s) → F,
        finRelHammingDist (M2 bg m') ((E₀.tensor E₀).encode W) ≤ δ)
    (WsAll : F × F → Fin 29 → Fin (s * s) → F)
    (hWsAll_lt13 : ∀ bg (m' : Fin 29) (hm : m'.val < 13), WsAll bg m' = Ws01 ⟨m'.val, hm⟩)
    (hWsAll_ge13 : ∀ bg, GoodTree bg → ∀ m' : Fin 16,
      finRelHammingDist (M2 bg m') ((E₀.tensor E₀).encode (WsAll bg ⟨13 + m'.val, by omega⟩)) ≤ δ)
    (V_fn : HpPlonkCoins F μ → Fin 77 → F) :
    let A₂ : Set (HpCoins F ℓ c μ q) :=
      {hc | (¬ GoodTree hc.1.1 ∨
          ∃ idx₀ : Fin 77, tsBilinearEval (WsAll hc.1.1 (hpMatIdx idx₀))
            (hpAVec hs hc.1.2.2.2 idx₀) (hpBVec hs hc.1.2.2.2 idx₀) ≠ V_fn hc.1 idx₀) ∧
        (tsBatchIOPTree (cur0 := 3 + 2 * μ) hc1 hs hℓ_card (by dsimp [hpTotR, hpAuxR]; omega)
          E₀ fc (hpMatRound μ) (hpMatOffset ℓ) (hpMatCausal μ) (hpMatFit ℓ c μ q) (hpTsFit ℓ c μ q)
          hpMatIdx (hpAVec hs hc.1.2.2.2) (hpBVec hs hc.1.2.2.2) (V_fn hc.1) hc.2 id).eval
          (fun _ ↦ PUnit.unit) P
            (hpHistR hc.1.1.1 hc.1.1.2 hc.1.2.1 hc.1.2.2.1 hc.1.2.2.2) = true}
    (PMF.uniformOfFintype (HpCoins F ℓ c μ q)).toOuterMeasure A₂ ≤
      (((μ * (ℓ + 1) + tsNumEqs 29 77 q q + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞)) + ENNReal.ofReal (2 * ((1 : ℝ) / 200)) +
        ENNReal.ofReal ((1 : ℝ) / 1000) := by
  intro A₂
  let errTs : ℝ≥0∞ :=
    (((μ * (ℓ + 1) + tsNumEqs 29 77 q q + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) /
      (Fintype.card F : ℝ≥0∞)) + ENNReal.ofReal (2 * ((1 : ℝ) / 200)) +
      ENNReal.ofReal ((1 : ℝ) / 1000)
  refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le
    (Equiv.refl (HpPlonkCoins F μ × TsCoins F ℓ c μ 29 77 q q))
    (fun _ : HpPlonkCoins F μ ↦ True) (fun z ↦ z ∈ A₂) (p_top := 0) (p_bot := errTs)
    (by simp) fun p _ ↦ ?_).trans (by rw [zero_add])
  rcases p with ⟨bg, lam, z, r⟩
  by_cases hgt : GoodTree bg
  · by_cases hbadV : ∃ idx₀ : Fin 77, tsBilinearEval (WsAll bg (hpMatIdx idx₀))
        (hpAVec hs r idx₀) (hpBVec hs r idx₀) ≠ V_fn (bg, lam, z, r) idx₀
    · have hclose29 : ∀ m' : Fin 29, finRelHammingDist
          (tsExtractMs P (hpHistR bg.1 bg.2 lam z r)
            (hpMatRound μ) (hpMatOffset ℓ) (hpMatCausal μ) (hpMatFit ℓ c μ q) m')
          ((E₀.tensor E₀).encode (WsAll bg m')) ≤ δ := fun m' ↦ by
        by_cases hm13 : m'.val < 13
        · rw [hWsAll_lt13 bg m' hm13]
          have hM := hM01_eq bg.1 bg.2 lam z r ⟨m'.val, hm13⟩
          exact (congrArg (fun u ↦ finRelHammingDist u _) hM).trans_le (hWs01 ⟨m'.val, hm13⟩)
        · have hsub13 : m' = ⟨13 + (m'.val - 13), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hsub13, hM2_eq bg lam z r ⟨m'.val - 13, by omega⟩]
          exact hWsAll_ge13 bg hgt ⟨m'.val - 13, by omega⟩
      have hts := tsBatchIOPTree_soundness h2 hs1 hℓ1 hc8 hs hℓ_card
        (by dsimp [hpTotR, hpAuxR]; omega) E₀ hδ₀ hδ₀_dist hδ_pos hδ_lt (by norm_num)
        hq_miss hq_miss fc hfc_good (hpMatRound μ) (hpMatOffset ℓ) (hpMatCausal μ)
        (hpMatFit ℓ c μ q) (hpTsFit ℓ c μ q) hpMatIdx (hpAVec hs r) (hpBVec hs r)
        (V_fn (bg, lam, z, r)) P (hpHistR bg.1 bg.2 lam z r)
        (Or.inr ⟨WsAll bg, hclose29, hbadV⟩)
      refine (MeasureTheory.measure_mono
        (s := {tsC | ((bg, lam, z, r), tsC) ∈ A₂})
        (t := {tsC | (tsBatchIOPTree (cur0 := 3 + 2 * μ) hc1 hs hℓ_card
          (by dsimp [hpTotR, hpAuxR]; omega) E₀ fc (hpMatRound μ) (hpMatOffset ℓ)
          (hpMatCausal μ) (hpMatFit ℓ c μ q) (hpTsFit ℓ c μ q) hpMatIdx (hpAVec hs r)
          (hpBVec hs r) (V_fn (bg, lam, z, r)) tsC id).eval (fun _ ↦ PUnit.unit) P
          (hpHistR bg.1 bg.2 lam z r) = true})
        (fun _ htsC ↦ htsC.2)).trans hts
    · have hemp : {tsC : TsCoins F ℓ c μ 29 77 q q | ((bg, lam, z, r), tsC) ∈ A₂} = ∅ := by
        ext tsC; simp [A₂, hgt, hbadV]
      simp [hemp]
  · have hex : ∃ m₀ : Fin 16,
        δ < relHammingDistSet (M2 bg m₀) (Set.range (E₀.tensor E₀).encode) := by
      by_contra hall; push Not at hall
      apply hgt; rw [hGood_def]; intro m'
      obtain ⟨_, ⟨W, rfl⟩, hW⟩ := exists_mem_relHammingDistSet_eq (u := M2 bg m')
        (S := Set.range (E₀.tensor E₀).encode) ⟨_, ⟨0, rfl⟩⟩
      exact ⟨W, hW.trans_le (hall m')⟩
    obtain ⟨m₀, hm₀⟩ := hex
    have hts := tsBatchIOPTree_soundness h2 hs1 hℓ1 hc8 hs hℓ_card
      (by dsimp [hpTotR, hpAuxR]; omega) E₀ hδ₀ hδ₀_dist hδ_pos hδ_lt (by norm_num)
      hq_miss hq_miss fc hfc_good (hpMatRound μ) (hpMatOffset ℓ) (hpMatCausal μ)
      (hpMatFit ℓ c μ q) (hpTsFit ℓ c μ q) hpMatIdx (hpAVec hs r) (hpBVec hs r)
      (V_fn (bg, lam, z, r)) P (hpHistR bg.1 bg.2 lam z r)
      (Or.inl ⟨⟨13 + m₀.val, by omega⟩, by rw [hM2_eq]; exact hm₀⟩)
    refine (MeasureTheory.measure_mono
      (s := {tsC | ((bg, lam, z, r), tsC) ∈ A₂})
      (t := {tsC | (tsBatchIOPTree (cur0 := 3 + 2 * μ) hc1 hs hℓ_card
        (by dsimp [hpTotR, hpAuxR]; omega) E₀ fc (hpMatRound μ) (hpMatOffset ℓ)
        (hpMatCausal μ) (hpMatFit ℓ c μ q) (hpTsFit ℓ c μ q) hpMatIdx (hpAVec hs r)
        (hpBVec hs r) (V_fn (bg, lam, z, r)) tsC id).eval (fun _ ↦ PUnit.unit) P
        (hpHistR bg.1 bg.2 lam z r) = true})
      (fun _ htsC ↦ htsC.2)).trans hts

/-- Soundness bound for `hpTree` against any causal prover `P` whose round-`0` commitment is
`δ`-far from every valid encoded witness of `inst`. -/
theorem hpTree_sound {F : Type u} [Field F] [DecidableEq F] [Fintype F]
    {n m S kOut s ℓ c μ q : ℕ} [NeZero ℓ] [NeZero c] {δ₀ δ : ℝ}
    (h2 : (2 : F) ≠ 0) (hs1 : 1 ≤ s) (hℓ1 : 1 ≤ ℓ) (hc8 : 8 ≤ c) (hc1 : 1 ≤ c)
    (hs : s ≤ 2 ^ μ) (h2s : 2 ^ μ ≤ 2 * s) (hN'_ss : S + n + m + kOut ≤ s * s)
    (hss_2ν : s * s ≤ 2 ^ (2 * μ)) (hN_2ν : S + n + m + kOut ≤ 2 ^ (2 * μ))
    (hℓ_card : ℓ ≤ Fintype.card F) (h4 : 4 * 2 ^ (2 * μ) ≤ Fintype.card F)
    (E₀ : LinearEncodableCode F s ℓ)
    (hδ₀ : 0 < δ₀) (hδ₀_dist : δ₀ ≤ encodingRelDist E₀.encode)
    (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀ ^ 2 / 4)
    (hq_miss : ∀ (T : Finset (Fin ℓ)), δ / 4 * (ℓ : ℝ) ≤ (T.card : ℝ) →
      (PMF.uniformOfFintype (Fin q → Fin ℓ)).toOuterMeasure {J | ∀ r : Fin q, J r ∉ T} ≤
        ENNReal.ofReal ((1 : ℝ) / 200))
    (fc : FoldableCode F c μ)
    (hfc_good : ∀ (i : ℕ) (hi : i ≤ μ) (v : Fin (2 ^ i) → F),
      v ≠ 0 → 3 * (c * 2 ^ i) ≤ 4 * hammingNorm (fc.encode i hi v))
    (inst : BooleanCircuitSatInst n m S kOut)
    (P : CausalIOPProver (hpTotR μ) (hpProofLen ℓ c μ q) (List F) F)
    (hfar0 : δ < relHammingDistSet (P 0 Fin.elim0)
      (AlgEncodedWitnessIOP.validCodewords
        (BooleanCircuitSatRel (n := n) (m := m) (S := S) (kOut := kOut))
        (encodeBoolSatWitness F (S + n + m + kOut))
        ((E₀.tensor E₀).padRestrict hN'_ss).encode inst)) :
    (PMF.uniformOfFintype (HpCoins F ℓ c μ q)).toOuterMeasure
        {hc | (hpTree hc1 hs hN_2ν hℓ_card h4 E₀ fc inst hc).eval (fun _ ↦ PUnit.unit) P
          Fin.elim0 = true} ≤
      (((8 * 2 ^ (2 * μ) + 6 * (2 * μ) + 7 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
      ((((μ * (ℓ + 1) + tsNumEqs 29 77 q q + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞)) + ENNReal.ofReal (2 * ((1 : ℝ) / 200)) +
        ENNReal.ofReal ((1 : ℝ) / 1000)) := by
  let T' := (compileBoolCircuitPlonk F hN_2ν inst).reindex (rowPerm2D hs)
  let errTs : ℝ≥0∞ :=
    (((μ * (ℓ + 1) + tsNumEqs 29 77 q q + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) /
      (Fintype.card F : ℝ≥0∞)) + ENNReal.ofReal (2 * ((1 : ℝ) / 200)) +
      ENNReal.ofReal ((1 : ℝ) / 1000)
  let errPlonk : ℝ≥0∞ :=
    ((8 * 2 ^ (2 * μ) + 6 * (2 * μ) + 7 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
  let M01 (m' : Fin 13) : Fin (ℓ * ℓ) → F :=
    if m'.val = 0 then P 0 Fin.elim0
    else fun idx ↦ P ⟨1, by dsimp [hpTotR, hpAuxR]; omega⟩ hpHist1
      ⟨(m'.val - 1) * (ℓ * ℓ) + idx.val, by
        rw [hpProofLen_1]
        have hle : (m'.val - 1) + 1 ≤ 12 := by omega
        have hmul := Nat.mul_le_mul_right (ℓ * ℓ) hle
        have hlt := idx.isLt; simp only [Nat.add_mul, one_mul] at hmul; omega⟩
  have hP_eq : ∀ (r₁ r₂ : Fin (hpTotR μ)) (hr : r₁ = r₂)
      (ms₁ : Fin r₁.val → List F) (ms₂ : Fin r₂.val → List F)
      (p₁ : Fin (hpProofLen ℓ c μ q r₁)) (p₂ : Fin (hpProofLen ℓ c μ q r₂)),
      (∀ u : Fin r₂.val, ms₁ (u.cast (congrArg Fin.val hr.symm)) = ms₂ u) →
      p₁.val = p₂.val → P r₁ ms₁ p₁ = P r₂ ms₂ p₂ := by
    rintro r₁ _ rfl ms₁ ms₂ p₁ p₂ hms hp
    have hms' : ms₁ = ms₂ := funext fun u ↦ by simpa using hms u
    rw [hms', Fin.ext hp]
  have hM01_eq : ∀ (β γ lam : F) (z r : Fin (2 * μ) → F) (m' : Fin 13),
      tsExtractMs P (hpHistR β γ lam z r) (hpMatRound μ) (hpMatOffset ℓ) (hpMatCausal μ)
        (hpMatFit ℓ c μ q) ⟨m'.val, by omega⟩ = M01 m' := fun β γ lam z r m' ↦ by
    funext idx; rw [tsExtractMs_apply]; dsimp only [M01]
    by_cases hm0 : m'.val = 0
    · simp only [hm0, ↓reduceIte]
      exact hP_eq _ 0 (Fin.ext (by simp [hpMatRound, hm0])) _ _ _ _ (fun u ↦ u.elim0)
        (by simp [hpMatOffset])
    · simp only [hm0, ↓reduceIte]
      refine hP_eq _ ⟨1, by dsimp [hpTotR, hpAuxR]; omega⟩
        (Fin.ext (by simp [hpMatRound, hm0, m'.isLt])) _ _ _ _ (fun u ↦ ?_)
        (by simp [hpMatOffset, hm0, m'.isLt])
      fin_cases u; exact hpHistR_zero β γ lam z r
  let M2 (bg : F × F) (m' : Fin 16) : Fin (ℓ * ℓ) → F :=
    fun idx ↦ P ⟨2, by dsimp [hpTotR, hpAuxR]; omega⟩ (hpHist2 bg.1 bg.2)
      ⟨m'.val * (ℓ * ℓ) + idx.val, by
        rw [hpProofLen_2]
        have hle : m'.val + 1 ≤ 16 := m'.isLt
        have hmul := Nat.mul_le_mul_right (ℓ * ℓ) hle
        have hlt := idx.isLt; simp only [Nat.add_mul, one_mul] at hmul; omega⟩
  have hM2_eq : ∀ (bg : F × F) (lam : F) (z r : Fin (2 * μ) → F) (m' : Fin 16),
      tsExtractMs P (hpHistR bg.1 bg.2 lam z r) (hpMatRound μ) (hpMatOffset ℓ) (hpMatCausal μ)
        (hpMatFit ℓ c μ q) ⟨13 + m'.val, by omega⟩ = M2 bg m' := fun bg lam z r m' ↦ by
    funext idx; rw [tsExtractMs_apply]; dsimp only [M2]
    refine hP_eq _ ⟨2, by dsimp [hpTotR, hpAuxR]; omega⟩
      (Fin.ext (by simp [hpMatRound, show ¬ 13 + m'.val < 13 by omega])) _ _ _ _ (fun u ↦ ?_)
      (by simp [hpMatOffset, show ¬ 13 + m'.val < 13 by omega])
    fin_cases u
    · exact hpHistR_zero bg.1 bg.2 lam z r
    · exact hpHistR_one bg.1 bg.2 lam z r
  by_cases hfar01 : ∃ m₀ : Fin 13,
      δ < relHammingDistSet (M01 m₀) (Set.range (E₀.tensor E₀).encode)
  · obtain ⟨m₀, hm₀⟩ := hfar01
    refine ((Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le
      (Equiv.refl (HpPlonkCoins F μ × TsCoins F ℓ c μ 29 77 q q))
      (fun _ : HpPlonkCoins F μ ↦ True)
      (fun hc ↦ (hpTree hc1 hs hN_2ν hℓ_card h4 E₀ fc inst hc).eval (fun _ ↦ PUnit.unit) P
        Fin.elim0 = true)
      (p_top := 0) (p_bot := errTs) (by simp) fun p _ ↦ ?_).trans
      (by rw [zero_add])).trans (le_add_of_nonneg_left zero_le)
    rcases p with ⟨⟨β, γ⟩, lam, z, r⟩
    have hts := tsBatchIOPTree_soundness h2 hs1 hℓ1 hc8 hs hℓ_card
      (by dsimp [hpTotR, hpAuxR]; omega) E₀ hδ₀ hδ₀_dist hδ_pos hδ_lt (by norm_num) hq_miss
      hq_miss fc hfc_good (hpMatRound μ) (hpMatOffset ℓ) (hpMatCausal μ) (hpMatFit ℓ c μ q)
      (hpTsFit ℓ c μ q) hpMatIdx (hpAVec hs r) (hpBVec hs r)
      (fun p' ↦ P ⟨3 + 2 * μ, by dsimp [hpTotR, hpAuxR]; omega⟩ (hpHistR β γ lam z r)
        ⟨p'.val, by rw [hpProofLen_V]; exact p'.isLt⟩) P (hpHistR β γ lam z r)
      (Or.inl ⟨⟨m₀.val, by omega⟩, by rw [hM01_eq]; exact hm₀⟩)
    refine (MeasureTheory.measure_mono ?_).trans hts
    intro tsC htsC
    simp only [Set.mem_ofPred_eq, Equiv.refl_symm, Equiv.refl_apply, hpTree_eval,
      Bool.and_eq_true] at htsC ⊢
    exact htsC.2
  · push Not at hfar01
    have hclose01 : ∀ m' : Fin 13, ∃ W : Fin (s * s) → F,
        finRelHammingDist (M01 m') ((E₀.tensor E₀).encode W) ≤ δ := fun m' ↦ by
      obtain ⟨_, ⟨W, rfl⟩, hW⟩ := exists_mem_relHammingDistSet_eq (u := M01 m')
        (S := Set.range (E₀.tensor E₀).encode) ⟨_, ⟨0, rfl⟩⟩
      exact ⟨W, hW.trans_le (hfar01 m')⟩
    choose Ws01 hWs01 using hclose01
    let GoodTree (bg : F × F) : Prop :=
      ∀ m' : Fin 16, ∃ W : Fin (s * s) → F,
        finRelHammingDist (M2 bg m') ((E₀.tensor E₀).encode W) ≤ δ
    let WsAll (bg : F × F) : Fin 29 → Fin (s * s) → F := fun m' ↦
      if hm : m'.val < 13 then Ws01 ⟨m'.val, hm⟩
      else if hgt : GoodTree bg then Classical.choose (hgt ⟨m'.val - 13, by omega⟩)
      else 0
    have hCols_eq : ∀ bg : F × F,
        hpColsFromWs hs h2s (WsAll bg) = hpColsFromWs hs h2s (WsAll (0, 0)) := fun bg ↦
      hpColsFromWs_congr_lt13 hs h2s _ _ fun m' hm ↦ by simp [WsAll, hm]
    let cols' := hpColsFromWs hs h2s (WsAll (0, 0))
    have hunsat : ¬ T'.Satisfied cols' :=
      hpTree_sound_unsat hs h2s hN'_ss hss_2ν hN_2ν E₀ inst P hfar0 (WsAll (0, 0))
        (by
          have h0 : WsAll (0, 0) 0 = Ws01 0 := by simp [WsAll]
          have hM0 : M01 0 = P 0 Fin.elim0 := by simp only [M01, Fin.val_zero, ↓reduceIte]; rfl
          rw [h0, ← hM0]; exact hWs01 0)
    let TL_fn (bg : F × F) := hpTreeFromWs hs h2s (WsAll bg) 0
    let TR_fn (bg : F × F) := hpTreeFromWs hs h2s (WsAll bg) 1
    let H_fn (bg : F × F) (lam : F) (z : Fin (2 * μ) → F) (k : Fin (2 * μ))
        (rPref : Fin k.val → F) (j : Fin 6) : F :=
      P ⟨3 + k.val, by dsimp [hpTotR, hpAuxR]; omega⟩ (hpHistR bg.1 bg.2 lam z rPref)
        ⟨j.val, by rw [hpProofLen_H]; exact j.isLt⟩
    let V_fn (p : HpPlonkCoins F μ) (idx : Fin 77) : F :=
      P ⟨3 + 2 * μ, by dsimp [hpTotR, hpAuxR]; omega⟩
        (hpHistR p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) ⟨idx.val, by rw [hpProofLen_V]; exact idx.isLt⟩
    let A₁ : Set (HpCoins F ℓ c μ q) :=
      {hc | plonkPolyIOPAccepts T' (hpCellId h4) cols' (TL_fn hc.1.1) (TR_fn hc.1.1)
        hc.1.1.1 hc.1.1.2 hc.1.2.1 hc.1.2.2.1 hc.1.2.2.2
        (H_fn hc.1.1 hc.1.2.1 hc.1.2.2.1) = true}
    let A₂ : Set (HpCoins F ℓ c μ q) :=
      {hc | (¬ GoodTree hc.1.1 ∨
          ∃ idx₀ : Fin 77, tsBilinearEval (WsAll hc.1.1 (hpMatIdx idx₀))
            (hpAVec hs hc.1.2.2.2 idx₀) (hpBVec hs hc.1.2.2.2 idx₀) ≠ V_fn hc.1 idx₀) ∧
        (tsBatchIOPTree (cur0 := 3 + 2 * μ) hc1 hs hℓ_card (by dsimp [hpTotR, hpAuxR]; omega)
          E₀ fc (hpMatRound μ) (hpMatOffset ℓ) (hpMatCausal μ) (hpMatFit ℓ c μ q) (hpTsFit ℓ c μ q)
          hpMatIdx (hpAVec hs hc.1.2.2.2) (hpBVec hs hc.1.2.2.2) (V_fn hc.1) hc.2 id).eval
          (fun _ ↦ PUnit.unit) P
            (hpHistR hc.1.1.1 hc.1.1.2 hc.1.2.1 hc.1.2.2.1 hc.1.2.2.2) = true}
    have hsub : {hc : HpCoins F ℓ c μ q |
        (hpTree hc1 hs hN_2ν hℓ_card h4 E₀ fc inst hc).eval (fun _ ↦ PUnit.unit) P Fin.elim0 =
          true} ⊆ A₁ ∪ A₂ := by
      intro hc hhc
      simp only [Set.mem_ofPred_eq, hpTree_eval, Bool.and_eq_true] at hhc
      by_cases hgt : GoodTree hc.1.1
      · by_cases hallV : ∀ idx : Fin 77,
            V_fn hc.1 idx = tsBilinearEval (WsAll hc.1.1 (hpMatIdx idx))
              (hpAVec hs hc.1.2.2.2 idx) (hpBVec hs hc.1.2.2.2 idx)
        · left
          have hEq := hpCheckAccepts_eq_plonkPolyIOPAccepts hs h2s T' (hpCellId h4) (WsAll hc.1.1)
            hc.1.1.1 hc.1.1.2 hc.1.2.1 hc.1.2.2.1 hc.1.2.2.2
            (H_fn hc.1.1 hc.1.2.1 hc.1.2.2.1) (V_fn hc.1) hallV
          rw [hCols_eq hc.1.1] at hEq
          exact hEq.symm.trans hhc.1
        · right
          push Not at hallV
          obtain ⟨idx₀, hidx₀⟩ := hallV
          exact ⟨Or.inr ⟨idx₀, hidx₀.symm⟩, hhc.2⟩
      · right; exact ⟨Or.inl hgt, hhc.2⟩
    have hA₁ : (PMF.uniformOfFintype (HpCoins F ℓ c μ q)).toOuterMeasure A₁ ≤ errPlonk := by
      refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le
        (Equiv.refl (HpPlonkCoins F μ × TsCoins F ℓ c μ 29 77 q q))
        (fun p : HpPlonkCoins F μ ↦ ¬ plonkPolyIOPAccepts T' (hpCellId h4) cols' (TL_fn p.1)
          (TR_fn p.1) p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 (H_fn p.1 p.2.1 p.2.2.1) = true)
        (fun z ↦ z ∈ A₁) (p_top := errPlonk) (p_bot := 0) ?_ ?_).trans (by rw [add_zero])
      · simpa only [not_not] using plonk_polyIOP_soundness T' (hpCellId h4) (hpCellId_inj h4)
          cols' hunsat TL_fn TR_fn H_fn
      · intro p hp
        have hemp : {tsC : TsCoins F ℓ c μ 29 77 q q | (p, tsC) ∈ A₁} = ∅ := by
          ext tsC; simp [A₁, hp]
        simp [hemp]
    have hA₂ : (PMF.uniformOfFintype (HpCoins F ℓ c μ q)).toOuterMeasure A₂ ≤ errTs :=
      hpTree_sound_A2 h2 hs1 hℓ1 hc8 hc1 hs hℓ_card E₀ hδ₀ hδ₀_dist hδ_pos hδ_lt hq_miss fc
        hfc_good P M01 M2 hM01_eq hM2_eq Ws01 hWs01 GoodTree (fun _ ↦ Iff.rfl) WsAll
        (fun _ _ hm ↦ by simp [WsAll, hm])
        (fun bg hgt m' ↦ by
          simpa [WsAll, hgt] using Classical.choose_spec (hgt m'))
        V_fn
    exact ((MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le A₁ A₂)).trans
      (add_le_add hA₁ hA₂)

/-- Batch, symbol-query, and verifier-message bounds for `hpTree`. -/
theorem hpTree_queries {F : Type u} [Field F] [DecidableEq F] [Fintype F]
    {n m S kOut s ℓ c μ q N' cParam : ℕ}
    (hc1 : 1 ≤ c) (hc_eq : c = 8 * (μ + 1)) (hs : s ≤ 2 ^ μ)
    (hN_2ν : S + n + m + kOut ≤ 2 ^ (2 * μ)) (hℓ_card : ℓ ≤ Fintype.card F)
    (h4 : 4 * 2 ^ (2 * μ) ≤ Fintype.card F)
    (hμ_log : μ ≤ 3 * (Nat.log 2 N' + 1))
    (hcP : 29 * q * q + 160 * tsNumVecs 29 77 q + 800 + 2 * q ≤ cParam)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (inst : BooleanCircuitSatInst n m S kOut) (hc : HpCoins F ℓ c μ q)
    (P : CausalIOPProver (hpTotR μ) (hpProofLen ℓ c μ q) (List F) F) :
    (hpTree hc1 hs hN_2ν hℓ_card h4 E₀ fc inst hc).batchesMade (fun _ ↦ PUnit.unit) P Fin.elim0 ≤
      cParam * (Nat.log 2 N' + 1) ∧
    (hpTree hc1 hs hN_2ν hℓ_card h4 E₀ fc inst hc).proofQueriesMade (fun _ ↦ PUnit.unit) P
      Fin.elim0 ≤ cParam * (Nat.log 2 N' + 1) ∧
    (hpTree hc1 hs hN_2ν hℓ_card h4 E₀ fc inst hc).verMsgCostMade List.length (fun _ ↦ PUnit.unit) P
      Fin.elim0 ≤ cParam * (Nat.log 2 N' + 1) := by
  rcases hc with ⟨⟨⟨β, γ⟩, lam, z, r⟩, tsC⟩
  have hL1 : 1 ≤ Nat.log 2 N' + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [hpTree, IOPTree.batchesMade_sendMsg, batchesMade_sendScalars,
      IOPTree.batchesMade_queryProofBatch, tsBatchIOPTree_batchesMade]
    have h2 : 2 ≤ cParam := by omega
    have hmul := Nat.mul_le_mul h2 hL1
    simpa using hmul
  · simp only [hpTree, IOPTree.proofQueriesMade_sendMsg, proofQueriesMade_sendScalars,
      IOPTree.proofQueriesMade_queryProofBatch]
    refine (Nat.add_le_add_left (tsBatchIOPTree_proofQueriesMade (cur0 := 3 + 2 * μ) hc1 hs hℓ_card
      (by dsimp [hpTotR, hpAuxR]; omega) E₀ fc (hpMatRound μ) (hpMatOffset ℓ) (hpMatCausal μ)
      (hpMatFit ℓ c μ q) (hpTsFit ℓ c μ q) hpMatIdx (hpAVec hs r) (hpBVec hs r)
      _ tsC _ P _) _).trans ?_
    have hif : (if 0 < μ then 128 else c) ≤ 128 := by split_ifs <;> omega
    have h1 : (if 0 < μ then 128 else c) * tsNumVecs 29 77 q ≤ 128 * tsNumVecs 29 77 q :=
      Nat.mul_le_mul_right _ hif
    have haddr := hpAddrs_len ℓ c μ q
    have hL : (hpAddrs ℓ c μ q).length + (29 * q * q + 6 * μ + tsNumVecs 29 77 q +
          (if 0 < μ then 128 else c) * tsNumVecs 29 77 q + 192 * μ + c) ≤
        (29 * q * q + 160 * tsNumVecs 29 77 q + 800 + 2 * q) * (Nat.log 2 N' + 1) := by
      have hq4 : 29 * q * q ≤ 29 * q * q * (Nat.log 2 N' + 1) := Nat.le_mul_of_pos_right _ hL1
      have hR4 : 129 * tsNumVecs 29 77 q ≤ 160 * tsNumVecs 29 77 q * (Nat.log 2 N' + 1) :=
        calc 129 * tsNumVecs 29 77 q ≤ 160 * tsNumVecs 29 77 q := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 160 * tsNumVecs 29 77 q * (Nat.log 2 N' + 1) := Nat.le_mul_of_pos_right _ hL1
      have hμ_part : 218 * μ + 85 ≤ 800 * (Nat.log 2 N' + 1) := by omega
      have h2q : 0 ≤ 2 * q * (Nat.log 2 N' + 1) := Nat.zero_le _
      calc (hpAddrs ℓ c μ q).length + (29 * q * q + 6 * μ + tsNumVecs 29 77 q +
              (if 0 < μ then 128 else c) * tsNumVecs 29 77 q + 192 * μ + c)
          ≤ 29 * q * q + 129 * tsNumVecs 29 77 q + (218 * μ + 85) := by omega
        _ ≤ 29 * q * q * (Nat.log 2 N' + 1) + 160 * tsNumVecs 29 77 q * (Nat.log 2 N' + 1) +
              800 * (Nat.log 2 N' + 1) + 2 * q * (Nat.log 2 N' + 1) := by omega
        _ = (29 * q * q + 160 * tsNumVecs 29 77 q + 800 + 2 * q) * (Nat.log 2 N' + 1) := by ring
    exact hL.trans (Nat.mul_le_mul_right _ hcP)
  · simp only [hpTree, IOPTree.verMsgCostMade_sendMsg, verMsgCostMade_sendScalars,
      IOPTree.verMsgCostMade_queryProofBatch, tsBatchIOPTree_verMsgCostMade,
      List.length_nil, List.length_cons, List.length_ofFn]
    have hq4 : q * q ≤ 29 * q * q * (Nat.log 2 N' + 1) :=
      calc q * q ≤ 29 * q * q := by nlinarith
        _ ≤ 29 * q * q * (Nat.log 2 N' + 1) := Nat.le_mul_of_pos_right _ hL1
    have hR4 : tsNumVecs 29 77 q ≤ 160 * tsNumVecs 29 77 q * (Nat.log 2 N' + 1) :=
      calc tsNumVecs 29 77 q ≤ 160 * tsNumVecs 29 77 q := by omega
        _ ≤ 160 * tsNumVecs 29 77 q * (Nat.log 2 N' + 1) := Nat.le_mul_of_pos_right _ hL1
    have hq1' : q ≤ 2 * q * (Nat.log 2 N' + 1) :=
      calc q ≤ 2 * q := by omega
        _ ≤ 2 * q * (Nat.log 2 N' + 1) := Nat.le_mul_of_pos_right _ hL1
    have hμ_part : 7 * μ + 4 ≤ 800 * (Nat.log 2 N' + 1) := by omega
    have hsum_m : 0 + (2 + (2 * μ + 1 + (2 * μ + (3 * μ + q + 1 + q * q + tsNumVecs 29 77 q)))) ≤
        (29 * q * q + 160 * tsNumVecs 29 77 q + 800 + 2 * q) * (Nat.log 2 N' + 1) := by
      calc 0 + (2 + (2 * μ + 1 + (2 * μ + (3 * μ + q + 1 + q * q + tsNumVecs 29 77 q))))
          = q * q + tsNumVecs 29 77 q + (7 * μ + 4) + q := by ring
        _ ≤ 29 * q * q * (Nat.log 2 N' + 1) + 160 * tsNumVecs 29 77 q * (Nat.log 2 N' + 1) +
            800 * (Nat.log 2 N' + 1) + 2 * q * (Nat.log 2 N' + 1) := by omega
        _ = (29 * q * q + 160 * tsNumVecs 29 77 q + 800 + 2 * q) * (Nat.log 2 N' + 1) := by ring
    exact hsum_m.trans (Nat.mul_le_mul_right _ hcP)

end PaperLib.Complexity
