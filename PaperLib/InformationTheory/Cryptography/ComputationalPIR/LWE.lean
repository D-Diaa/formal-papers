/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Computational.LWE.Decoding
public import CslibFrontier.Crypto.Computational.LWE.KeyGen
public import CslibFrontier.Crypto.Protocols.PIR.Block
public import CslibFrontier.Crypto.Protocols.PIR.Interactive
public import CslibFrontier.Crypto.Protocols.PIR.SingleServer
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Crypto.Game
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LWE / SimplePIR Single-Server Computational PIR

Single-server computational Private Information Retrieval (cPIR) from the Decision Learning With
Errors (`DecisionLWE`) assumption over power-of-two moduli `2 ^ w`, following the SimplePIR matrix
construction of Henzinger, Hong, Corrigan-Gibbs, Meiklejohn, and Vaikuntanathan (USENIX Security
2023), built on the Regev (JACM 2009) LWE assumption and the 2D matrix paradigm of Kushilevitz and
Ostrovsky (FOCS 1997).

## Main definitions

* `lweBlockScale`, `lweDecodeBlock`: block scaling factor `2 ^ (w - B) : ZMod (2 ^ w)` and rounding
  decoder modulo `2 ^ B` (guarded against `ℕ` subtraction underflow when `w ≤ B`).
* `lweBlockMatrixCPIR`: stateless one-round 2D `r × c` block-matrix LWE cPIR over `Fin (2 ^ B)`
  entries with centered-binomial noise parameter `η`.
* `lweBitMatrixCPIR`: bit-entry (`Bool`) specialization obtained from `lweBlockMatrixCPIR` at
  `B = 1` via `SingleServerCPIR.comap`.
* `addScaleToCol0`: total word-level column-0 shift adding `2 ^ (w - B) mod 2 ^ w` to entry
  `(j, 0)` of a row-major fixed-width binary matrix word.
* `simplePIRHint`, `simplePIROnlineQuery`, `simplePIROnlineAnswer`, `simplePIROnlineReconstruct`:
  the offline-hint SimplePIR preprocessing split (`H = D * A` offline, `c * w` upload and `r * w`
  download online, independent of the LWE dimension `n`).

## Main results

* `lweDecodeBlock_eq_of_error`: exact rounding recovery of `m < 2 ^ B` under
  `2 ^ (B + 1) * err.natAbs < 2 ^ w`, including wrap-around at `m = 0, err < 0`.
* `lweDecodeBlock_one_eq_decodeResidue`: at `B = 1` and `1 < w`, `lweDecodeBlock` agrees with
  upstream `LWE.decodeResidue` on all canonical residues (including quarter-boundary ties).
* `computableInPolyTime_lweDecodeBlock`, `computableInPolyTime_addScaleToCol0`: uniform
  polynomial-time certificates.
* `isCorrect_lweBlockMatrixCPIR`, `isCorrect_lweBitMatrixCPIR`: zero-error correctness under the
  deterministic centered-binomial support bound.
* `map_addScaleToCol0_uniformEnsemble`: translation invariance of uniform encoded matrices under
  column-0 scaling shifts.
* `decisionLWE_chosenIndexPrivate`: generic two-hop reduction from `DecisionLWE` to adaptive
  chosen-index privacy.
* `isChosenIndexPrivate_lweBlockMatrixCPIR`, `isCompPrivate_lweBlockMatrixCPIR`,
  `isChosenIndexPrivate_lweBitMatrixCPIR`, `isCompPrivate_lweBitMatrixCPIR`: adaptive chosen-index
  and static query privacy from `DecisionLWE`.
* `hasCommBound_lweBlockMatrixCPIR`, `hasCommBound_lweBitMatrixCPIR`: exact unframed one-round wire
  bound `(c + r) * (n κ + 1) * w κ`.
* `lweBlockComm_lt_itpir_communication`, `lweBlockComm_lt_interactive_itpir_depth`,
  `lweBlockComm_lt_block_itpir_communication`, `lweBlockComm_lt_interactive_block_itpir_depth`:
  concrete separations against one-round and interactive bit/block single-server IT-PIR lower
  bounds.
* `simplePIROnline_correct`, `simplePIROnline_comm_eq`, `simplePIRHint_comm_eq`,
  `simplePIROnline_beats_itpir`: correctness, exact `(r + c) * w` online wire communication
  (independent of `n`), and IT-PIR separation for SimplePIR with an offline hint.

## Scope and modeling boundaries

* **Modulus and noise law**: Inherits upstream `Cslib.Crypto.DecisionLWE` at power-of-two modulus
  `2 ^ w κ` with independent centered-binomial noise `LWE.noiseLaw (w κ) (η κ)`, giving
  deterministic coordinatewise error bound `|e_k| ≤ η κ` and hence zero-error correctness.
* **Stateless vs. offline-hint models**: `lweBlockMatrixCPIR` includes the fresh public matrix `A`
  in every one-round query (total wire `(c + r) * (n κ + 1) * w κ` bits), fitting
  `SingleServerCPIR`; the SimplePIR preprocessing split separates the query-independent hint
  `H = D * A` (`r * n * w` bits) from the `(r + c) * w`-bit online phase.
* **Growing families**: Asymptotic families with growing matrix dimensions and honest-party
  efficiency (`SingleServerCPIRFamily.IsEfficient`) live in `ComputationalPIR.LWEFamily`.

## References

* A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan,
  *One Server for the Price of Two: Simple and Fast Single-Server Private Information Retrieval*,
  32nd USENIX Security Symposium (USENIX Security 2023), pp. 3889–3905.
* O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*,
  Journal of the ACM 56(6) (2009), Article 34, pp. 1–40, doi:10.1145/1568318.1568324.
* E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*, Proceedings of the 38th Annual Symposium on
  Foundations of Computer Science (FOCS 1997), pp. 364–373, doi:10.1109/SFCS.1997.646125.
* B. Chor, E. Kushilevitz, O. Goldreich, and M. Sudan, *Private information retrieval*,
  Journal of the ACM 45(6) (1998), 965–982, doi:10.1145/293347.293350.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ComputationalPIR

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal

/-! ### 1. Block Scaling and Rounding Decoder -/

/-- Scaling factor `Δ = 2 ^ (w - B)` in `ZMod (2 ^ w)` for encoding `B`-bit blocks inside a
`w`-bit power-of-two residue ring. Totalized to `1` when `w ≤ B`. -/
@[expose] def lweBlockScale (w B : ℕ) : ZMod (2 ^ w) :=
  (2 ^ (w - B) : ZMod (2 ^ w))

/-- Rounding decoder for `B`-bit blocks scaled by `2 ^ (w - B)` modulo `2 ^ w`: adds half a step
`2 ^ (w - B - 1)`, divides by `2 ^ (w - B)`, and reduces modulo `2 ^ B` when `B < w`; guards `ℕ`
subtraction underflow at `w ≤ B` by returning `val % 2 ^ B`. -/
@[expose] def lweDecodeBlock (w B val : ℕ) : ℕ :=
  if B < w then ((val + 2 ^ (w - B - 1)) / 2 ^ (w - B)) % 2 ^ B else val % 2 ^ B

/-- `lweDecodeBlock w B val` always lies in `[0, 2 ^ B)`. -/
theorem lweDecodeBlock_lt (w B val : ℕ) : lweDecodeBlock w B val < 2 ^ B := by
  unfold lweDecodeBlock
  split_ifs <;> exact Nat.mod_lt _ (Nat.two_pow_pos B)

/-- Exact natural division from tight lower and upper multiples. -/
private theorem nat_div_eq_of_bounds {a b q : ℕ} (hb : 0 < b) (hlo : q * b ≤ a)
    (hhi : a < (q + 1) * b) : a / b = q :=
  le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr hhi))
    ((Nat.le_div_iff_mul_le hb).mpr hlo)

/-- Exact block rounding recovery: for `B < w`, `m < 2 ^ B`, and additive integer error `err`
satisfying `2 ^ (B + 1) * err.natAbs < 2 ^ w`, `lweDecodeBlock` recovers `m` from the canonical
residue of `m * 2 ^ (w - B) + err` modulo `2 ^ w` (including wrap-around at `m = 0, err < 0`). -/
theorem lweDecodeBlock_eq_of_error {w B m : ℕ} {err : ℤ} (hBw : B < w) (hm : m < 2 ^ B)
    (herr : 2 ^ (B + 1) * err.natAbs < 2 ^ w) :
    lweDecodeBlock w B (((m : ℤ) * 2 ^ (w - B) + err : ZMod (2 ^ w)).val) = m := by
  set k := w - B - 1
  have hsub : w - B = k + 1 := by omega
  have hw : w = B + 1 + k := by omega
  have hpow_w : 2 ^ w = 2 ^ (B + 1) * 2 ^ k := by rw [hw, pow_add]
  have hpow_step : 2 ^ (w - B) = 2 * 2 ^ k := by rw [hsub, pow_succ, mul_comm]
  have hpow_prod : 2 ^ B * 2 ^ (w - B) = 2 ^ w := by rw [← pow_add, Nat.add_sub_of_le hBw.le]
  have herr_nat : err.natAbs < 2 ^ k := by
    rw [hpow_w] at herr
    exact (Nat.mul_lt_mul_left (Nat.two_pow_pos (B + 1))).mp herr
  have herr_lo : -((2 ^ k : ℕ) : ℤ) < err := by omega
  have herr_hi : err < ((2 ^ k : ℕ) : ℤ) := by omega
  have hstep_z : ((2 ^ (w - B) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hpow_step
  have hprod_z : ((2 ^ B : ℕ) : ℤ) * ((2 ^ (w - B) : ℕ) : ℤ) = ((2 ^ w : ℕ) : ℤ) := by
    exact_mod_cast hpow_prod
  have hcast : ((m : ℤ) * 2 ^ (w - B) + err : ZMod (2 ^ w)) =
      (((m : ℤ) * ((2 ^ (w - B) : ℕ) : ℤ) + err : ℤ) : ZMod (2 ^ w)) := by
    push_cast
    rfl
  simp only [lweDecodeBlock, hBw, ↓reduceIte]
  rw [hcast]
  have hval_of_range (x : ℤ) (hx0 : 0 ≤ x) (hxw : x < (2 ^ w : ℕ)) :
      (((x : ZMod (2 ^ w)).val : ℕ) : ℤ) = x := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hx0 hxw]
  set x : ℤ := (m : ℤ) * ((2 ^ (w - B) : ℕ) : ℤ) + err
  have hm_le : m + 1 ≤ 2 ^ B := hm
  have hstep_pos : 0 < 2 ^ (w - B) := Nat.two_pow_pos (w - B)
  have hprod_ge : ((m + 1 : ℕ) : ℤ) * ((2 ^ (w - B) : ℕ) : ℤ) ≤ ((2 ^ w : ℕ) : ℤ) := by
    exact_mod_cast (show (m + 1) * 2 ^ (w - B) ≤ 2 ^ w from
      (Nat.mul_le_mul_right _ hm_le).trans_eq hpow_prod)
  by_cases hx0 : 0 ≤ x
  · have hxw : x < ((2 ^ w : ℕ) : ℤ) := by
      have hm_cast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
      rw [hm_cast] at hprod_ge
      linarith
    have hval : (((x : ZMod (2 ^ w)).val : ℕ) : ℤ) = x := hval_of_range x hx0 hxw
    have hlo : m * 2 ^ (w - B) ≤ (x : ZMod (2 ^ w)).val + 2 ^ k := by
      have : ((m * 2 ^ (w - B) : ℕ) : ℤ) ≤
          (((x : ZMod (2 ^ w)).val + 2 ^ k : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_add]; linarith
      exact_mod_cast this
    have hhi : (x : ZMod (2 ^ w)).val + 2 ^ k < (m + 1) * 2 ^ (w - B) := by
      have : (((x : ZMod (2 ^ w)).val + 2 ^ k : ℕ) : ℤ) <
          (((m + 1) * 2 ^ (w - B) : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith
      exact_mod_cast this
    rw [show w - B - 1 = k from rfl, nat_div_eq_of_bounds hstep_pos hlo hhi, Nat.mod_eq_of_lt hm]
  · have hm0 : m = 0 := by
      by_contra hne
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      have hk0 : (0 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := Int.natCast_nonneg _
      nlinarith
    have hge : ((2 ^ (w - B) : ℕ) : ℤ) ≤ ((2 ^ w : ℕ) : ℤ) := by
      have h1 : 1 ≤ 2 ^ B := Nat.two_pow_pos B
      exact_mod_cast (show 2 ^ (w - B) ≤ 2 ^ w from by
        calc 2 ^ (w - B) = 1 * 2 ^ (w - B) := (one_mul _).symm
          _ ≤ 2 ^ B * 2 ^ (w - B) := Nat.mul_le_mul_right _ h1
          _ = 2 ^ w := hpow_prod)
    subst hm0
    have hx_eq : x = err := by simp [x]
    rw [hx_eq] at hx0 ⊢
    have hxw0 : 0 ≤ err + ((2 ^ w : ℕ) : ℤ) := by linarith
    have hxw1 : err + ((2 ^ w : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by linarith
    have hval : (((err : ZMod (2 ^ w)).val : ℕ) : ℤ) = err + ((2 ^ w : ℕ) : ℤ) := by
      have h := hval_of_range (err + ((2 ^ w : ℕ) : ℤ)) hxw0 hxw1
      rw [ZMod.val_intCast, Int.add_emod_right, ← ZMod.val_intCast] at h
      exact h
    have hlo : 2 ^ B * 2 ^ (w - B) ≤ (err : ZMod (2 ^ w)).val + 2 ^ k := by
      have : ((2 ^ B * 2 ^ (w - B) : ℕ) : ℤ) ≤
          (((err : ZMod (2 ^ w)).val + 2 ^ k : ℕ) : ℤ) := by
        rw [Nat.cast_mul, hprod_z, Nat.cast_add]; linarith
      exact_mod_cast this
    have hhi : (err : ZMod (2 ^ w)).val + 2 ^ k < (2 ^ B + 1) * 2 ^ (w - B) := by
      have : (((err : ZMod (2 ^ w)).val + 2 ^ k : ℕ) : ℤ) <
          (((2 ^ B + 1) * 2 ^ (w - B) : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul, hprod_z]
        linarith
      exact_mod_cast this
    rw [show w - B - 1 = k from rfl, nat_div_eq_of_bounds hstep_pos hlo hhi, Nat.mod_self]

/-- At block width `B = 1` and modulus width `1 < w`, `lweDecodeBlock` specializes to upstream
`LWE.decodeResidue` on every canonical residue `val < 2 ^ w` (including quarter-boundary ties). -/
theorem lweDecodeBlock_one_eq_decodeResidue {w val : ℕ} (hw : 1 < w) (hval : val < 2 ^ w) :
    decide (lweDecodeBlock w 1 val = 1) = LWE.decodeResidue w val := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega⟩
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have h1 : k + 2 - 1 - 1 = k := by omega
  have h2 : k + 2 - 1 = k + 1 := by omega
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  have hpow4 : 2 ^ (k + 2) = 4 * 2 ^ k := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, hpow2]; ring
  simp only [lweDecodeBlock, hw, ↓reduceIte, pow_one, LWE.decodeResidue]
  rw [h1, h2, hpow2, hpow4]
  apply decide_eq_decide.mpr
  rw [hpow4] at hval
  by_cases hlo : val < 2 ^ k
  · have hq : (val + 2 ^ k) / (2 * 2 ^ k) = 0 := Nat.div_eq_of_lt (by omega)
    rw [hq]; omega
  · by_cases hhi : val < 3 * 2 ^ k
    · have hq : (val + 2 ^ k) / (2 * 2 ^ k) = 1 :=
        nat_div_eq_of_bounds (by omega) (by omega) (by omega)
      rw [hq]; omega
    · have hq : (val + 2 ^ k) / (2 * 2 ^ k) = 2 :=
        nat_div_eq_of_bounds (by omega) (by omega) (by omega)
      rw [hq]; omega

/-- `lweDecodeBlock` is computable in polynomial time from unary `w, B` and binary `val`. -/
@[fun_prop]
theorem computableInPolyTime_lweDecodeBlock {α : Type} {input : α ↪ List Bool}
    {w B val : α → ℕ}
    (hw : ComputableInPolyTime w input encUnary)
    (hB : ComputableInPolyTime B input encUnary)
    (hval : ComputableInPolyTime val input encNat) :
    ComputableInPolyTime (fun a => lweDecodeBlock (w a) (B a) (val a)) input encNat := by
  have hcond : ComputableInPolyTime (fun a => decide (B a < w a)) input encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp hB)
      (ComputableInPolyTime.unary_to_binary.comp hw)
  have hstep : ComputableInPolyTime (fun a => 2 ^ (w a - B a)) input encNat :=
    ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.unary_sub' hw hB)
  have hhalf : ComputableInPolyTime (fun a => 2 ^ (w a - B a - 1)) input encNat :=
    ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.unary_sub' hw hB)
        (ComputableInPolyTime.const 1))
  have hmodB : ComputableInPolyTime (fun a => 2 ^ B a) input encNat :=
    ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 2) hB
  have hthen : ComputableInPolyTime
      (fun a => ((val a + 2 ^ (w a - B a - 1)) / 2 ^ (w a - B a)) % 2 ^ B a) input encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_div' (ComputableInPolyTime.binary_add' hval hhalf) hstep)
      hmodB
  have helse : ComputableInPolyTime (fun a => val a % 2 ^ B a) input encNat :=
    ComputableInPolyTime.binary_mod' hval hmodB
  have hite := ComputableInPolyTime.ite hcond hthen helse
  convert hite using 1
  funext a
  simp [lweDecodeBlock]

/-! ### 2. 2D Block-Matrix LWE cPIR and Bit Specialization -/

/-- Interpret a 2D database `D : Fin r × Fin c → Fin (2 ^ B)` as an `r × c` matrix over
`ZMod (2 ^ w)` via canonical natural casts. -/
@[expose] def lweDbMatrix {r c w B : ℕ} (D : Fin r × Fin c → Fin (2 ^ B)) :
    _root_.Matrix (Fin r) (Fin c) (ZMod (2 ^ w)) :=
  fun i k => ((D (i, k)).val : ZMod (2 ^ w))

/-- Stateless one-round 2D `r × c` block-matrix LWE single-server cPIR protocol over `B`-bit block
entries `Fin (2 ^ B)`, with LWE dimension `n κ`, modulus `2 ^ w κ`, and centered-binomial noise
parameter `η κ`. The query sends the augmented matrix `[A *ᵥ s + e + Δ · e_j | A]`; the server
returns `D * [qu | A]`; the client multiplies row `i` by `(1, -s)` via `LWE.secretProductResidue`
and rounds with `lweDecodeBlock`. -/
@[expose] noncomputable def lweBlockMatrixCPIR (n w η : ℕ → ℕ) (r c B : ℕ) :
    SingleServerCPIR (Fin r × Fin c) (Fin (2 ^ B)) where
  query κ idx := do
    let inputs ← LWE.sampleKeyInputs (n κ) c (w κ) (η κ)
    let qu : Fin c → ZMod (2 ^ w κ) :=
      inputs.publicPart *ᵥ inputs.secret +
        (fun k => (inputs.error k : ZMod (2 ^ w κ))) +
        (fun k => if k = idx.2 then lweBlockScale (w κ) B else 0)
    return (LWE.serializeSecret inputs.secret,
      Cslib.Matrix.toBinary (LWE.augmentedMatrix inputs.publicPart qu))
  answer κ D qWord :=
    let M := Cslib.Matrix.ofBinary c (n κ + 1) (w κ) qWord
    Cslib.Matrix.toBinary (lweDbMatrix D * M)
  reconstruct κ idx sWord aWord :=
    let res := LWE.secretProductResidue (n κ) (w κ) idx.1.val sWord aWord
    ⟨lweDecodeBlock (w κ) B res, lweDecodeBlock_lt (w κ) B res⟩

/-- Bit-entry (`Bool`) specialization of `lweBlockMatrixCPIR` at `B = 1` via
`SingleServerCPIR.comap`. -/
@[expose] noncomputable def lweBitMatrixCPIR (n w η : ℕ → ℕ) (r c : ℕ) :
    SingleServerCPIR (Fin r × Fin c) Bool :=
  (lweBlockMatrixCPIR n w η r c 1).comap id
    (fun x p => ⟨(x p).toNat, by cases x p <;> decide⟩)
    (fun v => decide (v.val = 1))

/-- Deterministic row-noise magnitude bound for a database row with entries `< 2 ^ B` and
coordinatewise errors bounded by `η`. -/
private theorem natAbs_rowError_le {r c B η : ℕ} (D : Fin r × Fin c → Fin (2 ^ B))
    (e : Fin c → ℤ) (he : ∀ k, (e k).natAbs ≤ η) (i : Fin r) :
    (∑ k : Fin c, ((D (i, k)).val : ℤ) * e k).natAbs ≤ c * (2 ^ B - 1) * η := by
  calc (∑ k : Fin c, ((D (i, k)).val : ℤ) * e k).natAbs
      ≤ ∑ k : Fin c, (((D (i, k)).val : ℤ) * e k).natAbs := Int.natAbs_sum_le _ _
    _ = ∑ k : Fin c, (D (i, k)).val * (e k).natAbs := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ ∑ _k : Fin c, (2 ^ B - 1) * η := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact Nat.mul_le_mul (Nat.le_sub_one_of_lt (D (i, k)).isLt) (he k)
    _ = c * (2 ^ B - 1) * η := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- Shared linear-algebraic identity for both stateless `lweBlockMatrixCPIR` and offline-hint
SimplePIR: `D *ᵥ (e + Δ · e_j)` at row `i` equals `D_{i,j} * 2 ^ (w - B) + ∑_k D_{i,k} * e_k` in
`ZMod (2 ^ w)`. -/
private theorem lweDbMatrix_mulVec_noise_shift {r c w B : ℕ} (D : Fin r × Fin c → Fin (2 ^ B))
    (e : Fin c → ℤ) (i : Fin r) (j : Fin c) :
    (lweDbMatrix D *ᵥ fun k =>
        (e k : ZMod (2 ^ w)) + if k = j then lweBlockScale w B else 0) i =
      (((D (i, j)).val : ℤ) * 2 ^ (w - B) +
        (∑ k : Fin c, ((D (i, k)).val : ℤ) * e k : ℤ) : ZMod (2 ^ w)) := by
  simp only [_root_.Matrix.mulVec, dotProduct, lweDbMatrix, lweBlockScale, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [add_comm]
  push_cast
  rfl

/-- **Zero-error correctness of `lweBlockMatrixCPIR`**: whenever `B < w κ` and
`2 ^ (B + 1) * (c * (2 ^ B - 1) * η κ) < 2 ^ w κ` for every `κ`, every supported execution recovers
the exact requested `B`-bit block `D (i, j)`. -/
theorem isCorrect_lweBlockMatrixCPIR {n w η : ℕ → ℕ} {r c B : ℕ}
    (h : ∀ κ, B < w κ ∧ 2 ^ (B + 1) * (c * (2 ^ B - 1) * η κ) < 2 ^ w κ) :
    (lweBlockMatrixCPIR n w η r c B).IsCorrect := by
  rw [SingleServerCPIR.isCorrect_iff_forall_mem_support]
  rintro κ D ⟨i, j⟩ out hout
  simp only [SingleServerCPIR.run, lweBlockMatrixCPIR, pmf_norm, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, LWE.mem_support_sampleKeyInputs_iff] at hout
  obtain ⟨inputs, herr, rfl⟩ := hout
  apply Fin.ext
  dsimp only
  rw [Cslib.Matrix.ofBinary_toBinary, LWE.secretProductResidue_eq_dotProduct,
    Cslib.Matrix.ofBinary_toBinary, LWE.decode_serializeSecret]
  have hmul :
      ((lweDbMatrix D *
          LWE.augmentedMatrix inputs.publicPart
            (inputs.publicPart *ᵥ inputs.secret +
              (fun k => (inputs.error k : ZMod (2 ^ w κ))) +
              fun k => if k = j then lweBlockScale (w κ) B else 0) :
          _root_.Matrix (Fin r) (Fin (n κ + 1)) (ZMod (2 ^ w κ))) i) ⬝ᵥ
        LWE.secretVector inputs.secret =
      (((D (i, j)).val : ℤ) * 2 ^ (w κ - B) +
        (∑ k : Fin c, ((D (i, k)).val : ℤ) * inputs.error k : ℤ) : ZMod (2 ^ w κ)) := by
    have haug :
        LWE.augmentedMatrix inputs.publicPart
            (inputs.publicPart *ᵥ inputs.secret +
              (fun k => (inputs.error k : ZMod (2 ^ w κ))) +
              fun k => if k = j then lweBlockScale (w κ) B else 0) =
          LWE.publicMatrix inputs.publicPart inputs.secret
            (fun k => (inputs.error k : ZMod (2 ^ w κ)) +
              if k = j then lweBlockScale (w κ) B else 0) := by
      ext k col
      simp only [LWE.augmentedMatrix, LWE.publicMatrix, Pi.add_apply, add_assoc]
    rw [haug]
    change ((lweDbMatrix D * LWE.publicMatrix inputs.publicPart inputs.secret _) *ᵥ
        LWE.secretVector inputs.secret) i = _
    rw [← _root_.Matrix.mulVec_mulVec, LWE.publicMatrix_mulVec_secretVector]
    exact lweDbMatrix_mulVec_noise_shift D inputs.error i j
  rw [hmul]
  rcases h κ with ⟨hBw, hnoise⟩
  have hrow := natAbs_rowError_le D inputs.error herr i
  have hlt : 2 ^ (B + 1) * (∑ k : Fin c, ((D (i, k)).val : ℤ) * inputs.error k).natAbs <
      2 ^ w κ :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hrow) hnoise
  exact lweDecodeBlock_eq_of_error hBw (D (i, j)).isLt hlt

/-- **Zero-error correctness of `lweBitMatrixCPIR`**: whenever `1 < w κ` and
`4 * c * η κ < 2 ^ w κ` for every `κ`, every supported execution recovers the exact bit
`D (i, j)`. -/
theorem isCorrect_lweBitMatrixCPIR {n w η : ℕ → ℕ} {r c : ℕ}
    (h : ∀ κ, 1 < w κ ∧ 4 * c * η κ < 2 ^ w κ) :
    (lweBitMatrixCPIR n w η r c).IsCorrect := by
  have hblk : (lweBlockMatrixCPIR n w η r c 1).IsCorrect :=
    isCorrect_lweBlockMatrixCPIR fun κ => by
      rcases h κ with ⟨hw, hn⟩
      refine ⟨hw, ?_⟩
      have : 2 ^ (1 + 1) * (c * (2 ^ 1 - 1) * η κ) = 4 * c * η κ := by ring
      omega
  exact hblk.comap fun x p => by cases h : x p <;> simp [h]

/-! ### 3. Two-Hop `DecisionLWE` Privacy Reduction -/

/-- Matrix-level column-0 shift adding `lweBlockScale w B` to entry `(j, 0)` (no-op if `c ≤ j`). -/
@[expose] def shiftCol0Matrix {c n w : ℕ} (B j : ℕ)
    (M : _root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w))) :
    _root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)) :=
  M + _root_.Matrix.of fun (k : Fin c) (col : Fin (n + 1)) =>
    if k.val = j ∧ col = 0 then lweBlockScale w B else 0

/-- Word-level column-0 shift: reads a `c × (n + 1)` row-major binary matrix word with `w` bits per
entry, adds `2 ^ (w - B) mod 2 ^ w` to entry `(j, 0)`, and writes back the canonical
`c * (n + 1) * w`-bit matrix word (leaving all entries unchanged if `c ≤ j`). -/
@[expose] def addScaleToCol0 (n c w B j : ℕ) (matWord : List Bool) : List Bool :=
  (List.range c).flatMap fun k =>
    (List.range (n + 1)).flatMap fun col =>
      let entry := Cslib.Matrix.binaryEntry (n + 1) w matWord k col
      Cslib.BitString.lowBits w
        (if decide (k = j ∧ col = 0) then (entry + 2 ^ (w - B)) % 2 ^ w else entry)

/-- `addScaleToCol0` implements `shiftCol0Matrix` on canonical encoded matrices. -/
theorem addScaleToCol0_toBinary {c n w : ℕ} (B j : ℕ)
    (M : _root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w))) :
    addScaleToCol0 n c w B j (Cslib.Matrix.toBinary M) =
      Cslib.Matrix.toBinary (shiftCol0Matrix B j M) := by
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [addScaleToCol0, List.flatMap_def, List.map_range_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun k => ?_))
  refine congrArg List.flatten (congrArg List.ofFn (funext fun col => ?_))
  by_cases h : k.val = j ∧ col = 0
  · rcases h with ⟨hk, rfl⟩
    simp only [hk, Fin.val_zero, and_self, decide_true, ↓reduceIte,
      Cslib.BitString.lowBits_eq_ofFn_val, shiftCol0Matrix, _root_.Matrix.add_apply,
      _root_.Matrix.of_apply, lweBlockScale]
    congr 1 with t
    congr 2
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, ← hk]
    simpa [Fin.val_zero] using
      congrArg (· + (2 ^ (w - B) : ZMod (2 ^ w))) (Cslib.Matrix.binaryEntry_toBinary M k 0)
  · have h' : ¬(k.val = j ∧ col.val = 0) := fun ⟨hk, hcol⟩ => h ⟨hk, Fin.ext hcol⟩
    simp only [h', decide_false, Bool.false_eq_true, ↓reduceIte,
      Cslib.BitString.lowBits_eq_ofFn_val, shiftCol0Matrix, _root_.Matrix.add_apply,
      _root_.Matrix.of_apply, h, add_zero]
    congr 1 with t
    congr 2
    exact Cslib.Matrix.binaryEntry_toBinary M k col

/-- On an augmented matrix `[b | A]`, `addScaleToCol0` shifts entry `j` of column `b` by
`lweBlockScale w B`. -/
theorem addScaleToCol0_toBinary_augmentedMatrix {c n w : ℕ} (B : ℕ) (j : Fin c)
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (b : Fin c → ZMod (2 ^ w)) :
    addScaleToCol0 n c w B j.val (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) =
      Cslib.Matrix.toBinary
        (LWE.augmentedMatrix A (b + fun k => if k = j then lweBlockScale w B else 0)) := by
  rw [addScaleToCol0_toBinary]
  congr 1
  ext k col
  induction col using Fin.cases with
  | zero =>
    simp only [shiftCol0Matrix, _root_.Matrix.add_apply, _root_.Matrix.of_apply,
      LWE.augmentedMatrix, Fin.cons_zero, Pi.add_apply, and_true, Fin.val_inj]
  | succ col' =>
    simp only [shiftCol0Matrix, _root_.Matrix.add_apply, _root_.Matrix.of_apply,
      LWE.augmentedMatrix, Fin.cons_succ, Fin.succ_ne_zero, and_false, ↓reduceIte, add_zero]

/-- **Translation invariance (zero-advantage middle hop)**: shifting entry `(j, 0)` of a uniform
encoded matrix preserves `LWE.uniformEnsemble` identically, for every `j : ℕ`. -/
theorem map_addScaleToCol0_uniformEnsemble (n m w B : ℕ → ℕ) (κ j : ℕ) :
    (LWE.uniformEnsemble n m w κ).map (addScaleToCol0 (n κ) (m κ) (w κ) (B κ) j) =
      LWE.uniformEnsemble n m w κ := by
  unfold LWE.uniformEnsemble
  rw [PMF.map_comp]
  have hcomp :
      addScaleToCol0 (n κ) (m κ) (w κ) (B κ) j ∘ Cslib.Matrix.toBinary =
        Cslib.Matrix.toBinary ∘
          (shiftCol0Matrix (c := m κ) (n := n κ) (w := w κ) (B κ) j) :=
    funext fun M => addScaleToCol0_toBinary (B κ) j M
  rw [hcomp, ← PMF.map_comp]
  have heq :
      (PMF.uniformOfFintype
          (_root_.Matrix (Fin (m κ)) (Fin (n κ + 1)) (ZMod (2 ^ w κ)))).map
        (shiftCol0Matrix (B κ) j) =
      PMF.uniformOfFintype
        (_root_.Matrix (Fin (m κ)) (Fin (n κ + 1)) (ZMod (2 ^ w κ))) :=
    Probability.PMF.uniformOfFintype_map_equiv
      (Equiv.addRight (_root_.Matrix.of fun (k : Fin (m κ)) (col : Fin (n κ + 1)) =>
        if k.val = j ∧ col = 0 then lweBlockScale (w κ) (B κ) else 0))
  rw [heq]

/-- Executable distributional equivalence for `lweBlockMatrixCPIR.query`: sampling via
`LWE.keyGenSerialized` and applying `addScaleToCol0` gives the exact same `(state, query)` law. -/
theorem eval_query_lweBlockMatrixCPIR_eq_keyGenSerialized (n w η : ℕ → ℕ) (r c B κ : ℕ)
    (idx : Fin r × Fin c) :
    ProbComp.eval ((lweBlockMatrixCPIR n w η r c B).query κ idx) =
      ProbComp.eval (do
        let keys ← LWE.keyGenSerialized (n κ) c (w κ) (η κ)
        return (keys.2, addScaleToCol0 (n κ) c (w κ) B idx.2.val keys.1)) := by
  simp only [pmf_norm, LWE.eval_keyGenSerialized, LWE.keyGen, LWE.serializePublicMatrix,
    LWE.publicMatrixInt, LWE.publicMatrix_eq_augmentedMatrix, lweBlockMatrixCPIR]
  congr 1 with inputs
  simp only [addScaleToCol0_toBinary_augmentedMatrix]

/-- The server query marginal of `lweBlockMatrixCPIR` at `(i, j)` is `LWE.realEnsemble` shifted at
entry `(j, 0)` by `addScaleToCol0`. -/
theorem eval_serverQuery_lweBlockMatrixCPIR (n w η : ℕ → ℕ) (r c B κ : ℕ)
    (idx : Fin r × Fin c) :
    ProbComp.eval ((lweBlockMatrixCPIR n w η r c B).serverQuery κ idx) =
      (LWE.realEnsemble n (fun _ => c) w (fun k => LWE.noiseLaw (w k) (η k)) κ).map
        (addScaleToCol0 (n κ) c (w κ) B idx.2.val) := by
  rw [SingleServerCPIR.serverQuery, ProbComp.eval_map,
    eval_query_lweBlockMatrixCPIR_eq_keyGenSerialized]
  rw [← LWE.eval_keyGenSerialized_publicWord n (fun _ => c) w η κ]
  simp only [pmf_norm, Function.comp_def]
  rfl

/-- `addScaleToCol0` is computable in polynomial time for unary `n, c, w, B`, binary `j`, and raw
binary word `matWord`. -/
@[fun_prop]
theorem computableInPolyTime_addScaleToCol0 {α : Type} {input : α ↪ List Bool}
    {n c w B j : α → ℕ} {matWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hB : ComputableInPolyTime B input encUnary)
    (hj : ComputableInPolyTime j input encNat)
    (hmat : ComputableInPolyTime matWord input encBits) :
    ComputableInPolyTime
      (fun a => addScaleToCol0 (n a) (c a) (w a) (B a) (j a) (matWord a)) input encBits := by
  unfold addScaleToCol0
  apply ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.range.comp hc)
  have hE1 := ComputableInPolyTime.id' (encIn := encPair input encUnary)
  have hn1 : ComputableInPolyTime (fun p : α × ℕ => n p.1 + 1) (encPair input encUnary) encUnary :=
    ComputableInPolyTime.unary_add' (hn.comp hE1.fst') (ComputableInPolyTime.const 1)
  apply ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.range.comp hn1)
  let E2 := encPair (encPair input encUnary) encUnary
  have hE2 := ComputableInPolyTime.id' (encIn := E2)
  have ha : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.1) E2 input := hE2.fst'.fst'
  have hk : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.2) E2 encUnary := hE2.fst'.snd'
  have hcol : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.2) E2 encUnary := hE2.snd'
  have hw2 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => w q.1.1) E2 encUnary := hw.comp ha
  have hB2 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => B q.1.1) E2 encUnary := hB.comp ha
  have hn2 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => n q.1.1 + 1) E2 encUnary :=
    ComputableInPolyTime.unary_add' (hn.comp ha) (ComputableInPolyTime.const 1)
  have hentry : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ =>
        Cslib.Matrix.binaryEntry (n q.1.1 + 1) (w q.1.1) (matWord q.1.1) q.1.2 q.2) E2 encNat :=
    ComputableInPolyTime.matrixBinaryEntry hn2 hw2 (hmat.comp ha) hk hcol
  have hcond : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ => decide (q.1.2 = j q.1.1 ∧ q.2 = 0)) E2 encBool :=
    ComputableInPolyTime.decide_and
      (ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_to_binary.comp hk) (hj.comp ha))
      (ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_to_binary.comp hcol) (ComputableInPolyTime.const 0))
  have hscale : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => 2 ^ (w q.1.1 - B q.1.1)) E2 encNat :=
    ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.unary_sub' hw2 hB2)
  have hqmod : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => 2 ^ w q.1.1) E2 encNat :=
    ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 2) hw2
  have hshifted : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ =>
        (Cslib.Matrix.binaryEntry (n q.1.1 + 1) (w q.1.1) (matWord q.1.1) q.1.2 q.2 +
          2 ^ (w q.1.1 - B q.1.1)) % 2 ^ w q.1.1) E2 encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hentry hscale) hqmod
  exact ComputableInPolyTime.bitsLow hw2 (ComputableInPolyTime.ite hcond hshifted hentry)

/-- **Generic two-hop `DecisionLWE` privacy reduction**: if a `SingleServerCPIR` scheme's server
query equals `LWE.realEnsemble n m w noise κ` shifted in column `0` at a polynomial-time row
`colOf κ idx`, then `DecisionLWE n m w noise` implies adaptive chosen-index computational privacy.
The two hops go `real + Δ·e_{j₀} ≈_c uniform + Δ·e_{j₀} = uniform = uniform + Δ·e_{j₁} ≈_c
real + Δ·e_{j₁}`. -/
theorem decisionLWE_chosenIndexPrivate {ι β : Type} {encIdx : ι ↪ List Bool}
    {P : SingleServerCPIR ι β} {n m w B : ℕ → ℕ}
    {noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))}
    {colOf : ℕ → ι → ℕ}
    (hLWE : DecisionLWE n m w noise)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hcol : ComputableInPolyTime (fun p : ℕ × ι => colOf p.1 p.2)
      (encPair encUnary encIdx) encNat)
    (hquery : ∀ κ idx, ProbComp.eval (P.serverQuery κ idx) =
      (LWE.realEnsemble n m w noise κ).map
        (addScaleToCol0 (n κ) (m κ) (w κ) (B κ) (colOf κ idx))) :
    P.IsChosenIndexPrivate encIdx := by
  intro A hA
  let W (bit : Bool) : Crypto.Distinguisher := fun κ matWord => do
    let choice ← A.choose κ
    let q := addScaleToCol0 (n κ) (m κ) (w κ) (B κ)
      (colOf κ (if bit then choice.1.2 else choice.1.1)) matWord
    A.guess κ choice.2 q
  have hWPPT (bit : Bool) : IsPPT encBool (W bit) := by
    rcases hA with ⟨hchoose, hguess⟩
    change IsPPTOn (encPair encUnary encBits) encBool fun p => W bit p.1 p.2
    unfold W
    have hidx : ComputableInPolyTime
        (fun c : (ι × ι) × List Bool => if bit then c.1.2 else c.1.1)
        (Encryption.encChoiceOut encIdx) encIdx := by
      cases bit <;> fun_prop
    have hshift : ComputableInPolyTime
        (fun x : (ℕ × List Bool) × ((ι × ι) × List Bool) =>
          addScaleToCol0 (n x.1.1) (m x.1.1) (w x.1.1) (B x.1.1)
            (colOf x.1.1 (if bit then x.2.1.2 else x.2.1.1)) x.1.2)
        (encPair (encPair encUnary encBits) (Encryption.encChoiceOut encIdx)) encBits := by
      let E := encPair (encPair encUnary encBits) (Encryption.encChoiceOut encIdx)
      have hx := ComputableInPolyTime.id' (encIn := E)
      have hκ : ComputableInPolyTime (fun x : (ℕ × List Bool) × ((ι × ι) × List Bool) => x.1.1)
          E encUnary := hx.fst'.fst'
      have hcol' : ComputableInPolyTime
          (fun x : (ℕ × List Bool) × ((ι × ι) × List Bool) =>
            colOf x.1.1 (if bit then x.2.1.2 else x.2.1.1)) E encNat :=
        hcol.comp (hκ.prod (hidx.comp hx.snd'))
      exact computableInPolyTime_addScaleToCol0 (hn.comp hκ) (hm.comp hκ) (hw.comp hκ)
        (hB.comp hκ) hcol' hx.fst'.snd'
    ppt
  have hreal (bit : Bool) (κ : ℕ) :
      distinguishingGame (LWE.realEnsemble n m w noise κ) (W bit κ) =
        ProbComp.eval (P.chosenIndexGame A bit κ) := by
    simp only [distinguishingGame_eq_bind, W, SingleServerCPIR.chosenIndexGame, pmf_norm]
    rw [PMF.bind_comm]
    congr 1 with choice
    rw [hquery κ (if bit then choice.1.2 else choice.1.1), PMF.bind_map]
    rfl
  have hunif (bit : Bool) (κ : ℕ) :
      distinguishingGame (LWE.uniformEnsemble n m w κ) (W bit κ) =
        (ProbComp.eval (A.choose κ)).bind fun choice =>
          (LWE.uniformEnsemble n m w κ).bind fun q => ProbComp.eval (A.guess κ choice.2 q) := by
    simp only [distinguishingGame_eq_bind, W, pmf_norm]
    rw [PMF.bind_comm]
    congr 1 with choice
    have hshift := map_addScaleToCol0_uniformEnsemble n m w B κ
      (colOf κ (if bit then choice.1.2 else choice.1.1))
    conv_rhs => rw [← hshift, PMF.bind_map]
    rfl
  have h0 : Negligible (fun κ =>
      Game.advantage (distinguishingGame (LWE.realEnsemble n m w noise κ) (W false κ))
        (distinguishingGame (LWE.uniformEnsemble n m w κ) (W false κ))) :=
    hLWE.encoded (W false) (hWPPT false)
  have h1 : Negligible (fun κ =>
      Game.advantage (distinguishingGame (LWE.realEnsemble n m w noise κ) (W true κ))
        (distinguishingGame (LWE.uniformEnsemble n m w κ) (W true κ))) :=
    hLWE.encoded (W true) (hWPPT true)
  refine negligible_of_le (h0.add h1) fun κ => ?_
  dsimp only [Pi.add_apply]
  rw [← hreal false κ, ← hreal true κ]
  calc Game.advantage (distinguishingGame (LWE.realEnsemble n m w noise κ) (W false κ))
          (distinguishingGame (LWE.realEnsemble n m w noise κ) (W true κ))
      ≤ Game.advantage (distinguishingGame (LWE.realEnsemble n m w noise κ) (W false κ))
            (distinguishingGame (LWE.uniformEnsemble n m w κ) (W false κ)) +
          Game.advantage (distinguishingGame (LWE.uniformEnsemble n m w κ) (W false κ))
            (distinguishingGame (LWE.realEnsemble n m w noise κ) (W true κ)) :=
        Game.advantage_triangle _ _ _
    _ = Game.advantage (distinguishingGame (LWE.realEnsemble n m w noise κ) (W false κ))
            (distinguishingGame (LWE.uniformEnsemble n m w κ) (W false κ)) +
          Game.advantage (distinguishingGame (LWE.realEnsemble n m w noise κ) (W true κ))
            (distinguishingGame (LWE.uniformEnsemble n m w κ) (W true κ)) := by
        congr 1
        rw [hunif false κ, ← hunif true κ, Game.advantage_comm]

/-- **Adaptive chosen-index computational privacy of `lweBlockMatrixCPIR`**: under `DecisionLWE`
with `c` samples and centered-binomial noise `LWE.noiseLaw (w κ) (η κ)`, and unary-polynomial-time
`n, w`, `lweBlockMatrixCPIR` is adaptively chosen-index private for any index encoding `encIdx`. -/
theorem isChosenIndexPrivate_lweBlockMatrixCPIR {n w η : ℕ → ℕ} {r c B : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool)
    (hLWE : DecisionLWE n (fun _ => c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    (lweBlockMatrixCPIR n w η r c B).IsChosenIndexPrivate encIdx :=
  decisionLWE_chosenIndexPrivate (B := fun _ => B) (colOf := fun _ idx => idx.2.val)
    hLWE hn (ComputableInPolyTime.const c) hw (ComputableInPolyTime.const B)
    (ComputableInPolyTime.finite_cases (tag := Prod.snd) (tagEncoding := encIdx)
      (branch := fun idx _ => idx.2.val) (by polytime) fun _ => ComputableInPolyTime.const _)
    (eval_serverQuery_lweBlockMatrixCPIR n w η r c B)

/-- **Static query-level computational privacy of `lweBlockMatrixCPIR`**. -/
theorem isCompPrivate_lweBlockMatrixCPIR {n w η : ℕ → ℕ} {r c B : ℕ}
    (hLWE : DecisionLWE n (fun _ => c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    (lweBlockMatrixCPIR n w η r c B).IsCompPrivate :=
  (isChosenIndexPrivate_lweBlockMatrixCPIR (encFinEnum (Fin r × Fin c)) hLWE hn hw).isCompPrivate

/-- **Adaptive chosen-index computational privacy of `lweBitMatrixCPIR`**. -/
theorem isChosenIndexPrivate_lweBitMatrixCPIR {n w η : ℕ → ℕ} {r c : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool)
    (hLWE : DecisionLWE n (fun _ => c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    (lweBitMatrixCPIR n w η r c).IsChosenIndexPrivate encIdx :=
  (isChosenIndexPrivate_lweBlockMatrixCPIR encIdx hLWE hn hw).comap
    ComputableInPolyTime.id' _ _

/-- **Static query-level computational privacy of `lweBitMatrixCPIR`**. -/
theorem isCompPrivate_lweBitMatrixCPIR {n w η : ℕ → ℕ} {r c : ℕ}
    (hLWE : DecisionLWE n (fun _ => c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    (lweBitMatrixCPIR n w η r c).IsCompPrivate :=
  (isCompPrivate_lweBlockMatrixCPIR hLWE hn hw).comap

/-! ### 4. Communication Bounds and IT-PIR Separations -/

/-- Exact total wire length (query plus answer) for every supported execution of
`lweBlockMatrixCPIR`: zero framing overhead because `Matrix.toBinary` is fixed-width. -/
theorem length_query_add_answer_lweBlockMatrixCPIR (n w η : ℕ → ℕ) (r c B κ : ℕ)
    (D : Fin r × Fin c → Fin (2 ^ B)) (idx : Fin r × Fin c) (sWord qWord : List Bool)
    (hsupp : (sWord, qWord) ∈
      (ProbComp.eval ((lweBlockMatrixCPIR n w η r c B).query κ idx)).support) :
    qWord.length + ((lweBlockMatrixCPIR n w η r c B).answer κ D qWord).length =
      (c + r) * (n κ + 1) * w κ := by
  simp only [lweBlockMatrixCPIR, pmf_norm, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
  obtain ⟨_, _, rfl, rfl⟩ := hsupp
  simp only [lweBlockMatrixCPIR, Cslib.Matrix.length_toBinary]
  ring

/-- **Exact one-round wire bound for `lweBlockMatrixCPIR`**: `(c + r) * (n κ + 1) * w κ` bits. -/
theorem hasCommBound_lweBlockMatrixCPIR (n w η : ℕ → ℕ) (r c B : ℕ) :
    (lweBlockMatrixCPIR n w η r c B).HasCommBound (fun κ => (c + r) * (n κ + 1) * w κ) :=
  fun κ D idx sWord qWord hsupp =>
    (length_query_add_answer_lweBlockMatrixCPIR n w η r c B κ D idx sWord qWord hsupp).le

/-- **Exact one-round wire bound for `lweBitMatrixCPIR`**: `(c + r) * (n κ + 1) * w κ` bits. -/
theorem hasCommBound_lweBitMatrixCPIR (n w η : ℕ → ℕ) (r c : ℕ) :
    (lweBitMatrixCPIR n w η r c).HasCommBound (fun κ => (c + r) * (n κ + 1) * w κ) :=
  (hasCommBound_lweBlockMatrixCPIR n w η r c 1).comap

/-- **Concrete wire-bound separation against one-round single-server bit IT-PIR**: whenever
`(c + r) * (n + 1) * w < r * c * B`, the exact wire length of `lweBlockMatrixCPIR` strictly beats
every perfectly correct and perfectly private one-round single-server IT-PIR scheme over
`Fin r × Fin c × Fin B`. -/
theorem lweBlockComm_lt_itpir_communication {r c B n w : ℕ} {S R Q A : Type}
    [Fintype S] [Unique S] [Fintype Q] [Fintype A]
    {P : Protocols.PIR.Scheme (Fin r × Fin c × Fin B) S R Q A}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate)
    (h : (c + r) * (n + 1) * w < r * c * B) :
    (c + r) * (n + 1) * w < Protocols.PIR.communication S Q A := by
  have hcard : Fintype.card (Fin r × Fin c × Fin B) = r * c * B := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_assoc]
  exact h.trans_le (hcard ▸ P.card_le_communication hcorr hpriv)

/-- **Concrete wire-bound separation against interactive single-server bit IT-PIR**: whenever
`(c + r) * (n + 1) * w < r * c * B`, the exact wire length of `lweBlockMatrixCPIR` strictly beats
the protocol-tree depth of every perfectly correct and perfectly private multi-round single-server
IT-PIR scheme over `Fin r × Fin c × Fin B`. -/
theorem lweBlockComm_lt_interactive_itpir_depth {r c B n w : ℕ} {C D : Type}
    {P : Protocols.PIR.InteractiveScheme (Fin r × Fin c × Fin B) C D}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate)
    (h : (c + r) * (n + 1) * w < r * c * B) :
    (c + r) * (n + 1) * w < P.protocol.depth := by
  have hcard : Fintype.card (Fin r × Fin c × Fin B) = r * c * B := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_assoc]
  exact h.trans_le (hcard ▸ P.card_le_depth hcorr hpriv)

/-- **Concrete wire-bound separation against one-round single-server block IT-PIR**: whenever
`(c + r) * (n + 1) * w < r * c * B`, the exact wire length of `lweBlockMatrixCPIR` strictly beats
every perfectly correct and perfectly private one-round single-server block IT-PIR scheme over
`Fin r × Fin c` with `B`-bit blocks `Fin B → Bool`. -/
theorem lweBlockComm_lt_block_itpir_communication {r c B n w : ℕ} {S R Q A : Type}
    [Fintype S] [Unique S] [Fintype Q] [Fintype A]
    {P : Protocols.PIR.Scheme (Fin r × Fin c) S R Q A (Fin B → Bool)}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate)
    (h : (c + r) * (n + 1) * w < r * c * B) :
    (c + r) * (n + 1) * w < Protocols.PIR.communication S Q A := by
  have hcard : Fintype.card (Fin r × Fin c) * Fintype.card (Fin B) = r * c * B := by
    simp [Fintype.card_prod, Fintype.card_fin]
  exact h.trans_le (hcard ▸ P.card_mul_le_communication hcorr hpriv)

/-- **Concrete wire-bound separation against interactive single-server block IT-PIR**: whenever
`(c + r) * (n + 1) * w < r * c * B`, the exact wire length of `lweBlockMatrixCPIR` strictly beats
the protocol-tree depth of every perfectly correct and perfectly private multi-round single-server
block IT-PIR scheme over `Fin r × Fin c` with `B`-bit blocks `Fin B → Bool`. -/
theorem lweBlockComm_lt_interactive_block_itpir_depth {r c B n w : ℕ} {C D : Type}
    {P : Protocols.PIR.InteractiveScheme (Fin r × Fin c) C D (Fin B → Bool)}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate)
    (h : (c + r) * (n + 1) * w < r * c * B) :
    (c + r) * (n + 1) * w < P.protocol.depth := by
  have hcard : Fintype.card (Fin r × Fin c) * Fintype.card (Fin B) = r * c * B := by
    simp [Fintype.card_prod, Fintype.card_fin]
  exact h.trans_le (hcard ▸ P.card_mul_le_depth hcorr hpriv)

/-! ### 5. SimplePIR Offline-Hint Preprocessing Model -/

/-- SimplePIR query-independent offline hint `H = D * A` (`r × n` matrix over `ZMod (2 ^ w)`),
precomputed once from the database `D` and the shared public matrix `A`. -/
@[expose] def simplePIRHint {r c n w B : ℕ} (D : Fin r × Fin c → Fin (2 ^ B))
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) :
    _root_.Matrix (Fin r) (Fin n) (ZMod (2 ^ w)) :=
  lweDbMatrix D * A

/-- SimplePIR online query vector `qu = A *ᵥ s + e + Δ · e_j : Fin c → ZMod (2 ^ w)` (`c * w`
bits, independent of the LWE dimension `n`). -/
@[expose] def simplePIROnlineQuery {c n w : ℕ} (B : ℕ)
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (s : Fin n → ZMod (2 ^ w))
    (e : Fin c → ℤ) (j : Fin c) : Fin c → ZMod (2 ^ w) :=
  A *ᵥ s + (fun k => (e k : ZMod (2 ^ w))) +
    fun k => if k = j then lweBlockScale w B else 0

/-- SimplePIR online server answer vector `ans = D *ᵥ qu : Fin r → ZMod (2 ^ w)` (`r * w` bits,
independent of the LWE dimension `n`). -/
@[expose] def simplePIROnlineAnswer {r c w B : ℕ} (D : Fin r × Fin c → Fin (2 ^ B))
    (qu : Fin c → ZMod (2 ^ w)) : Fin r → ZMod (2 ^ w) :=
  lweDbMatrix D *ᵥ qu

/-- SimplePIR online client reconstruction: subtracts `⟨H_i, s⟩` from `ans_i` modulo `2 ^ w` and
applies `lweDecodeBlock w B`. -/
@[expose] def simplePIROnlineReconstruct {r n w : ℕ} (B : ℕ)
    (H : _root_.Matrix (Fin r) (Fin n) (ZMod (2 ^ w))) (s : Fin n → ZMod (2 ^ w))
    (ans : Fin r → ZMod (2 ^ w)) (i : Fin r) : Fin (2 ^ B) :=
  let res := (ans i - dotProduct (H i) s).val
  ⟨lweDecodeBlock w B res, lweDecodeBlock_lt w B res⟩

/-- **Exact correctness of SimplePIR online retrieval** under the same noise bound
`2 ^ (B + 1) * (c * (2 ^ B - 1) * η) < 2 ^ w` as `lweBlockMatrixCPIR`. -/
theorem simplePIROnline_correct {r c n w B η : ℕ} (D : Fin r × Fin c → Fin (2 ^ B))
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (s : Fin n → ZMod (2 ^ w))
    (e : Fin c → ℤ) (i : Fin r) (j : Fin c)
    (hBw : B < w) (he : ∀ k, (e k).natAbs ≤ η)
    (hnoise : 2 ^ (B + 1) * (c * (2 ^ B - 1) * η) < 2 ^ w) :
    simplePIROnlineReconstruct B (simplePIRHint D A) s
      (simplePIROnlineAnswer D (simplePIROnlineQuery B A s e j)) i = D (i, j) := by
  apply Fin.ext
  dsimp only [simplePIROnlineReconstruct, simplePIRHint, simplePIROnlineAnswer,
    simplePIROnlineQuery]
  have hsub :
      (lweDbMatrix D *ᵥ (A *ᵥ s + (fun k => (e k : ZMod (2 ^ w))) +
          fun k => if k = j then lweBlockScale w B else 0)) i -
        dotProduct ((lweDbMatrix (w := w) D * A) i) s =
      (((D (i, j)).val : ℤ) * 2 ^ (w - B) +
        (∑ k : Fin c, ((D (i, k)).val : ℤ) * e k : ℤ) : ZMod (2 ^ w)) := by
    rw [add_assoc, _root_.Matrix.mulVec_add, Pi.add_apply, _root_.Matrix.mulVec_mulVec]
    have hdot : dotProduct ((lweDbMatrix (w := w) D * A) i) s =
        ((lweDbMatrix (w := w) D * A) *ᵥ s) i := rfl
    rw [hdot, add_sub_cancel_left]
    exact lweDbMatrix_mulVec_noise_shift D e i j
  rw [hsub]
  have hlt : 2 ^ (B + 1) * (∑ k : Fin c, ((D (i, k)).val : ℤ) * e k).natAbs < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (natAbs_rowError_le D e he i)) hnoise
  exact lweDecodeBlock_eq_of_error hBw (D (i, j)).isLt hlt

/-- Serialized SimplePIR offline hint length is `r * n * w` bits (independent of the query
index `(i, j)`). -/
theorem simplePIRHint_comm_eq {r c n w B : ℕ} (D : Fin r × Fin c → Fin (2 ^ B))
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) :
    (Cslib.Matrix.toBinary (simplePIRHint D A)).length = r * n * w :=
  Cslib.Matrix.length_toBinary _

/-- **Exact SimplePIR online communication**: serialized online query (`c * w` bits) plus online
answer (`r * w` bits) equals `(r + c) * w` bits, completely independent of the LWE dimension `n`. -/
theorem simplePIROnline_comm_eq {r c n w B : ℕ} (D : Fin r × Fin c → Fin (2 ^ B))
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (s : Fin n → ZMod (2 ^ w))
    (e : Fin c → ℤ) (j : Fin c) :
    (Cslib.Matrix.toBinary
        (_root_.Matrix.of fun _ : Fin 1 => simplePIROnlineQuery B A s e j)).length +
      (Cslib.Matrix.toBinary
        (_root_.Matrix.of fun _ : Fin 1 =>
          simplePIROnlineAnswer D (simplePIROnlineQuery B A s e j))).length =
      (r + c) * w := by
  rw [Cslib.Matrix.length_toBinary, Cslib.Matrix.length_toBinary]
  ring

/-- Square-matrix threshold: for `r = c = s` with `2 * w < s * B` (i.e., `s > 2 * w / B`),
SimplePIR online communication `(s + s) * w` is strictly less than the database bit size
`s * s * B`. -/
theorem simplePIROnline_comm_lt_of_square {s w B : ℕ} (h : 2 * w < s * B) :
    (s + s) * w < s * s * B := by
  have hs : 0 < s := by
    by_contra hs0
    have : s = 0 := by omega
    subst this
    simp at h
  calc (s + s) * w = s * (2 * w) := by ring
    _ < s * (s * B) := Nat.mul_lt_mul_of_pos_left h hs
    _ = s * s * B := by ring

/-- **SimplePIR online communication beats one-round single-server IT-PIR** whenever
`(r + c) * w < r * c * B` (note: this compares online-phase communication against stateless
IT-PIR without an offline hint). -/
theorem simplePIROnline_beats_itpir {r c B w : ℕ} {S R Q A : Type}
    [Fintype S] [Unique S] [Fintype Q] [Fintype A]
    {P : Protocols.PIR.Scheme (Fin r × Fin c × Fin B) S R Q A}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate) (h : (r + c) * w < r * c * B) :
    (r + c) * w < Protocols.PIR.communication S Q A := by
  have hcard : Fintype.card (Fin r × Fin c × Fin B) = r * c * B := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_assoc]
  exact h.trans_le (hcard ▸ P.card_le_communication hcorr hpriv)

/-- **SimplePIR online communication beats one-round single-server block IT-PIR** whenever
`(r + c) * w < r * c * B`. -/
theorem simplePIROnline_beats_block_itpir {r c B w : ℕ} {S R Q A : Type}
    [Fintype S] [Unique S] [Fintype Q] [Fintype A]
    {P : Protocols.PIR.Scheme (Fin r × Fin c) S R Q A (Fin B → Bool)}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate) (h : (r + c) * w < r * c * B) :
    (r + c) * w < Protocols.PIR.communication S Q A := by
  have hcard : Fintype.card (Fin r × Fin c) * Fintype.card (Fin B) = r * c * B := by
    simp [Fintype.card_prod, Fintype.card_fin]
  exact h.trans_le (hcard ▸ P.card_mul_le_communication hcorr hpriv)

/-- **SimplePIR online communication beats interactive single-server block IT-PIR** whenever
`(r + c) * w < r * c * B`. -/
theorem simplePIROnline_beats_interactive_block_itpir {r c B w : ℕ} {C D : Type}
    {P : Protocols.PIR.InteractiveScheme (Fin r × Fin c) C D (Fin B → Bool)}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate) (h : (r + c) * w < r * c * B) :
    (r + c) * w < P.protocol.depth := by
  have hcard : Fintype.card (Fin r × Fin c) * Fintype.card (Fin B) = r * c * B := by
    simp [Fintype.card_prod, Fintype.card_fin]
  exact h.trans_le (hcard ▸ P.card_mul_le_depth hcorr hpriv)

/-! ### 6. Unconditional Non-Vacuity Witnesses -/

/-- Concrete joint witness at `n = 2, w = 8, η = 1, r = 4, c = 4, B = 2`
(`2 ^ 3 * (4 * 3 * 1) = 96 < 256 = 2 ^ 8`): jointly witnesses wrap-around rounding decoding
(`m = 0, err = -12`), zero-error correctness and exact wire bound `192` of `lweBlockMatrixCPIR`,
and zero-error correctness plus exact online wire length `64` of SimplePIR. -/
example (D : Fin 4 × Fin 4 → Fin (2 ^ 2)) (A : _root_.Matrix (Fin 4) (Fin 2) (ZMod (2 ^ 8)))
    (s : Fin 2 → ZMod (2 ^ 8)) (i j : Fin 4) :
    lweDecodeBlock 8 2 (((0 : ℤ) * 2 ^ (8 - 2) + (-12 : ℤ) : ZMod (2 ^ 8)).val) = 0 ∧
      (lweBlockMatrixCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) 4 4 2).IsCorrect ∧
      (lweBlockMatrixCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) 4 4 2).HasCommBound
        (fun _ => 192) ∧
      simplePIROnlineReconstruct 2 (simplePIRHint D A) s
        (simplePIROnlineAnswer D (simplePIROnlineQuery 2 A s (fun _ => -1) j)) i = D (i, j) ∧
      (Cslib.Matrix.toBinary
          (_root_.Matrix.of fun _ : Fin 1 => simplePIROnlineQuery 2 A s (fun _ => -1) j)).length +
        (Cslib.Matrix.toBinary
          (_root_.Matrix.of fun _ : Fin 1 =>
            simplePIROnlineAnswer D (simplePIROnlineQuery 2 A s (fun _ => -1) j))).length =
        64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact lweDecodeBlock_eq_of_error (m := 0) (err := -12) (by decide) (by decide) (by decide)
  · exact isCorrect_lweBlockMatrixCPIR fun _ => ⟨by decide, by decide⟩
  · exact (hasCommBound_lweBlockMatrixCPIR _ _ _ 4 4 2).mono fun _ => by decide
  · exact simplePIROnline_correct D A s (fun _ => -1) i j (η := 1) (by decide)
      (fun _ => by decide) (by decide)
  · exact simplePIROnline_comm_eq D A s (fun _ => -1) j

/-- Concrete SimplePIR online-communication separation witness at `r = c = 16, w = 12, B = 2,
η = 1`: noise bound `2 ^ 3 * (16 * 3 * 1) = 384 < 4096 = 2 ^ 12` and online communication
`(16 + 16) * 12 = 384 < 512 = 16 * 16 * 2`, strictly beating stateless single-server IT-PIR
(independent of any LWE dimension `n`). -/
example (n : ℕ) (D : Fin 16 × Fin 16 → Fin (2 ^ 2))
    (A : _root_.Matrix (Fin 16) (Fin n) (ZMod (2 ^ 12)))
    (s : Fin n → ZMod (2 ^ 12)) (i j : Fin 16) :
    simplePIROnlineReconstruct 2 (simplePIRHint D A) s
        (simplePIROnlineAnswer D (simplePIROnlineQuery 2 A s (fun _ => 1) j)) i = D (i, j) ∧
      (16 + 16) * 12 < Protocols.PIR.communication Unit Unit (Fin 16 × Fin 16 × Fin 2 → Bool) :=
  ⟨simplePIROnline_correct D A s (fun _ => 1) i j (η := 1) (by decide)
      (fun _ => by decide) (by decide),
    simplePIROnline_beats_itpir
      (Protocols.PIR.isCorrect_download (Fin 16 × Fin 16 × Fin 2))
      (Protocols.PIR.isPrivate_download (Fin 16 × Fin 16 × Fin 2))
      (simplePIROnline_comm_lt_of_square (by decide))⟩

/-- Concrete stateless one-round `lweBlockMatrixCPIR` separation witness at `n = 1, w = 12, η = 1,
r = c = 32, B = 2`: noise bound `2 ^ 3 * (32 * 3 * 1) = 768 < 4096 = 2 ^ 12` and total wire length
`(32 + 32) * (1 + 1) * 12 = 1536 < 2048 = 32 * 32 * 2`, strictly beating single-server IT-PIR. -/
example :
    let P := lweBlockMatrixCPIR (fun _ => 1) (fun _ => 12) (fun _ => 1) 32 32 2
    P.IsCorrect ∧ P.HasCommBound (fun _ => 1536) ∧
      1536 < Protocols.PIR.communication Unit Unit (Fin 32 × Fin 32 × Fin 2 → Bool) :=
  ⟨isCorrect_lweBlockMatrixCPIR fun _ => ⟨by decide, by decide⟩,
    (hasCommBound_lweBlockMatrixCPIR _ _ _ 32 32 2).mono fun _ => by decide,
    lweBlockComm_lt_itpir_communication (r := 32) (c := 32) (B := 2) (n := 1) (w := 12)
      (Protocols.PIR.isCorrect_download (Fin 32 × Fin 32 × Fin 2))
      (Protocols.PIR.isPrivate_download (Fin 32 × Fin 32 × Fin 2))
      (by decide)⟩

end PaperLib.InformationTheory.Cryptography.ComputationalPIR
