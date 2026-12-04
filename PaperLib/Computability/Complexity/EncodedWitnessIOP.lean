/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.InteractiveOracleProof

import PaperLib.Computability.Complexity.IOPTreeCombinators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Encoded-Witness IOPs, Interactive Local Decoders, and Sequential Repetition

Under standard Lean axioms, this module defines information-theoretic encoded-witness interactive
oracle proofs (EW-IOPs) and interactive local decoders over causal multi-round `IOPTree` verifiers,
together with zero-padded pullback, forgetful projection from algebraic-RAM decoders, and
`tRep`-fold sequential repetition sharing the round-`0` encoded oracle string:

1. **Information-theoretic EW-IOP (`EncodedWitnessIOP`)**: causal multi-round `IOPTree` protocol
   for a relation `R : Inst → Wit → Prop` over an encoded witness `Enc (encWit w)` with perfect
   completeness and soundness error at relative Hamming proximity `δ`.
2. **Information-theoretic interactive local decoder (`InteractiveLocalDecoder`)**: causal
   multi-round `IOPTree` decoder for `Enc : (Fin k → F) → Fin ℓ₀ → F`, with zero-padded pullback
   `pullbackPad` and forgetful projection `AlgInteractiveLocalDecoder.toInteractiveLocalDecoder`.
3. **Sequential repetition error amplification (`EncodedWitnessIOP.repeatSeq`,
   `InteractiveLocalDecoder.repeatSeq`)**: repeats any `IOPTree`-based EW-IOP or interactive
   local decoder `tRep` times with independent verifier coins while sharing the round-`0` oracle
   string, preserving perfect completeness, amplifying error from `ε₁` to `ε₁ ^ tRep`, and scaling
   rounds, proof length, query batches, proof queries, and verifier message length by `tRep`.

## Main definitions

* `PaperLib.Complexity.EncodedWitnessIOP`, `PaperLib.Complexity.InteractiveLocalDecoder`:
  information-theoretic EW-IOP and interactive local decoder structures.
* `PaperLib.Complexity.InteractiveLocalDecoder.pullbackPad`: zero-padded restriction pullback.
* `PaperLib.Complexity.AlgInteractiveLocalDecoder.toInteractiveLocalDecoder`: forgetful projection
  from `AlgInteractiveLocalDecoder` to `InteractiveLocalDecoder`.
* `PaperLib.Complexity.repAuxLen`, `PaperLib.Complexity.EncodedWitnessIOP.repeatSeq`,
  `PaperLib.Complexity.InteractiveLocalDecoder.repeatSeq`: `tRep`-fold sequential repetition
  combinators sharing round `0`.

## Main results

* `PaperLib.Complexity.InteractiveLocalDecoder.perfectCompleteness_pullbackPad`,
  `PaperLib.Complexity.InteractiveLocalDecoder.hasDecodingErrorAt_pullbackPad`: completeness and
  decoding-error preservation under zero-padded restriction.
* `PaperLib.Complexity.EncodedWitnessIOP.perfectCompleteness_repeatSeq`,
  `PaperLib.Complexity.EncodedWitnessIOP.hasSoundnessAt_repeatSeq`,
  `PaperLib.Complexity.EncodedWitnessIOP.support_verifier_repeatSeq_bounds`: completeness,
  exponential soundness amplification, and query/round/length scaling for EW-IOPs.
* `PaperLib.Complexity.InteractiveLocalDecoder.perfectCompleteness_repeatSeq`,
  `PaperLib.Complexity.InteractiveLocalDecoder.hasDecodingErrorAt_repeatSeq`,
  `PaperLib.Complexity.InteractiveLocalDecoder.support_decoder_repeatSeq_bounds`: completeness,
  exponential decoding-error amplification, and query/round/length scaling for interactive local
  decoders.

## References

* E. Ben-Sasson, A. Chiesa, and N. Spooner, *Interactive oracle proofs*, Proceedings of the 14th
  International Conference on Theory of Cryptography (TCC 2016-B), Part II, LNCS **9986**,
  Springer, 31–60, `doi:10.1007/978-3-662-53644-5_2`.
* O. Reingold, G. N. Rothblum, and R. D. Rothblum, *Constant-round interactive proofs for
  delegating computation*, Proceedings of the 48th Annual ACM Symposium on Theory of Computing
  (STOC 2016), ACM, 49–62, `doi:10.1145/2897518.2897652`.

## Tags

encoded-witness IOP, interactive local decoder, sequential repetition, error amplification,
interactive oracle proofs
-/

public section

open scoped BigOperators ENNReal
open PaperLib.Coding

namespace PaperLib.Complexity

universe u v w

/-! ### 1. Information-Theoretic EW-IOP and Interactive Local Decoder Carriers -/

/-- **Information-theoretic preprocessing encoded-witness interactive oracle proof (EW-IOP)** for
a binary relation `R : Inst → Wit → Prop` with witness embedding `encWit : Wit → Fin k → F` and
codeword map `Enc : (Fin k → F) → (Fin ℓ₀ → F)`. -/
@[ext]
structure EncodedWitnessIOP (F : Type u) {Inst : Type v} {Wit : Type w}
    (R : Inst → Wit → Prop) {k ℓ₀ : ℕ}
    (encWit : Wit → Fin k → F) (Enc : (Fin k → F) → (Fin ℓ₀ → F)) where
  /-- Number of auxiliary prover strings after the round-`0` encoded witness `π₀`. -/
  auxRounds : Inst → ℕ
  /-- Lengths of auxiliary prover strings on instance `x`. -/
  auxLen : (x : Inst) → Fin (auxRounds x) → ℕ
  /-- Randomized IOP verifier tree on instance `x`. -/
  verifier : (x : Inst) →
    PMF (IOPTree (auxRounds x + 1) (Fin.cons ℓ₀ (auxLen x)) (List F) F Unit Unit Bool 0)
  /-- Honest causal IOP prover on `(x, w)`. -/
  honestProver : (x : Inst) → (w : Wit) →
    CausalIOPProver (auxRounds x + 1) (Fin.cons ℓ₀ (auxLen x)) (List F) F
  /-- Honest round-`0` proof string on every valid pair `R x w` equals `Enc (encWit w)`. -/
  honest_first_msg : ∀ (x : Inst) (w : Wit), R x w →
    honestProver x w 0 Fin.elim0 = Enc (encWit w)

namespace EncodedWitnessIOP

variable {F : Type u} {Inst : Type v} {Wit : Type w}
  {R : Inst → Wit → Prop} {k ℓ₀ : ℕ} {encWit : Wit → Fin k → F}
  {Enc : (Fin k → F) → (Fin ℓ₀ → F)}

/-- Set of encodings of valid witnesses for instance `x`: `{Enc (encWit w) | R x w}`. -/
@[expose]
def validCodewords (R : Inst → Wit → Prop) (encWit : Wit → Fin k → F)
    (Enc : (Fin k → F) → (Fin ℓ₀ → F)) (x : Inst) : Set (Fin ℓ₀ → F) :=
  {c | ∃ w : Wit, R x w ∧ Enc (encWit w) = c}

/-- Acceptance distribution of `E` on instance `x` against causal prover `P`. -/
@[expose]
noncomputable def runDist (E : EncodedWitnessIOP F R encWit Enc) (x : Inst)
    (P : CausalIOPProver (E.auxRounds x + 1) (Fin.cons ℓ₀ (E.auxLen x)) (List F) F) :
    PMF Bool :=
  (E.verifier x).map fun t ↦ IOPTree.eval (fun _ ↦ PUnit.unit) P Fin.elim0 t

/-- Explicit map characterization of `EncodedWitnessIOP.runDist`. -/
theorem runDist_eq (E : EncodedWitnessIOP F R encWit Enc) (x : Inst)
    (P : CausalIOPProver (E.auxRounds x + 1) (Fin.cons ℓ₀ (E.auxLen x)) (List F) F) :
    E.runDist x P =
      (E.verifier x).map fun t ↦ IOPTree.eval (fun _ ↦ PUnit.unit) P Fin.elim0 t := rfl

/-- Perfect completeness of an `EncodedWitnessIOP`. -/
@[expose]
def PerfectCompleteness (E : EncodedWitnessIOP F R encWit Enc) : Prop :=
  ∀ (x : Inst) (w : Wit), R x w → E.runDist x (E.honestProver x w) true = 1

/-- Encoded-witness soundness error `εSound` at proximity parameter `δ`: whenever the cheating
prover's round-`0` message `P 0 Fin.elim0` is strictly more than `δ`-far from
`validCodewords R encWit Enc x`, the verifier accepts with probability at most `εSound`. -/
@[expose]
def HasSoundnessAt [DecidableEq F] (E : EncodedWitnessIOP F R encWit Enc)
    (δ εSound : ℝ) : Prop :=
  ∀ (x : Inst)
    (P : CausalIOPProver (E.auxRounds x + 1) (Fin.cons ℓ₀ (E.auxLen x)) (List F) F),
    δ < relHammingDistSet (P 0 Fin.elim0) (validCodewords R encWit Enc x) →
    E.runDist x P true ≤ ENNReal.ofReal εSound

end EncodedWitnessIOP

/-- **Information-theoretic interactive local decoder** for an encoding
`Enc : (Fin k → F) → (Fin ℓ₀ → F)`. -/
@[ext]
structure InteractiveLocalDecoder (F : Type u) {k ℓ₀ : ℕ}
    (_Enc : (Fin k → F) → (Fin ℓ₀ → F)) where
  /-- Number of auxiliary prover proof-string rounds. -/
  auxRounds : ℕ
  /-- Lengths of the prover's auxiliary proof strings. -/
  auxLen : Fin auxRounds → ℕ
  /-- Randomized decoder interaction tree on position list `I`. -/
  decoder : (I : List (Fin k)) →
    PMF (IOPTree (auxRounds + 1) (Fin.cons ℓ₀ auxLen) (List F) F Unit Unit
      (Option (List F)) 0)
  /-- Honest prover's causal auxiliary proof strings on `(w, I)`. -/
  honestProver : (w : Fin k → F) → (I : List (Fin k)) →
    (j : Fin auxRounds) → (Fin (j.val + 1) → List F) → Fin (auxLen j) → F

namespace InteractiveLocalDecoder

variable {F : Type u} {k ℓ₀ : ℕ} {Enc : (Fin k → F) → (Fin ℓ₀ → F)}

/-- Output distribution of `D` on position list `I`, oracle string `π`, and auxiliary prover
`P_aux`. -/
@[expose]
noncomputable def runDist (D : InteractiveLocalDecoder F Enc) (I : List (Fin k))
    (π : Fin ℓ₀ → F)
    (P_aux : (j : Fin D.auxRounds) → (Fin (j.val + 1) → List F) → Fin (D.auxLen j) → F) :
    PMF (Option (List F)) :=
  (D.decoder I).map fun t ↦
    IOPTree.eval (fun _ ↦ PUnit.unit) (withOracleString π P_aux) Fin.elim0 t

/-- Explicit map characterization of `InteractiveLocalDecoder.runDist`. -/
theorem runDist_eq (D : InteractiveLocalDecoder F Enc) (I : List (Fin k))
    (π : Fin ℓ₀ → F)
    (P_aux : (j : Fin D.auxRounds) → (Fin (j.val + 1) → List F) → Fin (D.auxLen j) → F) :
    D.runDist I π P_aux =
      (D.decoder I).map fun t ↦
        IOPTree.eval (fun _ ↦ PUnit.unit) (withOracleString π P_aux) Fin.elim0 t := rfl

/-- Perfect completeness of an `InteractiveLocalDecoder`. -/
@[expose]
def PerfectCompleteness (D : InteractiveLocalDecoder F Enc) : Prop :=
  ∀ (w : Fin k → F) (I : List (Fin k)),
    D.runDist I (Enc w) (D.honestProver w I) (some (restrictPositions w I)) = 1

/-- Decoding-error bound `εDec : ℕ → ℝ` at proximity parameter `δ`. -/
@[expose]
def HasDecodingErrorAt [DecidableEq F] (D : InteractiveLocalDecoder F Enc)
    (δ : ℝ) (εDec : ℕ → ℝ) : Prop :=
  ∀ (I : List (Fin k)) (w : Fin k → F) (π : Fin ℓ₀ → F)
    (P_aux : (j : Fin D.auxRounds) → (Fin (j.val + 1) → List F) → Fin (D.auxLen j) → F),
    finRelHammingDist π (Enc w) ≤ δ →
    (D.runDist I π P_aux).toOuterMeasure
      {out | out ≠ some (restrictPositions w I) ∧ out ≠ none} ≤
        ENNReal.ofReal (εDec I.length)

/-- Pull back an `InteractiveLocalDecoder` along a zero-padded restriction `k' ≤ k`
(`Enc' = Enc ∘ LinearEncodableCode.zeroPadLinear F hk`). -/
@[expose]
def pullbackPad [CommSemiring F] {k' : ℕ} (hk : k' ≤ k) (D : InteractiveLocalDecoder F Enc) :
    InteractiveLocalDecoder F (Enc ∘ LinearEncodableCode.zeroPadLinear F hk) where
  auxRounds := D.auxRounds
  auxLen := D.auxLen
  decoder I := D.decoder (I.map (Fin.castLE hk))
  honestProver w I :=
    D.honestProver (LinearEncodableCode.zeroPadLinear F hk w) (I.map (Fin.castLE hk))

private lemma restrictPositions_zeroPadLinear [CommSemiring F] {k' : ℕ} (hk : k' ≤ k)
    (w : Fin k' → F) (I : List (Fin k')) :
    restrictPositions (LinearEncodableCode.zeroPadLinear F hk w) (I.map (Fin.castLE hk)) =
      restrictPositions w I := by
  rw [restrictPositions_map]
  congr 1; funext i
  exact LinearEncodableCode.zeroPadLinear_castLE hk w i

/-- `pullbackPad` preserves `PerfectCompleteness`. -/
theorem perfectCompleteness_pullbackPad [CommSemiring F] {k' : ℕ} (hk : k' ≤ k)
    {D : InteractiveLocalDecoder F Enc} (hD : D.PerfectCompleteness) :
    (D.pullbackPad hk).PerfectCompleteness := fun w I ↦ by
  rw [← restrictPositions_zeroPadLinear hk w I]
  exact hD (LinearEncodableCode.zeroPadLinear F hk w) (I.map (Fin.castLE hk))

/-- `pullbackPad` preserves `HasDecodingErrorAt`. -/
theorem hasDecodingErrorAt_pullbackPad [CommSemiring F] [DecidableEq F] {k' : ℕ} (hk : k' ≤ k)
    {D : InteractiveLocalDecoder F Enc} {δ : ℝ} {εDec : ℕ → ℝ}
    (hD : D.HasDecodingErrorAt δ εDec) :
    (D.pullbackPad hk).HasDecodingErrorAt δ εDec := fun I w π P_aux hdist ↦ by
  simpa [pullbackPad, runDist, restrictPositions_zeroPadLinear] using
    hD (I.map (Fin.castLE hk)) (LinearEncodableCode.zeroPadLinear F hk w) π P_aux hdist

end InteractiveLocalDecoder

/-- Forget the algebraic-RAM components of an `AlgInteractiveLocalDecoder`, retaining its
underlying `InteractiveLocalDecoder`. -/
@[expose]
def AlgInteractiveLocalDecoder.toInteractiveLocalDecoder
    {F : Type u} [CommRing F] [Inv F] [DecidableEq F] {k ℓ₀ : ℕ}
    {Enc : (Fin k → F) → (Fin ℓ₀ → F)}
    (D : AlgInteractiveLocalDecoder F Enc) : InteractiveLocalDecoder F Enc where
  auxRounds := D.auxRounds
  auxLen := D.auxLen
  decoder := D.decoder
  honestProver := D.honestProver

/-- Forgetting algebraic-RAM components via `toInteractiveLocalDecoder` preserves
`PerfectCompleteness`. -/
theorem AlgInteractiveLocalDecoder.perfectCompleteness_toInteractiveLocalDecoder
    {F : Type u} [CommRing F] [Inv F] [DecidableEq F] {k ℓ₀ : ℕ}
    {Enc : (Fin k → F) → (Fin ℓ₀ → F)} {D : AlgInteractiveLocalDecoder F Enc}
    (hD : D.PerfectCompleteness) : D.toInteractiveLocalDecoder.PerfectCompleteness :=
  hD

/-- Forgetting algebraic-RAM components via `toInteractiveLocalDecoder` preserves
`HasDecodingErrorAt`. -/
theorem AlgInteractiveLocalDecoder.hasDecodingErrorAt_toInteractiveLocalDecoder
    {F : Type u} [CommRing F] [Inv F] [DecidableEq F] {k ℓ₀ : ℕ}
    {Enc : (Fin k → F) → (Fin ℓ₀ → F)} {D : AlgInteractiveLocalDecoder F Enc}
    {δ : ℝ} {εDec : ℕ → ℝ} (hD : D.HasDecodingErrorAt δ εDec) :
    D.toInteractiveLocalDecoder.HasDecodingErrorAt δ εDec :=
  hD

/-! ### 2. Sequential Repetition Combinators for EW-IOPs and Interactive Local Decoders -/

/-- Auxiliary proof-string lengths for `tRep`-fold sequential repetition of an `r`-round
protocol. -/
@[expose]
def repAuxLen (tRep : ℕ) {r : ℕ} (auxLen : Fin r → ℕ) : Fin (tRep * r) → ℕ :=
  fun j ↦ auxLen ⟨j.val % r,
    Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt))⟩

private lemma add_mod_zero {off r : ℕ} (h : off % r = 0) : (off + r) % r = 0 := by
  rw [Nat.add_mod, h, Nat.mod_self, Nat.zero_add, Nat.zero_mod]

private lemma hoff_head {off rem r totR : ℕ} (h : off + (rem + 1) * r ≤ totR) : off + r ≤ totR := by
  have : r ≤ (rem + 1) * r := Nat.le_mul_of_pos_left r (Nat.succ_pos rem); omega

private lemma hoff_tail {off rem r totR : ℕ} (h : off + (rem + 1) * r ≤ totR) :
    off + r + rem * r ≤ totR := by
  have : (rem + 1) * r = r + rem * r := by ring
  omega

private lemma sum_repAuxLen {r : ℕ} (auxLen : Fin r → ℕ) :
    ∀ tRep : ℕ, (∑ j : Fin (tRep * r), repAuxLen tRep auxLen j) =
      tRep * (∑ j : Fin r, auxLen j)
  | 0 => by simp
  | tRep + 1 => by
    let e : Fin ((tRep + 1) * r) ≃ Fin (tRep * r + r) := finCongr (by ring)
    calc (∑ j : Fin ((tRep + 1) * r), repAuxLen (tRep + 1) auxLen j)
        = ∑ j : Fin (tRep * r + r), repAuxLen (tRep + 1) auxLen (e.symm j) :=
            (Equiv.sum_comp e.symm _).symm
      _ = (∑ j : Fin (tRep * r), repAuxLen (tRep + 1) auxLen (e.symm (Fin.castAdd r j))) +
            (∑ k : Fin r, repAuxLen (tRep + 1) auxLen (e.symm (Fin.natAdd (tRep * r) k))) :=
            Fin.sum_univ_add (fun j ↦ repAuxLen (tRep + 1) auxLen (e.symm j))
      _ = (∑ j : Fin (tRep * r), repAuxLen tRep auxLen j) + (∑ k : Fin r, auxLen k) := by
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ congrArg auxLen (Fin.ext ?_)
            simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
            rw [mul_comm tRep r, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
      _ = tRep * (∑ j : Fin r, auxLen j) + (∑ j : Fin r, auxLen j) := by
            rw [sum_repAuxLen auxLen tRep]
      _ = (tRep + 1) * (∑ j : Fin r, auxLen j) := by ring

private def padEmptyMsgs {F : Type u} {a b : ℕ} (msgs : Fin a → List F) : Fin b → List F :=
  fun i ↦ if h : i.val < a then msgs ⟨i.val, h⟩ else []

private lemma padEmptyMsgs_snoc {F : Type u} {cur target : ℕ} (_h : cur < target)
    (msgs : Fin cur → List F) :
    padEmptyMsgs (b := target) (Fin.snoc (α := fun _ ↦ List F) msgs []) =
      padEmptyMsgs (b := target) msgs := by
  funext i; dsimp only [padEmptyMsgs]
  by_cases h1 : i.val < cur
  · have h2 : i.val < cur + 1 := by omega
    rw [dite_eq_left h2, dite_eq_left h1]
    have hcs : (⟨i.val, h2⟩ : Fin (cur + 1)) = (⟨i.val, h1⟩ : Fin cur).castSucc := rfl
    rw [hcs, Fin.snoc_castSucc]
  · by_cases h2 : i.val < cur + 1
    · have hlast : (⟨i.val, h2⟩ : Fin (cur + 1)) = Fin.last cur :=
        Fin.ext (by simp only [Fin.val_last]; omega)
      rw [dite_eq_left h2, hlast, Fin.snoc_last, dite_eq_right h1]
    · rw [dite_eq_right h2, dite_eq_right h1]

private def padRoundTo {totR : ℕ} {proofLen' : Fin (totR + 1) → ℕ} {F : Type u} {Out : Type*}
    (target : ℕ) (htarget : target ≤ totR) (cur : ℕ) (hcur : cur ≤ target)
    (cont : IOPTree (totR + 1) proofLen' (List F) F Unit Unit Out target) :
    IOPTree (totR + 1) proofLen' (List F) F Unit Unit Out cur :=
  if h : cur = target then h ▸ cont
  else IOPTree.sendMsg (by omega) [] (padRoundTo target htarget (cur + 1) (by omega) cont)
termination_by target - cur

private lemma padRoundTo_props {totR : ℕ} {proofLen' : Fin (totR + 1) → ℕ}
    {F : Type u} {Out : Type*} (target : ℕ) (htarget : target ≤ totR)
    (P : CausalIOPProver (totR + 1) proofLen' (List F) F)
    (cont : IOPTree (totR + 1) proofLen' (List F) F Unit Unit Out target)
    (cur : ℕ) (hcur : cur ≤ target) (msgs : Fin cur → List F) :
    let t := padRoundTo target htarget cur hcur cont
    t.eval (fun _ ↦ PUnit.unit) P msgs = cont.eval (fun _ ↦ PUnit.unit) P (padEmptyMsgs msgs) ∧
    t.batchesMade (fun _ ↦ PUnit.unit) P msgs =
      cont.batchesMade (fun _ ↦ PUnit.unit) P (padEmptyMsgs msgs) ∧
    t.proofQueriesMade (fun _ ↦ PUnit.unit) P msgs =
      cont.proofQueriesMade (fun _ ↦ PUnit.unit) P (padEmptyMsgs msgs) ∧
    t.verMsgCostMade List.length (fun _ ↦ PUnit.unit) P msgs =
      cont.verMsgCostMade List.length (fun _ ↦ PUnit.unit) P (padEmptyMsgs msgs) := by
  unfold padRoundTo; split_ifs with h
  · subst h
    have hp : padEmptyMsgs msgs = msgs := funext fun i ↦ by simp [padEmptyMsgs, i.isLt]
    simp [hp]
  · have hih := padRoundTo_props target htarget P cont (cur + 1) (by omega)
      (Fin.snoc (α := fun _ ↦ List F) msgs [])
    rw [padEmptyMsgs_snoc (by omega)] at hih
    simpa [IOPTree.eval_sendMsg, IOPTree.batchesMade_sendMsg, IOPTree.proofQueriesMade_sendMsg,
      IOPTree.verMsgCostMade_sendMsg] using hih
termination_by target - cur

section ShiftTree

variable {r totR : ℕ} {proofLen : Fin (r + 1) → ℕ} {proofLen' : Fin (totR + 1) → ℕ}
  {F : Type u} {Out : Type v} {Out' : Type*}

private def shiftAddr (off : ℕ) (hoff : off + r ≤ totR) (h0 : proofLen 0 = proofLen' 0)
    (hloc : ∀ j : Fin r, proofLen j.succ = proofLen' ⟨off + j.val + 1, by omega⟩)
    (a : Σ j : Fin (r + 1), Fin (proofLen j)) :
    Σ j : Fin (totR + 1), Fin (proofLen' j) :=
  if ha0 : a.fst.val = 0 then
    ⟨0, a.snd.cast ((congrArg proofLen (Fin.ext ha0)).trans h0)⟩
  else
    let j : Fin r := ⟨a.fst.val - 1, by omega⟩
    ⟨⟨off + j.val + 1, by omega⟩,
      a.snd.cast ((congrArg proofLen (Fin.ext (by simp [j]; omega) : a.fst = j.succ)).trans
        (hloc j))⟩

private lemma shiftAddr_causal (off : ℕ) (hoff : off + r ≤ totR) (h0 : proofLen 0 = proofLen' 0)
    (hloc : ∀ j : Fin r, proofLen j.succ = proofLen' ⟨off + j.val + 1, by omega⟩)
    {cur : ℕ} (a : Σ j : Fin (r + 1), Fin (proofLen j)) (ha : a.fst.val ≤ cur) :
    (shiftAddr off hoff h0 hloc a).fst.val ≤ off + cur := by
  dsimp only [shiftAddr]; split_ifs with ha0
  · exact Nat.zero_le _
  · dsimp only; omega

private def induceProver (off : ℕ) (hoff : off + r ≤ totR) (h0 : proofLen 0 = proofLen' 0)
    (hloc : ∀ j : Fin r, proofLen j.succ = proofLen' ⟨off + j.val + 1, by omega⟩)
    (P' : CausalIOPProver (totR + 1) proofLen' (List F) F)
    (prefixMsgs : Fin off → List F) :
    CausalIOPProver (r + 1) proofLen (List F) F := fun a msgs pos ↦
  if ha0 : a.val = 0 then
    P' 0 Fin.elim0 (pos.cast ((congrArg proofLen (Fin.ext ha0)).trans h0))
  else
    let j : Fin r := ⟨a.val - 1, by omega⟩
    let msgs' : Fin (off + j.val + 1) → List F :=
      appendMsgs (a := off) (b := j.val + 1) prefixMsgs fun t ↦
        msgs ⟨t.val, by have ht := t.isLt; dsimp [j] at ht; omega⟩
    P' ⟨off + j.val + 1, by omega⟩ msgs'
      (pos.cast ((congrArg proofLen (Fin.ext (by simp [j]; omega) : a = j.succ)).trans (hloc j)))

private lemma snoc_appendMsgs_loc {off cur : ℕ}
    (prefixMsgs : Fin off → List F) (locMsgs : Fin cur → List F) (m : List F) :
    Fin.snoc (α := fun _ ↦ List F) (appendMsgs prefixMsgs locMsgs) m =
      appendMsgs prefixMsgs (Fin.snoc (α := fun _ ↦ List F) locMsgs m) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last, appendMsgs_of_ge _ _ _ (by simp)]
    have hlast : (⟨(Fin.last (off + cur)).val - off, by simp⟩ : Fin (cur + 1)) =
        Fin.last cur := Fin.ext (by simp)
    rw [hlast, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    by_cases h1 : j.val < off
    · rw [appendMsgs_of_lt _ _ _ h1, appendMsgs_of_lt _ _ _ (by simpa using h1)]; rfl
    · rw [appendMsgs_of_ge _ _ _ h1, appendMsgs_of_ge _ _ _ (by simpa using h1)]
      have hcs : (⟨j.castSucc.val - off, by
            have := j.isLt; simp only [Fin.val_castSucc]; omega⟩ : Fin (cur + 1)) =
          (⟨j.val - off, by have := j.isLt; omega⟩ : Fin cur).castSucc := Fin.ext (by simp)
      rw [hcs, Fin.snoc_castSucc]

private lemma appendMsgs_elim0 {off : ℕ} (prefixMsgs : Fin off → List F) :
    appendMsgs prefixMsgs Fin.elim0 = prefixMsgs :=
  funext fun i ↦ appendMsgs_of_lt _ _ _ i.isLt

private lemma readBatch_shiftAddr {cur : ℕ} (off : ℕ) (hoff : off + r ≤ totR)
    (h0 : proofLen 0 = proofLen' 0)
    (hloc : ∀ j : Fin r, proofLen j.succ = proofLen' ⟨off + j.val + 1, by omega⟩)
    (P' : CausalIOPProver (totR + 1) proofLen' (List F) F)
    (prefixMsgs : Fin off → List F) (locMsgs : Fin cur → List F)
    (addrs : List (Σ j : Fin (r + 1), Fin (proofLen j)))
    (hcausal : ∀ a ∈ addrs, a.fst.val ≤ cur)
    (hcausal' : ∀ a' ∈ addrs.map (shiftAddr off hoff h0 hloc), a'.fst.val ≤ off + cur) :
    (IOPTree.readBatch P' (appendMsgs prefixMsgs locMsgs) (addrs.map (shiftAddr off hoff h0 hloc))
        hcausal' ∘ Fin.cast (List.length_map _).symm) =
      IOPTree.readBatch (induceProver off hoff h0 hloc P' prefixMsgs) locMsgs addrs hcausal := by
  funext k
  have hk_lt : k.val < (addrs.map (shiftAddr off hoff h0 hloc)).length := by
    rw [List.length_map]; exact k.isLt
  have ha_le : addrs[k.val].fst.val ≤ cur := hcausal _ (List.getElem_mem k.isLt)
  have ha'_eq : (addrs.map (shiftAddr off hoff h0 hloc))[k.val] =
      shiftAddr off hoff h0 hloc addrs[k.val] := by simp
  rw [Function.comp_apply,
    IOPTree.readBatch_eq_of_getElem P' (appendMsgs prefixMsgs locMsgs) hcausal'
      (k.cast (List.length_map _).symm) ha'_eq
      (shiftAddr_causal off hoff h0 hloc addrs[k.val] ha_le),
    IOPTree.readBatch_eq_of_getElem _ locMsgs hcausal k rfl ha_le]
  have hP0 : ∀ (r₁ r₂ : Fin (totR + 1)) (hr : r₁ = r₂)
      (m₁ : Fin r₁.val → List F) (m₂ : Fin r₂.val → List F)
      (hm : ∀ u : Fin r₁.val, m₁ u = m₂ (u.cast (by rw [hr])))
      (p₁ : Fin (proofLen' r₁)) (p₂ : Fin (proofLen' r₂)) (hp : p₁.val = p₂.val),
      P' r₁ m₁ p₁ = P' r₂ m₂ p₂ := by
    rintro r₁ _ rfl m₁ m₂ hm p₁ p₂ hp
    rw [show m₁ = m₂ from funext fun u ↦ by simpa using hm u, Fin.ext hp]
  by_cases ha0 : addrs[k.val].fst.val = 0
  · have hfst : (shiftAddr off hoff h0 hloc addrs[k.val]).fst = 0 := by
      dsimp only [shiftAddr]; rw [dite_eq_left ha0]
    have hsnd : (shiftAddr off hoff h0 hloc addrs[k.val]).snd.val = addrs[k.val].snd.val := by
      dsimp only [shiftAddr]; rw [dite_eq_left ha0]; rfl
    have hind : induceProver off hoff h0 hloc P' prefixMsgs addrs[k.val].fst
          (fun t ↦ locMsgs ⟨t.val, Nat.lt_of_lt_of_le t.isLt ha_le⟩) addrs[k.val].snd =
        P' 0 Fin.elim0 (addrs[k.val].snd.cast ((congrArg proofLen (Fin.ext ha0)).trans h0)) := by
      dsimp only [induceProver]; rw [dite_eq_left ha0]
    rw [hind]
    exact hP0 _ 0 hfst _ Fin.elim0
      (fun u ↦ absurd (lt_of_lt_of_eq u.isLt (congrArg Fin.val hfst)) (by simp))
      _ _ (by simp [hsnd])
  · let j : Fin r := ⟨addrs[k.val].fst.val - 1, by omega⟩
    let rTarget : Fin (totR + 1) := ⟨off + j.val + 1, by omega⟩
    have hfst : (shiftAddr off hoff h0 hloc addrs[k.val]).fst = rTarget := by
      dsimp only [shiftAddr]; rw [dite_eq_right ha0]
    have hsnd : (shiftAddr off hoff h0 hloc addrs[k.val]).snd.val = addrs[k.val].snd.val := by
      dsimp only [shiftAddr]; rw [dite_eq_right ha0]; rfl
    have hind : induceProver off hoff h0 hloc P' prefixMsgs addrs[k.val].fst
          (fun t ↦ locMsgs ⟨t.val, Nat.lt_of_lt_of_le t.isLt ha_le⟩) addrs[k.val].snd =
        P' rTarget (appendMsgs (a := off) (b := j.val + 1) prefixMsgs fun t ↦
          locMsgs ⟨t.val, Nat.lt_of_lt_of_le t.isLt (by dsimp [j] at *; omega)⟩)
          (addrs[k.val].snd.cast ((congrArg proofLen (Fin.ext (by simp [j]; omega) :
            addrs[k.val].fst = j.succ)).trans (hloc j))) := by
      dsimp only [induceProver]; rw [dite_eq_right ha0]
    rw [hind]
    refine hP0 _ rTarget hfst _ _ (fun u ↦ ?_) _ _ (by simp [hsnd])
    dsimp only [Fin.cast]
    by_cases hu : u.val < off
    · rw [appendMsgs_of_lt _ _ _ hu, appendMsgs_of_lt _ _ _ hu]
    · rw [appendMsgs_of_ge _ _ _ hu, appendMsgs_of_ge _ _ _ hu]

private def shiftAndBind (off : ℕ) (hoff : off + r ≤ totR) (h0 : proofLen 0 = proofLen' 0)
    (hloc : ∀ j : Fin r, proofLen j.succ = proofLen' ⟨off + j.val + 1, by omega⟩)
    (cont : Out → IOPTree (totR + 1) proofLen' (List F) F Unit Unit Out' (off + r)) :
    {cur : ℕ} → cur ≤ r →
    IOPTree (r + 1) proofLen (List F) F Unit Unit Out cur →
    IOPTree (totR + 1) proofLen' (List F) F Unit Unit Out' (off + cur)
  | cur, hcur, .ret v => padRoundTo (off + r) hoff (off + cur) (by omega) (cont v)
  | cur, hcur, .sendMsg hlt m next =>
    IOPTree.sendMsg (by omega) m
      (shiftAndBind off hoff h0 hloc cont (cur := cur + 1) (by omega) next)
  | cur, hcur, .queryProofBatch addrs hcausal next =>
    IOPTree.queryProofBatch (addrs.map (shiftAddr off hoff h0 hloc))
      (fun a' ha' ↦ by
        rw [List.mem_map] at ha'; obtain ⟨a, ha, rfl⟩ := ha'
        exact shiftAddr_causal off hoff h0 hloc a (hcausal a ha))
      (fun ans ↦
        shiftAndBind off hoff h0 hloc cont hcur
          (next (ans ∘ Fin.cast (List.length_map _).symm)))
  | cur, hcur, .queryOracle q next =>
    IOPTree.queryOracle q fun a ↦ shiftAndBind off hoff h0 hloc cont hcur (next a)

private lemma shiftAndBind_fullMsgs (off : ℕ) (hoff : off + r ≤ totR)
    (h0 : proofLen 0 = proofLen' 0)
    (hloc : ∀ j : Fin r, proofLen j.succ = proofLen' ⟨off + j.val + 1, by omega⟩)
    (P' : CausalIOPProver (totR + 1) proofLen' (List F) F) (prefixMsgs : Fin off → List F) :
    ∀ {cur : ℕ} (hcur : cur ≤ r) (locMsgs : Fin cur → List F)
      (t : IOPTree (r + 1) proofLen (List F) F Unit Unit Out cur),
      ∃ fullMsgs : Fin (off + r) → List F,
        ∀ cont : Out → IOPTree (totR + 1) proofLen' (List F) F Unit Unit Out' (off + r),
          let P_loc := induceProver off hoff h0 hloc P' prefixMsgs
          let out := t.eval (fun _ ↦ PUnit.unit) P_loc locMsgs
          let sh := shiftAndBind off hoff h0 hloc cont hcur t
          sh.eval (fun _ ↦ PUnit.unit) P' (appendMsgs prefixMsgs locMsgs) =
            (cont out).eval (fun _ ↦ PUnit.unit) P' fullMsgs ∧
          sh.batchesMade (fun _ ↦ PUnit.unit) P' (appendMsgs prefixMsgs locMsgs) =
            t.batchesMade (fun _ ↦ PUnit.unit) P_loc locMsgs +
              (cont out).batchesMade (fun _ ↦ PUnit.unit) P' fullMsgs ∧
          sh.proofQueriesMade (fun _ ↦ PUnit.unit) P' (appendMsgs prefixMsgs locMsgs) =
            t.proofQueriesMade (fun _ ↦ PUnit.unit) P_loc locMsgs +
              (cont out).proofQueriesMade (fun _ ↦ PUnit.unit) P' fullMsgs ∧
          sh.verMsgCostMade List.length (fun _ ↦ PUnit.unit) P' (appendMsgs prefixMsgs locMsgs) =
            t.verMsgCostMade List.length (fun _ ↦ PUnit.unit) P_loc locMsgs +
              (cont out).verMsgCostMade List.length (fun _ ↦ PUnit.unit) P' fullMsgs
  | cur, hcur, locMsgs, .ret v =>
    ⟨padEmptyMsgs (appendMsgs prefixMsgs locMsgs), fun cont ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := padRoundTo_props (off + r) hoff P' (cont v) (off + cur) (by omega)
        (appendMsgs prefixMsgs locMsgs)
      exact ⟨h1, by simpa [shiftAndBind] using h2, by simpa [shiftAndBind] using h3,
        by simpa [shiftAndBind] using h4⟩⟩
  | cur, hcur, locMsgs, .sendMsg hlt m next => by
    obtain ⟨fullMsgs, hfn⟩ :=
      shiftAndBind_fullMsgs off hoff h0 hloc P' prefixMsgs (cur := cur + 1) (by omega)
        (Fin.snoc (α := fun _ ↦ List F) locMsgs m) next
    refine ⟨fullMsgs, fun cont ↦ ?_⟩
    obtain ⟨hev, hbt, hpq, hvm⟩ := hfn cont
    refine ⟨by simpa [shiftAndBind, snoc_appendMsgs_loc] using hev,
      by simpa [shiftAndBind, snoc_appendMsgs_loc] using hbt,
      by simpa [shiftAndBind, snoc_appendMsgs_loc] using hpq, ?_⟩
    simp only [shiftAndBind, IOPTree.verMsgCostMade_sendMsg, IOPTree.eval_sendMsg,
      snoc_appendMsgs_loc]
    rw [hvm, add_assoc]
  | cur, hcur, locMsgs, .queryProofBatch addrs hcausal next => by
    let P_loc := induceProver off hoff h0 hloc P' prefixMsgs
    have hcausal' : ∀ a' ∈ addrs.map (shiftAddr off hoff h0 hloc), a'.1.val ≤ off + cur := by
      intro a' ha'; rw [List.mem_map] at ha'; obtain ⟨a, ha, rfl⟩ := ha'
      exact shiftAddr_causal off hoff h0 hloc a (hcausal a ha)
    have hrb := readBatch_shiftAddr off hoff h0 hloc P' prefixMsgs locMsgs addrs hcausal hcausal'
    obtain ⟨fullMsgs, hfn⟩ :=
      shiftAndBind_fullMsgs off hoff h0 hloc P' prefixMsgs hcur locMsgs
        (next (IOPTree.readBatch P_loc locMsgs addrs hcausal))
    refine ⟨fullMsgs, fun cont ↦ ?_⟩
    obtain ⟨hev, hbt, hpq, hvm⟩ := hfn cont
    refine ⟨by simp only [shiftAndBind, IOPTree.eval_queryProofBatch, hrb]; exact hev,
      by simp only [shiftAndBind, IOPTree.batchesMade_queryProofBatch,
          IOPTree.eval_queryProofBatch, hrb]; rw [hbt]; ring,
      by simp only [shiftAndBind, IOPTree.proofQueriesMade_queryProofBatch,
          IOPTree.eval_queryProofBatch, List.length_map, hrb]; rw [hpq]; ring,
      by simp only [shiftAndBind, IOPTree.verMsgCostMade_queryProofBatch,
          IOPTree.eval_queryProofBatch, hrb]; exact hvm⟩
  | cur, hcur, locMsgs, .queryOracle q next =>
    shiftAndBind_fullMsgs off hoff h0 hloc P' prefixMsgs hcur locMsgs (next PUnit.unit)

end ShiftTree

private lemma seq_h0 {r totR ℓ₀ : ℕ} {auxLen : Fin r → ℕ} {auxLen' : Fin totR → ℕ} :
    Fin.cons (α := fun _ ↦ ℕ) ℓ₀ auxLen 0 = Fin.cons (α := fun _ ↦ ℕ) ℓ₀ auxLen' 0 := rfl

private lemma seq_hloc {r totR ℓ₀ : ℕ} {auxLen : Fin r → ℕ} {auxLen' : Fin totR → ℕ}
    (hlocAll : ∀ (off : ℕ) (j : Fin r), off % r = 0 → (hoff : off + r ≤ totR) →
      auxLen j = auxLen' ⟨off + j.val, by have := j.isLt; omega⟩)
    {off : ℕ} (hoff_mod : off % r = 0) (hoff1 : off + r ≤ totR) (j : Fin r) :
    Fin.cons (α := fun _ ↦ ℕ) ℓ₀ auxLen j.succ =
      Fin.cons (α := fun _ ↦ ℕ) ℓ₀ auxLen' ⟨off + j.val + 1, by have := j.isLt; omega⟩ := by
  have hj : (⟨off + j.val + 1, by have := j.isLt; omega⟩ : Fin (totR + 1)) =
      (⟨off + j.val, by have := j.isLt; omega⟩ : Fin totR).succ := rfl
  rw [Fin.cons_succ, hj, Fin.cons_succ]
  exact hlocAll off j hoff_mod hoff1

section SeqTrees

variable {r totR ℓ₀ : ℕ} {auxLen : Fin r → ℕ} {auxLen' : Fin totR → ℕ}
  {F : Type u} {Out : Type v} {Out' : Type*}
  (hlocAll : ∀ (off : ℕ) (j : Fin r), off % r = 0 → (hoff : off + r ≤ totR) →
    auxLen j = auxLen' ⟨off + j.val, by have := j.isLt; omega⟩)
  (decide : List Out → Out')

private def seqTreesAux :
    (rem off : ℕ) → off % r = 0 → off + rem * r ≤ totR →
    (Fin rem → IOPTree (r + 1) (Fin.cons ℓ₀ auxLen) (List F) F Unit Unit Out 0) →
    List Out →
    IOPTree (totR + 1) (Fin.cons ℓ₀ auxLen') (List F) F Unit Unit Out' off
  | 0, _, _, _, _, acc => IOPTree.ret (decide acc)
  | rem + 1, off, hoff_mod, hoff, trees, acc =>
    shiftAndBind off (hoff_head hoff) seq_h0 (seq_hloc hlocAll hoff_mod (hoff_head hoff))
      (fun out ↦ seqTreesAux rem (off + r) (add_mod_zero hoff_mod)
        (hoff_tail hoff) (fun i ↦ trees i.succ) (out :: acc))
      (Nat.zero_le r) (trees 0)

private lemma seqTreesAux_eval_of_const
    (P' : CausalIOPProver (totR + 1) (Fin.cons ℓ₀ auxLen') (List F) F) (target : Out) :
    ∀ (rem off : ℕ) (hoff_mod : off % r = 0) (hoff : off + rem * r ≤ totR)
      (trees : Fin rem → IOPTree (r + 1) (Fin.cons ℓ₀ auxLen) (List F) F Unit Unit Out 0)
      (acc : List Out) (prefixMsgs : Fin off → List F),
      (∀ (off' : ℕ) (_hoff'_mod : off' % r = 0) (hoff' : off' + r ≤ totR)
          (hloc : ∀ j : Fin r, Fin.cons (α := fun _ ↦ ℕ) ℓ₀ auxLen j.succ =
            Fin.cons (α := fun _ ↦ ℕ) ℓ₀ auxLen' ⟨off' + j.val + 1, by have := j.isLt; omega⟩)
          (pMsgs : Fin off' → List F) (i : Fin rem),
        (trees i).eval (fun _ ↦ PUnit.unit)
          (induceProver off' hoff' seq_h0 hloc P' pMsgs) Fin.elim0 = target) →
      (seqTreesAux hlocAll decide rem off hoff_mod hoff trees acc).eval
          (fun _ ↦ PUnit.unit) P' prefixMsgs =
        decide (List.replicate rem target ++ acc)
  | 0, _, _, _, _, acc, _, _ => rfl
  | rem + 1, off, hoff_mod, hoff, trees, acc, prefixMsgs, hvals => by
    let hloc := seq_hloc (ℓ₀ := ℓ₀) hlocAll hoff_mod (hoff_head hoff)
    obtain ⟨fullMsgs, hfn⟩ :=
      shiftAndBind_fullMsgs off (hoff_head hoff) seq_h0 hloc
        P' prefixMsgs (Nat.zero_le r) Fin.elim0 (trees 0)
    obtain ⟨hev, _, _, _⟩ := hfn _
    rw [appendMsgs_elim0] at hev
    rw [seqTreesAux]
    rw [hev, hvals off hoff_mod (hoff_head hoff) hloc prefixMsgs 0,
      seqTreesAux_eval_of_const P' target rem (off + r) (add_mod_zero hoff_mod)
        (hoff_tail hoff) (fun i ↦ trees i.succ) (target :: acc) fullMsgs
        (fun off' hm hf hl pm i ↦ hvals off' hm hf hl pm i.succ),
      List.replicate_succ', List.append_assoc]; rfl

private lemma seqTreesAux_bounds
    (P' : CausalIOPProver (totR + 1) (Fin.cons ℓ₀ auxLen') (List F) F) {B Q M : ℕ} :
    ∀ (rem off : ℕ) (hoff_mod : off % r = 0) (hoff : off + rem * r ≤ totR)
      (trees : Fin rem → IOPTree (r + 1) (Fin.cons ℓ₀ auxLen) (List F) F Unit Unit Out 0)
      (acc : List Out) (prefixMsgs : Fin off → List F),
      (∀ (i : Fin rem) (P_loc : CausalIOPProver (r + 1) (Fin.cons ℓ₀ auxLen) (List F) F),
        (trees i).batchesMade (fun _ ↦ PUnit.unit) P_loc Fin.elim0 ≤ B ∧
        (trees i).proofQueriesMade (fun _ ↦ PUnit.unit) P_loc Fin.elim0 ≤ Q ∧
        (trees i).verMsgCostMade List.length (fun _ ↦ PUnit.unit) P_loc Fin.elim0 ≤ M) →
      (seqTreesAux hlocAll decide rem off hoff_mod hoff trees acc).batchesMade
          (fun _ ↦ PUnit.unit) P' prefixMsgs ≤ rem * B ∧
      (seqTreesAux hlocAll decide rem off hoff_mod hoff trees acc).proofQueriesMade
          (fun _ ↦ PUnit.unit) P' prefixMsgs ≤ rem * Q ∧
      (seqTreesAux hlocAll decide rem off hoff_mod hoff trees acc).verMsgCostMade List.length
          (fun _ ↦ PUnit.unit) P' prefixMsgs ≤ rem * M
  | 0, _, _, _, _, _, _, _ => by simp [seqTreesAux]
  | rem + 1, off, hoff_mod, hoff, trees, acc, prefixMsgs, hbounds => by
    let hloc := seq_hloc (ℓ₀ := ℓ₀) hlocAll hoff_mod (hoff_head hoff)
    obtain ⟨fullMsgs, hfn⟩ :=
      shiftAndBind_fullMsgs off (hoff_head hoff) seq_h0 hloc P' prefixMsgs (Nat.zero_le r) Fin.elim0
        (trees 0)
    obtain ⟨_, hbt, hpq, hvm⟩ := hfn _
    rw [appendMsgs_elim0] at hbt hpq hvm
    have hih := seqTreesAux_bounds P' rem (off + r) (add_mod_zero hoff_mod)
      (hoff_tail hoff) (fun i ↦ trees i.succ)
      ((trees 0).eval (fun _ ↦ PUnit.unit)
        (induceProver off (hoff_head hoff) seq_h0 hloc P' prefixMsgs) Fin.elim0 :: acc)
      fullMsgs (fun i ↦ hbounds i.succ)
    obtain ⟨hb0, hq0, hm0⟩ :=
      hbounds 0 (induceProver off (hoff_head hoff) seq_h0 hloc P' prefixMsgs)
    rw [seqTreesAux, hbt, hpq, hvm]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma seqTreesAux_bad_acc (BadOut : Out' → Prop) (BadLocal : Out → Prop)
    (hdec : ∀ outs, BadOut (decide outs) → ∀ x ∈ outs, BadLocal x)
    (P' : CausalIOPProver (totR + 1) (Fin.cons ℓ₀ auxLen') (List F) F) :
    ∀ (rem off : ℕ) (hoff_mod : off % r = 0) (hoff : off + rem * r ≤ totR)
      (trees : Fin rem → IOPTree (r + 1) (Fin.cons ℓ₀ auxLen) (List F) F Unit Unit Out 0)
      (acc : List Out) (prefixMsgs : Fin off → List F),
      BadOut ((seqTreesAux hlocAll decide rem off hoff_mod hoff trees acc).eval
        (fun _ ↦ PUnit.unit) P' prefixMsgs) →
      ∀ a ∈ acc, BadLocal a
  | 0, _, _, _, _, acc, _, hbad, a, ha => hdec acc hbad a ha
  | rem + 1, off, hoff_mod, hoff, trees, acc, prefixMsgs, hbad, a, ha => by
    let hloc := seq_hloc (ℓ₀ := ℓ₀) hlocAll hoff_mod (hoff_head hoff)
    obtain ⟨fullMsgs, hfn⟩ :=
      shiftAndBind_fullMsgs off (hoff_head hoff) seq_h0 hloc
        P' prefixMsgs (Nat.zero_le r) Fin.elim0 (trees 0)
    obtain ⟨hev, _, _, _⟩ := hfn _
    rw [appendMsgs_elim0] at hev
    rw [seqTreesAux, hev] at hbad
    exact seqTreesAux_bad_acc BadOut BadLocal hdec P' rem (off + r)
      (add_mod_zero hoff_mod) (hoff_tail hoff) (fun i ↦ trees i.succ) _ fullMsgs hbad a
      (List.mem_cons_of_mem _ ha)

end SeqTrees

private noncomputable def pmfPi {α : Type*} : (m : ℕ) → PMF α → PMF (Fin m → α)
  | 0, _ => PMF.pure Fin.elim0
  | m + 1, μ => μ.bind fun a ↦ (pmfPi m μ).map fun f ↦ Fin.cons a f

private lemma mem_support_pmfPi {α : Type*} (μ : PMF α) :
    ∀ {m : ℕ} {f : Fin m → α}, f ∈ (pmfPi m μ).support → ∀ i : Fin m, f i ∈ μ.support
  | 0, _, _, i => i.elim0
  | m + 1, f, hf, i => by
    rw [pmfPi, PMF.mem_support_bind_iff] at hf
    obtain ⟨a, ha, hmap⟩ := hf
    rw [PMF.mem_support_map_iff] at hmap
    obtain ⟨g, hg, rfl⟩ := hmap
    exact Fin.cases (by simpa using ha) (fun j ↦ by simpa using mem_support_pmfPi μ hg j) i

private lemma eq_of_mem_support_of_map_eq_one {α β : Type*} {μ : PMF α} {f : α → β} {y : β}
    (h1 : (μ.map f) y = 1) {a : α} (ha : a ∈ μ.support) : f a = y := by
  classical
  by_contra hne
  have hsum : (μ.map f) y + (μ.map f) (f a) ≤ 1 := by
    have hdisj : y ∉ ({f a} : Finset β) := by simp [Ne.symm hne]
    calc (μ.map f) y + (μ.map f) (f a)
        = ∑ b ∈ insert y {f a}, (μ.map f) b := by rw [Finset.sum_insert hdisj, Finset.sum_singleton]
      _ ≤ ∑' b, (μ.map f) b := sum_le_tsum _
      _ = 1 := (μ.map f).tsum_coe
  rw [h1] at hsum
  have hzero : (μ.map f) (f a) = 0 := by
    have hle : (μ.map f) (f a) ≤ 0 :=
      (ENNReal.add_le_add_iff_left (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mp (by simpa using hsum)
    exact le_antisymm hle zero_le
  have hpos : 0 < (μ.map f) (f a) := by
    rw [PMF.map_apply]
    refine lt_of_lt_of_le (pos_iff_ne_zero.mpr ((PMF.mem_support_iff μ a).mp ha)) ?_
    simpa using CompleteLattice.summable.le_tsum a (f := fun x ↦ if f a = f x then μ x else 0)
  exact hpos.ne' hzero

private lemma pmfPi_map_eq_one_of_forall {α : Type*} {β : Type*} (μ : PMF α) (m : ℕ)
    (eval : (Fin m → α) → β) (target : β)
    (h : ∀ f, (∀ i : Fin m, f i ∈ μ.support) → eval f = target) :
    ((pmfPi m μ).map eval) target = 1 := by
  classical
  have heq : (pmfPi m μ).map eval = PMF.pure target := by
    ext b; rw [PMF.map_apply, PMF.pure_apply]
    rcases eq_or_ne b target with rfl | hb
    · simp only [↓reduceIte]
      have hts : (∑' f, if b = eval f then (pmfPi m μ) f else 0) = ∑' f, (pmfPi m μ) f := by
        refine tsum_congr fun f ↦ ?_
        by_cases hf : f ∈ (pmfPi m μ).support
        · rw [h f (mem_support_pmfPi μ hf)]; simp
        · have hz : (pmfPi m μ) f = 0 := by simpa [PMF.mem_support_iff] using hf
          simp [hz]
      rw [hts, PMF.tsum_coe]
    · simp only [hb, ↓reduceIte]
      refine tsum_eq_zero_iff.mpr fun f ↦ ?_
      by_cases hf : f ∈ (pmfPi m μ).support
      · rw [h f (mem_support_pmfPi μ hf)]; simp [hb]
      · have hz : (pmfPi m μ) f = 0 := by simpa [PMF.mem_support_iff] using hf
        simp [hz]
  rw [heq, PMF.pure_apply_self]

private lemma toOuterMeasure_pmfPi_succ_le {α : Type*} (μ : PMF α) (m : ℕ)
    (A : α → Prop) (B : α → (Fin m → α) → Prop) {p_top p_bot : ℝ≥0∞}
    (htop : μ.toOuterMeasure {a | A a} ≤ p_top)
    (hbot : ∀ a, A a → (pmfPi m μ).toOuterMeasure {g | B a g} ≤ p_bot) :
    (pmfPi (m + 1) μ).toOuterMeasure {f | A (f 0) ∧ B (f 0) (fun i ↦ f i.succ)} ≤
      p_top * p_bot := by
  classical
  let S : Set (Fin (m + 1) → α) := {f | A (f 0) ∧ B (f 0) (fun i ↦ f i.succ)}
  have hbind : (pmfPi (m + 1) μ).toOuterMeasure S =
      ∑' a : α, μ a * ((pmfPi m μ).map (Fin.cons a)).toOuterMeasure S := by
    rw [pmfPi, PMF.toOuterMeasure_apply]
    simp only [Set.indicator_apply, PMF.bind_apply]
    have hite : ∀ b : Fin (m + 1) → α,
        (if b ∈ S then ∑' a : α, μ a * ((pmfPi m μ).map (Fin.cons a)) b else 0) =
          ∑' a : α, μ a * (if b ∈ S then ((pmfPi m μ).map (Fin.cons a)) b else 0) := fun b ↦ by
      by_cases hb : b ∈ S <;> simp [hb]
    rw [tsum_congr hite, tsum_comm]
    refine tsum_congr fun a ↦ ?_
    rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
    simp only [Set.indicator_apply]
  rw [hbind]
  have hterm : ∀ a : α,
      μ a * ((pmfPi m μ).map (Fin.cons a)).toOuterMeasure S ≤
        (if A a then μ a else 0) * p_bot := fun a ↦ by
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : Fin.cons a ⁻¹' S = {g | A a ∧ B a g} := by
      ext g; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Fin.cons_zero, Fin.cons_succ]
    rw [hpre]
    by_cases ha : A a
    · simp only [ha, true_and, ↓reduceIte]; exact mul_le_mul_right (hbot a ha) _
    · simp only [ha, false_and, ↓reduceIte, Set.ofPred_false, MeasureTheory.measure_empty,
        mul_zero, zero_le]
  calc (∑' a : α, μ a * ((pmfPi m μ).map (Fin.cons a)).toOuterMeasure S)
      ≤ ∑' a : α, (if A a then μ a else 0) * p_bot := tsum_le_tsum hterm
    _ = (∑' a : α, if A a then μ a else 0) * p_bot := ENNReal.tsum_mul_right
    _ = μ.toOuterMeasure {a | A a} * p_bot := by
          rw [PMF.toOuterMeasure_apply]; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    _ ≤ p_top * p_bot := mul_le_mul_left htop _

private lemma seqTreesAux_pmfPi_le {r totR ℓ₀ : ℕ} {auxLen : Fin r → ℕ} {auxLen' : Fin totR → ℕ}
    {F : Type u} {Out : Type v} {Out' : Type*}
    (hlocAll : ∀ (off : ℕ) (j : Fin r), off % r = 0 → (hoff : off + r ≤ totR) →
      auxLen j = auxLen' ⟨off + j.val, by have := j.isLt; omega⟩)
    (decide : List Out → Out') (BadOut : Out' → Prop) (BadLocal : Out → Prop)
    (hdec : ∀ outs, BadOut (decide outs) → ∀ x ∈ outs, BadLocal x)
    (μ : PMF (IOPTree (r + 1) (Fin.cons ℓ₀ auxLen) (List F) F Unit Unit Out 0))
    (P' : CausalIOPProver (totR + 1) (Fin.cons ℓ₀ auxLen') (List F) F) (p : ℝ≥0∞)
    (hstep : ∀ (off : ℕ) (_hoff_mod : off % r = 0) (hoff : off + r ≤ totR)
        (hloc : ∀ j : Fin r, Fin.cons (α := fun _ ↦ ℕ) ℓ₀ auxLen j.succ =
          Fin.cons (α := fun _ ↦ ℕ) ℓ₀ auxLen' ⟨off + j.val + 1, by have := j.isLt; omega⟩)
        (prefixMsgs : Fin off → List F),
      μ.toOuterMeasure {t | BadLocal (t.eval (fun _ ↦ PUnit.unit)
        (induceProver off hoff seq_h0 hloc P' prefixMsgs) Fin.elim0)} ≤ p) :
    ∀ (rem off : ℕ) (hoff_mod : off % r = 0) (hoff : off + rem * r ≤ totR)
      (acc : List Out) (prefixMsgs : Fin off → List F),
      (pmfPi rem μ).toOuterMeasure {ts |
        BadOut ((seqTreesAux hlocAll decide rem off hoff_mod hoff ts acc).eval
          (fun _ ↦ PUnit.unit) P' prefixMsgs)} ≤ p ^ rem
  | 0, _, _, _, _, _ => by
    simp only [pow_zero]
    calc (pmfPi 0 μ).toOuterMeasure _
        ≤ (pmfPi 0 μ).toOuterMeasure Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 1 := by
        rw [PMF.toOuterMeasure_apply]
        simp [pmfPi, Subsingleton.elim (default : Fin 0 → _) Fin.elim0]
  | rem + 1, off, hoff_mod, hoff, acc, prefixMsgs => by
    let hloc := seq_hloc (ℓ₀ := ℓ₀) hlocAll hoff_mod (hoff_head hoff)
    let A : IOPTree (r + 1) (Fin.cons ℓ₀ auxLen) (List F) F Unit Unit Out 0 → Prop :=
      fun t₀ ↦ BadLocal (t₀.eval (fun _ ↦ PUnit.unit)
        (induceProver off (hoff_head hoff) seq_h0 hloc P' prefixMsgs) Fin.elim0)
    let B : IOPTree (r + 1) (Fin.cons ℓ₀ auxLen) (List F) F Unit Unit Out 0 →
        (Fin rem → IOPTree (r + 1) (Fin.cons ℓ₀ auxLen) (List F) F Unit Unit Out 0) → Prop :=
      fun t₀ ts_rest ↦ BadOut ((seqTreesAux hlocAll decide (rem + 1) off hoff_mod hoff
        (Fin.cons t₀ ts_rest) acc).eval (fun _ ↦ PUnit.unit) P' prefixMsgs)
    have hsub : {ts : Fin (rem + 1) →
          IOPTree (r + 1) (Fin.cons ℓ₀ auxLen) (List F) F Unit Unit Out 0 |
          BadOut ((seqTreesAux hlocAll decide (rem + 1) off hoff_mod hoff ts acc).eval
            (fun _ ↦ PUnit.unit) P' prefixMsgs)} ⊆
        {ts | A (ts 0) ∧ B (ts 0) (fun i ↦ ts i.succ)} := by
      intro ts hts; simp only [Set.mem_ofPred_eq] at hts ⊢
      have hcons : Fin.cons (ts 0) (fun i ↦ ts i.succ) = ts :=
        funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k
      refine ⟨?_, by dsimp only [B]; rw [hcons]; exact hts⟩
      obtain ⟨fullMsgs, hfn⟩ := shiftAndBind_fullMsgs off (hoff_head hoff) seq_h0 hloc P' prefixMsgs
        (Nat.zero_le r) Fin.elim0 (ts 0)
      obtain ⟨hev, _, _, _⟩ := hfn _
      rw [appendMsgs_elim0] at hev
      rw [seqTreesAux, hev] at hts
      exact seqTreesAux_bad_acc hlocAll decide BadOut BadLocal hdec P' rem (off + r)
        (add_mod_zero hoff_mod) (hoff_tail hoff) (fun i ↦ ts i.succ) _ fullMsgs hts _
        List.mem_cons_self
    refine (MeasureTheory.measure_mono hsub).trans ?_
    have hbot : ∀ t₀, A t₀ → (pmfPi rem μ).toOuterMeasure {ts_rest | B t₀ ts_rest} ≤ p ^ rem := by
      intro t₀ _
      obtain ⟨fullMsgs, hfn⟩ := shiftAndBind_fullMsgs off (hoff_head hoff) seq_h0 hloc P' prefixMsgs
        (Nat.zero_le r) Fin.elim0 t₀
      have hB_eq : ∀ ts_rest, B t₀ ts_rest ↔
          BadOut ((seqTreesAux hlocAll decide rem (off + r) (add_mod_zero hoff_mod)
            (hoff_tail hoff) ts_rest (t₀.eval (fun _ ↦ PUnit.unit)
              (induceProver off (hoff_head hoff) seq_h0 hloc P' prefixMsgs) Fin.elim0 :: acc)).eval
            (fun _ ↦ PUnit.unit) P' fullMsgs) := fun ts_rest ↦ by
        obtain ⟨hev, _, _, _⟩ := hfn _
        rw [appendMsgs_elim0] at hev
        dsimp only [B]; rw [seqTreesAux]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [hev]
      simp_rw [hB_eq]
      exact seqTreesAux_pmfPi_le hlocAll decide BadOut BadLocal hdec μ P' p hstep rem (off + r)
        (add_mod_zero hoff_mod) (hoff_tail hoff) _ fullMsgs
    rw [pow_succ']
    exact toOuterMeasure_pmfPi_succ_le μ rem A B
      (hstep off hoff_mod (hoff_head hoff) hloc prefixMsgs) hbot

private lemma repAuxLen_hlocAll (tRep r : ℕ) (auxLen : Fin r → ℕ)
    (off : ℕ) (j : Fin r) (hoff_mod : off % r = 0) (hoff : off + r ≤ tRep * r) :
    auxLen j = repAuxLen tRep auxLen ⟨off + j.val, by have := j.isLt; omega⟩ :=
  congrArg auxLen (Fin.ext (by
    simp only [Nat.add_mod, hoff_mod, Nat.zero_add, Nat.mod_eq_of_lt j.isLt]))

private def repProverAux {r : ℕ} {auxLen : Fin r → ℕ} {F : Type u} (tRep : ℕ)
    (P_aux : (j : Fin r) → (Fin (j.val + 1) → List F) → Fin (auxLen j) → F)
    (j : Fin (tRep * r)) (msgs : Fin (j.val + 1) → List F)
    (pos : Fin (repAuxLen tRep auxLen j)) : F :=
  have hr : 0 < r := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  let rep : ℕ := j.val / r
  let loc : Fin r := ⟨j.val % r, Nat.mod_lt _ hr⟩
  have hdiv : rep * r + loc.val = j.val := by
    dsimp only [rep, loc]; rw [mul_comm]; exact Nat.div_add_mod j.val r
  let locMsgs : Fin (loc.val + 1) → List F := fun t ↦
    msgs ⟨rep * r + t.val, by have := t.isLt; omega⟩
  P_aux loc locMsgs pos

private lemma induceProver_withOracleString_repProverAux {r ℓ₀ : ℕ} {auxLen : Fin r → ℕ}
    {F : Type u} (tRep : ℕ) (π : Fin ℓ₀ → F)
    (P_aux : (j : Fin r) → (Fin (j.val + 1) → List F) → Fin (auxLen j) → F)
    (off : ℕ) (hoff_mod : off % r = 0) (hoff : off + r ≤ tRep * r)
    (hloc : ∀ j : Fin r, Fin.cons (α := fun _ ↦ ℕ) ℓ₀ auxLen j.succ =
      Fin.cons (α := fun _ ↦ ℕ) ℓ₀ (repAuxLen tRep auxLen)
        ⟨off + j.val + 1, by have := j.isLt; omega⟩)
    (pMsgs : Fin off → List F) :
    induceProver off hoff seq_h0 hloc
        (withOracleString π (repProverAux tRep P_aux)) pMsgs =
      withOracleString π P_aux := by
  funext a
  refine Fin.cases ?_ ?_ a
  · funext msgs pos
    have hm : msgs = Fin.elim0 := funext fun x ↦ absurd x.isLt (by simp)
    subst hm
    simp only [induceProver, Fin.val_zero, ↓reduceDIte, withOracleString_zero]
    exact congrArg π (Fin.ext rfl)
  · intro j; funext msgs pos
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    change induceProver off hoff seq_h0 hloc
        (withOracleString π (repProverAux tRep P_aux)) pMsgs j.succ msgs pos =
      withOracleString π P_aux j.succ msgs pos
    rw [withOracleString_succ]
    simp only [induceProver, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte]
    let k : Fin (tRep * r) :=
      ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩
    have hWcongr : ∀ (a₁ : Fin (tRep * r + 1)) (ha : a₁ = k.succ)
        (m₁ : Fin a₁.val → List F) (m₂ : Fin k.succ.val → List F)
        (hm : ∀ t : Fin a₁.val, m₁ t = m₂ (t.cast (by rw [ha])))
        (p₁ : Fin (Fin.cons (α := fun _ ↦ ℕ) ℓ₀ (repAuxLen tRep auxLen) a₁))
        (p₂ : Fin (repAuxLen tRep auxLen k)) (hp : p₁.val = p₂.val),
        withOracleString π (repProverAux tRep P_aux) a₁ m₁ p₁ =
          repProverAux tRep P_aux k m₂ p₂ := by
      rintro _ rfl m₁ m₂ hm p₁ p₂ hp
      rw [withOracleString_succ,
        show m₁ = m₂ from funext fun t ↦ by simpa using hm t, Fin.ext hp]
    have hdiv_eq : (off + j.val) / r * r = off := by
      have h1' := Nat.div_add_mod off r; rw [hoff_mod, Nat.add_zero] at h1'
      have hq : (off + j.val) / r = off / r := by
        conv_lhs => rw [← h1']
        rw [Nat.mul_add_div hr, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      rw [hq, mul_comm, h1']
    have hloc_eq : (⟨(off + j.val) % r, Nat.mod_lt _ hr⟩ : Fin r) = j :=
      Fin.ext (by simp only [Nat.add_mod, hoff_mod, Nat.zero_add, Nat.mod_eq_of_lt j.isLt])
    have hcongr : ∀ (j₁ j₂ : Fin r) (hj : j₁ = j₂)
        (m₁ : Fin (j₁.val + 1) → List F) (m₂ : Fin (j₂.val + 1) → List F)
        (hm : ∀ t : Fin (j₁.val + 1), m₁ t = m₂ (t.cast (by rw [hj])))
        (p₁ : Fin (auxLen j₁)) (p₂ : Fin (auxLen j₂)) (hp : p₁.val = p₂.val),
        P_aux j₁ m₁ p₁ = P_aux j₂ m₂ p₂ := by
      rintro j₁ _ rfl m₁ m₂ hm p₁ p₂ hp
      rw [show m₁ = m₂ from funext fun t ↦ by simpa using hm t, Fin.ext hp]
    let m₁_loc : Fin (j.val + 1) → List F := fun u ↦ msgs ⟨u.val, u.isLt⟩
    let m₂ : Fin k.succ.val → List F := fun t ↦
      appendMsgs (a := off) (b := j.val + 1) pMsgs m₁_loc
        ⟨t.val, by dsimp [k] at t; exact t.isLt⟩
    have hm₁₂ : ∀ t : Fin (off + (j.val + 1 - 1) + 1),
        (appendMsgs (a := off) (b := j.val + 1) pMsgs fun u ↦
          msgs ⟨u.val, by have := u.isLt; dsimp at *; omega⟩) t =
        m₂ (t.cast (by simp [k])) := fun _ ↦ rfl
    rw [hWcongr _ (Fin.ext (by simp [k])) _ m₂ hm₁₂ _ ⟨pos.val,
      lt_of_lt_of_eq pos.isLt (hloc j)⟩ (by simp)]
    dsimp only [repProverAux, k, m₂]
    refine hcongr _ j hloc_eq _ msgs (fun t ↦ ?_) _ pos (by simp)
    have ht' : (off + j.val) / r * r + t.val = off + t.val := by rw [hdiv_eq]
    dsimp only [Fin.cast]
    rw [appendMsgs_of_ge _ _ _ (by simp only [ht']; omega)]
    have hidx : (⟨(off + j.val) / r * r + t.val - off,
        by have := t.isLt; simp only [ht']; omega⟩ : Fin (j.val + 1)) =
        ⟨t.val, lt_of_lt_of_eq t.isLt (congrArg (fun x : Fin r ↦ x.val + 1) hloc_eq)⟩ :=
      Fin.ext (by simp [ht'])
    rw [hidx]

private def consistentDecode {F : Type u} [DecidableEq F] :
    List (Option (List F)) → Option (List F)
  | [] => none
  | x :: xs => if ∀ y ∈ xs, y = x then x else none

private lemma consistentDecode_replicate {F : Type u} [DecidableEq F]
    (n : ℕ) (hn : 1 ≤ n) (x : Option (List F)) :
    consistentDecode (List.replicate n x) = x := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [List.replicate_succ, consistentDecode]
    exact ite_eq_left (fun y hy ↦ List.eq_of_mem_replicate hy)

private lemma consistentDecode_bad {F : Type u} [DecidableEq F]
    (target : List F) (outs : List (Option (List F)))
    (hbad : consistentDecode outs ≠ some target ∧ consistentDecode outs ≠ none) :
    ∀ y ∈ outs, y ≠ some target ∧ y ≠ none := by
  cases outs with
  | nil => simp [consistentDecode] at hbad
  | cons x xs =>
    simp only [consistentDecode] at hbad
    by_cases hall : ∀ y ∈ xs, y = x
    · rw [ite_eq_left hall] at hbad
      intro y hy; rcases List.mem_cons.mp hy with rfl | hyxs
      · exact hbad
      · rw [hall y hyxs]; exact hbad
    · rw [ite_eq_right hall] at hbad; exact absurd rfl hbad.right

/-- **Sequential `tRep`-fold repetition** of an `EncodedWitnessIOP` sharing the round-`0` encoded
witness oracle. -/
noncomputable def EncodedWitnessIOP.repeatSeq {F : Type u} {Inst : Type v} {Wit : Type w}
    {R : Inst → Wit → Prop} {k ℓ₀ : ℕ} {encWit : Wit → Fin k → F}
    {Enc : (Fin k → F) → (Fin ℓ₀ → F)}
    (tRep : ℕ) (E : EncodedWitnessIOP F R encWit Enc) :
    EncodedWitnessIOP F R encWit Enc where
  auxRounds x := tRep * E.auxRounds x
  auxLen x := repAuxLen tRep (E.auxLen x)
  verifier x := (pmfPi tRep (E.verifier x)).map fun ts ↦
    seqTreesAux (repAuxLen_hlocAll tRep (E.auxRounds x) (E.auxLen x))
      (fun outs ↦ outs.all id) tRep 0 (Nat.zero_mod _) (by simp) ts []
  honestProver x w :=
    withOracleString (E.honestProver x w 0 Fin.elim0)
      (repProverAux tRep fun j msgs pos ↦ E.honestProver x w j.succ msgs pos)
  honest_first_msg x w hrel := E.honest_first_msg x w hrel

namespace EncodedWitnessIOP

variable {F : Type u} {Inst : Type v} {Wit : Type w}
  {R : Inst → Wit → Prop} {k ℓ₀ : ℕ} {encWit : Wit → Fin k → F}
  {Enc : (Fin k → F) → (Fin ℓ₀ → F)}

/-- Sequential `tRep`-fold repetition scales the auxiliary round count by `tRep`. -/
theorem auxRounds_repeatSeq (tRep : ℕ) (E : EncodedWitnessIOP F R encWit Enc) (x : Inst) :
    (E.repeatSeq tRep).auxRounds x = tRep * E.auxRounds x := by
  dsimp [repeatSeq]

/-- Sequential `tRep`-fold repetition scales the total auxiliary proof length by `tRep`. -/
theorem sum_auxLen_repeatSeq (tRep : ℕ) (E : EncodedWitnessIOP F R encWit Enc) (x : Inst) :
    (∑ j : Fin ((E.repeatSeq tRep).auxRounds x), (E.repeatSeq tRep).auxLen x j) =
      tRep * (∑ j : Fin (E.auxRounds x), E.auxLen x j) :=
  sum_repAuxLen (E.auxLen x) tRep

/-- Sequential `tRep`-fold repetition preserves `PerfectCompleteness` of an `EncodedWitnessIOP`. -/
theorem perfectCompleteness_repeatSeq {tRep : ℕ} (E : EncodedWitnessIOP F R encWit Enc)
    (hE : E.PerfectCompleteness) : (E.repeatSeq tRep).PerfectCompleteness := by
  intro x w hrel
  rw [runDist_eq]; dsimp only [repeatSeq]; rw [PMF.map_comp]
  refine pmfPi_map_eq_one_of_forall (E.verifier x) tRep _ true fun ts hts ↦ ?_
  have hP_eq : withOracleString (E.honestProver x w 0 Fin.elim0)
      (fun j msgs pos ↦ E.honestProver x w j.succ msgs pos) = E.honestProver x w := by
    funext a
    refine Fin.cases ?_ (fun _ ↦ rfl) a
    funext m p; have hm : m = Fin.elim0 := funext fun x ↦ absurd x.isLt (by simp); subst hm; rfl
  dsimp only [Function.comp_apply]
  rw [seqTreesAux_eval_of_const _ _ _ true tRep 0 (Nat.zero_mod _) (by simp) ts [] Fin.elim0
    (fun off' hoff'_mod hoff' hloc' pMsgs i ↦ by
      have hind := induceProver_withOracleString_repProverAux tRep (E.honestProver x w 0 Fin.elim0)
        (fun j msgs pos ↦ E.honestProver x w j.succ msgs pos) off' hoff'_mod hoff' hloc' pMsgs
      exact (congrArg (fun P ↦ (ts i).eval (fun _ ↦ PUnit.unit) P Fin.elim0)
        (hind.trans hP_eq)).trans (eq_of_mem_support_of_map_eq_one (hE x w hrel) (hts i)))]
  simp

/-- Sequential `tRep`-fold repetition amplifies soundness error at proximity `δ` from `ε₁ ≥ 0`
to `ε₁ ^ tRep`. -/
theorem hasSoundnessAt_repeatSeq [DecidableEq F] {tRep : ℕ}
    (E : EncodedWitnessIOP F R encWit Enc) {δ ε₁ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hE : E.HasSoundnessAt δ ε₁) :
    (E.repeatSeq tRep).HasSoundnessAt δ (ε₁ ^ tRep) := by
  intro x P hfar0
  dsimp only [repeatSeq] at P hfar0 ⊢
  rw [runDist_eq]; dsimp only [repeatSeq]; rw [PMF.map_comp]
  have hsing : ∀ (p : PMF Bool), p true = p.toOuterMeasure {b | b = true} := fun p ↦ by
    have hset : ({b : Bool | b = true} : Set Bool) = {true} := by ext b; simp
    rw [hset, PMF.toOuterMeasure_apply_singleton]
  rw [hsing, PMF.toOuterMeasure_map_apply]
  have hdec : ∀ outs : List Bool, outs.all id = true → ∀ b ∈ outs, b = true := fun outs h b hb ↦ by
    simpa using List.all_eq_true.mp h b hb
  have hstep : ∀ (off : ℕ) (hoff_mod : off % E.auxRounds x = 0)
      (hoff : off + E.auxRounds x ≤ tRep * E.auxRounds x)
      (hloc : ∀ j : Fin (E.auxRounds x), Fin.cons (α := fun _ ↦ ℕ) ℓ₀ (E.auxLen x) j.succ =
        Fin.cons (α := fun _ ↦ ℕ) ℓ₀ (repAuxLen tRep (E.auxLen x))
          ⟨off + j.val + 1, by have := j.isLt; omega⟩)
      (prefixMsgs : Fin off → List F),
      (E.verifier x).toOuterMeasure {t | t.eval (fun _ ↦ PUnit.unit)
        (induceProver off hoff seq_h0 hloc P prefixMsgs) Fin.elim0 = true} ≤
        ENNReal.ofReal ε₁ := by
    intro off _ hoff hloc prefixMsgs
    have hsnd := hE x (induceProver off hoff seq_h0 hloc P prefixMsgs) hfar0
    rw [runDist_eq, hsing, PMF.toOuterMeasure_map_apply] at hsnd
    exact hsnd
  have hle := seqTreesAux_pmfPi_le (repAuxLen_hlocAll tRep (E.auxRounds x) (E.auxLen x))
    (fun outs : List Bool ↦ outs.all id) (· = true) (· = true) hdec (E.verifier x) P
    (ENNReal.ofReal ε₁) hstep tRep 0 (Nat.zero_mod _) (by simp) [] Fin.elim0
  exact hle.trans_eq (ENNReal.ofReal_pow hε₁ tRep).symm

/-- Sequential `tRep`-fold repetition scales parallel query batches, proof-symbol queries, and
verifier message cost by `tRep` for every tree in the repeated verifier's support. -/
theorem support_verifier_repeatSeq_bounds (tRep : ℕ) (E : EncodedWitnessIOP F R encWit Enc)
    (x : Inst) {B Q M : ℕ}
    (hB : ∀ t₀ ∈ (E.verifier x).support,
      ∀ P₀ : CausalIOPProver (E.auxRounds x + 1) (Fin.cons ℓ₀ (E.auxLen x)) (List F) F,
        t₀.batchesMade (fun _ ↦ PUnit.unit) P₀ Fin.elim0 ≤ B ∧
        t₀.proofQueriesMade (fun _ ↦ PUnit.unit) P₀ Fin.elim0 ≤ Q ∧
        t₀.verMsgCostMade List.length (fun _ ↦ PUnit.unit) P₀ Fin.elim0 ≤ M) :
    ∀ t ∈ ((E.repeatSeq tRep).verifier x).support,
      ∀ P : CausalIOPProver ((E.repeatSeq tRep).auxRounds x + 1)
          (Fin.cons ℓ₀ ((E.repeatSeq tRep).auxLen x)) (List F) F,
        t.batchesMade (fun _ ↦ PUnit.unit) P Fin.elim0 ≤ tRep * B ∧
        t.proofQueriesMade (fun _ ↦ PUnit.unit) P Fin.elim0 ≤ tRep * Q ∧
        t.verMsgCostMade List.length (fun _ ↦ PUnit.unit) P Fin.elim0 ≤ tRep * M := by
  intro t ht P
  let t' : IOPTree (tRep * E.auxRounds x + 1)
      (Fin.cons ℓ₀ (repAuxLen tRep (E.auxLen x))) (List F) F Unit Unit Bool 0 := t
  let P' : CausalIOPProver (tRep * E.auxRounds x + 1)
      (Fin.cons ℓ₀ (repAuxLen tRep (E.auxLen x))) (List F) F := P
  have ht' : t' ∈ ((pmfPi tRep (E.verifier x)).map fun ts ↦
      seqTreesAux (repAuxLen_hlocAll tRep (E.auxRounds x) (E.auxLen x))
        (fun outs ↦ outs.all id) tRep 0 (Nat.zero_mod _) (by simp) ts []).support := ht
  rw [PMF.mem_support_map_iff] at ht'
  obtain ⟨ts, hts, heq⟩ := ht'
  change (t'.batchesMade _ P' Fin.elim0 ≤ tRep * B ∧
      t'.proofQueriesMade _ P' Fin.elim0 ≤ tRep * Q ∧
      t'.verMsgCostMade List.length _ P' Fin.elim0 ≤ tRep * M)
  rw [← heq]
  exact seqTreesAux_bounds (repAuxLen_hlocAll tRep (E.auxRounds x) (E.auxLen x))
    (fun outs ↦ outs.all id) P' tRep 0 (Nat.zero_mod _) (by simp) ts [] Fin.elim0
    fun i P₀ ↦ hB (ts i) (mem_support_pmfPi (E.verifier x) hts i) P₀

end EncodedWitnessIOP

/-- **Sequential `tRep`-fold repetition** of an `InteractiveLocalDecoder` sharing the round-`0`
encoded word oracle. -/
noncomputable def InteractiveLocalDecoder.repeatSeq {F : Type u} [DecidableEq F]
    {k ℓ₀ : ℕ} {Enc : (Fin k → F) → (Fin ℓ₀ → F)}
    (tRep : ℕ) (D : InteractiveLocalDecoder F Enc) :
    InteractiveLocalDecoder F Enc where
  auxRounds := tRep * D.auxRounds
  auxLen := repAuxLen tRep D.auxLen
  decoder I := (pmfPi tRep (D.decoder I)).map fun ts ↦
    seqTreesAux (repAuxLen_hlocAll tRep D.auxRounds D.auxLen)
      consistentDecode tRep 0 (Nat.zero_mod _) (by simp) ts []
  honestProver w I := repProverAux tRep (D.honestProver w I)

namespace InteractiveLocalDecoder

variable {F : Type u} [DecidableEq F] {k ℓ₀ : ℕ} {Enc : (Fin k → F) → (Fin ℓ₀ → F)}

/-- Sequential `tRep`-fold repetition scales the auxiliary round count by `tRep`. -/
theorem auxRounds_repeatSeq (tRep : ℕ) (D : InteractiveLocalDecoder F Enc) :
    (D.repeatSeq tRep).auxRounds = tRep * D.auxRounds := by
  dsimp [repeatSeq]

/-- Sequential `tRep`-fold repetition scales the total auxiliary proof length by `tRep`. -/
theorem sum_auxLen_repeatSeq (tRep : ℕ) (D : InteractiveLocalDecoder F Enc) :
    (∑ j : Fin (D.repeatSeq tRep).auxRounds, (D.repeatSeq tRep).auxLen j) =
      tRep * (∑ j : Fin D.auxRounds, D.auxLen j) :=
  sum_repAuxLen D.auxLen tRep

/-- Sequential `tRep`-fold repetition (`1 ≤ tRep`) preserves `PerfectCompleteness` of an
`InteractiveLocalDecoder`. -/
theorem perfectCompleteness_repeatSeq {tRep : ℕ} (htRep : 1 ≤ tRep)
    (D : InteractiveLocalDecoder F Enc) (hD : D.PerfectCompleteness) :
    (D.repeatSeq tRep).PerfectCompleteness := by
  intro w I
  rw [runDist_eq]; dsimp only [repeatSeq]; rw [PMF.map_comp]
  refine pmfPi_map_eq_one_of_forall (D.decoder I) tRep _ (some (restrictPositions w I))
      fun ts hts ↦ ?_
  dsimp only [Function.comp_apply]
  rw [seqTreesAux_eval_of_const _ _ _ (some (restrictPositions w I)) tRep 0 (Nat.zero_mod _)
    (by simp) ts [] Fin.elim0
    (fun off' hoff'_mod hoff' hloc' pMsgs i ↦ by
      rw [induceProver_withOracleString_repProverAux tRep _ _ off' hoff'_mod hoff' hloc' pMsgs]
      exact eq_of_mem_support_of_map_eq_one (hD w I) (hts i))]
  simpa using consistentDecode_replicate tRep htRep (some (restrictPositions w I))

/-- Sequential `tRep`-fold repetition amplifies a constant decoding-error bound `ε₁ ≥ 0` at
proximity `δ` to `ε₁ ^ tRep`. -/
theorem hasDecodingErrorAt_repeatSeq {tRep : ℕ}
    (D : InteractiveLocalDecoder F Enc) {δ ε₁ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hD : D.HasDecodingErrorAt δ (fun _ ↦ ε₁)) :
    (D.repeatSeq tRep).HasDecodingErrorAt δ (fun _ ↦ ε₁ ^ tRep) := by
  intro I w π P_aux hdist
  dsimp only [repeatSeq] at P_aux ⊢
  rw [runDist_eq]; dsimp only [repeatSeq]
  rw [PMF.map_comp, PMF.toOuterMeasure_map_apply]
  let BadOut : Option (List F) → Prop :=
    fun out ↦ out ≠ some (restrictPositions w I) ∧ out ≠ none
  have hstep : ∀ (off : ℕ) (hoff_mod : off % D.auxRounds = 0)
      (hoff : off + D.auxRounds ≤ tRep * D.auxRounds)
      (hloc : ∀ j : Fin D.auxRounds, Fin.cons (α := fun _ ↦ ℕ) ℓ₀ D.auxLen j.succ =
        Fin.cons (α := fun _ ↦ ℕ) ℓ₀ (repAuxLen tRep D.auxLen)
          ⟨off + j.val + 1, by have := j.isLt; omega⟩)
      (prefixMsgs : Fin off → List F),
      (D.decoder I).toOuterMeasure {t | BadOut (t.eval (fun _ ↦ PUnit.unit)
        (induceProver off hoff seq_h0 hloc (withOracleString π P_aux) prefixMsgs) Fin.elim0)} ≤
        ENNReal.ofReal ε₁ := by
    intro off _ hoff hloc prefixMsgs
    let P_aux_loc : (j : Fin D.auxRounds) → (Fin (j.val + 1) → List F) → Fin (D.auxLen j) → F :=
      fun j msgs_loc pos ↦
        have hlt : off + j.val < tRep * D.auxRounds :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff
        have hlocj : D.auxLen j = repAuxLen tRep D.auxLen ⟨off + j.val, hlt⟩ := by
          simpa only [Fin.cons_succ] using
            (hloc j).trans (Fin.cons_succ _ _ ⟨off + j.val, hlt⟩)
        P_aux ⟨off + j.val, hlt⟩
          (appendMsgs (a := off) (b := j.val + 1) prefixMsgs msgs_loc) (pos.cast hlocj)
    have hprover_eq : induceProver off hoff seq_h0 hloc (withOracleString π P_aux) prefixMsgs =
        withOracleString π P_aux_loc := by
      funext a
      refine Fin.cases ?_ ?_ a
      · funext m p
        have hm : m = Fin.elim0 := funext fun x ↦ absurd x.isLt (by simp)
        subst hm
        simp only [induceProver, Fin.val_zero, ↓reduceDIte, withOracleString_zero]
        exact congrArg π (Fin.ext rfl)
      · intro j; funext m p
        simp only [induceProver, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceDIte, withOracleString_succ, P_aux_loc]; rfl
    simp_rw [hprover_eq]
    have herr := hD I w π P_aux_loc hdist
    rwa [runDist_eq, PMF.toOuterMeasure_map_apply] at herr
  have hle := seqTreesAux_pmfPi_le (repAuxLen_hlocAll tRep D.auxRounds D.auxLen)
    consistentDecode BadOut BadOut (consistentDecode_bad (restrictPositions w I))
    (D.decoder I) (withOracleString π P_aux) (ENNReal.ofReal ε₁) hstep tRep 0 (Nat.zero_mod _)
    (by simp) [] Fin.elim0
  exact hle.trans_eq (ENNReal.ofReal_pow hε₁ tRep).symm

/-- Sequential `tRep`-fold repetition scales parallel query batches, proof-symbol queries, and
verifier message cost by `tRep` for every tree in the repeated decoder's support. -/
theorem support_decoder_repeatSeq_bounds (tRep : ℕ) (D : InteractiveLocalDecoder F Enc)
    (I : List (Fin k)) {B Q M : ℕ}
    (hB : ∀ t₀ ∈ (D.decoder I).support,
      ∀ (π : Fin ℓ₀ → F)
        (P_aux₀ : (j : Fin D.auxRounds) → (Fin (j.val + 1) → List F) → Fin (D.auxLen j) → F),
        t₀.batchesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux₀) Fin.elim0 ≤ B ∧
        t₀.proofQueriesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux₀) Fin.elim0 ≤ Q ∧
        t₀.verMsgCostMade List.length (fun _ ↦ PUnit.unit)
          (withOracleString π P_aux₀) Fin.elim0 ≤ M) :
    ∀ t ∈ ((D.repeatSeq tRep).decoder I).support,
      ∀ (π : Fin ℓ₀ → F)
        (P_aux : (j : Fin (D.repeatSeq tRep).auxRounds) →
          (Fin (j.val + 1) → List F) → Fin ((D.repeatSeq tRep).auxLen j) → F),
        t.batchesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux) Fin.elim0 ≤ tRep * B ∧
        t.proofQueriesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux) Fin.elim0 ≤
          tRep * Q ∧
        t.verMsgCostMade List.length (fun _ ↦ PUnit.unit)
          (withOracleString π P_aux) Fin.elim0 ≤ tRep * M := by
  intro t ht π P_aux
  let t' : IOPTree (tRep * D.auxRounds + 1)
      (Fin.cons ℓ₀ (repAuxLen tRep D.auxLen)) (List F) F Unit Unit (Option (List F)) 0 := t
  let P_aux' : (j : Fin (tRep * D.auxRounds)) →
      (Fin (j.val + 1) → List F) → Fin (repAuxLen tRep D.auxLen j) → F := P_aux
  have ht' : t' ∈ ((pmfPi tRep (D.decoder I)).map fun ts ↦
      seqTreesAux (repAuxLen_hlocAll tRep D.auxRounds D.auxLen)
        consistentDecode tRep 0 (Nat.zero_mod _) (by simp) ts []).support := ht
  rw [PMF.mem_support_map_iff] at ht'
  obtain ⟨ts, hts, heq⟩ := ht'
  change (t'.batchesMade _ (withOracleString π P_aux') Fin.elim0 ≤ tRep * B ∧
      t'.proofQueriesMade _ (withOracleString π P_aux') Fin.elim0 ≤ tRep * Q ∧
      t'.verMsgCostMade List.length _ (withOracleString π P_aux') Fin.elim0 ≤ tRep * M)
  rw [← heq]
  refine seqTreesAux_bounds (repAuxLen_hlocAll tRep D.auxRounds D.auxLen) consistentDecode
    (withOracleString π P_aux') tRep 0 (Nat.zero_mod _) (by simp) ts [] Fin.elim0 fun i P_loc ↦ ?_
  let P_aux₀ : (j : Fin D.auxRounds) → (Fin (j.val + 1) → List F) → Fin (D.auxLen j) → F :=
    fun j msgs pos ↦ P_loc j.succ msgs pos
  have hPloc_eq : P_loc = withOracleString (P_loc 0 Fin.elim0) P_aux₀ := by
    funext a
    refine Fin.cases ?_ (fun _ ↦ rfl) a
    funext m p; have hm : m = Fin.elim0 := funext fun x ↦ absurd x.isLt (by simp); subst hm; rfl
  rw [hPloc_eq]
  exact hB (ts i) (mem_support_pmfPi (D.decoder I) hts i) (P_loc 0 Fin.elim0) P_aux₀

end InteractiveLocalDecoder

end PaperLib.Complexity
