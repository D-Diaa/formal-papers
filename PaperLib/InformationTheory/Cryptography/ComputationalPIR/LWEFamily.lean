/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.Family
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.LWE

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Growing LWE Block-Matrix Single-Server cPIR Families

Security-parameter-indexed families of one-round single-server computational Private Information
Retrieval (cPIR) protocols built from `lweBlockMatrixCPIR`: at security parameter `κ`, a flat
database of `N κ = s κ ^ 2` blocks of `B κ` bits each (`Fin (B κ) → Bool`) is arranged in an
`s κ × s κ` matrix in row-major order and queried under `DecisionLWE` with dimension `n κ`,
`s κ` samples, modulus `2 ^ w κ`, and centered-binomial noise parameter `η κ`.

## Main definitions

* `lweBlockFamily`: the growing LWE block-matrix family over flat indices `Fin (s κ ^ 2)` and
  `B κ`-bit blocks `Fin (B κ) → Bool`.
* `lweQuerySerialized`: executable strict-PPT query program via `LWE.keyGenSerialized` and
  `addScaleToCol0`.

## Main results

* `isCorrect_lweBlockFamily`: zero-error correctness whenever `B κ < w κ` and
  `2 ^ (B κ + 1) * (s κ * (2 ^ B κ - 1) * η κ) < 2 ^ w κ` for every `κ`.
* `isChosenIndexPrivate_lweBlockFamily`, `isCompPrivate_lweBlockFamily`: adaptive chosen-index
  (hence uniform query-level) computational privacy via a two-hop reduction to
  `DecisionLWE n s w (fun κ => LWE.noiseLaw (w κ) (η κ))`.
* `hasCommBound_lweBlockFamily`: exact one-round wire bound `2 * s κ * (n κ + 1) * w κ` bits.
* `lweBlockFamilyComm_lt_dbBits`, `eventually_lweBlockFamilyComm_lt_dbBits`: strict sublinearity
  `2 * s κ * (n κ + 1) * w κ < s κ ^ 2 * B κ` whenever `2 * (n κ + 1) * w κ < s κ * B κ`.
* `isPPTOn_query_lweBlockFamily`, `computableInPolyTime_answer_lweBlockFamily`,
  `computableInPolyTime_reconstruct_lweBlockFamily`, `isEfficient_lweBlockFamily`: full
  honest-party efficiency (`SingleServerCPIRFamily.IsEfficient`).
* `lweBlockFamily_secure_sublinear_efficient`: simultaneous headline theorem combining correctness,
  adaptive chosen-index privacy, exact communication bound, eventual sublinearity, and full
  honest-party efficiency.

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
open scoped BigOperators _root_.Matrix

/-- **Growing LWE block-matrix single-server cPIR family**: at security parameter `κ`, a flat
database of `s κ ^ 2` blocks of `B κ` bits is viewed as an `s κ × s κ` matrix of `B κ`-bit integers
and queried with `lweBlockMatrixCPIR`. -/
@[expose] noncomputable def lweBlockFamily (n w η s B : ℕ → ℕ) :
    SingleServerCPIRFamily (fun κ => Fin (s κ ^ 2)) (fun κ => Fin (B κ) → Bool) :=
  SingleServerCPIRFamily.ofSeq fun κ =>
    (lweBlockMatrixCPIR n w η (s κ) (s κ) (B κ)).comap
      (flatToMatrixIdx (s κ))
      (fun x p => ⟨bitsToNat (B κ) (flatToMatrixDb (s κ) x p), bitsToNat_lt_two_pow _ _⟩)
      (fun v => natToBits (B κ) v.val)

/-- Executable serialized query sampler corresponding to `lweBlockMatrixCPIR.query` at column `j`:
draws `(pk, sk) ← LWE.keyGenSerialized n c w η` (using `LWE.sampleKeyInputsSerialized`) and shifts
entry `(j, 0)` of `pk` by `2 ^ (w - B) mod 2 ^ w`. -/
@[expose] noncomputable def lweQuerySerialized (n c w η B j : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let keys ← LWE.keyGenSerialized n c w η
  return (keys.2, addScaleToCol0 n c w B j keys.1)

/-! ### 1. Zero-Error Correctness -/

/-- **Zero-error correctness of `lweBlockFamily`**: whenever `B κ < w κ` and
`2 ^ (B κ + 1) * (s κ * (2 ^ B κ - 1) * η κ) < 2 ^ w κ` for every `κ`, every execution recovers the
exact requested `B κ`-bit block. -/
theorem isCorrect_lweBlockFamily {n w η s B : ℕ → ℕ}
    (h : ∀ κ, B κ < w κ ∧ 2 ^ (B κ + 1) * (s κ * (2 ^ B κ - 1) * η κ) < 2 ^ w κ) :
    (lweBlockFamily n w η s B).IsCorrect := by
  intro κ x i
  have hmem : (lweBlockMatrixCPIR (fun _ => n κ) (fun _ => w κ) (fun _ => η κ)
      (s κ) (s κ) (B κ)).IsCorrect :=
    isCorrect_lweBlockMatrixCPIR fun _ => h κ
  have hcomap := hmem.comap (e := flatToMatrixIdx (s κ))
    (embed := fun y p => ⟨bitsToNat (B κ) (flatToMatrixDb (s κ) y p), bitsToNat_lt_two_pow _ _⟩)
    (proj := fun v => natToBits (B κ) v.val)
    fun y idx => by
      dsimp only
      rw [natToBits_bitsToNat, flatToMatrixDb_flatToMatrixIdx]
  exact hcomap κ x i

/-! ### 2. Two-Hop `DecisionLWE` Privacy -/

/-- The server query marginal of `lweBlockFamily` at `i : Fin (s κ ^ 2)` equals
`LWE.realEnsemble n s w (fun k => LWE.noiseLaw (w k) (η k)) κ` shifted at column-0 row
`ofBits (encFinNat (s κ ^ 2) i) % s κ`. -/
theorem eval_serverQuery_lweBlockFamily (n w η s B : ℕ → ℕ) (κ : ℕ) (i : Fin (s κ ^ 2)) :
    ProbComp.eval ((lweBlockFamily n w η s B).serverQuery κ i) =
      (LWE.realEnsemble n s w (fun k => LWE.noiseLaw (w k) (η k)) κ).map
        (addScaleToCol0 (n κ) (s κ) (w κ) (B κ) (ofBits (encFinNat (s κ ^ 2) i) % s κ)) := by
  change ProbComp.eval
      ((lweBlockMatrixCPIR n w η (s κ) (s κ) (B κ)).serverQuery κ (flatToMatrixIdx (s κ) i)) = _
  rw [eval_serverQuery_lweBlockMatrixCPIR, val_flatToMatrixIdx_snd, encFinNat_apply, ofBits_encNat]
  rfl

/-- **Adaptive chosen-index computational privacy of `lweBlockFamily`**: two-hop reduction to
`DecisionLWE n s w (fun κ => LWE.noiseLaw (w κ) (η κ))` for binary-encoded flat indices
`encFinNat (s κ ^ 2)`. -/
theorem isChosenIndexPrivate_lweBlockFamily {n w η s B : ℕ → ℕ}
    (hLWE : DecisionLWE n s w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    (lweBlockFamily n w η s B).IsChosenIndexPrivate fun κ => encFinNat (s κ ^ 2) := by
  let Q : SingleServerCPIR (List Bool) Unit :=
    { query := fun κ word => lweQuerySerialized (n κ) (s κ) (w κ) (η κ) (B κ) (ofBits word % s κ)
      answer := fun _ _ _ => []
      reconstruct := fun _ _ _ _ => () }
  have hQq : ∀ κ word, ProbComp.eval (Q.serverQuery κ word) =
      (LWE.realEnsemble n s w (fun k => LWE.noiseLaw (w k) (η k)) κ).map
        (addScaleToCol0 (n κ) (s κ) (w κ) (B κ) (ofBits word % s κ)) := by
    intro κ word
    rw [← LWE.eval_keyGenSerialized_publicWord n s w η κ]
    simp only [Q, SingleServerCPIR.serverQuery, lweQuerySerialized, pmf_norm, Function.comp_def]
    rfl
  have hcol : ComputableInPolyTime (fun p : ℕ × List Bool => ofBits p.2 % s p.1)
      (encPair encUnary encBits) encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd encUnary encBits))
      (ComputableInPolyTime.unary_to_binary.comp
        (hs.comp (ComputableInPolyTime.fst encUnary encBits)))
  have hQ : Q.IsChosenIndexPrivate encBits :=
    decisionLWE_chosenIndexPrivate (P := Q) (B := B) (colOf := fun κ word => ofBits word % s κ)
      hLWE hn hs hw hB hcol hQq
  exact SingleServerCPIRFamily.isChosenIndexPrivate_of_serverQuery hQ fun κ i =>
    (eval_serverQuery_lweBlockFamily n w η s B κ i).trans (hQq κ _).symm

/-- **Uniform query-level computational privacy of `lweBlockFamily`**. -/
theorem isCompPrivate_lweBlockFamily {n w η s B : ℕ → ℕ}
    (hLWE : DecisionLWE n s w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    (lweBlockFamily n w η s B).IsCompPrivate fun κ => encFinNat (s κ ^ 2) :=
  (isChosenIndexPrivate_lweBlockFamily hLWE hn hw hs hB).isCompPrivate

/-! ### 3. Communication Bounds and Sublinearity -/

/-- **Exact one-round wire bound of `lweBlockFamily`**: `2 * s κ * (n κ + 1) * w κ` bits. -/
theorem hasCommBound_lweBlockFamily (n w η s B : ℕ → ℕ) :
    (lweBlockFamily n w η s B).HasCommBound fun κ => 2 * s κ * (n κ + 1) * w κ := by
  refine (SingleServerCPIRFamily.hasCommBound_ofSeq fun κ =>
    (hasCommBound_lweBlockMatrixCPIR n w η (s κ) (s κ) (B κ)).comap).mono fun κ => ?_
  linarith

/-- **Sublinearity of `lweBlockFamily`**: whenever `2 * (n κ + 1) * w κ < s κ * B κ`, the exact
wire bound `2 * s κ * (n κ + 1) * w κ` is strictly less than the database bit size
`s κ ^ 2 * B κ`. -/
theorem lweBlockFamilyComm_lt_dbBits {n w s B : ℕ → ℕ} {κ : ℕ}
    (h : 2 * (n κ + 1) * w κ < s κ * B κ) :
    2 * s κ * (n κ + 1) * w κ < s κ ^ 2 * B κ := by
  have hs : 0 < s κ := by
    by_contra hs0
    have : s κ = 0 := by omega
    rw [this, zero_mul] at h
    omega
  calc 2 * s κ * (n κ + 1) * w κ = s κ * (2 * (n κ + 1) * w κ) := by ring
    _ < s κ * (s κ * B κ) := Nat.mul_lt_mul_of_pos_left h hs
    _ = s κ ^ 2 * B κ := by ring

/-- **Eventual sublinearity of `lweBlockFamily`**. -/
theorem eventually_lweBlockFamilyComm_lt_dbBits {n w s B : ℕ → ℕ}
    (h : ∀ᶠ κ in Filter.atTop, 2 * (n κ + 1) * w κ < s κ * B κ) :
    ∀ᶠ κ in Filter.atTop, 2 * s κ * (n κ + 1) * w κ < s κ ^ 2 * B κ :=
  h.mono fun _ hκ => lweBlockFamilyComm_lt_dbBits hκ

/-! ### 4. Honest-Party Efficiency -/

/-- Query generation of `lweBlockFamily` is uniform strict PPT on `(1^κ, i)` (realized via
`LWE.sampleKeyInputsSerialized` / `LWE.keyGenSerialized` and `addScaleToCol0`). -/
theorem isPPTOn_query_lweBlockFamily {n w η s B : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    IsPPTOn (encSigma encUnary fun κ => encFinNat (s κ ^ 2)) (encPair encBits encBits)
      (fun x => (lweBlockFamily n w η s B).query x.1 x.2) := by
  let g : ℕ × ℕ → ProbComp (List Bool × List Bool) := fun p =>
    lweQuerySerialized (n p.1) (s p.1) (w p.1) (η p.1) (B p.1) (p.2 % s p.1)
  have hg : IsPPTOn (encPair encUnary encNat) (encPair encBits encBits) g := by
    let E := encPair encUnary encNat
    have hp := ComputableInPolyTime.id' (encIn := E)
    have hkey : IsPPTOn E (encPair encBits encBits)
        (fun p => LWE.keyGenSerialized (n p.1) (s p.1) (w p.1) (η p.1)) :=
      LWE.isPPTOn_keyGenSerialized (hn.comp hp.fst') (hs.comp hp.fst') (hw.comp hp.fst')
        (hη.comp hp.fst')
    have hpost : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
          (q.2.2, addScaleToCol0 (n q.1.1) (s q.1.1) (w q.1.1) (B q.1.1) (q.1.2 % s q.1.1) q.2.1))
        (encPair E (encPair encBits encBits)) (encPair encBits encBits) := by
      let E' := encPair E (encPair encBits encBits)
      have hq := ComputableInPolyTime.id' (encIn := E')
      have hκ : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List Bool × List Bool) => q.1.1)
          E' encUnary := hq.fst'.fst'
      have hj : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
          q.1.2 % s q.1.1) E' encNat :=
        ComputableInPolyTime.binary_mod' hq.fst'.snd'
          (ComputableInPolyTime.unary_to_binary.comp (hs.comp hκ))
      exact hq.snd'.snd'.prod
        (computableInPolyTime_addScaleToCol0 (hn.comp hκ) (hs.comp hκ) (hw.comp hκ) (hB.comp hκ)
          hj hq.snd'.fst')
    dsimp only [g, lweQuerySerialized]
    ppt
  have hsigma : IsPPTOn (encSigma encUnary fun κ => encFinNat (s κ ^ 2)) (encPair encBits encBits)
      (fun x => g (x.1, x.2.val)) :=
    hg.preprocess (computableInPolyTime_sigma_finNat fun κ => s κ ^ 2)
  refine hsigma.congr fun x => ?_
  symm
  change ProbComp.eval
      ((lweBlockMatrixCPIR n w η (s x.1) (s x.1) (B x.1)).query x.1
        (flatToMatrixIdx (s x.1) x.2)) = _
  rw [eval_query_lweBlockMatrixCPIR_eq_keyGenSerialized, val_flatToMatrixIdx_snd]
  rfl

private theorem bitsToNat_eq_ofBits (L : ℕ) (v : Fin L → Bool) :
    bitsToNat L v = ofBits (List.ofFn v) := by
  induction L with
  | zero => simp [bitsToNat, ofBits]
  | succ L ih =>
    rw [List.ofFn_succ, bitsToNat, Fin.sum_univ_succ]
    have htail : (∑ x : Fin L, if v x.succ then 2 ^ x.succ.val else 0) =
        2 * bitsToNat L (fun x => v x.succ) := by
      rw [bitsToNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases v x.succ <;> simp [pow_succ, mul_comm]
    rw [htail, ih]
    simp only [ofBits, List.foldr_cons, Nat.bit_val]
    cases v 0
    · simp
    · simp; ring

private theorem encList_map_eq {α β : Type} {e : α ↪ List Bool} {e' : β ↪ List Bool}
    {f : α → β} (hf : ∀ a, e' (f a) = e a) (l : List α) :
    encList e' (l.map f) = encList e l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [encList_cons, ih, hf]

/-- Word-level server matrix multiplication for `lweBlockFamily`: computes the row-major binary
word of `D * ofBinary s (n + 1) w qWord` over `ZMod (2 ^ w)`. -/
private def lweAnswerWord (n s w : ℕ) (vals : List ℕ) (qWord : List Bool) : List Bool :=
  (List.range s).flatMap fun a =>
    (List.range (n + 1)).flatMap fun col =>
      Cslib.BitString.lowBits w
        (((List.range s).map fun k =>
          vals.getD (a * s + k) 0 * Cslib.Matrix.binaryEntry (n + 1) w qWord k col).sum % 2 ^ w)

private theorem answer_lweBlockFamily_eq (n w η s B : ℕ → ℕ) (κ : ℕ)
    (x : Fin (s κ ^ 2) → Fin (B κ) → Bool) (qWord : List Bool) :
    (lweBlockFamily n w η s B).answer κ x qWord =
      lweAnswerWord (n κ) (s κ) (w κ) ((List.ofFn x).map fun v => ofBits (List.ofFn v)) qWord := by
  simp only [lweBlockFamily, SingleServerCPIRFamily.ofSeq, SingleServerCPIR.comap,
    lweBlockMatrixCPIR, lweAnswerWord]
  rw [Cslib.Matrix.toBinary_eq]
  simp only [List.flatMap_def, List.map_range_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun a => ?_))
  refine congrArg List.flatten (congrArg List.ofFn (funext fun col => ?_))
  rw [Cslib.BitString.lowBits_mod_two_pow, Cslib.BitString.lowBits_eq_ofFn_val]
  congr 1 with t
  congr 2
  rw [List.sum_ofFn, _root_.Matrix.mul_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hlt : a.val * s κ + k.val < s κ ^ 2 := by
    have ha := a.isLt
    have hk := k.isLt
    rw [sq]
    nlinarith
  have hget : ((List.ofFn x).map fun v => ofBits (List.ofFn v)).getD (a.val * s κ + k.val) 0 =
      bitsToNat (B κ) (flatToMatrixDb (s κ) x (a, k)) := by
    simp only [List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
      Function.comp_apply, Option.getD_some]
    rw [bitsToNat_eq_ofBits]
    congr 2
    simp only [flatToMatrixDb]
    congr 1
    ext
    simp [finProdFinEquiv_apply_val]
    ring
  rw [hget, Nat.cast_mul, Cslib.Matrix.ofBinary_apply]
  rfl

/-- The server answer of `lweBlockFamily` is polynomial-time on `(1^κ, database, query)`. -/
theorem computableInPolyTime_answer_lweBlockFamily {n w s : ℕ → ℕ} (η B : ℕ → ℕ)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun x : Σ κ, (Fin (s κ ^ 2) → Fin (B κ) → Bool) × List Bool =>
        (lweBlockFamily n w η s B).answer x.1 x.2.1 x.2.2)
      (encSigma encUnary fun κ => encPair (encFinFn (s κ ^ 2) (encFinFn (B κ) encBool)) encBits)
      encBits := by
  let E := encPair encUnary (encPair (encList (encList encBool)) encBits)
  have hview := ComputableInPolyTime.sigmaView encUnary (encPair (encList (encList encBool))
    encBits) (enc := fun κ => encPair (encFinFn (s κ ^ 2) (encFinFn (B κ) encBool)) encBits)
    (fun κ (xq : (Fin (s κ ^ 2) → Fin (B κ) → Bool) × List Bool) =>
      ((List.ofFn xq.1).map List.ofFn, xq.2)) fun κ xq => by
      simp only [encPair_apply, encFinFn_apply]
      rw [encList_map_eq (e := encFinFn (B κ) encBool) (fun v => by simp)]
  have hp := ComputableInPolyTime.id' (encIn := E)
  have hvals : ComputableInPolyTime
      (fun y : ℕ × List (List Bool) × List Bool => y.2.1.map fun bs => ofBits bs) E
      (encList encNat) :=
    ComputableInPolyTime.mapWith (par := fun y => y)
      (ComputableInPolyTime.bitsToNat.comp' ((bits_encList_polyTime encBool).2.comp'
        (ComputableInPolyTime.snd E (encList encBool))))
      hp hp.snd'.fst'
  have hG : ComputableInPolyTime
      (fun y : ℕ × List (List Bool) × List Bool =>
        lweAnswerWord (n y.1) (s y.1) (w y.1) (y.2.1.map fun bs => ofBits bs) y.2.2) E encBits := by
    unfold lweAnswerWord
    apply ComputableInPolyTime.flatMapToBitsWithInput
      (ComputableInPolyTime.range.comp (hs.comp hp.fst'))
    let E1 := encPair E encUnary
    have h1 := ComputableInPolyTime.id' (encIn := E1)
    have hn1 : ComputableInPolyTime (fun z : (ℕ × List (List Bool) × List Bool) × ℕ => n z.1.1 + 1)
        E1 encUnary :=
      ComputableInPolyTime.unary_add' (hn.comp h1.fst'.fst') (ComputableInPolyTime.const 1)
    apply ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.range.comp hn1)
    let E2 := encPair E1 encUnary
    have h2 := ComputableInPolyTime.id' (encIn := E2)
    have hy2 := h2.fst'.fst'
    have hκ2 := hy2.fst'
    have hw2 := hw.comp hκ2
    have hs2 := hs.comp hκ2
    let E3 := encPair E2 encUnary
    have h3 := ComputableInPolyTime.id' (encIn := E3)
    have hy3 := h3.fst'.fst'.fst'
    have hκ3 := hy3.fst'
    have hidx3 : ComputableInPolyTime
        (fun u : (((ℕ × List (List Bool) × List Bool) × ℕ) × ℕ) × ℕ =>
          u.1.1.2 * s u.1.1.1.1 + u.2) E3 encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' h3.fst'.fst'.snd' (hs.comp hκ3))
        h3.snd'
    have hterm : ComputableInPolyTime
        (fun u : (((ℕ × List (List Bool) × List Bool) × ℕ) × ℕ) × ℕ =>
          (u.1.1.1.2.1.map fun bs => ofBits bs).getD (u.1.1.2 * s u.1.1.1.1 + u.2) 0 *
            Cslib.Matrix.binaryEntry (n u.1.1.1.1 + 1) (w u.1.1.1.1) u.1.1.1.2.2 u.2 u.1.2)
        E3 encNat :=
      ComputableInPolyTime.binary_mul'
        ((ComputableInPolyTime.listGetD (encA := encNat) 0).comp ((hvals.comp hy3).prod hidx3))
        (ComputableInPolyTime.matrixBinaryEntry
          (ComputableInPolyTime.unary_add' (hn.comp hκ3) (ComputableInPolyTime.const 1))
          (hw.comp hκ3) hy3.snd'.snd' h3.snd' h3.fst'.snd')
    have hsum : ComputableInPolyTime
        (fun v : ((ℕ × List (List Bool) × List Bool) × ℕ) × ℕ =>
          ((List.range (s v.1.1.1)).map fun k =>
            (v.1.1.2.1.map fun bs => ofBits bs).getD (v.1.2 * s v.1.1.1 + k) 0 *
              Cslib.Matrix.binaryEntry (n v.1.1.1 + 1) (w v.1.1.1) v.1.1.2.2 k v.2).sum)
        E2 encNat :=
      ComputableInPolyTime.binary_sum.comp
        (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hs2) hterm)
    exact ComputableInPolyTime.bitsLow hw2
      (ComputableInPolyTime.binary_mod' hsum
        (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 2) hw2))
  convert hG.comp' hview using 1
  funext x
  rw [answer_lweBlockFamily_eq, List.map_map]
  rfl

/-- Truncate a binary natural number `q` at a unary bound `bound` by counting elements of
`List.range bound` strictly below `q`, returning `min q bound` in unary. -/
private def boundedUnary (bound q : ℕ) : ℕ :=
  ((List.range bound).map fun r => decide (r < q)).countP id

private theorem boundedUnary_eq_min (bound q : ℕ) : boundedUnary bound q = min q bound := by
  induction bound with
  | zero => simp [boundedUnary]
  | succ b ih =>
    simp only [boundedUnary, List.range_succ, List.map_append, List.map_singleton,
      List.countP_append, List.countP_singleton, id_eq] at ih ⊢
    rw [ih]
    by_cases h : b < q <;> simp [h] <;> omega

private theorem computableInPolyTime_boundedUnary {γ : Type} {encIn : γ ↪ List Bool}
    {bound q : γ → ℕ} (hbound : ComputableInPolyTime bound encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat) :
    ComputableInPolyTime (fun x => boundedUnary (bound x) (q x)) encIn encUnary := by
  have htest : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < p.1))
      (encPair encNat encUnary) encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNat encUnary))
      (ComputableInPolyTime.fst encNat encUnary)
  have hbits : ComputableInPolyTime
      (fun x => (List.range (bound x)).map fun r => decide (r < q x)) encIn encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.mapWith htest hq (ComputableInPolyTime.range.comp hbound))
  exact ComputableInPolyTime.bitsCountPWithInput hbits (ComputableInPolyTime.snd encIn encBool)

/-- Word-level client reconstruction for `lweBlockFamily`. -/
private def lweReconstructWord (n s w B i : ℕ) (sk ans : List Bool) : List Bool :=
  encList encBool ((List.range B).map fun t =>
    decide (lweDecodeBlock w B
      (LWE.secretProductResidue n w (boundedUnary s (i / s)) sk ans) / 2 ^ t % 2 = 1))

private theorem reconstruct_lweBlockFamily_eq (n w η s B : ℕ → ℕ) (κ : ℕ)
    (i : Fin (s κ ^ 2)) (sk ans : List Bool) :
    encFinFn (B κ) encBool ((lweBlockFamily n w η s B).reconstruct κ i sk ans) =
      lweReconstructWord (n κ) (s κ) (w κ) (B κ) i.val sk ans := by
  have hs_pos : 0 < s κ := by
    by_contra hs0
    have h0 : s κ = 0 := by omega
    have := i.isLt
    have hsq : s κ ^ 2 = 0 := by rw [h0]; rfl
    omega
  have hdiv_lt : i.val / s κ < s κ := by
    apply Nat.div_lt_of_lt_mul
    simpa [sq] using i.isLt
  have hrow : (flatToMatrixIdx (s κ) i).1.val = boundedUnary (s κ) (i.val / s κ) := by
    rw [val_flatToMatrixIdx_fst, boundedUnary_eq_min, Nat.min_eq_left hdiv_lt.le]
  simp only [lweBlockFamily, SingleServerCPIRFamily.ofSeq, SingleServerCPIR.comap,
    lweBlockMatrixCPIR, lweReconstructWord, encFinFn_apply, hrow]
  congr 1
  apply List.ext_getElem (by simp)
  intro t h₁ h₂
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, natToBits,
    Nat.testBit_eq_decide_div_mod_eq]

/-- Client reconstruction of `lweBlockFamily` is polynomial-time on
`(1^κ, index, state, answer)`. -/
theorem computableInPolyTime_reconstruct_lweBlockFamily {n w s B : ℕ → ℕ} (η : ℕ → ℕ)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun x : Σ κ, Fin (s κ ^ 2) × List Bool × List Bool =>
        encFinFn (B x.1) encBool
          ((lweBlockFamily n w η s B).reconstruct x.1 x.2.1 x.2.2.1 x.2.2.2))
      (encSigma encUnary fun κ => encPair (encFinNat (s κ ^ 2)) (encPair encBits encBits))
      encBits := by
  let E := encPair encUnary (encPair encNat (encPair encBits encBits))
  have hview := ComputableInPolyTime.sigmaView encUnary (encPair encNat (encPair encBits encBits))
    (enc := fun κ => encPair (encFinNat (s κ ^ 2)) (encPair encBits encBits))
    (fun _ (y : Fin _ × List Bool × List Bool) => (y.1.val, y.2)) fun _ _ => by
      simp only [encPair_apply, encFinNat_apply]
  have hp := ComputableInPolyTime.id' (encIn := E)
  have hn1 := hn.comp' hp.fst'
  have hw1 := hw.comp' hp.fst'
  have hs1 := hs.comp' hp.fst'
  have hB1 := hB.comp' hp.fst'
  have hrow : ComputableInPolyTime
      (fun y : ℕ × ℕ × List Bool × List Bool => boundedUnary (s y.1) (y.2.1 / s y.1)) E encUnary :=
    computableInPolyTime_boundedUnary hs1
      (ComputableInPolyTime.binary_div' hp.snd'.fst'
        (ComputableInPolyTime.unary_to_binary.comp' hs1))
  have hres : ComputableInPolyTime
      (fun y : ℕ × ℕ × List Bool × List Bool =>
        LWE.secretProductResidue (n y.1) (w y.1) (boundedUnary (s y.1) (y.2.1 / s y.1))
          y.2.2.1 y.2.2.2) E encNat :=
    LWE.computableInPolyTime_secretProductResidue hn1 hw1 hrow hp.snd'.snd'.fst' hp.snd'.snd'.snd'
  have hdec : ComputableInPolyTime
      (fun y : ℕ × ℕ × List Bool × List Bool =>
        lweDecodeBlock (w y.1) (B y.1)
          (LWE.secretProductResidue (n y.1) (w y.1) (boundedUnary (s y.1) (y.2.1 / s y.1))
            y.2.2.1 y.2.2.2)) E encNat :=
    computableInPolyTime_lweDecodeBlock hw1 hB1 hres
  let E' := encPair E encUnary
  have hz := ComputableInPolyTime.id' (encIn := E')
  have hbit : ComputableInPolyTime
      (fun z : (ℕ × ℕ × List Bool × List Bool) × ℕ =>
        decide (lweDecodeBlock (w z.1.1) (B z.1.1)
          (LWE.secretProductResidue (n z.1.1) (w z.1.1)
            (boundedUnary (s z.1.1) (z.1.2.1 / s z.1.1)) z.1.2.2.1 z.1.2.2.2) /
          2 ^ z.2 % 2 = 1)) E' encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_div' (hdec.comp' hz.fst')
          (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 2) hz.snd'))
        (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const 1)
  have hword : ComputableInPolyTime
      (fun y : ℕ × ℕ × List Bool × List Bool =>
        lweReconstructWord (n y.1) (s y.1) (w y.1) (B y.1) y.2.1 y.2.2.1 y.2.2.2) E encBits :=
    (ComputableInPolyTime.mapWith (par := fun y => y) hbit hp
      (ComputableInPolyTime.range.comp' hB1)).encoding_comp
  convert hword.comp' hview using 1
  funext x
  exact reconstruct_lweBlockFamily_eq n w η s B x.1 x.2.1 x.2.2.1 x.2.2.2

/-- **Full honest-party efficiency of `lweBlockFamily`**: for unary-polynomial-time parameters
`n, w, η, s, B`, query generation is strict PPT and server answer and client reconstruction are
polynomial-time. -/
theorem isEfficient_lweBlockFamily {n w η s B : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    (lweBlockFamily n w η s B).IsEfficient (fun κ => encFinNat (s κ ^ 2))
      (fun κ => encFinFn (s κ ^ 2) (encFinFn (B κ) encBool)) (fun κ => encFinFn (B κ) encBool) where
  query_isPPT := isPPTOn_query_lweBlockFamily hn hw hη hs hB
  answer_polyTime := computableInPolyTime_answer_lweBlockFamily η B hn hw hs
  reconstruct_polyTime := computableInPolyTime_reconstruct_lweBlockFamily η hn hw hs hB

/-! ### 5. Simultaneous Headline Theorem -/

/-- **Headline: secure, sublinear-communication, efficient growing LWE block-matrix cPIR family**:
simultaneously establishes zero-error correctness, adaptive chosen-index privacy over
`Fin (s κ ^ 2)` (via a two-hop reduction to
`DecisionLWE n s w (fun κ => LWE.noiseLaw (w κ) (η κ))`), exact wire bound
`2 * s κ * (n κ + 1) * w κ`, eventual strict sublinearity `< s κ ^ 2 * B κ`, and full honest-party
efficiency (`IsEfficient`). -/
theorem lweBlockFamily_secure_sublinear_efficient {n w η s B : ℕ → ℕ}
    (hnoise : ∀ κ, B κ < w κ ∧ 2 ^ (B κ + 1) * (s κ * (2 ^ B κ - 1) * η κ) < 2 ^ w κ)
    (hLWE : DecisionLWE n s w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hsub : ∀ᶠ κ in Filter.atTop, 2 * (n κ + 1) * w κ < s κ * B κ)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    let P := lweBlockFamily n w η s B
    let C := fun κ => 2 * s κ * (n κ + 1) * w κ
    P.IsCorrect ∧ P.IsChosenIndexPrivate (fun κ => encFinNat (s κ ^ 2)) ∧ P.HasCommBound C ∧
      (∀ᶠ κ in Filter.atTop, C κ < s κ ^ 2 * B κ) ∧
      P.IsEfficient (fun κ => encFinNat (s κ ^ 2))
        (fun κ => encFinFn (s κ ^ 2) (encFinFn (B κ) encBool))
        (fun κ => encFinFn (B κ) encBool) :=
  ⟨isCorrect_lweBlockFamily hnoise,
    isChosenIndexPrivate_lweBlockFamily hLWE hn hw hs hB,
    hasCommBound_lweBlockFamily n w η s B,
    eventually_lweBlockFamilyComm_lt_dbBits hsub,
    isEfficient_lweBlockFamily hn hw hη hs hB⟩

/-! ### 6. Unconditional Non-Vacuity Witness -/

/-- Unconditional joint non-vacuity witness for `lweBlockFamily` with `n κ = 1`, `w κ = κ + 8`,
`η κ = 1`, `s κ = 3 * κ + 1`, and `B κ = 2`: zero-error correctness, exact wire bound
`2 * (3 * κ + 1) * 2 * (κ + 8)`, eventual strict sublinearity `< (3 * κ + 1) ^ 2 * 2` (for all
`κ ≥ 16`), and full honest-party efficiency hold simultaneously. -/
example :
    let n : ℕ → ℕ := fun _ => 1
    let w : ℕ → ℕ := fun κ => κ + 8
    let η : ℕ → ℕ := fun _ => 1
    let s : ℕ → ℕ := fun κ => 3 * κ + 1
    let B : ℕ → ℕ := fun _ => 2
    let P := lweBlockFamily n w η s B
    P.IsCorrect ∧ P.HasCommBound (fun κ => 2 * s κ * (n κ + 1) * w κ) ∧
      (∀ᶠ κ in Filter.atTop, 2 * s κ * (n κ + 1) * w κ < s κ ^ 2 * B κ) ∧
      P.IsEfficient (fun κ => encFinNat (s κ ^ 2))
        (fun κ => encFinFn (s κ ^ 2) (encFinFn (B κ) encBool))
        (fun κ => encFinFn (B κ) encBool) := by
  intro n w η s B P
  have hn : ComputableInPolyTime n encUnary encUnary := ComputableInPolyTime.const 1
  have hw : ComputableInPolyTime w encUnary encUnary := by polytime
  have hη : ComputableInPolyTime η encUnary encUnary := ComputableInPolyTime.const 1
  have hs : ComputableInPolyTime s encUnary encUnary := by polytime
  have hB : ComputableInPolyTime B encUnary encUnary := ComputableInPolyTime.const 2
  refine ⟨isCorrect_lweBlockFamily fun κ => ?_, hasCommBound_lweBlockFamily n w η s B,
    eventually_lweBlockFamilyComm_lt_dbBits ?_, isEfficient_lweBlockFamily hn hw hη hs hB⟩
  · refine ⟨by dsimp [B, w]; omega, ?_⟩
    have hpow : κ + 1 ≤ 2 ^ κ := Nat.lt_two_pow_self
    have h2 : 2 ^ (κ + 8) = 2 ^ κ * 256 := by rw [pow_add]; norm_num
    dsimp only [n, w, η, s, B]
    rw [h2]
    omega
  · rw [Filter.eventually_atTop]
    exact ⟨16, fun κ hκ => by dsimp only [n, w, s, B]; omega⟩

end PaperLib.InformationTheory.Cryptography.ComputationalPIR
