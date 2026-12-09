/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.Asymptotics
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.Family
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi

import PaperLib.InformationTheory.Cryptography.ComputationalPIR.GoldwasserMicaliFamily

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum.Prime

/-!
# Growing Recursive Goldwasser–Micali cPIR Families

The Kushilevitz–Ostrovsky (FOCS 1997, Section 3.2) `d`-dimensional recursive single-server
computational PIR protocol over Goldwasser–Micali encryption as a growing family: at security
parameter `n` the database is a flat bit string of `N n = s n ^ d` bits, viewed as a
`d`-dimensional hypercube of side `s n` through the little-endian digit equivalence
`finFunctionFinEquiv`.

## Main definitions

* `gmRecursiveFamily`: the growing recursive family over flat indices `Fin (s n ^ d)`.
* `gmRecursiveEncodeWord`: the polynomial-time plaintext encoder (concatenated one-hot vectors of
  the base-`s n` digits of a binary index).
* `gmRecAnswerWord`, `gmRecReconstructWord`: word-level server answer and client reconstruction.

## Main results

* `isCorrect_gmRecursiveFamily_blum`, `isStatCorrect_gmRecursiveFamily_textbook`,
  `isChosenIndexPrivate_gmRecursiveFamily_blum`, `isChosenIndexPrivate_gmRecursiveFamily_textbook`,
  `hasCommBound_gmRecursiveFamily_blum`, `hasCommBound_gmRecursiveFamily_textbook`: correctness,
  adaptive chosen-index privacy from `QuadraticResiduosityHard`, and explicit communication.
* `query_isPPT_gmRecursiveFamily`, `answer_polyTime_gmRecursiveFamily`,
  `reconstruct_polyTime_gmRecursiveFamily`, `isEfficient_gmRecursiveFamily`: honest-party
  efficiency for every fixed dimension `d`.
* `gmRecursiveFamily_blum_sublinear`, `gmRecursiveFamily_textbook_sublinear`: with dimension
  `2 * m` and side `recursiveSide m a n`, the family is simultaneously correct, chosen-index
  private, efficient, and has `O(N ^ (1 / m))` communication, eventually strictly below `N`.

## Scope and modeling boundaries

* **Fixed dimension**: The dimension `d` is fixed independently of `n`; efficiency proofs proceed
  by induction on `d`, and polynomial bounds depend on `d`.
* **Non-vacuity**: Privacy needs `n ≤ d.p.size`, which no constant modulus sampler satisfies, so
  the concrete witness (`N = 77`) certifies correctness, communication, sublinearity, and
  efficiency jointly, while the adversary witness certifies that chosen-index privacy is
  non-collapsing over the growing index types.

## References

* E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*, Proceedings of the 38th Annual Symposium on
  Foundations of Computer Science (FOCS 1997), pp. 364–373, doi:10.1109/SFCS.1997.646125.
* S. Goldwasser and S. Micali, *Probabilistic encryption*, Journal of Computer and System
  Sciences 28(2) (1984), 270–299, doi:10.1016/0022-0000(84)90070-9.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ComputationalPIR

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- The growing recursive Goldwasser–Micali family over flat indices `Fin (s n ^ d)`. -/
@[expose] noncomputable def gmRecursiveFamily (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (d : ℕ) (s : ℕ → ℕ) : SingleServerCPIRFamily (fun n => Fin (s n ^ d)) :=
  SingleServerCPIRFamily.ofSeq fun n => (gmRecursiveCPIR keyGen d (s n)).comap
    (fun i => finFunctionFinEquiv.symm i) (fun x idx => x (finFunctionFinEquiv idx)) id

/-- Plaintext encoder: the concatenated one-hot vectors of the base-`s n` digits. -/
@[expose] def gmRecursiveEncodeWord (d : ℕ) (s : ℕ → ℕ) (n : ℕ) (w : List Bool) : List Bool :=
  (List.range d).flatMap fun k => oneHotNat (s n) (ofBits w / s n ^ k % s n)

/-- The recursive indicator plaintext of a flat index is `gmRecursiveEncodeWord` of its binary
encoding. -/
theorem multiOneHotBits_finFunctionFinEquiv_symm (d : ℕ) (s : ℕ → ℕ) (n : ℕ)
    (i : Fin (s n ^ d)) :
    multiOneHotBits (finFunctionFinEquiv.symm i) =
      gmRecursiveEncodeWord d s n (encFinNat (s n ^ d) i) := by
  simp only [multiOneHotBits, gmRecursiveEncodeWord, encFinNat_apply, ofBits_encNat,
    oneHotBits_eq_oneHotNat, finFunctionFinEquiv_symm_apply_val]
  have hrange : List.range d = (List.finRange d).map Fin.val :=
    List.ext_getElem (by simp) (by simp)
  rw [hrange, List.flatMap_map]

/-- `gmRecursiveEncodeWord` produces plaintexts of length `d * s n`. -/
theorem length_gmRecursiveEncodeWord (d : ℕ) (s : ℕ → ℕ) (n : ℕ) (w : List Bool) :
    (gmRecursiveEncodeWord d s n w).length = d * s n := by
  simp [gmRecursiveEncodeWord, List.length_flatMap]

/-- `gmRecursiveEncodeWord` is polynomial-time on `(1ⁿ, w)` for unary polynomial-time `s`. -/
theorem computableInPolyTime_gmRecursiveEncodeWord (d : ℕ) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => gmRecursiveEncodeWord d s p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hs' : ComputableInPolyTime (fun p : ℕ × List Bool => s p.1)
      (encPair encUnary encBits) encUnary := hs.comp (ComputableInPolyTime.fst encUnary encBits)
  have hsb : ComputableInPolyTime (fun p : ℕ × List Bool => s p.1)
      (encPair encUnary encBits) encNat := ComputableInPolyTime.unary_to_binary.comp hs'
  have hw : ComputableInPolyTime (fun p : ℕ × List Bool => ofBits p.2)
      (encPair encUnary encBits) encNat :=
    ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd encUnary encBits)
  have hk : ∀ k ∈ List.range d, ComputableInPolyTime
      (fun p : ℕ × List Bool => oneHotNat (s p.1) (ofBits p.2 / s p.1 ^ k % s p.1))
      (encPair encUnary encBits) (encList encBool) := by
    intro k _
    refine (bits_encList_polyTime encBool).1.comp (computableInPolyTime_oneHotNat hs' ?_)
    exact ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_div' hw
      (ComputableInPolyTime.binary_pow' hsb (ComputableInPolyTime.const k))) hsb
  exact (bits_encList_polyTime encBool).2.comp (ComputableInPolyTime.flatMapConst _ hk)

/-! ### Correctness, Privacy and Communication -/

section Guarantees

variable {gen : ℕ → ProbComp ModulusDesc}

/-- The server query of `gmRecursiveFamily` is the public-key ciphertext query on the encoded
flat index. -/
theorem eval_serverQuery_gmRecursiveFamily (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (d : ℕ) (s : ℕ → ℕ) (n : ℕ) (i : Fin (s n ^ d)) :
    ProbComp.eval ((gmRecursiveFamily keyGen d s).serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery keyGen GoldwasserMicali.encryptWord
        (fun _ => gmRecursiveEncodeWord d s n (encFinNat (s n ^ d) i)) n) := by
  rw [← multiOneHotBits_finFunctionFinEquiv_symm]
  exact eval_serverQuery_gmRecursiveCPIR keyGen d (s n) n _

private theorem proj_embed (d : ℕ) (s : ℕ) (x : Fin (s ^ d) → Bool) (i : Fin (s ^ d)) :
    id ((fun x idx => x (finFunctionFinEquiv idx)) x ((fun i => finFunctionFinEquiv.symm i) i)) =
      x i := by
  simp

/-- **Perfect correctness of `gmRecursiveFamily` under `GoldwasserMicali.keyGen`**. -/
theorem isCorrect_gmRecursiveFamily_keyGen (gen : ℕ → ProbComp GoldwasserMicali.KeyDesc)
    (d : ℕ) (s : ℕ → ℕ) : (gmRecursiveFamily (GoldwasserMicali.keyGen gen) d s).IsCorrect :=
  SingleServerCPIRFamily.isCorrect_ofSeq fun n =>
    (isCorrect_gmRecursiveCPIR_keyGen gen d (s n)).comap (proj_embed d (s n))

/-- **Perfect correctness of `gmRecursiveFamily` under `blumKeyGen`** whenever `gen` draws Blum
moduli. -/
theorem isCorrect_gmRecursiveFamily_blum
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (d : ℕ) (s : ℕ → ℕ) : (gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) d s).IsCorrect :=
  SingleServerCPIRFamily.isCorrect_ofSeq fun n =>
    (isCorrect_gmRecursiveCPIR_blum hblum d (s n)).comap (proj_embed d (s n))

/-- **`1 / 2 ^ n`-statistical correctness of `gmRecursiveFamily` under `textbookKeyGen`**. -/
theorem isStatCorrect_gmRecursiveFamily_textbook (gen : ℕ → ProbComp ModulusDesc)
    (d : ℕ) (s : ℕ → ℕ) :
    (gmRecursiveFamily (GoldwasserMicali.textbookKeyGen gen) d s).IsStatCorrect
      (fun n => 1 / 2 ^ n) :=
  SingleServerCPIRFamily.isStatCorrect_ofSeq (δs := fun _ n => 1 / 2 ^ n) fun n =>
    (isStatCorrect_gmRecursiveCPIR_textbook gen d (s n)).comap (proj_embed d (s n))

/-- **Adaptive chosen-index privacy of `gmRecursiveFamily` under `blumKeyGen`** from
`QuadraticResiduosityHard`, for every unary polynomial-time side length `s`. -/
theorem isChosenIndexPrivate_gmRecursiveFamily_blum
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (d : ℕ) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) d s).IsChosenIndexPrivate
      (fun n => encFinNat (s n ^ d)) :=
  SingleServerCPIRFamily.wordINDCPA_chosenIndexPrivate_family
    (GoldwasserMicali.wordINDCPA_blumGoldwasserMicali hbound hblum hsize hupper hQR)
    (computableInPolyTime_gmRecursiveEncodeWord d hs)
    (fun n _ _ => by simp only [length_gmRecursiveEncodeWord])
    (eval_serverQuery_gmRecursiveFamily _ d s)

/-- **Adaptive chosen-index privacy of `gmRecursiveFamily` under `textbookKeyGen`** from
`QuadraticResiduosityHard`, without any Blum restriction. -/
theorem isChosenIndexPrivate_gmRecursiveFamily_textbook
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (d : ℕ) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmRecursiveFamily (GoldwasserMicali.textbookKeyGen gen) d s).IsChosenIndexPrivate
      (fun n => encFinNat (s n ^ d)) :=
  SingleServerCPIRFamily.wordINDCPA_chosenIndexPrivate_family
    (GoldwasserMicali.wordINDCPA_textbookGoldwasserMicali hbound hsize hupper hQR)
    (computableInPolyTime_gmRecursiveEncodeWord d hs)
    (fun n _ _ => by simp only [length_gmRecursiveEncodeWord])
    (eval_serverQuery_gmRecursiveFamily _ d s)

/-- **Communication bound of `gmRecursiveFamily` under `blumKeyGen`**. -/
theorem hasCommBound_gmRecursiveFamily_blum {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (d : ℕ) (s : ℕ → ℕ) :
    (gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) d s).HasCommBound
      (fun n => gmRecursiveWireBound d (s n) (sizeBound n)) :=
  SingleServerCPIRFamily.hasCommBound_ofSeq
    (Bs := fun n k => gmRecursiveWireBound d (s n) (sizeBound k)) fun n =>
      (hasCommBound_gmRecursiveCPIR_blum hupper d (s n)).comap

/-- **Communication bound of `gmRecursiveFamily` under `textbookKeyGen`**. -/
theorem hasCommBound_gmRecursiveFamily_textbook {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (d : ℕ) (s : ℕ → ℕ) :
    (gmRecursiveFamily (GoldwasserMicali.textbookKeyGen gen) d s).HasCommBound
      (fun n => gmRecursiveWireBound d (s n) (sizeBound n)) :=
  SingleServerCPIRFamily.hasCommBound_ofSeq
    (Bs := fun n k => gmRecursiveWireBound d (s n) (sizeBound k)) fun n =>
      (hasCommBound_gmRecursiveCPIR_textbook hupper d (s n)).comap

end Guarantees

/-! ### Polynomial Side Length -/

/-- The side length `recursiveSide m a` is unary polynomial-time. -/
theorem computableInPolyTime_recursiveSide (m a : ℕ) :
    ComputableInPolyTime (recursiveSide m a) encUnary encUnary := by
  unfold recursiveSide
  fun_prop

/-- The prime bit-length cap `C * (n + 1) ^ a` is polynomially bounded. -/
theorem polynomiallyBounded_mul_succ_pow (C a : ℕ) :
    PolynomiallyBounded fun n => C * (n + 1) ^ a := by
  fun_prop

/-! ### Honest-Party Efficiency -/

/-- Query generation of `gmRecursiveFamily` is uniform strict PPT whenever key generation is and
the side length is unary polynomial-time. -/
theorem query_isPPT_gmRecursiveFamily {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hkey : IsPPTOn encUnary (encPair encBits encBits) keyGen) (d : ℕ) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    IsPPTOn (encSigma encUnary fun n => encFinNat (s n ^ d)) (encPair encBits encBits)
      (fun x => (gmRecursiveFamily keyGen d s).query x.1 x.2) := by
  have hprog := isPPTOn_pkQueryProgram hkey GoldwasserMicali.isPPTOn_encryptWord
    (computableInPolyTime_gmRecursiveEncodeWord d hs)
  have hpre : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1, encNat p.2))
      (encPair encUnary encNat) (encPair encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine isPPTOn_sigma_finNat (hprog.preprocess hpre) fun n i => ?_
  change (gmRecursiveCPIR keyGen d (s n)).query n (finFunctionFinEquiv.symm i) =
    pkQueryProgram keyGen _ (gmRecursiveEncodeWord d s) n (encFinNat (s n ^ d) i)
  simp only [pkQueryProgram, gmRecursiveCPIR, multiOneHotBits_finFunctionFinEquiv_symm]

/-- Word-level recursive reconstruction on a raw answer string `bs` of length `L ^ d`: decrypt
the `L`-bit ciphertext assembled from the `L` recursively reconstructed sub-blocks. -/
@[expose] def gmRecReconstructWord (p q L : ℕ) : ℕ → List Bool → Bool
  | 0, bs => bs.headD false
  | d + 1, bs => GoldwasserMicali.decryptNat p q
      (ofBits ((List.range L).map fun ℓ =>
        gmRecReconstructWord p q L d ((bs.drop (ℓ * L ^ d)).take (L ^ d))))

/-- `bitsToNat` is the little-endian value `ofBits` of the bit list. -/
theorem bitsToNat_eq_ofBits_ofFn : ∀ (L : ℕ) (v : Fin L → Bool),
    bitsToNat L v = ofBits (List.ofFn v)
  | 0, v => by simp [bitsToNat, ofBits]
  | L + 1, v => by
    have ih := bitsToNat_eq_ofBits_ofFn L (fun i => v i.succ)
    have hsum : bitsToNat (L + 1) v =
        (if v 0 then 1 else 0) + 2 * bitsToNat L (fun i => v i.succ) := by
      simp only [bitsToNat, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Fin.val_succ,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [pow_succ, mul_comm]
    rw [hsum, ih, List.ofFn_succ]
    change _ = Nat.bit (v 0) (ofBits (List.ofFn fun i => v i.succ))
    cases v 0 <;> simp [Nat.bit, add_comm]

/-- `gmRecReconstruct` on an unflattened answer is the word-level `gmRecReconstructWord`. -/
theorem gmRecReconstruct_unflattenAnswer (p q L : ℕ) :
    ∀ (d : ℕ) (bs : List Bool),
      gmRecReconstruct p q L d (unflattenAnswer L d bs) = gmRecReconstructWord p q L d bs
  | 0, bs => rfl
  | d + 1, bs => by
    have hrange : List.range L = (List.finRange L).map Fin.val :=
      List.ext_getElem (by simp) (by simp)
    simp only [gmRecReconstruct, gmRecReconstructWord, bitsToNat_eq_ofBits_ofFn, hrange,
      List.map_map, List.ofFn_eq_map]
    congr 3
    funext ℓ
    rw [Function.comp_apply, ← gmRecReconstruct_unflattenAnswer p q L d]
    congr 1

/-- Word-level recursive reconstruction is polynomial-time for every fixed depth `d`. -/
theorem computableInPolyTime_gmRecReconstructWord (d : ℕ) :
    ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List Bool =>
        gmRecReconstructWord x.1.1 x.1.2.1 x.1.2.2 d x.2)
      (encPair (encPair encNat (encPair encNat encUnary)) encBits) encBool := by
  induction d with
  | zero =>
    simp only [gmRecReconstructWord]
    fun_prop
  | succ d ih =>
    simp only [gmRecReconstructWord]
    have hchunk : ComputableInPolyTime (fun y : ((ℕ × ℕ × ℕ) × List Bool) × ℕ =>
        (y.1.1, (y.1.2.drop (y.2 * y.1.1.2.2 ^ d)).take (y.1.1.2.2 ^ d)))
        (encPair (encPair (encPair encNat (encPair encNat encUnary)) encBits) encUnary)
        (encPair (encPair encNat (encPair encNat encUnary)) encBits) := by
      fun_prop
    have hmap := ComputableInPolyTime.mapWith (ih.comp hchunk) ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (by fun_prop :
        ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List Bool => x.1.2.2)
          (encPair (encPair encNat (encPair encNat encUnary)) encBits) encUnary))
    refine GoldwasserMicali.computableInPolyTime_decryptNat (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.bitsToNat.comp ((bits_encList_polyTime encBool).2.comp hmap))

/-- Client reconstruction of `gmRecursiveFamily` is polynomial-time on `(1ⁿ, index, state,
answer)` for every fixed dimension `d`. -/
theorem reconstruct_polyTime_gmRecursiveFamily (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (d : ℕ) (s : ℕ → ℕ) :
    ComputableInPolyTime (fun x : Σ n, Fin (s n ^ d) × List Bool × List Bool =>
        encBool ((gmRecursiveFamily keyGen d s).reconstruct x.1 x.2.1 x.2.2.1 x.2.2.2))
      (encSigma encUnary fun n => encPair (encFinNat (s n ^ d)) (encPair encBits encBits))
      encBits := by
  have hview : ComputableInPolyTime
      (fun x : Σ n, Fin (s n ^ d) × List Bool × List Bool => (x.1, x.2.1.val, x.2.2))
      (encSigma encUnary fun n => encPair (encFinNat (s n ^ d)) (encPair encBits encBits))
      (encPair encUnary (encPair encNat (encPair encBits encBits))) :=
    ComputableInPolyTime.sigmaView encUnary (encPair encNat (encPair encBits encBits))
      (fun n (y : Fin (s n ^ d) × List Bool × List Bool) => (y.1.val, y.2)) fun _ _ => rfl
  have hkeys : ComputableInPolyTime (fun y : ℕ × ℕ × List Bool × List Bool =>
      ((ofBits (unframe y.2.2.1), ofBits (dropFrame y.2.2.1),
        (ofBits (unframe y.2.2.1) * ofBits (dropFrame y.2.2.1)).size), y.2.2.2))
      (encPair encUnary (encPair encNat (encPair encBits encBits)))
      (encPair (encPair encNat (encPair encNat encUnary)) encBits) := by
    fun_prop
  have hall := ComputableInPolyTime.encoding_comp
    (((computableInPolyTime_gmRecReconstructWord d).comp hkeys).comp hview)
  convert hall using 2 with x
  exact congrArg encBool (gmRecReconstruct_unflattenAnswer _ _ _ d _)

/-- Word-level recursive server answer on modulus `N`, ciphertext width `L`, side `s`, depth
`d`, little-endian flat database `db` of length `s ^ d`, and flat ciphertext list `cts`: fold the
first coordinate homomorphically into `s ^ d` ciphertexts, then recurse on each of their `L` bit
planes. -/
@[expose] def gmRecAnswerWord (N L s : ℕ) : ℕ → List Bool → List ℕ → List Bool
  | 0, db, _ => [db.headD false]
  | d + 1, db, cts => (List.range L).flatMap fun ℓ =>
      gmRecAnswerWord N L s d
        ((List.range (s ^ d)).map fun t =>
          (gmHomDotNat N ((db.drop (t * s)).take s) (cts.take s)).testBit ℓ)
        (cts.drop s)

/-- Little-endian digit recursion for `finFunctionFinEquiv`. -/
theorem val_finFunctionFinEquiv_cons {d s : ℕ} (j : Fin s) (tail : Fin d → Fin s) :
    (finFunctionFinEquiv (Fin.cons j tail : Fin (d + 1) → Fin s)).val =
      j.val + s * (finFunctionFinEquiv tail).val := by
  simp only [finFunctionFinEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The flattened recursive answer is the word-level `gmRecAnswerWord` on any little-endian
flat database and flat ciphertext list matching the hypercube database and coordinate queries. -/
theorem flattenAnswer_gmRecAnswer (N L s : ℕ) :
    ∀ (d : ℕ) (x : (Fin d → Fin s) → Bool) (db : List Bool) (cts : List ℕ)
      (q : Fin d → List ℕ), db.length = s ^ d →
      (∀ idx, x idx = db.getD (finFunctionFinEquiv idx).val false) →
      (∀ m : Fin d, q m = (cts.drop (m.val * s)).take s) →
      flattenAnswer L d (gmRecAnswer N L s d x q) = gmRecAnswerWord N L s d db cts
  | 0, x, db, cts, q, _, hx, _ => by
    have h0 : (finFunctionFinEquiv (Fin.elim0 : Fin 0 → Fin s)).val = 0 := by
      simp
    simp only [flattenAnswer, gmRecAnswer, gmRecAnswerWord, hx, h0]
    cases db <;> rfl
  | d + 1, x, db, cts, q, hlen, hx, hq => by
    have hrange : List.range L = (List.finRange L).map Fin.val :=
      List.ext_getElem (by simp) (by simp)
    simp only [flattenAnswer, gmRecAnswerWord, hrange, List.flatMap_map]
    congr 1
    funext ℓ
    have hrec : (fun g => gmRecAnswer N L s (d + 1) x q (Fin.cons ℓ g)) =
        gmRecAnswer N L s d (fun tail => natToBits L
          (gmHomDotNat N (List.ofFn fun j => x (Fin.cons j tail)) (q 0)) ℓ) (Fin.tail q) := by
      funext g
      simp [gmRecAnswer]
    rw [hrec]
    refine flattenAnswer_gmRecAnswer N L s d _ _ _ _ (by simp) (fun tail => ?_) (fun m => ?_)
    · have ht := (finFunctionFinEquiv tail).isLt
      have hts : (finFunctionFinEquiv tail).val * s + s ≤ db.length := by
        rw [hlen, pow_succ]
        nlinarith
      rw [List.getD_eq_getElem _ _
        (by simp only [List.length_map, List.length_range]; exact ht)]
      simp only [List.getElem_map, List.getElem_range, natToBits, hq 0, Fin.val_zero, zero_mul,
        List.drop_zero]
      congr 2
      apply List.ext_getElem
        (by simp only [List.length_ofFn, List.length_take, List.length_drop]; omega)
      intro j h₁ h₂
      have hj : j < s := by simpa only [List.length_ofFn] using h₁
      rw [List.getElem_ofFn, hx, val_finFunctionFinEquiv_cons,
        List.getD_eq_getElem _ _ (by dsimp only; nlinarith)]
      simp only [List.getElem_take, List.getElem_drop]
      congr 1
      ring
    · simp only [Fin.tail, hq m.succ, Fin.val_succ, List.drop_drop]
      congr 2
      ring

/-- The server answer of `gmRecursiveFamily` is `gmRecAnswerWord` on the flattened database. -/
theorem answer_gmRecursiveFamily (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d : ℕ)
    (s : ℕ → ℕ) (n : ℕ) (x : Fin (s n ^ d) → Bool) (q : List Bool) :
    (gmRecursiveFamily keyGen d s).answer n x q =
      gmRecAnswerWord (ofBits (unframe (unframe q))) (ofBits (unframe (unframe q))).size (s n) d
        (List.ofFn x) ((frames (dropFrame q)).map ofBits) := by
  refine flattenAnswer_gmRecAnswer _ _ _ d _ _ _ _ (by simp) (fun idx => ?_) (fun _ => rfl)
  rw [List.getD_eq_getElem _ _
    (by simp only [List.length_ofFn]; exact (finFunctionFinEquiv idx).isLt), List.getElem_ofFn]

private theorem computableInPolyTime_testBit {γ : Type} {enc : γ ↪ List Bool} {c ℓ : γ → ℕ}
    (hc : ComputableInPolyTime c enc encNat) (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun x => (c x).testBit (ℓ x)) enc encBool := by
  have h := ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.natBits.comp hc) hℓ false
  convert h using 2 with x
  rw [Nat.testBit_eq_inth, ← List.getD_default_eq_getI]
  rfl

/-- Word-level recursive server answer is polynomial-time for every fixed depth `d`. -/
theorem computableInPolyTime_gmRecAnswerWord (d : ℕ) :
    ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List Bool × List ℕ =>
        gmRecAnswerWord x.1.1 x.1.2.1 x.1.2.2 d x.2.1 x.2.2)
      (encPair (encPair encNat (encPair encUnary encUnary))
        (encPair (encList encBool) (encList encNat))) (encList encBool) := by
  induction d with
  | zero =>
    simp only [gmRecAnswerWord]
    fun_prop
  | succ d ih =>
    simp only [gmRecAnswerWord, gmHomDotNat_eq_gmHomDotFold]
    let E := encPair (encPair encNat (encPair encUnary encUnary))
      (encPair (encList encBool) (encList encNat))
    have hX := ComputableInPolyTime.fst (encPair E encUnary) encUnary
    have hT := ComputableInPolyTime.snd (encPair E encUnary) encUnary
    have hP := hX.fst'
    have hℓ := hX.snd'
    have hN := hP.fst'.fst'
    have hS := hP.fst'.snd'.snd'
    have hdb := hP.snd'.fst'
    have hcts := hP.snd'.snd'
    have hrow : ComputableInPolyTime
        (fun p : (((ℕ × ℕ × ℕ) × List Bool × List ℕ) × ℕ) × ℕ =>
          (((p.1.1.2.1.drop (p.2 * p.1.1.1.2.2)).take p.1.1.1.2.2).zip
            (p.1.1.2.2.take p.1.1.1.2.2)).reverse)
        (encPair (encPair E encUnary) encUnary) (encList (encPair encBool encNat)) :=
      (ComputableInPolyTime.listReverse _).comp ((ComputableInPolyTime.zip encBool encNat).comp
        ((ComputableInPolyTime.listTakeWithInput (ComputableInPolyTime.listDropWithInput hdb
          (ComputableInPolyTime.unary_mul' hT hS)) hS).prod
          (ComputableInPolyTime.listTakeWithInput hcts hS)))
    have hbit := computableInPolyTime_testBit
      (computableInPolyTime_gmHomDotFold.comp (hN.prod hrow)) hℓ
    have hplane := ComputableInPolyTime.mapWithInput
      (f := fun (x : ((ℕ × ℕ × ℕ) × List Bool × List ℕ) × ℕ) (t : ℕ) =>
        (gmHomDotFold x.1.1.1 ((((x.1.2.1.drop (t * x.1.1.2.2)).take x.1.1.2.2).zip
          (x.1.2.2.take x.1.1.2.2)).reverse)).testBit x.2)
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.unary_pow d).comp
        (ComputableInPolyTime.fst E encUnary).fst'.snd'.snd')) hbit
    have hrec := ih.comp ((ComputableInPolyTime.fst E encUnary).fst'.prod (hplane.prod
      (ComputableInPolyTime.listDropWithInput (ComputableInPolyTime.fst E encUnary).snd'.snd'
        (ComputableInPolyTime.fst E encUnary).fst'.snd'.snd')))
    have hL : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List Bool × List ℕ => x.1.2.1) E
        encUnary := (ComputableInPolyTime.fst _ _).snd'.fst'
    exact ComputableInPolyTime.flatMapWithInput
      (f := fun (x : (ℕ × ℕ × ℕ) × List Bool × List ℕ) (ℓ : ℕ) =>
        gmRecAnswerWord x.1.1 x.1.2.1 x.1.2.2 d
          ((List.range (x.1.2.2 ^ d)).map fun t =>
            (gmHomDotFold x.1.1 ((((x.2.1.drop (t * x.1.2.2)).take x.1.2.2).zip
              (x.2.2.take x.1.2.2)).reverse)).testBit ℓ)
          (x.2.2.drop x.1.2.2))
      (ComputableInPolyTime.range.comp hL) hrec

/-- **Polynomial-time server answer of `gmRecursiveFamily`** on `(1ⁿ, database, query)` for every
fixed dimension `d`, with the database encoded in canonical index order by `encFinFn`. -/
theorem answer_polyTime_gmRecursiveFamily (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (d : ℕ) {s : ℕ → ℕ} (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun x : Σ n, (Fin (s n ^ d) → Bool) × List Bool =>
        (gmRecursiveFamily keyGen d s).answer x.1 x.2.1 x.2.2)
      (encSigma encUnary fun n => encPair (encFinFn (s n ^ d) encBool) encBits) encBits := by
  have hview := ComputableInPolyTime.sigmaView (β := fun n => (Fin (s n ^ d) → Bool) × List Bool)
    (enc := fun n => encPair (encFinFn (s n ^ d) encBool) encBits) encUnary
    (encPair (encList encBool) encBits) (fun _ p => (List.ofFn p.1, p.2)) fun _ _ => rfl
  have hframes : ComputableInPolyTime (fun w : List Bool => (frames (dropFrame w)).map ofBits)
      encBits (encList encNat) := by fun_prop
  let E := encPair encUnary (encPair (encList encBool) encBits)
  have hq : ComputableInPolyTime (fun y : ℕ × List Bool × List Bool => y.2.2) E encBits :=
    (ComputableInPolyTime.snd _ _).snd'
  have hN : ComputableInPolyTime (fun y : ℕ × List Bool × List Bool =>
      ofBits (unframe (unframe y.2.2))) E encNat :=
    ComputableInPolyTime.bitsToNat.comp
      (ComputableInPolyTime.unframe.comp (ComputableInPolyTime.unframe.comp hq))
  have hin : ComputableInPolyTime (fun y : ℕ × List Bool × List Bool =>
      ((ofBits (unframe (unframe y.2.2)), (ofBits (unframe (unframe y.2.2))).size, s y.1),
        y.2.1, (frames (dropFrame y.2.2)).map ofBits)) E
      (encPair (encPair encNat (encPair encUnary encUnary))
        (encPair (encList encBool) (encList encNat))) :=
    (hN.prod ((ComputableInPolyTime.binary_size.comp hN).prod
      (hs.comp (ComputableInPolyTime.fst _ _)))).prod
      ((ComputableInPolyTime.snd _ _).fst'.prod (hframes.comp hq))
  have h := (bits_encList_polyTime encBool).2.comp
    (((computableInPolyTime_gmRecAnswerWord d).comp hin).comp hview)
  convert h using 2 with x
  exact answer_gmRecursiveFamily keyGen d s x.1 x.2.1 x.2.2

/-- **Honest-party efficiency of `gmRecursiveFamily`** for every fixed dimension `d`: strict-PPT
query generation (given strict-PPT key generation), and polynomial-time answer and
reconstruction, for every unary polynomial-time side length `s`. -/
theorem isEfficient_gmRecursiveFamily {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hkey : IsPPTOn encUnary (encPair encBits encBits) keyGen) (d : ℕ) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmRecursiveFamily keyGen d s).IsEfficient (fun n => encFinNat (s n ^ d))
      (fun n => encFinFn (s n ^ d) encBool) (fun _ => encBool) where
  query_isPPT := query_isPPT_gmRecursiveFamily hkey d hs
  answer_polyTime := answer_polyTime_gmRecursiveFamily keyGen d hs
  reconstruct_polyTime := reconstruct_polyTime_gmRecursiveFamily keyGen d s

/-! ### Headline: Simultaneous Security, Sublinearity and Efficiency -/

/-- **Simultaneous correctness, privacy and `O(N ^ (1 / m))` communication (`blumKeyGen`)**:
with dimension `2 * m`, side `recursiveSide m a n` (database size
`N n = recursiveSide m a n ^ (2 * m)`) and prime bit-lengths at most `C * (n + 1) ^ a`, the
recursive Goldwasser–Micali family is perfectly correct, adaptively chosen-index private under
`QuadraticResiduosityHard`, has communication `O(N ^ (1 / m))`, and eventually communicates
strictly fewer than `N` bits, with honest-party efficiency for every strict-PPT modulus sampler
`gen`. -/
theorem gmRecursiveFamily_blum_sublinear {gen : ℕ → ProbComp ModulusDesc} {m a C : ℕ}
    (hm : 1 ≤ m)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupperC : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ C * (n + 1) ^ a ∧ d.q.size ≤ C * (n + 1) ^ a)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    (hgen : IsPPTOn encUnary encModulusDesc gen) :
    (gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) (2 * m) (recursiveSide m a)).IsCorrect ∧
      (gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) (2 * m)
        (recursiveSide m a)).IsChosenIndexPrivate
          (fun n => encFinNat (recursiveSide m a n ^ (2 * m))) ∧
      (gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) (2 * m)
        (recursiveSide m a)).HasCommBound
          (fun n => gmRecursiveWireBound (2 * m) (recursiveSide m a n) (C * (n + 1) ^ a)) ∧
      (fun n => (gmRecursiveWireBound (2 * m) (recursiveSide m a n) (C * (n + 1) ^ a) : ℝ))
        =O[Filter.atTop]
          (fun n => (((recursiveSide m a n ^ (2 * m) : ℕ) : ℝ)) ^ (1 / (m : ℝ))) ∧
      (∀ᶠ n in Filter.atTop,
        gmRecursiveWireBound (2 * m) (recursiveSide m a n) (C * (n + 1) ^ a) <
          recursiveSide m a n ^ (2 * m)) ∧
      (gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) (2 * m)
        (recursiveSide m a)).IsEfficient (fun n => encFinNat (recursiveSide m a n ^ (2 * m)))
          (fun n => encFinFn (recursiveSide m a n ^ (2 * m)) encBool) (fun _ => encBool) :=
  ⟨isCorrect_gmRecursiveFamily_blum hblum _ _,
    isChosenIndexPrivate_gmRecursiveFamily_blum (polynomiallyBounded_mul_succ_pow C a) hblum
      hsize hupperC hQR _ (computableInPolyTime_recursiveSide m a),
    hasCommBound_gmRecursiveFamily_blum hupperC _ _,
    gmRecursiveWireBound_isBigO hm fun _ => le_rfl,
    eventually_gmRecursiveWireBound_lt hm fun _ => le_rfl,
    isEfficient_gmRecursiveFamily (GoldwasserMicali.isPPTOn_blumKeyGen hgen) _
      (computableInPolyTime_recursiveSide m a)⟩

/-- **Simultaneous statistical correctness, privacy and `O(N ^ (1 / m))` communication
(`textbookKeyGen`)**: as `gmRecursiveFamily_blum_sublinear`, without any Blum restriction and
with `1 / 2 ^ n`-statistical correctness. -/
theorem gmRecursiveFamily_textbook_sublinear {gen : ℕ → ProbComp ModulusDesc} {m a C : ℕ}
    (hm : 1 ≤ m)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupperC : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ C * (n + 1) ^ a ∧ d.q.size ≤ C * (n + 1) ^ a)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    (hgen : IsPPTOn encUnary encModulusDesc gen) :
    (gmRecursiveFamily (GoldwasserMicali.textbookKeyGen gen) (2 * m)
        (recursiveSide m a)).IsStatCorrect (fun n => 1 / 2 ^ n) ∧
      (gmRecursiveFamily (GoldwasserMicali.textbookKeyGen gen) (2 * m)
        (recursiveSide m a)).IsChosenIndexPrivate
          (fun n => encFinNat (recursiveSide m a n ^ (2 * m))) ∧
      (gmRecursiveFamily (GoldwasserMicali.textbookKeyGen gen) (2 * m)
        (recursiveSide m a)).HasCommBound
          (fun n => gmRecursiveWireBound (2 * m) (recursiveSide m a n) (C * (n + 1) ^ a)) ∧
      (fun n => (gmRecursiveWireBound (2 * m) (recursiveSide m a n) (C * (n + 1) ^ a) : ℝ))
        =O[Filter.atTop]
          (fun n => (((recursiveSide m a n ^ (2 * m) : ℕ) : ℝ)) ^ (1 / (m : ℝ))) ∧
      (∀ᶠ n in Filter.atTop,
        gmRecursiveWireBound (2 * m) (recursiveSide m a n) (C * (n + 1) ^ a) <
          recursiveSide m a n ^ (2 * m)) ∧
      (gmRecursiveFamily (GoldwasserMicali.textbookKeyGen gen) (2 * m)
        (recursiveSide m a)).IsEfficient (fun n => encFinNat (recursiveSide m a n ^ (2 * m)))
          (fun n => encFinFn (recursiveSide m a n ^ (2 * m)) encBool) (fun _ => encBool) :=
  ⟨isStatCorrect_gmRecursiveFamily_textbook gen _ _,
    isChosenIndexPrivate_gmRecursiveFamily_textbook (polynomiallyBounded_mul_succ_pow C a)
      hsize hupperC hQR _ (computableInPolyTime_recursiveSide m a),
    hasCommBound_gmRecursiveFamily_textbook hupperC _ _,
    gmRecursiveWireBound_isBigO hm fun _ => le_rfl,
    eventually_gmRecursiveWireBound_lt hm fun _ => le_rfl,
    isEfficient_gmRecursiveFamily (GoldwasserMicali.isPPTOn_textbookKeyGen hgen) _
      (computableInPolyTime_recursiveSide m a)⟩


/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity of adaptive chosen-index privacy over the growing index types
`Fin (recursiveSide m a n ^ (2 * m))`: a uniform strict-PPT adversary choosing the first and the
last index, which are distinct for every `n ≥ 1`. -/
example (m a : ℕ) (hm : 1 ≤ m) :
    ∃ A : ChosenIndexAdversaryFamily (fun n => Fin (recursiveSide m a n ^ (2 * m))),
      A.IsPPT (fun n => encFinNat (recursiveSide m a n ^ (2 * m))) ∧
      ∀ n, 1 ≤ n → ∀ c ∈ (ProbComp.eval (A.choose n)).support, c.1.1 ≠ c.1.2 := by
  have hpos : ∀ n, 0 < recursiveSide m a n ^ (2 * m) := fun n =>
    Nat.pow_pos (one_le_recursiveSide m a n)
  refine ⟨{ choose := fun n => pure ((⟨0, hpos n⟩,
              ⟨recursiveSide m a n ^ (2 * m) - 1, Nat.sub_lt (hpos n) Nat.one_pos⟩), [])
            guess := fun _ _ q => pure (q.headD false) }, ⟨?_, ?_⟩, ?_⟩
  · change IsPPTOn encUnary (Encryption.encChoiceOut encBits)
      (fun n => (pure ((encNat 0, encNat (recursiveSide m a n ^ (2 * m) - 1)), []) :
        ProbComp ((List Bool × List Bool) × List Bool)))
    have h := computableInPolyTime_recursiveSide m a
    ppt
  · change IsPPTOn Encryption.encGuessInput encBool (fun p => pure (p.2.2.headD false))
    ppt
  · intro n hn c hc
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hc
    subst hc
    simp only [ne_eq, Fin.mk.injEq]
    have h2 : 2 ≤ recursiveSide m a n := by
      unfold recursiveSide
      calc 2 ≤ n + 1 := by omega
        _ ≤ (n + 1) ^ (2 * m * a + 1) := Nat.le_self_pow (by omega) _
    have : 2 ≤ recursiveSide m a n ^ (2 * m) :=
      h2.trans (Nat.le_self_pow (by omega) _)
    omega

private def blumModulus77Rec : ModulusDesc where
  p := 7
  q := 11
  prime_p := by norm_num
  prime_q := by norm_num
  ne_pq := by decide
  two_lt_p := by decide
  two_lt_q := by decide

/-- Unconditional joint non-vacuity witness for the asymptotic recursive Goldwasser–Micali family
(`N = 77`, `m = 1`, `a = 1`, `C = 4`, database size `recursiveSide 1 1 n ^ 2 = (n + 1) ^ 6`):
perfect correctness, the explicit communication bound, `O(N ^ (1 / m))` communication, eventual
strict sublinearity, and full honest-party efficiency hold simultaneously. -/
example :
    let gen : ℕ → ProbComp ModulusDesc := fun _ => pure blumModulus77Rec
    let P := gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) (2 * 1) (recursiveSide 1 1)
    let B := fun n => gmRecursiveWireBound (2 * 1) (recursiveSide 1 1 n) (4 * (n + 1) ^ 1)
    P.IsCorrect ∧ P.HasCommBound B ∧
      (fun n => (B n : ℝ)) =O[Filter.atTop]
        (fun n => (((recursiveSide 1 1 n ^ (2 * 1) : ℕ) : ℝ)) ^ (1 / ((1 : ℕ) : ℝ))) ∧
      (∀ᶠ n in Filter.atTop, B n < recursiveSide 1 1 n ^ (2 * 1)) ∧
      P.IsEfficient (fun n => encFinNat (recursiveSide 1 1 n ^ (2 * 1)))
        (fun n => encFinFn (recursiveSide 1 1 n ^ (2 * 1)) encBool) (fun _ => encBool) := by
  intro gen P B
  have hsupp : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d = blumModulus77Rec := by
    intro n d hd
    simpa [gen] using hd
  have hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q := by
    intro n d hd
    rw [hsupp n d hd]
    exact ⟨⟨blumModulus77Rec.prime_p, by decide⟩, ⟨blumModulus77Rec.prime_q, by decide⟩,
      blumModulus77Rec.ne_pq⟩
  have hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ 4 * (n + 1) ^ 1 ∧ d.q.size ≤ 4 * (n + 1) ^ 1 := by
    intro n d hd
    rw [hsupp n d hd]
    have h4 : 4 ≤ 4 * (n + 1) ^ 1 := by simp
    constructor <;> exact (Nat.size_le.mpr (by decide)).trans h4
  have hgen : IsPPTOn encUnary encModulusDesc gen := by
    simp only [gen]
    ppt
  exact ⟨isCorrect_gmRecursiveFamily_blum hblum _ _,
    hasCommBound_gmRecursiveFamily_blum hupper _ _,
    gmRecursiveWireBound_isBigO le_rfl fun _ => le_rfl,
    eventually_gmRecursiveWireBound_lt le_rfl fun _ => le_rfl,
    isEfficient_gmRecursiveFamily (GoldwasserMicali.isPPTOn_blumKeyGen hgen) _
      (computableInPolyTime_recursiveSide 1 1)⟩

end PaperLib.InformationTheory.Cryptography.ComputationalPIR
