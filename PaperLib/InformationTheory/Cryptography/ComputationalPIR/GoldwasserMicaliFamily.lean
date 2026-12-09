/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.Family
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.GoldwasserMicali
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.NormNum.Prime

/-!
# Growing Goldwasser–Micali Matrix cPIR Families

The Kushilevitz–Ostrovsky (FOCS 1997) 2D matrix single-server cPIR protocol over
Goldwasser–Micali encryption as a growing family: at security parameter `n` the database is a
flat bit string of `N n = s n ^ 2` bits, viewed as an `s n × s n` matrix in row-major order.

## Main definitions

* `gmMatrixFamily`: the growing flat-database family built from `gmMatrixCPIR`.
* `gmMatrixEncodeWord`: the polynomial-time plaintext encoder (one-hot column selector of the
  encoded flat index).
* `gmMatrixAnswerWord`: the server answer as an explicit word-level algorithm on the flattened
  database.

## Main results

* `isCorrect_gmMatrixFamily_blum`, `isStatCorrect_gmMatrixFamily_textbook`: correctness.
* `isChosenIndexPrivate_gmMatrixFamily_blum`, `isChosenIndexPrivate_gmMatrixFamily_textbook`:
  adaptive chosen-index privacy over the growing index types `Fin (s n ^ 2)` from
  `QuadraticResiduosityHard`.
* `hasCommBound_gmMatrixFamily_blum`, `hasCommBound_gmMatrixFamily_textbook`,
  `gmMatrixFamily_comm_lt_dbSize`: `O(√(N n) · K n)` communication, strictly below `N n` once
  `8 * K n + 4 ≤ s n`.
* `isEfficient_gmMatrixFamily`: honest-party efficiency (strict-PPT query generation,
  polynomial-time answer and reconstruction).
* `gmMatrixFamily_blum_secure_sublinear_efficient`: all of the above simultaneously.

## References

* E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*, FOCS 1997, pp. 364–373,
  doi:10.1109/SFCS.1997.646125.
* S. Goldwasser and S. Micali, *Probabilistic encryption*, Journal of Computer and System
  Sciences 28(2) (1984), 270–299, doi:10.1016/0022-0000(84)90070-9.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ComputationalPIR

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- **Growing Goldwasser–Micali matrix cPIR family**: at security parameter `n`, the database is a
flat bit string `Fin (s n ^ 2) → Bool`, viewed as an `s n × s n` matrix in row-major order and
served by `gmMatrixCPIR keyGen (s n) (s n)`. -/
@[expose] noncomputable def gmMatrixFamily (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (s : ℕ → ℕ) : SingleServerCPIRFamily (fun n => Fin (s n ^ 2)) :=
  SingleServerCPIRFamily.ofSeq fun n =>
    (gmMatrixCPIR keyGen (s n) (s n)).comap (flatToMatrixIdx (s n)) (flatToMatrixDb (s n)) id

/-- Plaintext encoder of `gmMatrixFamily`: the one-hot column selector `oneHotNat (s n) (j % s n)`
of the binary-encoded flat index `j`. -/
@[expose] def gmMatrixEncodeWord (s : ℕ → ℕ) (n : ℕ) (w : List Bool) : List Bool :=
  oneHotNat (s n) (ofBits w % s n)

/-- The plaintext encoder of `gmMatrixFamily` is polynomial-time whenever `s` is computable in
unary polynomial time. -/
theorem computableInPolyTime_gmMatrixEncodeWord {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => gmMatrixEncodeWord s p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hsn : ComputableInPolyTime (fun p : ℕ × List Bool => s p.1) (encPair encUnary encBits)
      encUnary := hs.comp (ComputableInPolyTime.fst encUnary encBits)
  exact computableInPolyTime_oneHotNat hsn
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd encUnary encBits))
      (ComputableInPolyTime.unary_to_binary.comp hsn))

/-- The query program of `gmMatrixFamily` is the generic public-key query program on the encoded
flat index. -/
theorem query_gmMatrixFamily (keyGen : ℕ → ProbComp (List Bool × List Bool)) (s : ℕ → ℕ)
    (n : ℕ) (i : Fin (s n ^ 2)) :
    (gmMatrixFamily keyGen s).query n i =
      pkQueryProgram keyGen GoldwasserMicali.encryptWord (gmMatrixEncodeWord s) n
        (encFinNat (s n ^ 2) i) := by
  simp only [gmMatrixFamily, SingleServerCPIRFamily.ofSeq, SingleServerCPIR.comap, gmMatrixCPIR,
    pkQueryProgram, gmMatrixEncodeWord, encFinNat_apply, ofBits_encNat, oneHotBits_eq_oneHotNat,
    val_flatToMatrixIdx_snd]

/-- The server query of `gmMatrixFamily` is the public-key ciphertext query on the encoded flat
index. -/
theorem eval_serverQuery_gmMatrixFamily (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (s : ℕ → ℕ) (n : ℕ) (i : Fin (s n ^ 2)) :
    ProbComp.eval ((gmMatrixFamily keyGen s).serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery keyGen GoldwasserMicali.encryptWord
        (fun _ => gmMatrixEncodeWord s n (encFinNat (s n ^ 2) i)) n) := by
  rw [SingleServerCPIRFamily.serverQuery, query_gmMatrixFamily, eval_map_snd_pkQueryProgram]

/-! ### Correctness -/

/-- **Perfect correctness of `gmMatrixFamily` under `GoldwasserMicali.keyGen`**. -/
theorem isCorrect_gmMatrixFamily_keyGen (gen : ℕ → ProbComp GoldwasserMicali.KeyDesc)
    (s : ℕ → ℕ) : (gmMatrixFamily (GoldwasserMicali.keyGen gen) s).IsCorrect :=
  SingleServerCPIRFamily.isCorrect_ofSeq fun n =>
    (isCorrect_gmMatrixCPIR_keyGen gen (s n) (s n)).comap fun x i =>
      flatToMatrixDb_flatToMatrixIdx (s n) x i

/-- **Perfect correctness of `gmMatrixFamily` under `GoldwasserMicali.blumKeyGen`** whenever `gen`
draws Blum moduli. -/
theorem isCorrect_gmMatrixFamily_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q) (s : ℕ → ℕ) :
    (gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s).IsCorrect :=
  SingleServerCPIRFamily.isCorrect_ofSeq fun n =>
    (isCorrect_gmMatrixCPIR_blum hblum (s n) (s n)).comap fun x i =>
      flatToMatrixDb_flatToMatrixIdx (s n) x i

/-- **`1 / 2 ^ n`-statistical correctness of `gmMatrixFamily` under
`GoldwasserMicali.textbookKeyGen`**. -/
theorem isStatCorrect_gmMatrixFamily_textbook (gen : ℕ → ProbComp ModulusDesc) (s : ℕ → ℕ) :
    (gmMatrixFamily (GoldwasserMicali.textbookKeyGen gen) s).IsStatCorrect
      (fun n => 1 / 2 ^ n) :=
  SingleServerCPIRFamily.isStatCorrect_ofSeq (δs := fun _ n => 1 / 2 ^ n) fun n =>
    (isStatCorrect_gmMatrixCPIR_textbook gen (s n) (s n)).comap fun x i =>
      flatToMatrixDb_flatToMatrixIdx (s n) x i

/-! ### Adaptive Chosen-Index Privacy over Growing Index Types -/

private theorem length_gmMatrixEncodeWord (s : ℕ → ℕ) (n : ℕ) (w₀ w₁ : List Bool) :
    (gmMatrixEncodeWord s n w₀).length = (gmMatrixEncodeWord s n w₁).length := by
  simp [gmMatrixEncodeWord]

/-- **Adaptive chosen-index privacy of `gmMatrixFamily` under `blumKeyGen`**: over the growing flat
index types `Fin (s n ^ 2)` (binary-encoded), from `QuadraticResiduosityHard` on Blum moduli. -/
theorem isChosenIndexPrivate_gmMatrixFamily_blum {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s).IsChosenIndexPrivate
      (fun n => encFinNat (s n ^ 2)) :=
  SingleServerCPIRFamily.wordINDCPA_chosenIndexPrivate_family
    (GoldwasserMicali.wordINDCPA_blumGoldwasserMicali hbound hblum hsize hupper hQR)
    (computableInPolyTime_gmMatrixEncodeWord hs) (length_gmMatrixEncodeWord s)
    (eval_serverQuery_gmMatrixFamily _ s)

/-- **Adaptive chosen-index privacy of `gmMatrixFamily` under `textbookKeyGen`**: from
`QuadraticResiduosityHard` without any Blum restriction. -/
theorem isChosenIndexPrivate_gmMatrixFamily_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmMatrixFamily (GoldwasserMicali.textbookKeyGen gen) s).IsChosenIndexPrivate
      (fun n => encFinNat (s n ^ 2)) :=
  SingleServerCPIRFamily.wordINDCPA_chosenIndexPrivate_family
    (GoldwasserMicali.wordINDCPA_textbookGoldwasserMicali hbound hsize hupper hQR)
    (computableInPolyTime_gmMatrixEncodeWord hs) (length_gmMatrixEncodeWord s)
    (eval_serverQuery_gmMatrixFamily _ s)

/-! ### Communication -/

/-- **Communication of `gmMatrixFamily` under `blumKeyGen`**: at most
`gmMatrixWireBound (s n) (s n) (sizeBound n) = (12 K + 3) + 2 s (4 K + 1)` bits, i.e.
`O(√(N n) · K n)` for `N n = s n ^ 2` and prime bit-length cap `K n = sizeBound n`. -/
theorem hasCommBound_gmMatrixFamily_blum {gen : ℕ → ProbComp ModulusDesc} {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (s : ℕ → ℕ) :
    (gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s).HasCommBound
      (fun n => gmMatrixWireBound (s n) (s n) (sizeBound n)) :=
  SingleServerCPIRFamily.hasCommBound_ofSeq
    (Bs := fun n k => gmMatrixWireBound (s n) (s n) (sizeBound k)) fun n =>
      (hasCommBound_gmMatrixCPIR_blum hupper (s n) (s n)).comap

/-- **Communication of `gmMatrixFamily` under `textbookKeyGen`**. -/
theorem hasCommBound_gmMatrixFamily_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (s : ℕ → ℕ) :
    (gmMatrixFamily (GoldwasserMicali.textbookKeyGen gen) s).HasCommBound
      (fun n => gmMatrixWireBound (s n) (s n) (sizeBound n)) :=
  SingleServerCPIRFamily.hasCommBound_ofSeq
    (Bs := fun n k => gmMatrixWireBound (s n) (s n) (sizeBound k)) fun n =>
      (hasCommBound_gmMatrixCPIR_textbook hupper (s n) (s n)).comap

/-- The matrix wire bound is `O(√N · K)`: at most `20 * s * (K + 1)` for an `s × s` matrix with
prime bit-length cap `K`, whenever `s ≥ 1`. -/
theorem gmMatrixWireBound_le_sqrt_mul (s K : ℕ) (hs : 1 ≤ s) :
    gmMatrixWireBound s s K ≤ 20 * s * (K + 1) := by
  simp only [gmMatrixWireBound]
  nlinarith

/-- **Sublinear communication of `gmMatrixFamily`**: whenever `8 * K n + 4 ≤ s n`, the wire bound
is strictly below the database size `N n = s n ^ 2`. -/
theorem gmMatrixFamily_comm_lt_dbSize {s K : ℕ → ℕ} {n : ℕ} (h : 8 * K n + 4 ≤ s n) :
    gmMatrixWireBound (s n) (s n) (K n) < s n ^ 2 := by
  rw [sq]
  exact gmMatrixWireBound_lt_sq h

/-! ### Honest-Party Efficiency -/

/-- **Strict-PPT query generation of `gmMatrixFamily`**, given strict-PPT key generation and a
unary polynomial-time side length `s`. -/
theorem isPPTOn_query_gmMatrixFamily {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hkey : IsPPTOn encUnary (encPair encBits encBits) keyGen) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    IsPPTOn (encSigma encUnary fun n => encFinNat (s n ^ 2)) (encPair encBits encBits)
      (fun x => (gmMatrixFamily keyGen s).query x.1 x.2) := by
  have hprep : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1, encNat p.2))
      (encPair encUnary encNat) (encPair encUnary encBits) :=
    (ComputableInPolyTime.fst encUnary encNat).prod
      (ComputableInPolyTime.snd encUnary encNat).encoding_comp
  exact isPPTOn_sigma_finNat
    (g := fun p => pkQueryProgram keyGen GoldwasserMicali.encryptWord (gmMatrixEncodeWord s) p.1
      (encNat p.2))
    ((isPPTOn_pkQueryProgram hkey GoldwasserMicali.isPPTOn_encryptWord
      (computableInPolyTime_gmMatrixEncodeWord hs)).preprocess hprep)
    (fun n i => query_gmMatrixFamily keyGen s n i)

/-- Left-fold form of the homomorphic XOR dot product over zipped `(bit, ciphertext)` pairs. -/
@[expose] def gmHomDotFold (N : ℕ) (l : List (Bool × ℕ)) : ℕ :=
  l.foldl (fun acc bc => if bc.1 then bc.2 * acc % N else acc) (1 % N)

/-- `gmHomDotNat` is the left fold `gmHomDotFold` over the reversed zipped list. -/
theorem gmHomDotNat_eq_gmHomDotFold (N : ℕ) (bits : List Bool) (cts : List ℕ) :
    gmHomDotNat N bits cts = gmHomDotFold N (bits.zip cts).reverse := by
  rw [gmHomDotFold, List.foldl_reverse]
  induction bits generalizing cts with
  | nil => rfl
  | cons b bs ih =>
    cases cts with
    | nil => rfl
    | cons c cs =>
      simp only [gmHomDotNat, List.zip_cons_cons, List.foldr_cons, ih cs,
        GoldwasserMicali.mulCiphertextsNat]

/-- `gmHomDotFold` is polynomial-time. -/
theorem computableInPolyTime_gmHomDotFold :
    ComputableInPolyTime (fun p : ℕ × List (Bool × ℕ) => gmHomDotFold p.1 p.2)
      (encPair encNat (encList (encPair encBool encNat))) encNat := by
  let E := encPair encNat (encList (encPair encBool encNat))
  have hP := ComputableInPolyTime.fst (encPair encNat encNat) (encPair encBool encNat)
  have hV := ComputableInPolyTime.snd (encPair encNat encNat) (encPair encBool encNat)
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (Bool × ℕ) => if p.2.1 then p.2.2 * p.1.2 % p.1.1 else p.1.2)
      (encPair (encPair encNat encNat) (encPair encBool encNat)) encNat :=
    ComputableInPolyTime.ite hV.fst'
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hV.snd' hP.snd')
        hP.fst')
      hP.snd'
  have h := ComputableInPolyTime.foldlWith_of_bounded_growth (encIn := E)
    (encL := encList (encPair encBool encNat)) (encB := encNat)
    (par := fun p : ℕ × List (Bool × ℕ) => p.1) (list := fun p => p.2)
    (init := fun p => 1 % p.1)
    (step := fun N acc bc => if bc.1 then bc.2 * acc % N else acc)
    (ComputableInPolyTime.fst encNat (encList (encPair encBool encNat)))
    (ComputableInPolyTime.snd encNat (encList (encPair encBool encNat)))
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.fst encNat (encList (encPair encBool encNat))))
    hstep (growth := fun p => (E p).length) .self
    (fun p acc bc hbc => by
      have hmem := length_le_encList_of_mem (encPair encBool encNat) hbc
      have hpair : (encNat bc.2).length ≤ (encPair encBool encNat bc).length := by
        simp only [encPair_apply, List.length_append, length_frame]
        omega
      have hlist : (encList (encPair encBool encNat) p.2).length ≤ (E p).length := by
        simp only [E, encPair_apply, List.length_append, length_frame]
        omega
      split_ifs
      · simp only [encNat_apply, Nat.size_eq_bits_len] at hpair ⊢
        have h1 : (bc.2 * acc % p.1).size ≤ (bc.2 * acc).size :=
          Nat.size_le_size (Nat.mod_le _ _)
        have h2 := Nat.size_mul_le bc.2 acc
        omega
      · omega)
  simpa only [gmHomDotFold] using h

/-- Word-level server answer of `gmMatrixFamily` on side length `s`, flattened database `db`, and
query `q`: for each row `a < s`, homomorphically select from the `s`-bit row slice of `db`. -/
@[expose] def gmMatrixAnswerWord (s : ℕ) (db q : List Bool) : List Bool :=
  encList encBits ((List.range s).map fun a =>
    encNat (gmHomDotFold (ofBits (unframe (unframe q)))
      ((((db.drop (a * s)).take s).zip ((frames (dropFrame q)).map ofBits)).reverse)))

/-- The server answer of `gmMatrixFamily` is the word-level algorithm `gmMatrixAnswerWord` on the
flattened database `List.ofFn x`. -/
theorem answer_gmMatrixFamily (keyGen : ℕ → ProbComp (List Bool × List Bool)) (s : ℕ → ℕ)
    (n : ℕ) (x : Fin (s n ^ 2) → Bool) (q : List Bool) :
    (gmMatrixFamily keyGen s).answer n x q = gmMatrixAnswerWord (s n) (List.ofFn x) q := by
  simp only [gmMatrixFamily, SingleServerCPIRFamily.ofSeq, SingleServerCPIR.comap, gmMatrixCPIR,
    gmMatrixAnswerWord, matrixRowBits]
  congr 1
  apply List.ext_getElem (by simp)
  intro a h₁ h₂
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  rw [ofFn_flatToMatrixDb_row, gmHomDotNat_eq_gmHomDotFold]

/-- `gmMatrixAnswerWord` is polynomial-time on `(1ⁿ, db, q)` whenever the side length `s` is
unary polynomial-time. -/
theorem computableInPolyTime_gmMatrixAnswerWord {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => gmMatrixAnswerWord (s x.1) x.2.1 x.2.2)
      (encPair encUnary (encPair (encList encBool) encBits)) encBits := by
  let E := encPair encUnary (encPair (encList encBool) encBits)
  have hX := ComputableInPolyTime.fst E encUnary
  have hA := ComputableInPolyTime.snd E encUnary
  have hq : ComputableInPolyTime (fun p : (ℕ × List Bool × List Bool) × ℕ => p.1.2.2)
      (encPair E encUnary) encBits := hX.snd'.snd'
  have hdb : ComputableInPolyTime (fun p : (ℕ × List Bool × List Bool) × ℕ => p.1.2.1)
      (encPair E encUnary) (encList encBool) := hX.snd'.fst'
  have hsn : ComputableInPolyTime (fun p : (ℕ × List Bool × List Bool) × ℕ => s p.1.1)
      (encPair E encUnary) encUnary := hs.comp hX.fst'
  have hN : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × ℕ => ofBits (unframe (unframe p.1.2.2)))
      (encPair E encUnary) encNat :=
    ComputableInPolyTime.bitsToNat.comp
      (ComputableInPolyTime.unframe.comp (ComputableInPolyTime.unframe.comp hq))
  have hframes : ComputableInPolyTime (fun w : List Bool => (frames (dropFrame w)).map ofBits)
      encBits (encList encNat) := by fun_prop
  have hcts := hframes.comp hq
  have hrow : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × ℕ => (p.1.2.1.drop (p.2 * s p.1.1)).take (s p.1.1))
      (encPair E encUnary) (encList encBool) :=
    ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.listDropWithInput hdb (ComputableInPolyTime.unary_mul' hA hsn)) hsn
  have hzip := ((ComputableInPolyTime.listReverse _).comp
    ((ComputableInPolyTime.zip encBool encNat).comp (hrow.prod hcts)))
  have hf : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × ℕ =>
        encNat (gmHomDotFold (ofBits (unframe (unframe p.1.2.2)))
          ((((p.1.2.1.drop (p.2 * s p.1.1)).take (s p.1.1)).zip
            ((frames (dropFrame p.1.2.2)).map ofBits)).reverse)))
      (encPair E encUnary) encBits :=
    (computableInPolyTime_gmHomDotFold.comp (hN.prod hzip)).encoding_comp
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun (x : ℕ × List Bool × List Bool) (a : ℕ) =>
      encNat (gmHomDotFold (ofBits (unframe (unframe x.2.2)))
        ((((x.2.1.drop (a * s x.1)).take (s x.1)).zip
          ((frames (dropFrame x.2.2)).map ofBits)).reverse)))
    (ComputableInPolyTime.range.comp (hs.comp (ComputableInPolyTime.fst encUnary
      (encPair (encList encBool) encBits)))) hf
  exact hmap.encoding_comp

/-- **Polynomial-time server answer of `gmMatrixFamily`** on `(1ⁿ, database, query)`, with the
database encoded in canonical index order by `encFinFn`. -/
theorem computableInPolyTime_answer_gmMatrixFamily
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun x : Σ n, (Fin (s n ^ 2) → Bool) × List Bool =>
        (gmMatrixFamily keyGen s).answer x.1 x.2.1 x.2.2)
      (encSigma encUnary fun n => encPair (encFinFn (s n ^ 2) encBool) encBits) encBits := by
  have hview := ComputableInPolyTime.sigmaView (β := fun n => (Fin (s n ^ 2) → Bool) × List Bool)
    (enc := fun n => encPair (encFinFn (s n ^ 2) encBool) encBits) encUnary
    (encPair (encList encBool) encBits) (fun _ p => (List.ofFn p.1, p.2)) fun _ _ => rfl
  have h := (computableInPolyTime_gmMatrixAnswerWord hs).comp hview
  simpa only [Function.comp_def, answer_gmMatrixFamily] using h

/-- Word-level reconstruction of `gmMatrixFamily`: decrypt the answer ciphertext of row
`j / s` of the binary-encoded flat index `j`. -/
@[expose] def gmMatrixReconstructWord (s j : ℕ) (sk ans : List Bool) : Bool :=
  GoldwasserMicali.decrypt sk ((frames ans).getD (j / s) [])

/-- `gmMatrixReconstructWord` is polynomial-time on `(1ⁿ, j, sk, ans)`. -/
theorem computableInPolyTime_gmMatrixReconstructWord {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun x : ℕ × ℕ × List Bool × List Bool =>
        gmMatrixReconstructWord (s x.1) x.2.1 x.2.2.1 x.2.2.2)
      (encPair encUnary (encPair encNat (encPair encBits encBits))) encBool := by
  let E := encPair encUnary (encPair encNat (encPair encBits encBits))
  have hY := ComputableInPolyTime.snd encUnary (encPair encNat (encPair encBits encBits))
  have hsn : ComputableInPolyTime (fun x : ℕ × ℕ × List Bool × List Bool => s x.1) E encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (hs.comp (ComputableInPolyTime.fst encUnary (encPair encNat (encPair encBits encBits))))
  have hidx : ComputableInPolyTime (fun x : ℕ × ℕ × List Bool × List Bool => x.2.1 / s x.1) E
      encNat := ComputableInPolyTime.binary_div' hY.fst' hsn
  have hframes : ComputableInPolyTime (fun w : List Bool => frames w) encBits
      (encList encBits) := by
    fun_prop
  have hget : ComputableInPolyTime
      (fun x : ℕ × ℕ × List Bool × List Bool => (frames x.2.2.2).getD (x.2.1 / s x.1) []) E
      encBits :=
    ComputableInPolyTime.listGetD_binary [] (hframes.comp hY.snd'.snd') hidx
  exact GoldwasserMicali.computableInPolyTime_decrypt.comp (hY.snd'.fst'.prod hget)

/-- **Polynomial-time reconstruction of `gmMatrixFamily`** on `(1ⁿ, index, state, answer)`. -/
theorem computableInPolyTime_reconstruct_gmMatrixFamily
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun x : Σ n, Fin (s n ^ 2) × List Bool × List Bool =>
        encBool ((gmMatrixFamily keyGen s).reconstruct x.1 x.2.1 x.2.2.1 x.2.2.2))
      (encSigma encUnary fun n => encPair (encFinNat (s n ^ 2)) (encPair encBits encBits))
      encBits := by
  have hview := ComputableInPolyTime.sigmaView
    (β := fun n => Fin (s n ^ 2) × List Bool × List Bool)
    (enc := fun n => encPair (encFinNat (s n ^ 2)) (encPair encBits encBits)) encUnary
    (encPair encNat (encPair encBits encBits)) (fun _ p => (p.1.val, p.2.1, p.2.2))
    fun _ _ => rfl
  have h := ((computableInPolyTime_gmMatrixReconstructWord hs).comp hview).encoding_comp
  convert h using 2 with x
  simp [gmMatrixFamily, SingleServerCPIRFamily.ofSeq, SingleServerCPIR.comap, gmMatrixCPIR,
    gmMatrixReconstructWord]

/-- **Honest-party efficiency of `gmMatrixFamily`**: strict-PPT query generation (given strict-PPT
key generation), and polynomial-time answer and reconstruction, for every unary polynomial-time
side length `s`. -/
theorem isEfficient_gmMatrixFamily {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hkey : IsPPTOn encUnary (encPair encBits encBits) keyGen) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmMatrixFamily keyGen s).IsEfficient (fun n => encFinNat (s n ^ 2))
      (fun n => encFinFn (s n ^ 2) encBool) (fun _ => encBool) where
  query_isPPT := isPPTOn_query_gmMatrixFamily hkey hs
  answer_polyTime := computableInPolyTime_answer_gmMatrixFamily keyGen hs
  reconstruct_polyTime := computableInPolyTime_reconstruct_gmMatrixFamily keyGen hs

/-! ### Headline Theorem and Non-Vacuity -/

/-- **Simultaneous security, sublinearity, and efficiency of the growing Goldwasser–Micali matrix
family** (Blum moduli): perfect correctness, adaptive chosen-index privacy over `Fin (s n ^ 2)`
from `QuadraticResiduosityHard`, `O(√(N n) · K n)` communication (strictly below `N n` once
`8 * K n + 4 ≤ s n`), and honest-party efficiency, for every unary polynomial-time side length
`s` and strict-PPT modulus sampler `gen`. -/
theorem gmMatrixFamily_blum_secure_sublinear_efficient {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    (hgen : IsPPTOn encUnary encModulusDesc gen) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    let P := gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s
    let B := fun n => gmMatrixWireBound (s n) (s n) (sizeBound n)
    P.IsCorrect ∧ P.IsChosenIndexPrivate (fun n => encFinNat (s n ^ 2)) ∧ P.HasCommBound B ∧
      (∀ n, 1 ≤ s n → B n ≤ 20 * s n * (sizeBound n + 1)) ∧
      (∀ n, 8 * sizeBound n + 4 ≤ s n → B n < s n ^ 2) ∧
      P.IsEfficient (fun n => encFinNat (s n ^ 2)) (fun n => encFinFn (s n ^ 2) encBool)
        (fun _ => encBool) :=
  ⟨isCorrect_gmMatrixFamily_blum hblum s,
    isChosenIndexPrivate_gmMatrixFamily_blum hbound hblum hsize hupper hQR hs,
    hasCommBound_gmMatrixFamily_blum hupper s,
    fun n hn => gmMatrixWireBound_le_sqrt_mul (s n) (sizeBound n) hn,
    fun _ h => gmMatrixFamily_comm_lt_dbSize h,
    isEfficient_gmMatrixFamily (GoldwasserMicali.isPPTOn_blumKeyGen hgen) hs⟩

private def blumModulus77Family : ModulusDesc where
  p := 7
  q := 11
  prime_p := by norm_num
  prime_q := by norm_num
  ne_pq := by decide
  two_lt_p := by decide
  two_lt_q := by decide

/-- Unconditional joint non-vacuity witness for the growing Goldwasser–Micali matrix family
(`N = 77`, side length `s n = n + 1`, database size `(n + 1) ^ 2`): perfect correctness, the
explicit communication bound, and full honest-party efficiency hold simultaneously. -/
example :
    let gen : ℕ → ProbComp ModulusDesc := fun _ => pure blumModulus77Family
    let P := gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) (fun n => n + 1)
    P.IsCorrect ∧ P.HasCommBound (fun n => gmMatrixWireBound (n + 1) (n + 1) 4) ∧
      P.IsEfficient (fun n => encFinNat ((n + 1) ^ 2)) (fun n => encFinFn ((n + 1) ^ 2) encBool)
        (fun _ => encBool) := by
  intro gen P
  have hsupp : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d = blumModulus77Family := by
    intro n d hd
    simpa [gen] using hd
  have hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q := by
    intro n d hd
    rw [hsupp n d hd]
    exact ⟨⟨blumModulus77Family.prime_p, by decide⟩, ⟨blumModulus77Family.prime_q, by decide⟩,
      blumModulus77Family.ne_pq⟩
  have hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ 4 ∧ d.q.size ≤ 4 := by
    intro n d hd
    rw [hsupp n d hd]
    constructor <;> exact Nat.size_le.mpr (by decide)
  have hgen : IsPPTOn encUnary encModulusDesc gen := by
    simp only [gen]
    ppt
  have hs : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by
    polytime
  exact ⟨isCorrect_gmMatrixFamily_blum hblum _,
    hasCommBound_gmMatrixFamily_blum (sizeBound := fun _ => 4) hupper _,
    isEfficient_gmMatrixFamily (GoldwasserMicali.isPPTOn_blumKeyGen hgen) hs⟩

end PaperLib.InformationTheory.Cryptography.ComputationalPIR
