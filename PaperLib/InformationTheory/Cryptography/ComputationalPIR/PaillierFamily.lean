/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.Family
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.Paillier

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Size

/-!
# Growing Paillier Block-Matrix Single-Server cPIR Families

The Kushilevitz–Ostrovsky (FOCS 1997) 2D matrix single-server computational PIR framework
instantiated with the additively homomorphic Paillier (EUROCRYPT 1999) cryptosystem, as a
security-parameter-indexed family: at security parameter `n` the database consists of
`N n = s n ^ 2` blocks of `B n` bits each, viewed as an `s n × s n` matrix in row-major order.

## Main definitions

* `paillierBlockFamily`: the growing Paillier block-matrix family over flat indices
  `Fin (s n ^ 2)` and `B n`-bit blocks `Fin (B n) → Bool`.
* `paillierBlockEncodeWord`: the polynomial-time plaintext encoder (column selector) of a
  binary-encoded flat index.

## Main results

* `isCorrect_paillierBlockFamily`: perfect correctness whenever `2 ^ B n` is at most every
  generated modulus; `two_pow_max_one_le_modulus` discharges this for `B n = max 1 n` from
  `n`-bit primes.
* `isChosenIndexPrivate_paillierBlockFamily`, `isCompPrivate_paillierBlockFamily`: adaptive
  chosen-index (hence query-level) computational privacy under `DCR`.
* `hasCommBound_paillierBlockFamily`, `hasCommBound_paillierBlockFamily_sqrt`,
  `paillierBlockFamilyComm_lt_dbBits`: worst-case communication
  `(4 K + 1) + 2 s (8 K + 1) ≤ 21 s (K + 1) = O(√N · K)`, strictly below the database bit size
  `s ^ 2 * B` once `20 K + 3 < s B`.
* `isEfficient_paillierBlockFamily`: strict-PPT query generation and polynomial-time answer and
  reconstruction.
* `paillierBlockFamily_secure_sublinear_efficient`: all of the above simultaneously for
  `B n = max 1 n`.

## References

* P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity Classes*,
  EUROCRYPT 1999, LNCS 1592, pp. 223–238, doi:10.1007/3-540-48910-X_16.
* E. Kushilevitz, R. Ostrovsky, *Replication is Not Needed: Single Database,
  Computationally-Private Information Retrieval*, FOCS 1997, pp. 364–373,
  doi:10.1109/SFCS.1997.646125.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ComputationalPIR

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- **Growing Paillier block-matrix single-server cPIR family**: at security parameter `n`, a flat
database of `s n ^ 2` blocks of `B n` bits is viewed as an `s n × s n` matrix of `B n`-bit integers
and queried with `paillierBlockMatrixCPIR`. -/
@[expose] noncomputable def paillierBlockFamily (gen : ℕ → ProbComp BalancedModulus.Desc)
    (s B : ℕ → ℕ) :
    SingleServerCPIRFamily (fun n => Fin (s n ^ 2)) (fun n => Fin (B n) → Bool) :=
  SingleServerCPIRFamily.ofSeq fun n => (paillierBlockMatrixCPIR gen (s n) (s n) (B n)).comap
    (flatToMatrixIdx (s n))
    (fun x p => ⟨bitsToNat (B n) (flatToMatrixDb (s n) x p), bitsToNat_lt_two_pow _ _⟩)
    (fun v => natToBits (B n) v.val)

/-! ### Correctness -/

/-- **Perfect correctness** of `paillierBlockFamily` whenever every modulus generated at security
parameter `n` is at least `2 ^ B n`. -/
theorem isCorrect_paillierBlockFamily {gen : ℕ → ProbComp BalancedModulus.Desc} {s B : ℕ → ℕ}
    (hB : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, 2 ^ B n ≤ d.modulus) :
    (paillierBlockFamily gen s B).IsCorrect := by
  intro n x i
  have h := isCorrect_paillierBlockMatrixCPIR (gen := fun _ => gen n) (r := s n) (c := s n)
    (B := B n) fun _ d hd => hB n d hd
  have hrun := (h.comap (e := flatToMatrixIdx (s n))
    (embed := fun x p => ⟨bitsToNat (B n) (flatToMatrixDb (s n) x p), bitsToNat_lt_two_pow _ _⟩)
    (proj := fun v => natToBits (B n) v.val) fun x i => by
      simp [natToBits_bitsToNat]) n x i
  exact hrun

/-- `n`-bit primes give a modulus of at least `2 ^ max 1 n` (including `n = 0, 1`). -/
theorem two_pow_max_one_le_modulus {n : ℕ} {d : BalancedModulus.Desc}
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) : 2 ^ max 1 n ≤ d.modulus := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : max 1 n = 1 := by omega
    rw [this, pow_one]
    exact d.one_lt_modulus
  · have hp : 2 ^ (n - 1) ≤ d.p := by
      by_contra h
      have := Nat.size_le.mpr (not_le.mp h)
      omega
    have hq : 2 ^ (n - 1) ≤ d.q := by
      by_contra h
      have := Nat.size_le.mpr (not_le.mp h)
      omega
    have hmax : max 1 n = n := by omega
    calc 2 ^ max 1 n ≤ 2 ^ (n - 1) * 2 ^ (n - 1) := by
          rw [hmax, ← pow_add]
          exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ d.p * d.q := Nat.mul_le_mul hp hq
      _ = d.modulus := rfl

/-- Perfect correctness of `paillierBlockFamily` with block width `B n = max 1 n`, for any
generator of primes with at least `n` bits. -/
theorem isCorrect_paillierBlockFamily_max {gen : ℕ → ProbComp BalancedModulus.Desc} {s : ℕ → ℕ}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size) :
    (paillierBlockFamily gen s fun n => max 1 n).IsCorrect :=
  isCorrect_paillierBlockFamily fun n d hd => two_pow_max_one_le_modulus (hsize n d hd)

/-! ### Computational Privacy -/

/-- Plaintext encoder of `paillierBlockFamily`: the column selector `oneHotNat (s n) (i % s n)` of
the binary-encoded flat index `i`. -/
@[expose] def paillierBlockEncodeWord (s : ℕ → ℕ) (n : ℕ) (w : List Bool) : List Bool :=
  oneHotNat (s n) (ofBits w % s n)

theorem computableInPolyTime_paillierBlockEncodeWord {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => paillierBlockEncodeWord s p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hs' : ComputableInPolyTime (fun p : ℕ × List Bool => s p.1) (encPair encUnary encBits)
      encUnary := hs.comp (ComputableInPolyTime.fst encUnary encBits)
  exact computableInPolyTime_oneHotNat hs'
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd encUnary encBits))
      (ComputableInPolyTime.unary_to_binary.comp hs'))

private theorem oneHotBits_flatToMatrixIdx (s : ℕ) (i : Fin (s ^ 2)) :
    oneHotBits s (flatToMatrixIdx s i).2 = oneHotNat s (ofBits (encNat i.val) % s) := by
  rw [oneHotBits_eq_oneHotNat, val_flatToMatrixIdx_snd, ofBits_encNat]

theorem eval_serverQuery_paillierBlockFamily (gen : ℕ → ProbComp BalancedModulus.Desc)
    (s B : ℕ → ℕ) (n : ℕ) (i : Fin (s n ^ 2)) :
    ProbComp.eval ((paillierBlockFamily gen s B).serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery (Paillier.keyGen gen) paillierEncryptWord
        (fun _ => paillierBlockEncodeWord s n (encFinNat (s n ^ 2) i)) n) := by
  rw [paillierBlockFamily, SingleServerCPIRFamily.serverQuery_ofSeq,
    SingleServerCPIR.serverQuery_comap, eval_serverQuery_paillierBlockMatrixCPIR,
    oneHotBits_flatToMatrixIdx]
  rfl

/-- **Adaptive chosen-index computational privacy** of `paillierBlockFamily` under `DCR`, with
flat indices encoded in binary. -/
theorem isChosenIndexPrivate_paillierBlockFamily {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ} (s B : ℕ → ℕ) (hs : ComputableInPolyTime s encUnary encUnary)
    (hbound : Cslib.PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    (paillierBlockFamily gen s B).IsChosenIndexPrivate fun n => encFinNat (s n ^ 2) :=
  SingleServerCPIRFamily.wordINDCPA_chosenIndexPrivate_family
    (wordINDCPA_paillierBit hbound hsize hupper hDCR)
    (computableInPolyTime_paillierBlockEncodeWord hs)
    (fun _ _ _ => by simp [paillierBlockEncodeWord])
    (eval_serverQuery_paillierBlockFamily gen s B)

/-- **Query-level computational privacy** of `paillierBlockFamily` under `DCR`. -/
theorem isCompPrivate_paillierBlockFamily {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ} (s B : ℕ → ℕ) (hs : ComputableInPolyTime s encUnary encUnary)
    (hbound : Cslib.PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    (paillierBlockFamily gen s B).IsCompPrivate fun n => encFinNat (s n ^ 2) :=
  (isChosenIndexPrivate_paillierBlockFamily s B hs hbound hsize hupper hDCR).isCompPrivate

/-! ### Communication -/

/-- **Worst-case communication of `paillierBlockFamily`**: when generated primes have at most
`K n` bits, query plus answer take at most `(4 * K n + 1) + (s n + s n) * (8 * K n + 1)` bits. -/
theorem hasCommBound_paillierBlockFamily {gen : ℕ → ProbComp BalancedModulus.Desc}
    {K : ℕ → ℕ} (s B : ℕ → ℕ)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ K n ∧ d.q.size ≤ K n) :
    (paillierBlockFamily gen s B).HasCommBound
      (fun n => (4 * K n + 1) + (s n + s n) * (8 * K n + 1)) :=
  SingleServerCPIRFamily.hasCommBound_ofSeq
    (Bs := fun n k => (4 * K k + 1) + (s n + s n) * (8 * K k + 1)) fun n =>
      (hasCommBound_paillierBlockMatrixCPIR (s n) (s n) (B n) hupper).comap

/-- The Paillier block wire bound is `O(s · K)`: at most `21 * s * (K + 1)` for `s ≥ 1`. -/
theorem paillierBlockComm_le_sqrt {s K : ℕ} (hs : 1 ≤ s) :
    (4 * K + 1) + (s + s) * (8 * K + 1) ≤ 21 * s * (K + 1) := by
  nlinarith

/-- **`O(√N · K)` communication of `paillierBlockFamily`**: with `N n = s n ^ 2` blocks and primes
of at most `K n` bits, query plus answer take at most `21 * s n * (K n + 1)` bits. -/
theorem hasCommBound_paillierBlockFamily_sqrt {gen : ℕ → ProbComp BalancedModulus.Desc}
    {K : ℕ → ℕ} (s B : ℕ → ℕ) (hs : ∀ n, 1 ≤ s n)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ K n ∧ d.q.size ≤ K n) :
    (paillierBlockFamily gen s B).HasCommBound (fun n => 21 * s n * (K n + 1)) :=
  (hasCommBound_paillierBlockFamily s B hupper).mono fun n => paillierBlockComm_le_sqrt (hs n)

/-- **Sublinearity of `paillierBlockFamily`**: whenever `20 * K n + 3 < s n * B n`, the wire bound
is strictly less than the database bit size `s n ^ 2 * B n`. -/
theorem paillierBlockFamilyComm_lt_dbBits {s B K : ℕ → ℕ} {n : ℕ}
    (h : 20 * K n + 3 < s n * B n) :
    (4 * K n + 1) + (s n + s n) * (8 * K n + 1) < s n ^ 2 * B n := by
  rw [sq]
  exact paillierBlockComm_lt_dbBits h

/-- **Eventual sublinearity of `paillierBlockFamily`**: if eventually `20 * K n + 3 < s n * B n`,
then eventually the wire bound is strictly less than the database bit size `s n ^ 2 * B n`. -/
theorem eventually_paillierBlockFamilyComm_lt_dbBits {s B K : ℕ → ℕ}
    (h : ∀ᶠ n in Filter.atTop, 20 * K n + 3 < s n * B n) :
    ∀ᶠ n in Filter.atTop, (4 * K n + 1) + (s n + s n) * (8 * K n + 1) < s n ^ 2 * B n :=
  h.mono fun _ hn => paillierBlockFamilyComm_lt_dbBits hn

/-! ### Efficiency -/

/-- Query generation of `paillierBlockFamily` is uniform strict PPT on `(1ⁿ, i)`. -/
theorem isPPTOn_query_paillierBlockFamily {gen : ℕ → ProbComp BalancedModulus.Desc}
    {s : ℕ → ℕ} (B : ℕ → ℕ) (hgen : IsPPTOn encUnary BalancedModulus.encDesc gen)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    IsPPTOn (encSigma encUnary fun n => encFinNat (s n ^ 2)) (encPair encBits encBits)
      (fun x => (paillierBlockFamily gen s B).query x.1 x.2) := by
  have hprog := isPPTOn_pkQueryProgram (Paillier.isPPTOn_keyGen hgen)
    (Encryption.isPPTOn_bitwiseEncrypt isPPTOn_paillierEncryptBit)
    (computableInPolyTime_paillierBlockEncodeWord hs)
  have hprep : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1, encNat p.2))
      (encPair encUnary encNat) (encPair encUnary encBits) :=
    (ComputableInPolyTime.fst encUnary encNat).prod
      (ComputableInPolyTime.natBits.comp (ComputableInPolyTime.snd encUnary encNat))
  refine isPPTOn_sigma_finNat (hprog.preprocess hprep) fun n i => ?_
  simp only [paillierBlockFamily, SingleServerCPIRFamily.ofSeq, SingleServerCPIR.comap,
    paillierBlockMatrixCPIR, pkQueryProgram, paillierBlockEncodeWord,
    oneHotBits_flatToMatrixIdx]
  rfl

/-- One left-fold step of the homomorphic inner product: multiply the accumulator by `c ^ v`
modulo `N ^ 2`. -/
private def innerStep (N acc : ℕ) (vc : ℕ × ℕ) : ℕ :=
  acc * powMod (N ^ 2) vc.2 vc.1 % N ^ 2

private theorem foldl_innerStep (N : ℕ) (vals cts : List ℕ) (acc : ℕ) :
    (List.zip vals cts).foldl (innerStep N) (acc % N ^ 2) =
      acc * paillierInnerProdNat N vals cts % N ^ 2 := by
  induction vals generalizing cts acc with
  | nil => simp [paillierInnerProdNat, Nat.mul_mod_mod]
  | cons v vs ih =>
    cases cts with
    | nil => simp [paillierInnerProdNat, Nat.mul_mod_mod]
    | cons c cs =>
      simp only [List.zip_cons_cons, List.foldl_cons, innerStep, Nat.mod_mul_mod]
      rw [ih]
      simp only [paillierInnerProdNat, paillierAddNat, paillierScaleNat, Nat.mul_mod_mod,
        mul_assoc]

private theorem paillierInnerProdNat_eq_foldl (N : ℕ) (vals cts : List ℕ) :
    paillierInnerProdNat N vals cts = (List.zip vals cts).foldl (innerStep N) (1 % N ^ 2) := by
  rw [foldl_innerStep, one_mul]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact (Nat.mod_eq_of_lt (paillierInnerProdNat_lt hN.ne' vals cts)).symm

private theorem length_encNat_innerStep_le (N acc : ℕ) (vc : ℕ × ℕ) :
    (encNat (innerStep N acc vc)).length ≤
      (encNat acc).length + ((encNat N).length + (encNat N).length) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [innerStep, powMod]
  · have hlt : innerStep N acc vc < 2 ^ ((encNat N).length + (encNat N).length) := by
      have hN2 : N ^ 2 < 2 ^ ((encNat N).length + (encNat N).length) := by
        rw [encNat_apply, Nat.size_eq_bits_len, pow_add, sq]
        exact Nat.mul_lt_mul'' (Nat.lt_size_self N) (Nat.lt_size_self N)
      exact (Nat.mod_lt _ (Nat.pow_pos hN)).trans hN2
    have := Nat.size_le.mpr hlt
    rw [encNat_apply, Nat.size_eq_bits_len] at ⊢
    omega

/-- The homomorphic inner product `paillierInnerProdNat` is polynomial-time computable. -/
private theorem computableInPolyTime_paillierInnerProdNat {γ : Type} {encIn : γ ↪ List Bool}
    {N : γ → ℕ} {vals cts : γ → List ℕ} (hN : ComputableInPolyTime N encIn encNat)
    (hv : ComputableInPolyTime vals encIn (encList encNat))
    (hc : ComputableInPolyTime cts encIn (encList encNat)) :
    ComputableInPolyTime (fun x => paillierInnerProdNat (N x) (vals x) (cts x)) encIn encNat := by
  have heq : (fun x => paillierInnerProdNat (N x) (vals x) (cts x)) =
      fun x => (List.zip (vals x) (cts x)).foldl (innerStep (N x)) (1 % N x ^ 2) :=
    funext fun x => paillierInnerProdNat_eq_foldl _ _ _
  rw [heq]
  let E := encPair (encPair encNat encNat) (encPair encNat encNat)
  have hp := ComputableInPolyTime.id' (encIn := E)
  have hM : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1 ^ 2) E encNat :=
    Paillier.computableInPolyTime_sq hp.fst'.fst'
  have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => innerStep p.1.1 p.1.2 p.2) E
      encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hp.fst'.snd'
      (computableInPolyTime_powMod hM hp.snd'.snd' hp.snd'.fst')) hM
  have hlen : ComputableInPolyTime (fun x => (encNat (N x)).length) encIn encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp' hN
  exact ComputableInPolyTime.foldlWith_of_bounded_growth (step := innerStep) hN
    ((ComputableInPolyTime.zip encNat encNat).comp' (hv.prod hc))
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1)
      (Paillier.computableInPolyTime_sq hN)) hstep
    (hlen.unary_add' hlen).polyBounded fun x acc vc _ => length_encNat_innerStep_le _ _ _

/-- Word-level server answer of `paillierBlockFamily` on side length `s`, block values `vals`
(row-major), and query word `q`. -/
private def blockAnswerWord (s : ℕ) (vals : List ℕ) (q : List Bool) : List Bool :=
  encList encBits ((List.range s).map fun a =>
    encNat (paillierInnerProdNat (ofBits (unframe q)) ((vals.drop (a * s)).take s)
      ((frames (dropFrame q)).map ofBits)))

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

private theorem answer_paillierBlockFamily_eq (gen : ℕ → ProbComp BalancedModulus.Desc)
    (s B : ℕ → ℕ) (n : ℕ) (x : Fin (s n ^ 2) → Fin (B n) → Bool) (q : List Bool) :
    (paillierBlockFamily gen s B).answer n x q =
      blockAnswerWord (s n) ((List.ofFn x).map fun v => ofBits (List.ofFn v)) q := by
  simp only [paillierBlockFamily, SingleServerCPIRFamily.ofSeq, SingleServerCPIR.comap,
    paillierBlockMatrixCPIR, blockAnswerWord]
  congr 1
  apply List.ext_getElem (by simp)
  intro a h₁ h₂
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  have ha : a < s n := by simpa using h₁
  have hrow := ofFn_flatToMatrixDb_row (s n) (fun i => ofBits (List.ofFn (x i))) ⟨a, ha⟩
  simp only at hrow
  rw [List.map_ofFn, Function.comp_def, ← hrow]
  simp [flatToMatrixDb, bitsToNat_eq_ofBits]

private theorem encList_map_eq {α β : Type} {e : α ↪ List Bool} {e' : β ↪ List Bool}
    {f : α → β} (hf : ∀ a, e' (f a) = e a) (l : List α) : encList e' (l.map f) = encList e l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [encList_cons, ih, hf]

/-- The server answer of `paillierBlockFamily` is polynomial-time on `(1ⁿ, database, query)`. -/
theorem computableInPolyTime_answer_paillierBlockFamily
    (gen : ℕ → ProbComp BalancedModulus.Desc) {s : ℕ → ℕ} (B : ℕ → ℕ)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun x : Σ n, (Fin (s n ^ 2) → Fin (B n) → Bool) × List Bool =>
        (paillierBlockFamily gen s B).answer x.1 x.2.1 x.2.2)
      (encSigma encUnary fun n => encPair (encFinFn (s n ^ 2) (encFinFn (B n) encBool)) encBits)
      encBits := by
  let E := encPair encUnary (encPair (encList (encList encBool)) encBits)
  have hview := ComputableInPolyTime.sigmaView encUnary (encPair (encList (encList encBool))
    encBits) (enc := fun n => encPair (encFinFn (s n ^ 2) (encFinFn (B n) encBool)) encBits)
    (fun n (xq : (Fin (s n ^ 2) → Fin (B n) → Bool) × List Bool) =>
      ((List.ofFn xq.1).map List.ofFn, xq.2)) fun n xq => by
      simp only [encPair_apply, encFinFn_apply]
      rw [encList_map_eq (e := encFinFn (B n) encBool) (fun v => by simp)]
  have hp := ComputableInPolyTime.id' (encIn := E)
  have hs1 : ComputableInPolyTime (fun y : ℕ × List (List Bool) × List Bool => s y.1) E
      encUnary := hs.comp' hp.fst'
  have hq : ComputableInPolyTime (fun y : ℕ × List (List Bool) × List Bool => y.2.2) E encBits :=
    hp.snd'.snd'
  have hvals : ComputableInPolyTime
      (fun y : ℕ × List (List Bool) × List Bool => y.2.1.map fun bs => ofBits bs) E
      (encList encNat) :=
    ComputableInPolyTime.mapWith (par := fun y => y)
      (ComputableInPolyTime.bitsToNat.comp' ((bits_encList_polyTime encBool).2.comp'
        (ComputableInPolyTime.snd E (encList encBool))))
      hp hp.snd'.fst'
  have hN : ComputableInPolyTime (fun y : ℕ × List (List Bool) × List Bool =>
      ofBits (unframe y.2.2)) E encNat :=
    ComputableInPolyTime.bitsToNat.comp' (ComputableInPolyTime.unframe.comp' hq)
  have hcts : ComputableInPolyTime (fun y : ℕ × List (List Bool) × List Bool =>
      (frames (dropFrame y.2.2)).map ofBits) E (encList encNat) :=
    ComputableInPolyTime.mapWith (par := fun y => y)
      (ComputableInPolyTime.bitsToNat.comp' (ComputableInPolyTime.snd E encBits)) hp
      (computableInPolyTime_frames.comp' (ComputableInPolyTime.dropFrame.comp' hq))
  let E' := encPair E encUnary
  have hz := ComputableInPolyTime.id' (encIn := E')
  have hy : ComputableInPolyTime (fun z : (ℕ × List (List Bool) × List Bool) × ℕ => z.1) E' E :=
    hz.fst'
  have hrow : ComputableInPolyTime (fun z : (ℕ × List (List Bool) × List Bool) × ℕ =>
      encNat (paillierInnerProdNat (ofBits (unframe z.1.2.2))
        (((z.1.2.1.map fun bs => ofBits bs).drop (z.2 * s z.1.1)).take (s z.1.1))
        ((frames (dropFrame z.1.2.2)).map ofBits))) E' encBits :=
    (computableInPolyTime_paillierInnerProdNat (hN.comp' hy)
      (ComputableInPolyTime.listTakeWithInput
        (ComputableInPolyTime.listDropWithInput (hvals.comp' hy)
          (ComputableInPolyTime.unary_mul' hz.snd' (hs1.comp' hy)))
        (hs1.comp' hy))
      (hcts.comp' hy)).encoding_comp
  have hrows := ComputableInPolyTime.mapWith (par := fun y => y) hrow hp
    (ComputableInPolyTime.range.comp' hs1)
  have hG : ComputableInPolyTime (fun y : ℕ × List (List Bool) × List Bool =>
      blockAnswerWord (s y.1) (y.2.1.map fun bs => ofBits bs) y.2.2) E encBits :=
    hrows.encoding_comp
  convert hG.comp' hview using 1
  funext x
  rw [answer_paillierBlockFamily_eq, List.map_map]
  rfl

/-- Decrypted answer frame `i / s` of the word-level reconstruction. -/
private def blockDecrypt (s i : ℕ) (sk ans : List Bool) : ℕ :=
  ofBits (Paillier.decrypt sk ((frames ans).getD (i / s) []))

/-- Replace out-of-range plaintexts `v ≥ 2 ^ B` by `0`. -/
private def clampBlock (B v : ℕ) : ℕ :=
  if decide (v < 2 ^ B) = true then v else 0

/-- Word-level client reconstruction of `paillierBlockFamily`: decrypt answer frame `i / s`,
replace out-of-range plaintexts by `0`, and output the low `B` bits. -/
private def blockReconstructWord (s B i : ℕ) (sk ans : List Bool) : List Bool :=
  encList encBool ((List.range B).map fun t =>
    decide (clampBlock B (blockDecrypt s i sk ans) / 2 ^ t % 2 = 1))

private theorem reconstruct_paillierBlockFamily_eq (gen : ℕ → ProbComp BalancedModulus.Desc)
    (s B : ℕ → ℕ) (n : ℕ) (i : Fin (s n ^ 2)) (sk ans : List Bool) :
    encFinFn (B n) encBool ((paillierBlockFamily gen s B).reconstruct n i sk ans) =
      blockReconstructWord (s n) (B n) i.val sk ans := by
  simp only [paillierBlockFamily, SingleServerCPIRFamily.ofSeq, SingleServerCPIR.comap,
    paillierBlockMatrixCPIR, blockReconstructWord, encFinFn_apply]
  have key : ofBits (Paillier.decrypt sk ((frames ans).getD (flatToMatrixIdx (s n) i).1.val [])) =
      blockDecrypt (s n) i.val sk ans := by
    rw [blockDecrypt, val_flatToMatrixIdx_fst]
  rw [key]
  generalize blockDecrypt (s n) i.val sk ans = v
  congr 1
  apply List.ext_getElem (by simp)
  intro t h₁ h₂
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, natToBits,
    Nat.testBit_eq_decide_div_mod_eq, clampBlock]
  split_ifs <;> simp_all
  omega

private theorem computableInPolyTime_blockReconstructWord {s B : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime (fun y : ℕ × ℕ × List Bool × List Bool =>
      blockReconstructWord (s y.1) (B y.1) y.2.1 y.2.2.1 y.2.2.2)
      (encPair encUnary (encPair encNat (encPair encBits encBits))) encBits := by
  let E := encPair encUnary (encPair encNat (encPair encBits encBits))
  have hp := ComputableInPolyTime.id' (encIn := E)
  have hs1 : ComputableInPolyTime (fun y : ℕ × ℕ × List Bool × List Bool => s y.1) E encUnary :=
    hs.comp' hp.fst'
  have hB1 : ComputableInPolyTime (fun y : ℕ × ℕ × List Bool × List Bool => B y.1) E encUnary :=
    hB.comp' hp.fst'
  have hframe : ComputableInPolyTime (fun y : ℕ × ℕ × List Bool × List Bool =>
      (frames y.2.2.2).getD (y.2.1 / s y.1) []) E encBits :=
    ComputableInPolyTime.listGetD_binary [] (computableInPolyTime_frames.comp' hp.snd'.snd'.snd')
      (ComputableInPolyTime.binary_div' hp.snd'.fst'
        (ComputableInPolyTime.unary_to_binary.comp' hs1))
  have hdec : ComputableInPolyTime (fun y : ℕ × ℕ × List Bool × List Bool =>
      Paillier.decrypt y.2.2.1 ((frames y.2.2.2).getD (y.2.1 / s y.1) [])) E encBits :=
    ComputableInPolyTime.comp' (f := fun x : List Bool × List Bool => Paillier.decrypt x.1 x.2)
      (g := fun y : ℕ × ℕ × List Bool × List Bool =>
        (y.2.2.1, (frames y.2.2.2).getD (y.2.1 / s y.1) []))
      Paillier.computableInPolyTime_decrypt (hp.snd'.snd'.fst'.prod hframe)
  have hv : ComputableInPolyTime (fun y : ℕ × ℕ × List Bool × List Bool =>
      blockDecrypt (s y.1) y.2.1 y.2.2.1 y.2.2.2) E encNat :=
    ComputableInPolyTime.comp' (f := ofBits) (g := fun y : ℕ × ℕ × List Bool × List Bool =>
        Paillier.decrypt y.2.2.1 ((frames y.2.2.2).getD (y.2.1 / s y.1) []))
      ComputableInPolyTime.bitsToNat hdec
  have hw : ComputableInPolyTime (fun y : ℕ × ℕ × List Bool × List Bool =>
      clampBlock (B y.1) (blockDecrypt (s y.1) y.2.1 y.2.2.1 y.2.2.2)) E encNat :=
    ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hv
      (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 2) hB1)) hv
      (ComputableInPolyTime.const 0)
  let E' := encPair E encUnary
  have hz := ComputableInPolyTime.id' (encIn := E')
  have hbit : ComputableInPolyTime (fun z : (ℕ × ℕ × List Bool × List Bool) × ℕ =>
      decide (clampBlock (B z.1.1) (blockDecrypt (s z.1.1) z.1.2.1 z.1.2.2.1 z.1.2.2.2) /
        2 ^ z.2 % 2 = 1)) E' encBool :=
    ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_div' (hw.comp' hz.fst')
        (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 2) hz.snd'))
      (ComputableInPolyTime.const 2)) (ComputableInPolyTime.const 1)
  exact (ComputableInPolyTime.mapWith (par := fun y => y) hbit hp
    (ComputableInPolyTime.range.comp' hB1)).encoding_comp

/-- Client reconstruction of `paillierBlockFamily` is polynomial-time on
`(1ⁿ, index, state, answer)`. -/
theorem computableInPolyTime_reconstruct_paillierBlockFamily
    (gen : ℕ → ProbComp BalancedModulus.Desc) {s B : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun x : Σ n, Fin (s n ^ 2) × List Bool × List Bool =>
        encFinFn (B x.1) encBool
          ((paillierBlockFamily gen s B).reconstruct x.1 x.2.1 x.2.2.1 x.2.2.2))
      (encSigma encUnary fun n => encPair (encFinNat (s n ^ 2)) (encPair encBits encBits))
      encBits := by
  have hview := ComputableInPolyTime.sigmaView encUnary (encPair encNat (encPair encBits encBits))
    (enc := fun n => encPair (encFinNat (s n ^ 2)) (encPair encBits encBits))
    (fun n (y : Fin (s n ^ 2) × List Bool × List Bool) => (y.1.val, y.2)) fun n y => by
      simp only [encPair_apply, encFinNat_apply]
  have hfun : (fun x : Σ n, Fin (s n ^ 2) × List Bool × List Bool =>
      encFinFn (B x.1) encBool
        ((paillierBlockFamily gen s B).reconstruct x.1 x.2.1 x.2.2.1 x.2.2.2)) =
      fun x => blockReconstructWord (s x.1) (B x.1) x.2.1.val x.2.2.1 x.2.2.2 :=
    funext fun x => reconstruct_paillierBlockFamily_eq gen s B x.1 x.2.1 x.2.2.1 x.2.2.2
  rw [hfun]
  exact ComputableInPolyTime.comp' (f := fun y : ℕ × ℕ × List Bool × List Bool =>
      blockReconstructWord (s y.1) (B y.1) y.2.1 y.2.2.1 y.2.2.2)
    (g := fun x : Σ n, Fin (s n ^ 2) × List Bool × List Bool => (x.1, x.2.1.val, x.2.2))
    (computableInPolyTime_blockReconstructWord hs hB) hview

/-- **Honest-party efficiency of `paillierBlockFamily`**: for a strict-PPT modulus generator and
unary-polynomial-time `s` and `B`, query generation is strict PPT and the server answer and client
reconstruction are polynomial-time, with binary flat indices, row-major canonical-order database
tables, and canonical-order `B n`-bit blocks. -/
theorem isEfficient_paillierBlockFamily {gen : ℕ → ProbComp BalancedModulus.Desc}
    {s B : ℕ → ℕ} (hgen : IsPPTOn encUnary BalancedModulus.encDesc gen)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    (paillierBlockFamily gen s B).IsEfficient (fun n => encFinNat (s n ^ 2))
      (fun n => encFinFn (s n ^ 2) (encFinFn (B n) encBool)) (fun n => encFinFn (B n) encBool) where
  query_isPPT := isPPTOn_query_paillierBlockFamily B hgen hs
  answer_polyTime := computableInPolyTime_answer_paillierBlockFamily gen B hs
  reconstruct_polyTime := computableInPolyTime_reconstruct_paillierBlockFamily gen hs hB

/-- **Headline: secure, `O(√N · K)`-communication, efficient growing Paillier block family**
with `B n = max 1 n`-bit blocks: perfect correctness, adaptive chosen-index privacy over
`Fin (s n ^ 2)` from `DCR`, the explicit wire bound `C n` with `C n ≤ 21 * s n * (K n + 1)` and
`C n < s n ^ 2 * max 1 n` once `20 * K n + 3 < s n * max 1 n`, and honest-party efficiency, for
every unary polynomial-time side length `s` and strict-PPT balanced-modulus sampler `gen`. -/
theorem paillierBlockFamily_secure_sublinear_efficient {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ} (hbound : Cslib.PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hDCR : DCR fun n => ProbComp.eval (gen n))
    (hgen : IsPPTOn encUnary BalancedModulus.encDesc gen) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    let P := paillierBlockFamily gen s fun n => max 1 n
    let C := fun n => (4 * sizeBound n + 1) + (s n + s n) * (8 * sizeBound n + 1)
    P.IsCorrect ∧ P.IsChosenIndexPrivate (fun n => encFinNat (s n ^ 2)) ∧ P.HasCommBound C ∧
      (∀ n, 1 ≤ s n → C n ≤ 21 * s n * (sizeBound n + 1)) ∧
      (∀ n, 20 * sizeBound n + 3 < s n * max 1 n → C n < s n ^ 2 * max 1 n) ∧
      P.IsEfficient (fun n => encFinNat (s n ^ 2))
        (fun n => encFinFn (s n ^ 2) (encFinFn (max 1 n) encBool))
        (fun n => encFinFn (max 1 n) encBool) := by
  have hB : ComputableInPolyTime (fun n : ℕ => max 1 n) encUnary encUnary := by
    polytime
  exact ⟨isCorrect_paillierBlockFamily_max hsize,
    isChosenIndexPrivate_paillierBlockFamily s _ hs hbound hsize hupper hDCR,
    hasCommBound_paillierBlockFamily s _ hupper,
    fun _ hn => paillierBlockComm_le_sqrt hn,
    fun _ h => paillierBlockFamilyComm_lt_dbBits (K := sizeBound) (B := fun n => max 1 n) h,
    isEfficient_paillierBlockFamily hgen hs hB⟩

/-! ### Non-Vacuity Witness -/

/-- Balanced Paillier modulus `N = 5 * 7 = 35` used by the concrete witness. -/
private def paillierModulus35 : BalancedModulus.Desc :=
  ⟨(5, 7),
    { prime_fst := by decide
      prime_snd := by decide
      fst_ne_snd := by decide
      two_lt_fst := by decide
      two_lt_snd := by decide
      size_eq := by decide }⟩

/-- Unconditional joint non-vacuity witness for the growing Paillier block family (`N = 35`,
side length `s n = n + 1`, `5`-bit blocks, database of `(n + 1) ^ 2` blocks): perfect
correctness, the explicit communication bound, and full honest-party efficiency hold
simultaneously. -/
example :
    let gen : ℕ → ProbComp BalancedModulus.Desc := fun _ => pure paillierModulus35
    let P := paillierBlockFamily gen (fun n => n + 1) (fun _ => 5)
    P.IsCorrect ∧ P.HasCommBound (fun n => (4 * 3 + 1) + (n + 1 + (n + 1)) * (8 * 3 + 1)) ∧
      P.IsEfficient (fun n => encFinNat ((n + 1) ^ 2))
        (fun n => encFinFn ((n + 1) ^ 2) (encFinFn 5 encBool)) (fun _ => encFinFn 5 encBool) := by
  intro gen P
  have hsupp : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d = paillierModulus35 := by
    intro n d hd
    simpa [gen] using hd
  have hgen : IsPPTOn encUnary BalancedModulus.encDesc gen := by
    simp only [gen]
    ppt
  have hs : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by
    polytime
  have hB : ComputableInPolyTime (fun _ : ℕ => 5) encUnary encUnary :=
    ComputableInPolyTime.const 5
  refine ⟨isCorrect_paillierBlockFamily fun n d hd => ?_,
    hasCommBound_paillierBlockFamily (K := fun _ => 3) _ _ fun n d hd => ?_,
    isEfficient_paillierBlockFamily hgen hs hB⟩
  · rw [hsupp n d hd]
    decide
  · rw [hsupp n d hd]
    exact ⟨by decide, by decide⟩

end PaperLib.InformationTheory.Cryptography.ComputationalPIR
