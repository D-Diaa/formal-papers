/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.Basic
public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Crypto.Computational.Paillier.Security

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paillier-Based Single-Server Computational Private Information Retrieval (cPIR)

Concrete single-server computational Private Information Retrieval (cPIR) constructions based on
the additively homomorphic Paillier cryptosystem (Paillier, EUROCRYPT 1999) inside the 2D matrix
single-server cPIR framework of Kushilevitz and Ostrovsky (FOCS 1997), proved under standard Lean
axioms.

Unlike bit-level XOR-homomorphic cPIR (which retrieves one database bit per answer ciphertext),
Paillier's additive homomorphism over `ℤ_N` supports homomorphic inner products against `B`-bit
database blocks (`2 ^ B ≤ N`). On an `r × c` matrix of `B`-bit blocks (storing `r * c * B` total
database bits), the server returns `r` ciphertexts encoding whole `B`-bit blocks, achieving
worst-case wire communication `(4 * K + 1) + (r + c) * (8 * K + 1)` when the prime factors have
bit-length at most `K`, which scales as `O(sqrt(n_bits * K))` and beats `r * c * B` whenever
`20 * K + 3 < s * B` for a square `s × s` block matrix.

## Main definitions

* `paillierEncryptBit`, `paillierEncryptWord`: single-bit and bitwise word-level Paillier
  encryption wrappers.
* `paillierScaleNat`, `paillierAddNat`, `paillierInnerProdNat`, `natDot`: arithmetic homomorphic
  scalar multiplication, ciphertext addition, and inner product modulo `N ^ 2`.
* `paillierBlockMatrixCPIR`: 2D `r × c` matrix single-server cPIR over `B`-bit blocks
  `Fin (2 ^ B)`.
* `paillierBitMatrixCPIR`: 2D `r × c` matrix single-server cPIR over single bits `Bool`.

## Main results

* `isPPTOn_paillierEncryptBit`, `indcpa_paillierBit`, `wordINDCPA_paillierBit`: DCR implies
  single-bit `INDCPA` and bitwise multi-bit `WordINDCPA` for Paillier encryption.
* `natCast_paillierInnerProdNat`, `decryptNat_paillierInnerProdNat_oneHot`: algebraic homomorphic
  inner-product invariant in `ZMod (N ^ 2)` and exact recovery on one-hot encrypted queries.
* `isCorrect_paillierBlockMatrixCPIR`, `isCorrect_paillierBitMatrixCPIR`: perfect correctness.
* `isCompPrivate_paillierBlockMatrixCPIR`, `isCompPrivate_paillierBitMatrixCPIR`,
  `isChosenIndexPrivate_paillierBlockMatrixCPIR`, `isChosenIndexPrivate_paillierBitMatrixCPIR`:
  query-level and adaptive chosen-index computational privacy under `DCR`.
* `hasCommBound_paillierBlockMatrixCPIR`, `hasCommBound_paillierBitMatrixCPIR`,
  `paillierBlockComm_lt_dbBits`, `paillierBlockComm_lt_itpir_communication`: explicit worst-case
  full framed wire-length bounds, strict sublinearity against total database bit size `s * s * B`,
  and strict separation against every single-server IT-PIR scheme on `Fin s × Fin s × Fin B`.

## Scope and modeling boundaries

* **Efficiency vs. security**: Mirroring upstream `Cslib.Crypto.Protocols.PIR.Scheme`,
  `SingleServerCPIR` (and hence `paillierBlockMatrixCPIR` and `paillierBitMatrixCPIR`) does not
  bundle client/server polynomial-time efficiency certificates for `query`, `answer`, or
  `reconstruct`. Computational privacy (`IsCompPrivate` and `IsChosenIndexPrivate`) holds against
  uniform strict-PPT adversaries (with `isPPTOn_paillierEncryptBit` certifying the encryption
  oracle in the multi-bit hybrid), and all wire functions are explicit bitstring algorithms.
* **Fixed database shape vs. security parameter**: The matrix dimensions `(r, c)` and block width
  `B` are fixed outside the security parameter `n : ℕ`. Under `hsize : n ≤ d.p.size ∧ n ≤ d.q.size`,
  `sizeBound n` grows with `n`, so sublinearity and IT-PIR separation hold pointwise at any target
  security parameter `n₀` once `20 * K + 3 < s * B` (while `∀ n, 2 ^ B ≤ d.modulus` and `hsize`
  remain jointly satisfiable for all `n`, e.g. via `max n (B + 2)`-bit balanced primes).

## References

* P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity Classes*,
  EUROCRYPT 1999, LNCS 1592, pp. 223–238.
* E. Kushilevitz, R. Ostrovsky, *Replication is Not Needed: Single Database,
  Computationally-Private Information Retrieval*, FOCS 1997, pp. 364–373.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ComputationalPIR

open Cslib Cslib.Crypto Cslib.Crypto.BalancedModulus Cslib.Probability Turing.MultiTapeTM
open scoped Cslib.Probability.PMF

/-! ### Part A: Bitwise Paillier `WordINDCPA` from DCR -/

/-- Single-bit Paillier encryption: encrypt `b : Bool` as `1` or `0` in `ℤ_N`. -/
@[expose] noncomputable def paillierEncryptBit (n : ℕ) (pk : List Bool) (b : Bool) :
    ProbComp (List Bool) :=
  Paillier.encrypt n pk (if b then 1 else 0)

/-- Bitwise multi-bit Paillier encryption obtained by applying `Encryption.bitwiseEncrypt` to
`paillierEncryptBit`. -/
@[expose] noncomputable def paillierEncryptWord (n : ℕ) (pk : List Bool) (bits : List Bool) :
    ProbComp (List Bool) :=
  Encryption.bitwiseEncrypt paillierEncryptBit n pk bits

/-- `paillierEncryptBit` is uniformly strict PPT. -/
theorem isPPTOn_paillierEncryptBit :
    IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => paillierEncryptBit n pk b) := by
  have _ := Paillier.isPPTOn_encrypt
  change IsPPTOn (encPair encUnary (encPair encBits encBool)) encBits
    (fun p => Paillier.encrypt p.1 p.2.1 (if p.2.2 then 1 else 0))
  ppt

/-- Lift a single-bit IND-CPA adversary `A` to a natural-number `AdversaryOf ℕ` targeting
`Paillier.encrypt` on `{0, 1}`. -/
private def bitToNatAdversary (A : Encryption.Adversary) : Encryption.AdversaryOf ℕ where
  choose n pk :=
    (fun c : Encryption.ChoiceOut Bool =>
      ((if c.1.1 then (1 : ℕ) else 0, if c.1.2 then (1 : ℕ) else 0), c.2)) <$> A.choose n pk
  guess n st ct := A.guess n st ct

private theorem isPPT_bitToNatAdversary {A : Encryption.Adversary} (hA : A.IsPPT) :
    (bitToNatAdversary A).IsPPT encNat where
  choose := by
    have _ := hA.choose
    change Probability.IsPPT (Encryption.encChoiceOut encNat)
      (fun n pk =>
        (fun c : Encryption.ChoiceOut Bool =>
          ((if c.1.1 then (1 : ℕ) else 0, if c.1.2 then (1 : ℕ) else 0), c.2)) <$> A.choose n pk)
    ppt
  guess := hA.guess

private theorem eval_game_bitToNatAdversary (gen : ℕ → ProbComp BalancedModulus.Desc)
    (A : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.game (Paillier.keyGen gen) paillierEncryptBit A bit n) =
      ProbComp.eval
        (Encryption.gameOn Paillier.validMessages (Paillier.keyGen gen) Paillier.encrypt
          (bitToNatAdversary A) bit n) := by
  rw [Encryption.eval_game, Encryption.eval_gameOn]
  refine PMF.bind_congr_on_support _ _ _ fun pk hpk => ?_
  rw [PMF.mem_support_map_iff] at hpk
  obtain ⟨keys, hkeys, rfl⟩ := hpk
  obtain ⟨d, rfl⟩ := Paillier.exists_of_mem_support_keyGen hkeys
  simp only [bitToNatAdversary, ProbComp.eval_map, PMF.monad_bind_eq_bind, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun choice _ => ?_
  have hvalid :
      Paillier.validMessages n (encNat d.modulus)
        (if choice.1.1 then 1 else 0) (if choice.1.2 then 1 else 0) = true := by
    have hlt : 1 < d.modulus := d.one_lt_modulus
    simp only [Paillier.validMessages, ofBits_encNat, decide_eq_true_eq]
    constructor <;> split_ifs <;> omega
  simp only [Function.comp_apply, Encryption.ChoiceOut.msg₀_mk, Encryption.ChoiceOut.msg₁_mk,
    Encryption.ChoiceOut.state_mk, hvalid, ↓reduceIte, paillierEncryptBit]
  cases bit <;> rfl

/-- Single-bit Paillier encryption (`Paillier.keyGen gen`, `paillierEncryptBit`) is `INDCPA`-secure
under `DCR` whenever generated primes have at least `n` bits. -/
theorem indcpa_paillierBit {gen : ℕ → ProbComp BalancedModulus.Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    Encryption.INDCPA (Paillier.keyGen gen) paillierEncryptBit := by
  have hind := Paillier.DCR.indcpaOn_paillier hsize hDCR
  intro A hA
  have hred := hind (bitToNatAdversary A) (isPPT_bitToNatAdversary hA)
  simpa only [← eval_game_bitToNatAdversary] using hred

/-- Upper bound on the bit-length of a Paillier modulus `N = p * q` from prime bit-lengths. -/
theorem length_encNat_modulus_le {d : BalancedModulus.Desc} {K : ℕ}
    (hp : d.p.size ≤ K) (hq : d.q.size ≤ K) :
    (encNat d.modulus).length ≤ 2 * K := by
  have hp_lt : d.p < 2 ^ K := (Nat.lt_size_self d.p).trans_le (Nat.pow_le_pow_right (by omega) hp)
  have hq_lt : d.q < 2 ^ K := (Nat.lt_size_self d.q).trans_le (Nat.pow_le_pow_right (by omega) hq)
  have hmul : d.modulus < 2 ^ (2 * K) := by
    calc d.modulus = d.p * d.q := rfl
      _ < 2 ^ K * 2 ^ K := Nat.mul_lt_mul'' hp_lt hq_lt
      _ = 2 ^ (2 * K) := by rw [← pow_add, two_mul]
  have hsize : d.modulus.size ≤ 2 * K := Nat.size_le.mpr hmul
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact hsize

/-- Bitwise multi-bit Paillier encryption (`Paillier.keyGen gen`, `paillierEncryptWord`) is
`WordINDCPA`-secure under `DCR` whenever generated primes have bit-length between `n` and a
polynomially bounded function `sizeBound n`. -/
theorem wordINDCPA_paillierBit {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ} (hbound : Cslib.PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    Encryption.WordINDCPA (Paillier.keyGen gen) paillierEncryptWord := by
  have hpkBound : Cslib.PolynomiallyBounded (fun n => 2 * sizeBound n) :=
    (Cslib.PolynomiallyBounded.const 2).mul hbound
  have hpkLen : ∀ n keys, keys ∈ (ProbComp.eval (Paillier.keyGen gen n)).support →
      keys.1.length ≤ 2 * sizeBound n := by
    intro n keys hkeys
    supp_cases hkeys [Paillier.keyGen] with ⟨d, hd, rfl⟩
    exact length_encNat_modulus_le (hupper n d hd).1 (hupper n d hd).2
  exact Encryption.INDCPA.wordINDCPA_bitwiseEncrypt_of_publicKey_length_le
    hpkBound hpkLen isPPTOn_paillierEncryptBit (indcpa_paillierBit hsize hDCR)

/-! ### Part B: Homomorphic Inner Product over `ℤ_N` -/

/-- Natural-number inner product of two lists `vals` and `es`. -/
@[expose] def natDot : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | v :: vals, e :: es => v * e + natDot vals es

/-- Homomorphic scalar multiplication of a Paillier ciphertext `c` by a plaintext scalar `v`
modulo `N ^ 2`: computes `c ^ v mod N ^ 2`. -/
@[expose] def paillierScaleNat (N c v : ℕ) : ℕ :=
  powMod (N ^ 2) c v

/-- Homomorphic addition of two Paillier ciphertexts `c₁` and `c₂` modulo `N ^ 2`: computes
`c₁ * c₂ mod N ^ 2`. -/
@[expose] def paillierAddNat (N c₁ c₂ : ℕ) : ℕ :=
  c₁ * c₂ % N ^ 2

/-- Homomorphic inner product of plaintext coefficients `vals` against Paillier ciphertexts `cts`
modulo `N ^ 2`: computes `∏ j, cts[j] ^ vals[j] mod N ^ 2`. -/
@[expose] def paillierInnerProdNat (N : ℕ) : List ℕ → List ℕ → ℕ
  | [], _ => 1 % N ^ 2
  | _, [] => 1 % N ^ 2
  | v :: vals, c :: cts =>
    paillierAddNat N (paillierScaleNat N c v) (paillierInnerProdNat N vals cts)

/-- Every `paillierInnerProdNat N vals cts` lies strictly below `N ^ 2` when `N ≠ 0`. -/
theorem paillierInnerProdNat_lt {N : ℕ} (hN : N ≠ 0) (vals cts : List ℕ) :
    paillierInnerProdNat N vals cts < N ^ 2 := by
  have hpos : 0 < N ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hN)
  cases vals with
  | nil => exact Nat.mod_lt _ hpos
  | cons v vs =>
    cases cts with
    | nil => exact Nat.mod_lt _ hpos
    | cons c cs => exact Nat.mod_lt _ hpos

private theorem natCast_paillierScaleNat {N : ℕ} (hN : N ≠ 0) (c v : ℕ) :
    (paillierScaleNat N c v : ZMod (N ^ 2)) = (c : ZMod (N ^ 2)) ^ v := by
  have hsq : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  simp only [paillierScaleNat, powMod_of_ne_zero hsq, ZMod.natCast_mod, Nat.cast_pow]

private theorem natCast_paillierAddNat (N c₁ c₂ : ℕ) :
    (paillierAddNat N c₁ c₂ : ZMod (N ^ 2)) =
      (c₁ : ZMod (N ^ 2)) * (c₂ : ZMod (N ^ 2)) := by
  simp only [paillierAddNat, ZMod.natCast_mod, Nat.cast_mul]

/-- **Algebraic homomorphic inner-product invariant**: if each ciphertext `cts[j]` satisfies
`cts[j] ≡ (1 + N) ^ es[j] * r_j ^ N (mod N ^ 2)` for some unit `r_j` coprime to `N`, then
`paillierInnerProdNat N vals cts` has the same Paillier form encrypting `natDot vals es` with
combined randomness `rF` coprime to `N`. -/
theorem natCast_paillierInnerProdNat {N : ℕ} (hN : N ≠ 0)
    (vals cts es : List ℕ) (hvc : vals.length = cts.length) (hce : cts.length = es.length)
    (hcts : ∀ (j : ℕ) (hj : j < cts.length),
      ∃ r : ℕ, r.Coprime N ∧
        (cts[j] : ZMod (N ^ 2)) =
          (1 + (N : ZMod (N ^ 2))) ^ (es[j]'(hce ▸ hj)) * (r : ZMod (N ^ 2)) ^ N) :
    ∃ rF : ℕ, rF.Coprime N ∧
      (paillierInnerProdNat N vals cts : ZMod (N ^ 2)) =
        (1 + (N : ZMod (N ^ 2))) ^ natDot vals es * (rF : ZMod (N ^ 2)) ^ N := by
  induction vals generalizing cts es with
  | nil =>
    cases cts with
    | nil =>
      cases es with
      | nil =>
        refine ⟨1, Nat.coprime_one_left N, ?_⟩
        simp [paillierInnerProdNat, natDot, ZMod.natCast_mod]
      | cons _ _ => simp at hce
    | cons _ _ => simp at hvc
  | cons v vs ih =>
    cases cts with
    | nil => simp at hvc
    | cons c cs =>
      cases es with
      | nil => simp at hce
      | cons e es' =>
        simp only [List.length_cons, Nat.succ.injEq] at hvc hce
        obtain ⟨r₀, hr₀, hc₀⟩ := hcts 0 (by simp)
        simp only [List.getElem_cons_zero] at hc₀
        obtain ⟨rT, hrT, hcT⟩ := ih cs es' hvc hce fun j hj => by
          have hstep := hcts (j + 1) (by simpa using hj)
          simpa only [List.getElem_cons_succ] using hstep
        refine ⟨r₀ ^ v * rT, (hr₀.pow_left v).mul_left hrT, ?_⟩
        simp only [paillierInnerProdNat, natDot, natCast_paillierAddNat,
          natCast_paillierScaleNat hN]
        rw [hc₀, hcT]
        push_cast
        rw [pow_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          mul_comm e v, mul_comm N v]
        ring

private theorem natDot_eq_zero_of_all_zero (vals es : List ℕ) (hlen : vals.length = es.length)
    (hzero : ∀ (j : ℕ) (hj : j < es.length), es[j] = 0) :
    natDot vals es = 0 := by
  induction vals generalizing es with
  | nil => rfl
  | cons v vs ih =>
    cases es with
    | nil => simp at hlen
    | cons e es' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have he : e = 0 := hzero 0 (by simp)
      have hrest : natDot vs es' = 0 := ih es' hlen fun j hj =>
        hzero (j + 1) (by simpa using hj)
      simp [natDot, he, hrest]

private theorem natDot_indicator (vals es : List ℕ) (hlen : vals.length = es.length)
    (idx : ℕ) (hidx : idx < vals.length)
    (hself : es[idx]'(hlen ▸ hidx) = 1)
    (hne : ∀ (j : ℕ) (hj : j < es.length), j ≠ idx → es[j] = 0) :
    natDot vals es = vals[idx] := by
  induction vals generalizing es idx with
  | nil => simp at hidx
  | cons v vs ih =>
    cases es with
    | nil => simp at hlen
    | cons e es' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero] at hself ⊢
        have hzero : natDot vs es' = 0 :=
          natDot_eq_zero_of_all_zero vs es' hlen fun j hj =>
            hne (j + 1) (by simpa using hj) (by omega)
        simp [natDot, hself, hzero]
      | succ k =>
        have he0 : e = 0 := hne 0 (by simp) (by omega)
        have htail : natDot vs es' = vs[k]'(Nat.lt_of_succ_lt_succ hidx) :=
          ih es' hlen k (Nat.lt_of_succ_lt_succ hidx)
            hself
            fun j hj hjk => hne (j + 1) (by simpa using hj) (by omega)
        simp [natDot, he0, htail]

/-- **Exact one-hot inner-product decryption**: for a balanced modulus `d`, if `cts` encrypts the
one-hot indicator vector of column `j* : Fin c` and `vals[j*] < d.modulus`, then Paillier
decryption of `paillierInnerProdNat d.modulus vals cts` recovers `vals[j*]` exactly. -/
theorem decryptNat_paillierInnerProdNat_oneHot (d : BalancedModulus.Desc) {c : ℕ} (jStar : Fin c)
    (vals cts : List ℕ) (hvals : vals.length = c) (hcts : cts.length = c)
    (hv : vals[jStar.val]'(hvals.symm ▸ jStar.isLt) < d.modulus)
    (henc : ∀ (j : ℕ) (hj : j < c),
      ∃ r : ℕ, r.Coprime d.modulus ∧
        (cts[j]'(hcts.symm ▸ hj) : ZMod (d.modulus ^ 2)) =
          (1 + (d.modulus : ZMod (d.modulus ^ 2))) ^ (if j = jStar.val then 1 else 0) *
            (r : ZMod (d.modulus ^ 2)) ^ d.modulus) :
    Paillier.decryptNat d.modulus d.modulus.totient (paillierInnerProdNat d.modulus vals cts) =
      vals[jStar.val]'(hvals.symm ▸ jStar.isLt) := by
  let es : List ℕ := (oneHotBits c jStar).map (fun b => if b then 1 else 0)
  have hes_len : es.length = c := by simp [es]
  have hN : d.modulus ≠ 0 := by have := d.one_lt_modulus; omega
  obtain ⟨rF, hrF, hcast⟩ :=
    natCast_paillierInnerProdNat hN vals cts es (hvals.trans hcts.symm) (hcts.trans hes_len.symm)
      fun j hj => by
        have hjc : j < c := hcts ▸ hj
        obtain ⟨r, hr, hcr⟩ := henc j hjc
        refine ⟨r, hr, ?_⟩
        have hesj : es[j]'(by simp [es, hjc]) = if j = jStar.val then 1 else 0 := by
          simp [es, getElem_oneHotBits]
        simpa [hesj] using hcr
  have hdec := Paillier.decryptNat_eq d.one_lt_modulus d.coprime_totient hrF hcast
  have hdot : natDot vals es = vals[jStar.val]'(hvals.symm ▸ jStar.isLt) :=
    natDot_indicator vals es (hvals.trans hes_len.symm) jStar.val (hvals.symm ▸ jStar.isLt)
      (by simp [es, getElem_oneHotBits])
      fun j hj hne => by
        have hjc : j < c := hes_len ▸ hj
        simp [es, getElem_oneHotBits, hne]
  rw [hdec, hdot, Nat.mod_eq_of_lt hv]

/-! ### Part C: Block-Entry and Bit-Entry Paillier 2D Matrix Single-Server cPIR -/

/-- **Paillier 2D block-matrix single-server cPIR**: retrieves a `B`-bit block `x (i*, j*)` from
an `r × c` database of `B`-bit values (`Fin (2 ^ B)`). The client encrypts the `c`-bit column
selector `oneHotBits c j*` bit-by-bit under Paillier; the server evaluates the `r` homomorphic
row inner products modulo `N ^ 2`; the client decrypts row `i*`. -/
@[expose] noncomputable def paillierBlockMatrixCPIR
    (gen : ℕ → ProbComp BalancedModulus.Desc) (r c B : ℕ) :
    SingleServerCPIR (Fin r × Fin c) (Fin (2 ^ B)) where
  query n idx := do
    let keys ← Paillier.keyGen gen n
    let ct ← paillierEncryptWord n keys.1 (oneHotBits c idx.2)
    return (keys.2, encPair encBits encBits (keys.1, ct))
  answer _ x q :=
    let N := ofBits (unframe q)
    let cts := (frames (dropFrame q)).map ofBits
    encList encBits (List.ofFn fun a : Fin r =>
      encNat (paillierInnerProdNat N (List.ofFn fun j : Fin c => (x (a, j)).val) cts))
  reconstruct _ idx sk ans :=
    let v := ofBits (Paillier.decrypt sk ((frames ans).getD idx.1.val []))
    if hv : v < 2 ^ B then ⟨v, hv⟩ else ⟨0, Nat.two_pow_pos B⟩

/-- **Paillier 2D bit-matrix single-server cPIR**: specialization to single-bit database entries
`Bool` on an `r × c` matrix. -/
@[expose] noncomputable def paillierBitMatrixCPIR
    (gen : ℕ → ProbComp BalancedModulus.Desc) (r c : ℕ) :
    SingleServerCPIR (Fin r × Fin c) Bool where
  query n idx := do
    let keys ← Paillier.keyGen gen n
    let ct ← paillierEncryptWord n keys.1 (oneHotBits c idx.2)
    return (keys.2, encPair encBits encBits (keys.1, ct))
  answer _ x q :=
    let N := ofBits (unframe q)
    let cts := (frames (dropFrame q)).map ofBits
    encList encBits (List.ofFn fun a : Fin r =>
      encNat (paillierInnerProdNat N
        (List.ofFn fun j : Fin c => if x (a, j) then 1 else 0) cts))
  reconstruct _ idx sk ans :=
    decide (ofBits (Paillier.decrypt sk ((frames ans).getD idx.1.val [])) = 1)

private theorem pmf_eq_pure_of_support {α : Type*} {p : PMF α} {a : α}
    (h : ∀ y ∈ p.support, y = a) : p = PMF.pure a := by
  ext y
  by_cases hy : y = a
  · subst hy
    rw [PMF.pure_apply_self, ← p.tsum_coe, tsum_eq_single y]
    intro z hz
    by_contra hne
    exact hz (h z hne)
  · rw [PMF.pure_apply_of_ne _ _ hy]
    by_contra hne
    exact hy (h y hne)

private theorem exists_of_mem_support_paillierEncryptWord {n : ℕ} {d : BalancedModulus.Desc}
    {bits ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (paillierEncryptWord n (encNat d.modulus) bits)).support) :
    ∃ (ctWords : List (List Bool)) (hlen : ctWords.length = bits.length),
      ct = encList encBits ctWords ∧
      ∀ (j : ℕ) (hj : j < bits.length),
        ∃ r : ℕ, r.Coprime d.modulus ∧
          ctWords[j]'(hlen.symm ▸ hj) =
            encNat (Paillier.ciphertext d.modulus (if bits[j] then 1 else 0) r) := by
  supp_cases hct [paillierEncryptWord, Encryption.bitwiseEncrypt] with ⟨ctWords, hmap, rfl⟩
  rw [ProbComp.mem_support_mapM_iff] at hmap
  have hlen : ctWords.length = bits.length := hmap.length_eq.symm
  refine ⟨ctWords, hlen, rfl, fun j hj => ?_⟩
  have hmem := (List.forall₂_iff_get.mp hmap).2 j hj (hlen.symm ▸ hj)
  exact Paillier.exists_of_mem_support_encrypt hmem

private theorem map_encBits (xs : List (List Bool)) : xs.map encBits = xs := by
  induction xs <;> simp [*]

private theorem decrypt_paillier_secretKey (d : BalancedModulus.Desc) (y : ℕ) :
    Paillier.decrypt (encPair encNat encNat (d.modulus, d.totient)) (encNat y) =
      encNat (Paillier.decryptNat d.modulus d.modulus.totient y) := by
  simp only [Paillier.decrypt, unframe_encPair, dropFrame_encPair, ofBits_encNat, d.totient_eq]

/-- **Perfect correctness of `paillierBlockMatrixCPIR`**: whenever every modulus generated by
`gen` satisfies `2 ^ B ≤ d.modulus`, every `B`-bit block query is recovered with probability `1`. -/
theorem isCorrect_paillierBlockMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {r c B : ℕ} (hB : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, 2 ^ B ≤ d.modulus) :
    (paillierBlockMatrixCPIR gen r c B).IsCorrect := by
  intro n x idx
  refine pmf_eq_pure_of_support fun out hout => ?_
  supp_cases hout [SingleServerCPIR.run] with ⟨rq, hrq, rfl⟩
  supp_cases hrq [paillierBlockMatrixCPIR] with ⟨keys, hkeys, ct, hct, hpair⟩
  supp_cases hkeys [Paillier.keyGen] with ⟨d, hd, rfl⟩
  cases hpair
  obtain ⟨ctWords, hlen, rfl, hword⟩ := exists_of_mem_support_paillierEncryptWord hct
  have hlen_c : ctWords.length = c := by simpa using hlen
  have hN : d.modulus ≠ 0 := by have := d.one_lt_modulus; omega
  have hcts_len : (ctWords.map ofBits).length = c := by simp [hlen_c]
  let rowVals : List ℕ := List.ofFn fun j : Fin c => (x (idx.1, j)).val
  have hrow_len : rowVals.length = c := by simp [rowVals]
  have hrow_lt : rowVals[idx.2.val]'(hrow_len.symm ▸ idx.2.isLt) < d.modulus := by
    have hltB : (x (idx.1, idx.2)).val < 2 ^ B := (x (idx.1, idx.2)).isLt
    have hBd : 2 ^ B ≤ d.modulus := hB n d hd
    have hget : rowVals[idx.2.val]'(hrow_len.symm ▸ idx.2.isLt) = (x (idx.1, idx.2)).val := by
      simp [rowVals]
    rw [hget]
    exact lt_of_lt_of_le hltB hBd
  have henc : ∀ (j : ℕ) (hj : j < c),
      ∃ rho : ℕ, rho.Coprime d.modulus ∧
        ((ctWords.map ofBits)[j]'(hcts_len.symm ▸ hj) : ZMod (d.modulus ^ 2)) =
          (1 + (d.modulus : ZMod (d.modulus ^ 2))) ^ (if j = idx.2.val then 1 else 0) *
            (rho : ZMod (d.modulus ^ 2)) ^ d.modulus := by
    intro j hj
    obtain ⟨rho, hrho, hctj⟩ := hword j (by simp [hj])
    refine ⟨rho, hrho, ?_⟩
    have hbit : (oneHotBits c idx.2)[j]'(by simp [hj]) = decide (j = idx.2.val) :=
      getElem_oneHotBits idx.2 j (by simp [hj])
    have hcast_ct :
        (ctWords.map ofBits)[j]'(hcts_len.symm ▸ hj) =
          Paillier.ciphertext d.modulus (if j = idx.2.val then 1 else 0) rho := by
      simp only [List.getElem_map, hctj, hbit, ofBits_encNat, decide_eq_true_eq]
    rw [hcast_ct]
    exact Paillier.natCast_ciphertext hN _ rho
  have hdec := decryptNat_paillierInnerProdNat_oneHot d idx.2 rowVals (ctWords.map ofBits)
    hrow_len hcts_len hrow_lt henc
  have hgetRow : rowVals[idx.2.val]'(hrow_len.symm ▸ idx.2.isLt) = (x (idx.1, idx.2)).val := by
    simp [rowVals]
  rw [hgetRow] at hdec
  have hgetD :
      (List.ofFn fun a : Fin r =>
        encNat (paillierInnerProdNat d.modulus
          (List.ofFn fun j : Fin c => (x (a, j)).val) (ctWords.map ofBits))).getD idx.1.val [] =
      encNat (paillierInnerProdNat d.modulus rowVals (ctWords.map ofBits)) := by
    simp [List.getD, idx.1.isLt, rowVals]
  have hv :
      ofBits (Paillier.decrypt (encPair encNat encNat (d.modulus, d.totient))
        ((frames (encList encBits (List.ofFn fun a : Fin r =>
          encNat (paillierInnerProdNat d.modulus
            (List.ofFn fun j : Fin c => (x (a, j)).val)
            ((frames (encList encBits ctWords)).map ofBits))))).getD idx.1.val [])) =
      (x (idx.1, idx.2)).val := by
    simp only [frames_encList, map_encBits, hgetD, decrypt_paillier_secretKey, ofBits_encNat, hdec]
  simp only [paillierBlockMatrixCPIR, unframe_encPair_encBits, dropFrame_encPair_encBits,
    ofBits_encNat]
  simp only [hv, (x (idx.1, idx.2)).isLt, ↓reduceDIte, Fin.eta]

/-- **Perfect correctness of `paillierBitMatrixCPIR`**: unconditional for every balanced-modulus
generator `gen`, because `0, 1 < d.modulus` holds automatically from `1 < d.modulus`. -/
theorem isCorrect_paillierBitMatrixCPIR (gen : ℕ → ProbComp BalancedModulus.Desc) (r c : ℕ) :
    (paillierBitMatrixCPIR gen r c).IsCorrect := by
  intro n x idx
  refine pmf_eq_pure_of_support fun out hout => ?_
  supp_cases hout [SingleServerCPIR.run] with ⟨rq, hrq, rfl⟩
  supp_cases hrq [paillierBitMatrixCPIR] with ⟨keys, hkeys, ct, hct, hpair⟩
  supp_cases hkeys [Paillier.keyGen] with ⟨d, _, rfl⟩
  cases hpair
  obtain ⟨ctWords, hlen, rfl, hword⟩ := exists_of_mem_support_paillierEncryptWord hct
  have hlen_c : ctWords.length = c := by simpa using hlen
  have hN : d.modulus ≠ 0 := by have := d.one_lt_modulus; omega
  have hcts_len : (ctWords.map ofBits).length = c := by simp [hlen_c]
  let rowVals : List ℕ := List.ofFn fun j : Fin c => if x (idx.1, j) then 1 else 0
  have hrow_len : rowVals.length = c := by simp [rowVals]
  have hrow_lt : rowVals[idx.2.val]'(hrow_len.symm ▸ idx.2.isLt) < d.modulus := by
    have hget :
        rowVals[idx.2.val]'(hrow_len.symm ▸ idx.2.isLt) =
          if x (idx.1, idx.2) then 1 else 0 := by
      simp [rowVals]
    rw [hget]
    have hlt := d.one_lt_modulus
    split_ifs <;> omega
  have henc : ∀ (j : ℕ) (hj : j < c),
      ∃ rho : ℕ, rho.Coprime d.modulus ∧
        ((ctWords.map ofBits)[j]'(hcts_len.symm ▸ hj) : ZMod (d.modulus ^ 2)) =
          (1 + (d.modulus : ZMod (d.modulus ^ 2))) ^ (if j = idx.2.val then 1 else 0) *
            (rho : ZMod (d.modulus ^ 2)) ^ d.modulus := by
    intro j hj
    obtain ⟨rho, hrho, hctj⟩ := hword j (by simp [hj])
    refine ⟨rho, hrho, ?_⟩
    have hbit : (oneHotBits c idx.2)[j]'(by simp [hj]) = decide (j = idx.2.val) :=
      getElem_oneHotBits idx.2 j (by simp [hj])
    have hcast_ct :
        (ctWords.map ofBits)[j]'(hcts_len.symm ▸ hj) =
          Paillier.ciphertext d.modulus (if j = idx.2.val then 1 else 0) rho := by
      simp only [List.getElem_map, hctj, hbit, ofBits_encNat, decide_eq_true_eq]
    rw [hcast_ct]
    exact Paillier.natCast_ciphertext hN _ rho
  have hdec := decryptNat_paillierInnerProdNat_oneHot d idx.2 rowVals (ctWords.map ofBits)
    hrow_len hcts_len hrow_lt henc
  have hgetRow :
      rowVals[idx.2.val]'(hrow_len.symm ▸ idx.2.isLt) =
        if x (idx.1, idx.2) then 1 else 0 := by
    simp [rowVals]
  rw [hgetRow] at hdec
  have hgetD :
      (List.ofFn fun a : Fin r =>
        encNat (paillierInnerProdNat d.modulus
          (List.ofFn fun j : Fin c => if x (a, j) then 1 else 0)
          (ctWords.map ofBits))).getD idx.1.val [] =
      encNat (paillierInnerProdNat d.modulus rowVals (ctWords.map ofBits)) := by
    simp [List.getD, idx.1.isLt, rowVals]
  simp only [paillierBitMatrixCPIR, unframe_encPair_encBits, dropFrame_encPair_encBits,
    ofBits_encNat, frames_encList, map_encBits, hgetD, decrypt_paillier_secretKey, hdec]
  cases x (idx.1, idx.2) <;> rfl

private theorem eval_serverQuery_paillierBlockMatrixCPIR
    (gen : ℕ → ProbComp BalancedModulus.Desc) (r c B n : ℕ) (idx : Fin r × Fin c) :
    ProbComp.eval ((paillierBlockMatrixCPIR gen r c B).serverQuery n idx) =
      ProbComp.eval (pkCiphertextQuery (Paillier.keyGen gen) paillierEncryptWord
        (fun _ => oneHotBits c idx.2) n) := by
  simp [SingleServerCPIR.serverQuery, paillierBlockMatrixCPIR, pkCiphertextQuery,
    ProbComp.eval_map, ProbComp.eval_bind]

private theorem eval_serverQuery_paillierBitMatrixCPIR
    (gen : ℕ → ProbComp BalancedModulus.Desc) (r c n : ℕ) (idx : Fin r × Fin c) :
    ProbComp.eval ((paillierBitMatrixCPIR gen r c).serverQuery n idx) =
      ProbComp.eval (pkCiphertextQuery (Paillier.keyGen gen) paillierEncryptWord
        (fun _ => oneHotBits c idx.2) n) := by
  simp [SingleServerCPIR.serverQuery, paillierBitMatrixCPIR, pkCiphertextQuery,
    ProbComp.eval_map, ProbComp.eval_bind]

/-- **Query-level computational privacy of `paillierBlockMatrixCPIR`** under `DCR`. -/
theorem isCompPrivate_paillierBlockMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ} (r c B : ℕ) (hbound : Cslib.PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    (paillierBlockMatrixCPIR gen r c B).IsCompPrivate := by
  have hIND := wordINDCPA_paillierBit hbound hsize hupper hDCR
  intro i₀ i₁
  have hq : ∀ i,
      (fun n => ProbComp.eval ((paillierBlockMatrixCPIR gen r c B).serverQuery n i)) =
        (fun n => ProbComp.eval (pkCiphertextQuery (Paillier.keyGen gen) paillierEncryptWord
          (fun _ => oneHotBits c i.2) n)) :=
    fun i => funext fun n => eval_serverQuery_paillierBlockMatrixCPIR gen r c B n i
  rw [hq i₀, hq i₁]
  exact wordINDCPA_pkCiphertextQuery_const_indistinguishable hIND (by simp)

/-- **Query-level computational privacy of `paillierBitMatrixCPIR`** under `DCR`. -/
theorem isCompPrivate_paillierBitMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ} (r c : ℕ) (hbound : Cslib.PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    (paillierBitMatrixCPIR gen r c).IsCompPrivate := by
  have hIND := wordINDCPA_paillierBit hbound hsize hupper hDCR
  intro i₀ i₁
  have hq : ∀ i,
      (fun n => ProbComp.eval ((paillierBitMatrixCPIR gen r c).serverQuery n i)) =
        (fun n => ProbComp.eval (pkCiphertextQuery (Paillier.keyGen gen) paillierEncryptWord
          (fun _ => oneHotBits c i.2) n)) :=
    fun i => funext fun n => eval_serverQuery_paillierBitMatrixCPIR gen r c n i
  rw [hq i₀, hq i₁]
  exact wordINDCPA_pkCiphertextQuery_const_indistinguishable hIND (by simp)

/-- **Adaptive chosen-index computational privacy of `paillierBlockMatrixCPIR`** under `DCR`:
holds for any index encoding `encIdx : (Fin r × Fin c) ↪ List Bool`. -/
theorem isChosenIndexPrivate_paillierBlockMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ} (r c B : ℕ) (hbound : Cslib.PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hDCR : DCR fun n => ProbComp.eval (gen n))
    (encIdx : (Fin r × Fin c) ↪ List Bool) :
    (paillierBlockMatrixCPIR gen r c B).IsChosenIndexPrivate encIdx :=
  wordINDCPA_chosenIndexPrivate_of_finite encIdx
    (wordINDCPA_paillierBit hbound hsize hupper hDCR)
    (fun _ _ => by simp)
    (eval_serverQuery_paillierBlockMatrixCPIR gen r c B)

/-- **Adaptive chosen-index computational privacy of `paillierBitMatrixCPIR`** under `DCR`:
holds for any index encoding `encIdx : (Fin r × Fin c) ↪ List Bool`. -/
theorem isChosenIndexPrivate_paillierBitMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ} (r c : ℕ) (hbound : Cslib.PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hDCR : DCR fun n => ProbComp.eval (gen n))
    (encIdx : (Fin r × Fin c) ↪ List Bool) :
    (paillierBitMatrixCPIR gen r c).IsChosenIndexPrivate encIdx :=
  wordINDCPA_chosenIndexPrivate_of_finite encIdx
    (wordINDCPA_paillierBit hbound hsize hupper hDCR)
    (fun _ _ => by simp)
    (eval_serverQuery_paillierBitMatrixCPIR gen r c)

/-! #### Explicit Wire-Length Communication Bounds and Block-cPIR Sublinearity -/

private theorem length_encNat_lt_sq_le {d : BalancedModulus.Desc} {K y : ℕ}
    (hp : d.p.size ≤ K) (hq : d.q.size ≤ K) (hy : y < d.modulus ^ 2) :
    (encNat y).length ≤ 4 * K := by
  have hp_lt : d.p < 2 ^ K := (Nat.lt_size_self d.p).trans_le (Nat.pow_le_pow_right (by omega) hp)
  have hq_lt : d.q < 2 ^ K := (Nat.lt_size_self d.q).trans_le (Nat.pow_le_pow_right (by omega) hq)
  have hN : d.modulus < 2 ^ (2 * K) := by
    calc d.modulus = d.p * d.q := rfl
      _ < 2 ^ K * 2 ^ K := Nat.mul_lt_mul'' hp_lt hq_lt
      _ = 2 ^ (2 * K) := by rw [← pow_add, two_mul]
  have hsq : d.modulus ^ 2 < 2 ^ (4 * K) := by
    calc d.modulus ^ 2 = d.modulus * d.modulus := sq d.modulus
      _ < 2 ^ (2 * K) * 2 ^ (2 * K) := Nat.mul_lt_mul'' hN hN
      _ = 2 ^ (4 * K) := by rw [← pow_add]; congr 1; omega
  have hsize : y.size ≤ 4 * K := Nat.size_le.mpr (hy.trans hsq)
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact hsize

private theorem length_encList_encBits_le {L : ℕ} (ws : List (List Bool))
    (hws : ∀ w ∈ ws, w.length ≤ L) :
    (encList encBits ws).length ≤ ws.length * (2 * L + 1) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [encList_cons, encBits_apply, List.length_append, length_frame, List.length_cons]
    have hw : w.length ≤ L := hws w (by simp)
    have hrest : (encList encBits ws).length ≤ ws.length * (2 * L + 1) :=
      ih fun u hu => hws u (by simp [hu])
    have : (ws.length + 1) * (2 * L + 1) = (2 * L + 1) + ws.length * (2 * L + 1) := by ring
    omega

private theorem length_paillierCiphertext_query_le {n c K : ℕ} {d : BalancedModulus.Desc}
    {jStar : Fin c} {ct : List Bool}
    (hp : d.p.size ≤ K) (hq : d.q.size ≤ K)
    (hct : ct ∈ (ProbComp.eval (paillierEncryptWord n (encNat d.modulus)
      (oneHotBits c jStar))).support) :
    (encPair encBits encBits (encNat d.modulus, ct)).length ≤
      (4 * K + 1) + c * (8 * K + 1) := by
  obtain ⟨ctWords, hlen, rfl, hword⟩ := exists_of_mem_support_paillierEncryptWord hct
  have hlen_c : ctWords.length = c := by simpa using hlen
  have hN : d.modulus ≠ 0 := by have := d.one_lt_modulus; omega
  have hpos : 0 < d.modulus ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hN)
  have hpk : (encNat d.modulus).length ≤ 2 * K := length_encNat_modulus_le hp hq
  have hws : ∀ w ∈ ctWords, w.length ≤ 4 * K := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    obtain ⟨rho, _, hctj⟩ := hword j (by simp [hlen_c ▸ hj])
    rw [hctj]
    exact length_encNat_lt_sq_le hp hq (Nat.mod_lt _ hpos)
  have hct_len : (encList encBits ctWords).length ≤ c * (8 * K + 1) := by
    have h1 := length_encList_encBits_le ctWords hws
    rw [hlen_c] at h1
    have h2 : 2 * (4 * K) + 1 = 8 * K + 1 := by ring
    rwa [h2] at h1
  simp only [encPair_apply, encBits_apply, List.length_append, length_frame]
  omega

/-- **Worst-case wire-length communication bound for `paillierBlockMatrixCPIR`**: when every
generated prime has bit-length at most `K n`, the total query-plus-answer wire length is at most
`(4 * K n + 1) + (r + c) * (8 * K n + 1)`. -/
theorem hasCommBound_paillierBlockMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {K : ℕ → ℕ} (r c B : ℕ)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ K n ∧ d.q.size ≤ K n) :
    (paillierBlockMatrixCPIR gen r c B).HasCommBound
      (fun n => (4 * K n + 1) + (r + c) * (8 * K n + 1)) := by
  intro n x idx sk q hsupp
  supp_cases hsupp [paillierBlockMatrixCPIR] with ⟨keys, hkeys, ct, hct, hpair⟩
  supp_cases hkeys [Paillier.keyGen] with ⟨d, hd, rfl⟩
  rcases hpair with ⟨rfl, rfl⟩
  dsimp only
  have hp := (hupper n d hd).1
  have hq := (hupper n d hd).2
  have hN : d.modulus ≠ 0 := by have := d.one_lt_modulus; omega
  have hq_len := length_paillierCiphertext_query_le hp hq hct
  have hans_ws :
      ∀ w ∈ (List.ofFn fun a : Fin r =>
          encNat (paillierInnerProdNat d.modulus
            (List.ofFn fun j : Fin c => (x (a, j)).val)
            ((frames ct).map ofBits))),
        w.length ≤ 4 * K n := by
    intro w hw
    rw [List.mem_ofFn] at hw
    obtain ⟨a, rfl⟩ := hw
    exact length_encNat_lt_sq_le hp hq (paillierInnerProdNat_lt hN _ _)
  have hans_len :
      ((paillierBlockMatrixCPIR gen r c B).answer n x
        (encPair encBits encBits (encNat d.modulus, ct))).length ≤ r * (8 * K n + 1) := by
    simp only [paillierBlockMatrixCPIR, unframe_encPair_encBits, dropFrame_encPair_encBits,
      ofBits_encNat]
    have h1 := length_encList_encBits_le _ hans_ws
    simp only [List.length_ofFn] at h1
    have h2 : 2 * (4 * K n) + 1 = 8 * K n + 1 := by ring
    rwa [h2] at h1
  have hcomb : (r + c) * (8 * K n + 1) = r * (8 * K n + 1) + c * (8 * K n + 1) := by ring
  omega

/-- **Worst-case wire-length communication bound for `paillierBitMatrixCPIR`**: when every
generated prime has bit-length at most `K n`, total wire length is at most
`(4 * K n + 1) + (r + c) * (8 * K n + 1)`. -/
theorem hasCommBound_paillierBitMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {K : ℕ → ℕ} (r c : ℕ)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ K n ∧ d.q.size ≤ K n) :
    (paillierBitMatrixCPIR gen r c).HasCommBound
      (fun n => (4 * K n + 1) + (r + c) * (8 * K n + 1)) := by
  intro n x idx sk q hsupp
  supp_cases hsupp [paillierBitMatrixCPIR] with ⟨keys, hkeys, ct, hct, hpair⟩
  supp_cases hkeys [Paillier.keyGen] with ⟨d, hd, rfl⟩
  rcases hpair with ⟨rfl, rfl⟩
  dsimp only
  have hp := (hupper n d hd).1
  have hq := (hupper n d hd).2
  have hN : d.modulus ≠ 0 := by have := d.one_lt_modulus; omega
  have hq_len := length_paillierCiphertext_query_le hp hq hct
  have hans_ws :
      ∀ w ∈ (List.ofFn fun a : Fin r =>
          encNat (paillierInnerProdNat d.modulus
            (List.ofFn fun j : Fin c => if x (a, j) then 1 else 0)
            ((frames ct).map ofBits))),
        w.length ≤ 4 * K n := by
    intro w hw
    rw [List.mem_ofFn] at hw
    obtain ⟨a, rfl⟩ := hw
    exact length_encNat_lt_sq_le hp hq (paillierInnerProdNat_lt hN _ _)
  have hans_len :
      ((paillierBitMatrixCPIR gen r c).answer n x
        (encPair encBits encBits (encNat d.modulus, ct))).length ≤ r * (8 * K n + 1) := by
    simp only [paillierBitMatrixCPIR, unframe_encPair_encBits, dropFrame_encPair_encBits,
      ofBits_encNat]
    have h1 := length_encList_encBits_le _ hans_ws
    simp only [List.length_ofFn] at h1
    have h2 : 2 * (4 * K n) + 1 = 8 * K n + 1 := by ring
    rwa [h2] at h1
  have hcomb : (r + c) * (8 * K n + 1) = r * (8 * K n + 1) + c * (8 * K n + 1) := by ring
  omega

/-- **Strict sublinearity of Paillier block-cPIR communication against total database bit size**:
on a square `s × s` matrix of `B`-bit blocks (storing `s * s * B` total database bits), the
worst-case wire communication `(4 * K + 1) + (s + s) * (8 * K + 1)` is strictly less than the
database bit size `s * s * B` whenever `20 * K + 3 < s * B`. In particular, for `B = K ≥ 1`,
sublinearity holds already at constant matrix side `s = 24`. -/
theorem paillierBlockComm_lt_dbBits {s B K : ℕ} (h : 20 * K + 3 < s * B) :
    (4 * K + 1) + (s + s) * (8 * K + 1) < s * s * B := by
  have hs : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0, zero_mul] at h
    omega
  have h1 : 4 * K + 1 ≤ s * (4 * K + 1) := Nat.le_mul_of_pos_left _ hs
  have h2 : (4 * K + 1) + (s + s) * (8 * K + 1) ≤ s * (20 * K + 3) := by
    calc (4 * K + 1) + (s + s) * (8 * K + 1)
        ≤ s * (4 * K + 1) + (s + s) * (8 * K + 1) := Nat.add_le_add_right h1 _
      _ = s * (20 * K + 3) := by ring
  have h3 : s * (20 * K + 3) < s * (s * B) := Nat.mul_lt_mul_of_pos_left h hs
  calc (4 * K + 1) + (s + s) * (8 * K + 1)
      ≤ s * (20 * K + 3) := h2
    _ < s * (s * B) := h3
    _ = s * s * B := by ring

/-- **Concrete framed wire-bound IT-PIR vs. cPIR separation (Paillier 2D block matrix)**: on a
square `s × s` matrix of `B`-bit blocks (storing `s * s * B` total database bits, indexed by
`Fin s × Fin s × Fin B`), whenever `20 * K + 3 < s * B`, the full framed wire bound
`(4 * K + 1) + (s + s) * (8 * K + 1)` of `paillierBlockMatrixCPIR` (including ephemeral public
key, `s` upload ciphertexts, and `s` download ciphertexts) is strictly less than
`Protocols.PIR.communication S Q A` for every perfectly correct and perfectly private
single-server IT-PIR scheme over `Fin s × Fin s × Fin B`. -/
theorem paillierBlockComm_lt_itpir_communication {s B K : ℕ} {S R Q A : Type}
    [Fintype S] [Unique S] [Fintype Q] [Fintype A]
    {P : Protocols.PIR.Scheme (Fin s × Fin s × Fin B) S R Q A}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate) (h : 20 * K + 3 < s * B) :
    (4 * K + 1) + (s + s) * (8 * K + 1) < Protocols.PIR.communication S Q A := by
  have hcard : Fintype.card (Fin s × Fin s × Fin B) = s * s * B := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_assoc]
  exact (paillierBlockComm_lt_dbBits h).trans_le (hcard ▸ P.card_le_communication hcorr hpriv)

/-! ### Part D: Non-Vacuity Witnesses -/

/-- Concrete balanced Paillier modulus `N = 5 * 7 = 35` (`p = 5`, `q = 7`, prime bit-length `3`)
simultaneously witnessing perfect correctness of both `paillierBitMatrixCPIR` and
`paillierBlockMatrixCPIR` (with `5`-bit blocks, `2 ^ 5 = 32 ≤ 35`) together with strictly
sublinear worst-case wire communication (`663 < 845 = 13 * 13 * 5` total database bits). -/
example :
    ∃ d : BalancedModulus.Desc,
      d.modulus = 35 ∧
      (paillierBitMatrixCPIR (fun _ => pure d) 13 13).IsCorrect ∧
      (paillierBlockMatrixCPIR (fun _ => pure d) 13 13 5).IsCorrect ∧
      (paillierBlockMatrixCPIR (fun _ => pure d) 13 13 5).HasCommBound (fun _ => 663) ∧
      663 < 13 * 13 * 5 := by
  let d : BalancedModulus.Desc :=
    ⟨(5, 7),
      { prime_fst := by decide
        prime_snd := by decide
        fst_ne_snd := by decide
        two_lt_fst := by decide
        two_lt_snd := by decide
        size_eq := by decide }⟩
  have hsup : ∀ e : BalancedModulus.Desc,
      e ∈ (ProbComp.eval (pure d : ProbComp BalancedModulus.Desc)).support → e = d := by
    intro e he
    simpa using he
  refine ⟨d, by decide, isCorrect_paillierBitMatrixCPIR _ 13 13, ?_, ?_, by decide⟩
  · exact isCorrect_paillierBlockMatrixCPIR fun _ e he => by
      rw [hsup e he]
      decide
  · have hcomm := hasCommBound_paillierBlockMatrixCPIR (gen := fun _ => pure d)
      (K := fun _ => 3) 13 13 5 fun _ e he => by
        rw [hsup e he]
        exact ⟨by decide, by decide⟩
    exact hcomm.mono fun _ => by decide

end PaperLib.InformationTheory.Cryptography.ComputationalPIR

end
