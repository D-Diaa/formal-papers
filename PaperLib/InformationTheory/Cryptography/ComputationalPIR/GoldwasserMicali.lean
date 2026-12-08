/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Computational.GoldwasserMicali
public import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.NormNum.Prime

/-!
# Goldwasser–Micali Single-Server Computational PIR (Kushilevitz–Ostrovsky 1997)

Concrete instantiations of the Kushilevitz–Ostrovsky (FOCS 1997) single-server computational
Private Information Retrieval (cPIR) protocols over the Goldwasser–Micali (1984) XOR-homomorphic
public-key encryption scheme, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `boolDot`, `gmHomDotNat`: plaintext Boolean inner product and homomorphic XOR dot product over
  Goldwasser–Micali ciphertexts modulo `N`.
* `matrixRowBits`, `gmMatrixCPIR`, `gmMatrixWireBound`: Kushilevitz–Ostrovsky Section 3.1 2D
  matrix single-server cPIR protocol on an `r × c` Boolean database and its explicit wire-length
  bound.
* `gmRecAnswer`, `gmRecReconstruct`, `flattenAnswer`, `unflattenAnswer`, `gmRecursiveCPIR`,
  `gmRecursiveWireBound`: Kushilevitz–Ostrovsky Section 3.2 `d`-dimensional recursive
  single-server cPIR protocol on an `s ^ d`-bit hypercube database with zero-overhead `L ^ d`-bit
  answer serialization and its explicit wire-length bound.

## Main results

* `gmHomDotNat_eq_ciphertext`, `decryptNat_gmHomDotNat_oneHot`: homomorphic XOR dot-product
  invariant and exact selection under one-hot encrypted indicator vectors.
* `isCorrect_gmMatrixCPIR_keyGen`, `isCorrect_gmMatrixCPIR_blum`,
  `isStatCorrect_gmMatrixCPIR_textbook`: perfect correctness (for `keyGen` and `blumKeyGen`) and
  `1 / 2 ^ n`-statistical correctness (for `textbookKeyGen`) of `gmMatrixCPIR`.
* `isCompPrivate_gmMatrixCPIR_blum`, `isCompPrivate_gmMatrixCPIR_textbook`,
  `isChosenIndexPrivate_gmMatrixCPIR_blum`, `isChosenIndexPrivate_gmMatrixCPIR_textbook`:
  query-level and adaptive chosen-index computational privacy of `gmMatrixCPIR` from
  `QuadraticResiduosityHard`.
* `hasCommBound_gmMatrixCPIR_blum`, `hasCommBound_gmMatrixCPIR_textbook`,
  `gmMatrixWireBound_lt_sq`, `gmMatrixWireBound_lt_itpir_communication`: explicit
  `O(B (r + c))` full framed wire-length bounds for `gmMatrixCPIR`, strictly sublinear (`< r * r`)
  for `r ≥ 8 * B + 4` and strictly below every single-server IT-PIR scheme on `Fin r × Fin r`.
* `length_flattenAnswer`, `unflattenAnswer_flattenAnswer`, `gmRecReconstruct_gmRecAnswer`:
  exact `L ^ d` answer length, serialization round-trip, and inductive algebraic correctness of
  the `d`-dimensional recursive protocol.
* `isCorrect_gmRecursiveCPIR_keyGen`, `isCorrect_gmRecursiveCPIR_blum`,
  `isStatCorrect_gmRecursiveCPIR_textbook`: perfect and `1 / 2 ^ n`-statistical correctness of
  `gmRecursiveCPIR`.
* `isCompPrivate_gmRecursiveCPIR_blum`, `isCompPrivate_gmRecursiveCPIR_textbook`,
  `isChosenIndexPrivate_gmRecursiveCPIR_blum`, `isChosenIndexPrivate_gmRecursiveCPIR_textbook`:
  query-level and adaptive chosen-index computational privacy of `gmRecursiveCPIR` from
  `QuadraticResiduosityHard`.
* `hasCommBound_gmRecursiveCPIR_blum`, `hasCommBound_gmRecursiveCPIR_textbook`,
  `gmRecursiveWireBound_lt_pow`, `exists_gmRecursiveWireBound_lt`,
  `gmRecursiveWireBound_lt_itpir_communication`: explicit `O(d s B + (2 B) ^ d)` full framed
  wire-length bounds for `gmRecursiveCPIR`, strictly sublinear (`< s ^ d`) for every `d ≥ 2` and
  sufficiently large `s`, and strictly below every single-server IT-PIR scheme on `Fin d → Fin s`.

## Scope and modeling boundaries

* **Efficiency vs. security**: Mirroring upstream `Cslib.Crypto.Protocols.PIR.Scheme`,
  `SingleServerCPIR` (and hence `gmMatrixCPIR` and `gmRecursiveCPIR`) does not bundle
  client/server polynomial-time efficiency certificates for `query`, `answer`, or `reconstruct`.
  Computational privacy (`IsCompPrivate` and `IsChosenIndexPrivate`) holds against uniform
  strict-PPT adversaries, and all wire functions are explicit bitstring algorithms.
* **Fixed database shape vs. security parameter**: The database dimensions `(r, c)` and `(d, s)`
  are fixed outside the security parameter `n : ℕ`. Under `hsize : n ≤ d.p.size ∧ n ≤ d.q.size`,
  `sizeBound n` grows with `n`, so strict sublinearity and IT-PIR separation hold pointwise at any
  target security parameter `n₀` once database dimensions exceed the explicit threshold
  (`r ≥ 8 * B + 4` for 2D matrix, `(12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)` for
  `d`-dimensional recursive).

## References

* E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*, Proceedings of the 38th Annual Symposium on
  Foundations of Computer Science (FOCS 1997), pp. 364–373, doi:10.1109/SFCS.1997.646125,
  Zbl 8202945.
* S. Goldwasser and S. Micali, *Probabilistic encryption*, Journal of Computer and System
  Sciences 28(2) (1984), 270–299, doi:10.1016/0022-0000(84)90070-9, Zbl 0563.94013.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ComputationalPIR

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Part A: Homomorphic XOR Dot-Product Core -/

/-- Plaintext Boolean inner product (XOR of pairwise ANDs) of two bit lists. -/
@[expose] def boolDot : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | b :: bs, e :: es => (b && e) ^^ boolDot bs es

/-- Homomorphic XOR dot product of a plaintext bit list `bits` against a list of
Goldwasser–Micali ciphertexts `cts` modulo `N`, multiplying those `cts[j]` with `bits[j] = true`
starting from `1 % N`. -/
@[expose] def gmHomDotNat (N : ℕ) : List Bool → List ℕ → ℕ
  | [], _ => 1 % N
  | _, [] => 1 % N
  | b :: bs, c :: cs =>
    let rest := gmHomDotNat N bs cs
    if b then GoldwasserMicali.mulCiphertextsNat N c rest else rest

/-- Every output of `gmHomDotNat N` is strictly less than `N` whenever `0 < N`. -/
theorem gmHomDotNat_lt {N : ℕ} (hN : 0 < N) (bits : List Bool) (cts : List ℕ) :
    gmHomDotNat N bits cts < N := by
  induction bits generalizing cts with
  | nil => exact Nat.mod_lt 1 hN
  | cons b bs ih =>
    cases cts with
    | nil => exact Nat.mod_lt 1 hN
    | cons c cs =>
      simp only [gmHomDotNat]
      cases b
      · exact ih cs
      · exact Nat.mod_lt _ hN

private theorem ciphertext_false_one {N : ℕ} (hN : N ≠ 0) (z : ℕ) :
    GoldwasserMicali.ciphertext N z false 1 = 1 % N := by
  simp [GoldwasserMicali.ciphertext, powMod_of_ne_zero hN]

/-- **Homomorphic XOR dot-product invariant**: under a valid `KeyDesc` `k`, if `cts` encrypts the
bit list `es` entrywise with coprime randomness, then `gmHomDotNat k.modulus bits cts` is a valid
Goldwasser–Micali encryption of `boolDot bits es` with coprime randomness. -/
theorem gmHomDotNat_eq_ciphertext (k : GoldwasserMicali.KeyDesc) (bits es : List Bool)
    (cts : List ℕ) (hlen : cts.length = es.length)
    (hcts : ∀ (j : ℕ) (hj : j < es.length),
      ∃ r : ℕ, r.Coprime k.modulus ∧
        cts[j]'(hlen.symm ▸ hj) = GoldwasserMicali.ciphertext k.modulus k.z es[j] r) :
    ∃ rF : ℕ, rF.Coprime k.modulus ∧
      gmHomDotNat k.modulus bits cts =
        GoldwasserMicali.ciphertext k.modulus k.z (boolDot bits es) rF := by
  have hN : k.modulus ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one k.one_lt_modulus)
  induction es generalizing bits cts with
  | nil =>
    cases cts with
    | nil =>
      refine ⟨1, Nat.coprime_one_left _, ?_⟩
      cases bits <;> simp [gmHomDotNat, boolDot, ciphertext_false_one hN]
    | cons _ _ => simp at hlen
  | cons e es' ih =>
    cases cts with
    | nil => simp at hlen
    | cons c cs =>
      cases bits with
      | nil =>
        exact ⟨1, Nat.coprime_one_left _, by simp [gmHomDotNat, boolDot, ciphertext_false_one hN]⟩
      | cons b bs =>
        have hlen' : cs.length = es'.length := by simpa using hlen
        have hcts' : ∀ (j : ℕ) (hj : j < es'.length),
            ∃ r : ℕ, r.Coprime k.modulus ∧
              cs[j]'(hlen'.symm ▸ hj) = GoldwasserMicali.ciphertext k.modulus k.z es'[j] r := by
          intro j hj
          simpa using hcts (j + 1) (Nat.succ_lt_succ hj)
        obtain ⟨rRest, hrRest, hrest⟩ := ih bs cs hlen' hcts'
        obtain ⟨r0, hr0, hc0⟩ := hcts 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at hc0
        cases b with
        | false =>
          refine ⟨rRest, hrRest, ?_⟩
          simpa [gmHomDotNat, boolDot] using hrest
        | true =>
          let zFactor := if e && boolDot bs es' then k.z else 1
          refine ⟨zFactor * r0 * rRest, ?_, ?_⟩
          · have hzF : zFactor.Coprime k.modulus := by
              dsimp only [zFactor]
              split_ifs
              · exact k.coprime_z
              · exact Nat.coprime_one_left _
            exact (hzF.mul_left hr0).mul_left hrRest
          · simp only [gmHomDotNat, boolDot, Bool.true_and, hc0, hrest]
            exact GoldwasserMicali.mulCiphertextsNat_ciphertext hN k.z e (boolDot bs es') r0 rRest

private theorem boolDot_replicate_false (bits : List Bool) (n : ℕ) :
    boolDot bits (List.replicate n false) = false := by
  induction n generalizing bits with
  | zero => cases bits <;> rfl
  | succ n ih =>
    cases bits with
    | nil => rfl
    | cons b bs => simp [List.replicate_succ, boolDot, ih]

private theorem oneHotBits_succ_zero (c : ℕ) :
    oneHotBits (c + 1) 0 = true :: List.replicate c false := by
  apply List.ext_getElem
  · simp
  · intro j hj _
    rw [getElem_oneHotBits]
    cases j with
    | zero => simp
    | succ j' => simp

private theorem oneHotBits_succ_succ (c : ℕ) (j : Fin c) :
    oneHotBits (c + 1) j.succ = false :: oneHotBits c j := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    rw [getElem_oneHotBits]
    cases i with
    | zero => simp
    | succ i' => simp [getElem_oneHotBits]

/-- Plaintext Boolean inner product against a one-hot vector selects entry `j`. -/
theorem boolDot_oneHotBits {c : ℕ} {bits : List Bool} (hbits : bits.length = c) (j : Fin c) :
    boolDot bits (oneHotBits c j) = bits[j.val]'(hbits.symm ▸ j.isLt) := by
  induction c generalizing bits with
  | zero => exact j.elim0
  | succ c ih =>
    cases bits with
    | nil => simp at hbits
    | cons b bs =>
      have hbs : bs.length = c := by simpa using hbits
      refine Fin.cases ?_ ?_ j
      · simp [oneHotBits_succ_zero, boolDot, boolDot_replicate_false]
      · intro j'
        simp [oneHotBits_succ_succ, boolDot, ih hbs j']

/-- **Homomorphic selection via one-hot Goldwasser–Micali query**: decrypting
`gmHomDotNat k.modulus bits cts` recovers `bits[j]` whenever `cts` encrypts `oneHotBits c j`
under `k`. -/
theorem decryptNat_gmHomDotNat_oneHot (k : GoldwasserMicali.KeyDesc) {c : ℕ}
    {bits : List Bool} (hbits : bits.length = c) (j : Fin c) {cts : List ℕ}
    (hlen : cts.length = c)
    (hcts : ∀ (idx : ℕ) (hidx : idx < c),
      ∃ r : ℕ, r.Coprime k.modulus ∧
        cts[idx]'(hlen.symm ▸ hidx) =
          GoldwasserMicali.ciphertext k.modulus k.z
            ((oneHotBits c j)[idx]'(by simp [hidx])) r) :
    GoldwasserMicali.decryptNat k.p k.q (gmHomDotNat k.modulus bits cts) =
      bits[j.val]'(hbits.symm ▸ j.isLt) := by
  have hlen' : cts.length = (oneHotBits c j).length := by simp [hlen]
  have hcts' : ∀ (idx : ℕ) (hidx : idx < (oneHotBits c j).length),
      ∃ r : ℕ, r.Coprime k.modulus ∧
        cts[idx]'(hlen'.symm ▸ hidx) =
          GoldwasserMicali.ciphertext k.modulus k.z (oneHotBits c j)[idx] r := by
    intro idx hidx
    exact hcts idx (by simpa using hidx)
  obtain ⟨rF, hrF, heq⟩ := gmHomDotNat_eq_ciphertext k bits (oneHotBits c j) cts hlen' hcts'
  rw [heq, k.decryptNat_ciphertext hrF, boolDot_oneHotBits hbits j]

/-! #### Internal Support & Framing Helpers -/

private theorem forall₂_getElem {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    R l₁[i] l₂[i] := by
  induction h generalizing i with
  | nil => simp at h₁
  | cons hr _ ih =>
    cases i with
    | zero => exact hr
    | succ i' => exact ih i' (by simpa using h₁) (by simpa using h₂)

private theorem pmf_eq_pure_of_support {α : Type*} {p : PMF α} {a : α}
    (h : ∀ b ∈ p.support, b = a) : p = PMF.pure a := by
  have hzero : ∀ b, b ≠ a → p b = 0 := by
    intro b hb
    rw [PMF.apply_eq_zero_iff]
    exact fun hm => hb (h b hm)
  have hone : p a = 1 := by
    have hsum := p.tsum_coe
    rw [tsum_eq_single a hzero] at hsum
    exact hsum
  ext b
  by_cases hb : b = a
  · subst hb; simp [hone]
  · simp [hzero b hb, hb]

private theorem support_encryptWord_spec {n N z : ℕ} {es : List Bool} {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encPair encNat encNat (N, z)) es)).support) :
    ∃ ctList : List (List Bool),
      ct = encList encBits ctList ∧
      List.Forall₂
        (fun b w => ∃ r : ℕ, r.Coprime N ∧ w = encNat (GoldwasserMicali.ciphertext N z b r))
        es ctList := by
  simp only [GoldwasserMicali.encryptWord, GoldwasserMicali.encryptBits] at hct
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hct
  obtain ⟨ctList, hctList, rfl⟩ := hct
  refine ⟨ctList, rfl, ?_⟩
  rw [ProbComp.mem_support_mapM_iff] at hctList
  exact hctList.imp fun _ _ h => GoldwasserMicali.exists_of_mem_support_encrypt rfl h

private theorem length_encList_bits_le {l : List (List Bool)} {M : ℕ}
    (hl : ∀ w ∈ l, w.length ≤ M) :
    (encList encBits l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    have hw : w.length ≤ M := hl w (List.mem_cons_self ..)
    have hws : (encList encBits ws).length ≤ ws.length * (2 * M + 1) :=
      ih fun u hu => hl u (List.mem_cons_of_mem w hu)
    simp only [encList_cons, encBits_apply, List.length_append, length_frame, List.length_cons,
      Nat.add_mul, one_mul]
    omega

private theorem length_encNat_lt_two_pow {c K : ℕ} (hc : c < 2 ^ K) :
    (encNat c).length ≤ K := by
  rw [encNat_apply, Nat.size_eq_bits_len c]
  exact Nat.size_le.mpr hc

private theorem mul_lt_two_pow_double {p q B : ℕ} (hp : p.size ≤ B) (hq : q.size ≤ B) :
    p * q < 2 ^ (2 * B) := by
  calc p * q < 2 ^ B * 2 ^ B := Nat.mul_lt_mul'' (Nat.size_le.mp hp) (Nat.size_le.mp hq)
    _ = 2 ^ (2 * B) := by rw [two_mul, pow_add]

private theorem eval_run_eq_pure_of_keyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp GoldwasserMicali.KeyDesc} {encode : ι → List Bool}
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.keyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encPair encBits encBits (keys.1, ct)))
    (hdet : ∀ n x i (k : GoldwasserMicali.KeyDesc) {ct : List Bool},
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encPair encNat encNat (k.modulus, k.z))
          (encode i))).support →
      P.reconstruct n i (encPair encNat encNat (k.p, k.q))
        (P.answer n x (encPair encBits encBits (encPair encNat encNat (k.modulus, k.z), ct))) =
        x i) :
    P.IsCorrect := by
  intro n x i
  apply pmf_eq_pure_of_support
  intro b hb
  simp only [SingleServerCPIR.run, hquery] at hb
  supp_cases hb with ⟨rq, hrq, rfl⟩
  obtain ⟨keys, hkeys, ct, hct, rfl⟩ := hrq
  obtain ⟨k, hkeq⟩ := GoldwasserMicali.exists_of_mem_support_keyGen hkeys
  rw [hkeq] at hct ⊢
  exact hdet n x i k hct

private theorem eval_run_eq_pure_of_blumKeyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp ModulusDesc} {encode : ι → List Bool}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.blumKeyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encPair encBits encBits (keys.1, ct)))
    (hdet : ∀ n x i (k : GoldwasserMicali.KeyDesc) {ct : List Bool},
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encPair encNat encNat (k.modulus, k.z))
          (encode i))).support →
      P.reconstruct n i (encPair encNat encNat (k.p, k.q))
        (P.answer n x (encPair encBits encBits (encPair encNat encNat (k.modulus, k.z), ct))) =
        x i) :
    P.IsCorrect := by
  intro n x i
  apply pmf_eq_pure_of_support
  intro b hb
  simp only [SingleServerCPIR.run, hquery] at hb
  supp_cases hb with ⟨rq, hrq, rfl⟩
  obtain ⟨keys, hkeys, ct, hct, rfl⟩ := hrq
  supp_cases hkeys [GoldwasserMicali.blumKeyGen] with ⟨d, hd, rfl⟩
  let k := GoldwasserMicali.KeyDesc.ofBlum d (hblum n d hd)
  exact hdet n x i k hct

private theorem isStatCorrect_of_textbookKeyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp ModulusDesc} {encode : ι → List Bool}
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.textbookKeyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encPair encBits encBits (keys.1, ct)))
    (hdet : ∀ n x i (k : GoldwasserMicali.KeyDesc) {ct : List Bool},
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encPair encNat encNat (k.modulus, k.z))
          (encode i))).support →
      P.reconstruct n i (encPair encNat encNat (k.p, k.q))
        (P.answer n x (encPair encBits encBits (encPair encNat encNat (k.modulus, k.z), ct))) =
        x i) :
    P.IsStatCorrect (fun n => 1 / 2 ^ n) := by
  intro n x i
  have hrun : ProbComp.eval (P.run n x i) =
      ProbComp.eval (do
        let keys ← GoldwasserMicali.textbookKeyGen gen n
        let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
        return P.reconstruct n i keys.2
          (P.answer n x (encPair encBits encBits (keys.1, ct)))) := by
    simp [SingleServerCPIR.run, hquery, ProbComp.eval_bind]
  rw [hrun, ProbComp.eval_bind, closeTo_pure_iff]
  let bad : Set (List Bool × List Bool) :=
    {keys | ¬ ∃ k : GoldwasserMicali.KeyDesc,
      keys = (encPair encNat encNat (k.modulus, k.z), encPair encNat encNat (k.p, k.q))}
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add
    (ProbComp.eval (GoldwasserMicali.textbookKeyGen gen n))
    (fun keys => ProbComp.eval (do
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return P.reconstruct n i keys.2
        (P.answer n x (encPair encBits encBits (keys.1, ct)))))
    bad {x i}ᶜ 0 ?_).trans ?_
  · intro keys _ hnotbad
    have hgood : ∃ k : GoldwasserMicali.KeyDesc,
        keys = (encPair encNat encNat (k.modulus, k.z), encPair encNat encNat (k.p, k.q)) :=
      not_not.mp hnotbad
    obtain ⟨k, hkeq⟩ := hgood
    obtain ⟨hpk, hsk⟩ := Prod.ext_iff.mp hkeq
    rw [nonpos_iff_eq_zero, PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
    intro out
    by_cases hm : out ∈ ({x i}ᶜ : Set Bool)
    · rw [Set.indicator_of_mem hm, PMF.apply_eq_zero_iff]
      intro hout
      rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hout
      obtain ⟨ct, hct, hout_eq⟩ := hout
      rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hout_eq
      rw [hpk] at hct
      exact hm (by rw [hout_eq, hsk, hpk, hdet n x i k hct]; rfl)
    · exact Set.indicator_of_notMem hm _
  · rw [add_zero]
    exact GoldwasserMicali.toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le gen n

/-! ### Part B: Kushilevitz–Ostrovsky Section 3.1 — 2D Matrix Single-Server cPIR -/

/-- Extract row `a` of an `r × c` Boolean matrix `x` as a `List Bool` of length `c`. -/
@[expose] def matrixRowBits {r c : ℕ} (x : Fin r × Fin c → Bool) (a : Fin r) : List Bool :=
  List.ofFn (fun j : Fin c => x (a, j))

/-- **Kushilevitz–Ostrovsky 2D matrix single-server cPIR** (KO97, Section 3.1) over an `r × c`
Boolean database, parameterized by a Goldwasser–Micali key generator `keyGen`.
- `query n (_, j*)`: sample `(pk, sk) ← keyGen n`, encrypt `oneHotBits c j*` with
  `GoldwasserMicali.encryptWord`, and return `(sk, encPair encBits encBits (pk, ct))`.
- `answer _ x q`: unpack modulus `N` and `c` ciphertexts from `q`, evaluate `gmHomDotNat` on every
  row `a : Fin r`, and return the framed list of `r` ciphertexts.
- `reconstruct _ (i*, _) sk ans`: decrypt the `i*`-th answer ciphertext under `sk`. -/
@[expose] noncomputable def gmMatrixCPIR
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c : ℕ) :
    SingleServerCPIR (Fin r × Fin c) Bool where
  query n idx := do
    let keys ← keyGen n
    let ct ← GoldwasserMicali.encryptWord n keys.1 (oneHotBits c idx.2)
    return (keys.2, encPair encBits encBits (keys.1, ct))
  answer _ x q :=
    let N := ofBits (unframe (unframe q))
    let cts := (frames (dropFrame q)).map ofBits
    encList encBits (List.ofFn fun a : Fin r =>
      encNat (gmHomDotNat N (matrixRowBits x a) cts))
  reconstruct _ idx sk ans :=
    GoldwasserMicali.decrypt sk ((frames ans).getD idx.1.val [])

/-- Explicit wire-length bound for `gmMatrixCPIR` with prime bit-length cap `B`:
`(12 * B + 3) + (r + c) * (4 * B + 1)` bits (framed public key plus `c` upload and `r` download
framed ciphertexts). -/
@[expose] def gmMatrixWireBound (r c B : ℕ) : ℕ :=
  (12 * B + 3) + (r + c) * (4 * B + 1)

private theorem gmMatrixCPIR_reconstruct_answer_of_keyDesc
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c n : ℕ)
    (x : Fin r × Fin c → Bool) (idx : Fin r × Fin c) (k : GoldwasserMicali.KeyDesc)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encPair encNat encNat (k.modulus, k.z))
        (oneHotBits c idx.2))).support) :
    (gmMatrixCPIR keyGen r c).reconstruct n idx (encPair encNat encNat (k.p, k.q))
      ((gmMatrixCPIR keyGen r c).answer n x
        (encPair encBits encBits (encPair encNat encNat (k.modulus, k.z), ct))) = x idx := by
  obtain ⟨ctList, rfl, hfor⟩ := support_encryptWord_spec hct
  have hlen_list : ctList.length = c := by
    have := hfor.length_eq
    simpa using this.symm
  have hcts_len : ((frames (encList encBits ctList)).map ofBits).length = c := by
    simp [frames_encList, hlen_list]
  have hcts_enc : ∀ (j : ℕ) (hj : j < c),
      ∃ r : ℕ, r.Coprime k.modulus ∧
        ((frames (encList encBits ctList)).map ofBits)[j]'(by simpa [hcts_len] using hj) =
          GoldwasserMicali.ciphertext k.modulus k.z
            ((oneHotBits c idx.2)[j]'(by simp [hj])) r := by
    intro j hj
    have hj' : j < (oneHotBits c idx.2).length := by simp [hj]
    obtain ⟨r, hr, hct_j⟩ := forall₂_getElem hfor j hj' (by omega)
    refine ⟨r, hr, ?_⟩
    simp [frames_encList, hct_j]
  simp only [gmMatrixCPIR, unframe_encPair, dropFrame_encPair, encBits_apply, ofBits_encNat,
    frames_encList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn,
    idx.1.isLt, dite_true, Option.map_some, Option.getD_some, GoldwasserMicali.decrypt_encPair]
  have hrow_len : (matrixRowBits x idx.1).length = c := by simp [matrixRowBits]
  have hdec := decryptNat_gmHomDotNat_oneHot k hrow_len idx.2 hcts_len hcts_enc
  simpa [matrixRowBits, frames_encList] using hdec

/-- **Perfect correctness of `gmMatrixCPIR` under `GoldwasserMicali.keyGen`**. -/
theorem isCorrect_gmMatrixCPIR_keyGen (gen : ℕ → ProbComp GoldwasserMicali.KeyDesc) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.keyGen gen) r c).IsCorrect :=
  eval_run_eq_pure_of_keyGen (fun _ _ => rfl) fun n x idx k _ hct =>
    gmMatrixCPIR_reconstruct_answer_of_keyDesc _ r c n x idx k hct

/-- **Perfect correctness of `gmMatrixCPIR` under `GoldwasserMicali.blumKeyGen`** whenever `gen`
draws Blum moduli. -/
theorem isCorrect_gmMatrixCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c).IsCorrect :=
  eval_run_eq_pure_of_blumKeyGen hblum (fun _ _ => rfl) fun n x idx k _ hct =>
    gmMatrixCPIR_reconstruct_answer_of_keyDesc _ r c n x idx k hct

/-- **`1 / 2 ^ n`-statistical correctness of `gmMatrixCPIR` under
`GoldwasserMicali.textbookKeyGen`** (no Blum restriction required). -/
theorem isStatCorrect_gmMatrixCPIR_textbook (gen : ℕ → ProbComp ModulusDesc) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c).IsStatCorrect
      (fun n => 1 / 2 ^ n) :=
  isStatCorrect_of_textbookKeyGen (fun _ _ => rfl) fun n x idx k _ hct =>
    gmMatrixCPIR_reconstruct_answer_of_keyDesc _ r c n x idx k hct

private theorem eval_serverQuery_gmMatrixCPIR
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c n : ℕ) (idx : Fin r × Fin c) :
    ProbComp.eval ((gmMatrixCPIR keyGen r c).serverQuery n idx) =
      ProbComp.eval (pkCiphertextQuery keyGen GoldwasserMicali.encryptWord
        (fun _ => oneHotBits c idx.2) n) := by
  simp [SingleServerCPIR.serverQuery, gmMatrixCPIR, pkCiphertextQuery,
    ProbComp.eval_map, ProbComp.eval_bind]

/-- **Computational privacy of `gmMatrixCPIR` under `blumKeyGen`** (KO97, Section 3.1): follows
from quadratic residuosity hardness (`QuadraticResiduosityHard`) on Blum moduli with `n`-bit
polynomially bounded primes. -/
theorem isCompPrivate_gmMatrixCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c).IsCompPrivate := by
  intro i₀ i₁
  have hIND := GoldwasserMicali.wordINDCPA_blumGoldwasserMicali hbound hblum hsize hupper hQR
  have hpriv := wordINDCPA_pkCiphertextQuery_const_indistinguishable hIND
    (m₀ := oneHotBits c i₀.2) (m₁ := oneHotBits c i₁.2) (by simp)
  simpa only [eval_serverQuery_gmMatrixCPIR] using hpriv

/-- **Computational privacy of `gmMatrixCPIR` under `textbookKeyGen`** (KO97, Section 3.1):
follows from `QuadraticResiduosityHard` without any Blum restriction. -/
theorem isCompPrivate_gmMatrixCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c).IsCompPrivate := by
  intro i₀ i₁
  have hIND := GoldwasserMicali.wordINDCPA_textbookGoldwasserMicali hbound hsize hupper hQR
  have hpriv := wordINDCPA_pkCiphertextQuery_const_indistinguishable hIND
    (m₀ := oneHotBits c i₀.2) (m₁ := oneHotBits c i₁.2) (by simp)
  simpa only [eval_serverQuery_gmMatrixCPIR] using hpriv

/-- **Adaptive chosen-index computational privacy of `gmMatrixCPIR` under `blumKeyGen`**: holds
for any index encoding `encIdx : (Fin r × Fin c) ↪ List Bool` under `QuadraticResiduosityHard`. -/
theorem isChosenIndexPrivate_gmMatrixCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (r c : ℕ)
    (encIdx : (Fin r × Fin c) ↪ List Bool) :
    (gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c).IsChosenIndexPrivate encIdx :=
  wordINDCPA_chosenIndexPrivate_of_finite encIdx
    (GoldwasserMicali.wordINDCPA_blumGoldwasserMicali hbound hblum hsize hupper hQR)
    (fun _ _ => by simp)
    (eval_serverQuery_gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c)

/-- **Adaptive chosen-index computational privacy of `gmMatrixCPIR` under `textbookKeyGen`**:
holds for any index encoding `encIdx : (Fin r × Fin c) ↪ List Bool` under
`QuadraticResiduosityHard` without any Blum restriction. -/
theorem isChosenIndexPrivate_gmMatrixCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (r c : ℕ)
    (encIdx : (Fin r × Fin c) ↪ List Bool) :
    (gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c).IsChosenIndexPrivate encIdx :=
  wordINDCPA_chosenIndexPrivate_of_finite encIdx
    (GoldwasserMicali.wordINDCPA_textbookGoldwasserMicali hbound hsize hupper hQR)
    (fun _ _ => by simp)
    (eval_serverQuery_gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c)

private theorem gmMatrixCPIR_wire_le_of_pk
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c n B N z : ℕ)
    (hN_pos : 0 < N) (hN_lt : N < 2 ^ (2 * B))
    (hpk_len : (encPair encNat encNat (N, z)).length ≤ 6 * B + 1)
    (x : Fin r × Fin c → Bool) (idx : Fin r × Fin c) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encPair encNat encNat (N, z))
        (oneHotBits c idx.2))).support) :
    let q := encPair encBits encBits (encPair encNat encNat (N, z), ct)
    q.length + ((gmMatrixCPIR keyGen r c).answer n x q).length ≤ gmMatrixWireBound r c B := by
  obtain ⟨ctList, rfl, hfor⟩ := support_encryptWord_spec hct
  have hmul4 : 2 * (2 * B) + 1 = 4 * B + 1 := by omega
  have hct_len : (encList encBits ctList).length ≤ c * (4 * B + 1) := by
    have hlen_c : ctList.length = c := by simpa using hfor.length_eq.symm
    have hmem : ∀ w ∈ ctList, w.length ≤ 2 * B := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨r, _, hweq⟩ :=
        forall₂_getElem hfor j (by rw [length_oneHotBits, ← hlen_c]; exact hj) hj
      rw [hweq]
      exact length_encNat_lt_two_pow (lt_trans (Nat.mod_lt _ hN_pos) hN_lt)
    simpa [hlen_c, hmul4] using length_encList_bits_le hmem
  have hans_len :
      ((gmMatrixCPIR keyGen r c).answer n x
        (encPair encBits encBits (encPair encNat encNat (N, z), encList encBits ctList))).length ≤
        r * (4 * B + 1) := by
    simp only [gmMatrixCPIR, unframe_encPair, dropFrame_encPair, encBits_apply, ofBits_encNat]
    have hmem : ∀ w ∈ List.ofFn (fun a : Fin r =>
        encNat (gmHomDotNat N (matrixRowBits x a)
          ((frames (encList encBits ctList)).map ofBits))),
        w.length ≤ 2 * B := by
      intro w hw
      rw [List.mem_ofFn] at hw
      obtain ⟨a, rfl⟩ := hw
      exact length_encNat_lt_two_pow (lt_trans (gmHomDotNat_lt hN_pos _ _) hN_lt)
    simpa [List.length_ofFn, hmul4] using length_encList_bits_le hmem
  have hq_len :
      (encPair encBits encBits (encPair encNat encNat (N, z), encList encBits ctList)).length =
        2 * (encPair encNat encNat (N, z)).length + 1 + (encList encBits ctList).length := by
    simp only [encPair_apply, encBits_apply, List.length_append, length_frame]
  dsimp only
  rw [hq_len, gmMatrixWireBound]
  have hadd : (r + c) * (4 * B + 1) = r * (4 * B + 1) + c * (4 * B + 1) := Nat.add_mul ..
  omega

/-- **Explicit wire-length communication bound for `gmMatrixCPIR` under `blumKeyGen`**: when prime
sizes are at most `sizeBound n`, total query plus answer wire length is at most
`gmMatrixWireBound r c (sizeBound n) = (12 * B + 3) + (r + c) * (4 * B + 1)`. -/
theorem hasCommBound_gmMatrixCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c).HasCommBound
      (fun n => gmMatrixWireBound r c (sizeBound n)) := by
  intro n x idx sk q hsupp
  simp only [gmMatrixCPIR] at hsupp
  supp_cases hsupp with ⟨keys, hkeys, hct_bind⟩
  obtain ⟨ct, hct, rfl, rfl⟩ := hct_bind
  supp_cases hkeys [GoldwasserMicali.blumKeyGen] with ⟨d, hd, rfl⟩
  obtain ⟨hp, hq⟩ := hupper n d hd
  have hN_pos : 0 < d.p * d.q := lt_trans Nat.zero_lt_one d.one_lt_mul
  have hN_lt : d.p * d.q < 2 ^ (2 * sizeBound n) := mul_lt_two_pow_double hp hq
  have hpk : (GoldwasserMicali.blumPublicKey (d.p * d.q)).length ≤ 6 * sizeBound n + 1 :=
    GoldwasserMicali.length_blumPublicKey_le hp hq
  exact gmMatrixCPIR_wire_le_of_pk _ r c n (sizeBound n) (d.p * d.q) (d.p * d.q - 1)
    hN_pos hN_lt hpk x idx hct

/-- **Explicit wire-length communication bound for `gmMatrixCPIR` under `textbookKeyGen`**: holds
for every supported transcript whenever prime sizes are at most `sizeBound n`. -/
theorem hasCommBound_gmMatrixCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c).HasCommBound
      (fun n => gmMatrixWireBound r c (sizeBound n)) := by
  intro n x idx sk q hsupp
  simp only [gmMatrixCPIR] at hsupp
  supp_cases hsupp with ⟨keys, hkeys, hct_bind⟩
  obtain ⟨ct, hct, rfl, rfl⟩ := hct_bind
  obtain ⟨d, hd, z_p, z_q, hkeq⟩ := GoldwasserMicali.exists_of_mem_support_textbookKeyGen hkeys
  rw [hkeq] at hct ⊢
  obtain ⟨hp, hq⟩ := hupper n d hd
  have hN_pos : 0 < d.p * d.q := lt_trans Nat.zero_lt_one d.one_lt_mul
  have hN_lt : d.p * d.q < 2 ^ (2 * sizeBound n) := mul_lt_two_pow_double hp hq
  have hp_pos : 0 < d.p := lt_trans Nat.zero_lt_two d.two_lt_p
  have hq_pos : 0 < d.q := lt_trans Nat.zero_lt_two d.two_lt_q
  have hpk : (GoldwasserMicali.textbookPublicKey d.p d.q z_p z_q).length ≤ 6 * sizeBound n + 1 :=
    GoldwasserMicali.length_textbookPublicKey_le hp_pos hq_pos hp hq z_p z_q
  exact gmMatrixCPIR_wire_le_of_pk _ r c n (sizeBound n) (d.p * d.q)
    (crtCombine d.p d.q (z_p % d.p) z_q (BinaryGcd.modInv d.p d.q))
    hN_pos hN_lt hpk x idx hct

/-- **Sublinearity of 2D matrix wire communication**: for any prime bit-length cap `B` and square
matrix side `r ≥ 8 * B + 4`, total wire communication `gmMatrixWireBound r r B` is strictly less
than the database size `r * r`. -/
theorem gmMatrixWireBound_lt_sq {r B : ℕ} (hr : 8 * B + 4 ≤ r) :
    gmMatrixWireBound r r B < r * r := by
  simp only [gmMatrixWireBound]
  nlinarith

/-- **Concrete framed wire-bound IT-PIR vs. cPIR separation (2D GM matrix)**: for any prime
bit-length cap `B` and square matrix side `r ≥ 8 * B + 4`, the full framed wire bound
`gmMatrixWireBound r r B` (including ephemeral public key, `r` upload ciphertexts, and `r`
download ciphertexts) of `gmMatrixCPIR` is strictly less than `Protocols.PIR.communication S Q A`
for every perfectly correct and perfectly private single-server IT-PIR scheme on `Fin r × Fin r`.
-/
theorem gmMatrixWireBound_lt_itpir_communication {r B : ℕ} {S R Q A : Type}
    [Fintype S] [Unique S] [Fintype Q] [Fintype A]
    {P : Protocols.PIR.Scheme (Fin r × Fin r) S R Q A}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate) (hr : 8 * B + 4 ≤ r) :
    gmMatrixWireBound r r B < Protocols.PIR.communication S Q A := by
  have hcard : Fintype.card (Fin r × Fin r) = r * r := by
    simp [Fintype.card_prod, Fintype.card_fin]
  exact (gmMatrixWireBound_lt_sq hr).trans_le (hcard ▸ P.card_le_communication hcorr hpriv)

/-! ### Part C: Kushilevitz–Ostrovsky Section 3.2 — `d`-Dimensional Recursive cPIR -/

/-- Inductive server answer computation for Kushilevitz–Ostrovsky `d`-dimensional recursive cPIR
over an `s ^ d`-bit hypercube database `x : (Fin d → Fin s) → Bool`, modulus `N`, ciphertext
bit-width `L`, and per-coordinate encrypted indicator lists `q : Fin d → List ℕ`. -/
@[expose] def gmRecAnswer (N L s : ℕ) :
    (d : ℕ) → ((Fin d → Fin s) → Bool) → (Fin d → List ℕ) → ((Fin d → Fin L) → Bool)
  | 0, x, _ => fun _ => x Fin.elim0
  | d + 1, x, q =>
    let ct : (Fin d → Fin s) → ℕ :=
      fun tail => gmHomDotNat N (List.ofFn fun j : Fin s => x (Fin.cons j tail)) (q 0)
    let recAns : Fin L → (Fin d → Fin L) → Bool :=
      fun ℓ => gmRecAnswer N L s d (fun tail => natToBits L (ct tail) ℓ) (Fin.tail q)
    fun f => recAns (f 0) (Fin.tail f)

/-- Inductive client reconstruction for Kushilevitz–Ostrovsky `d`-dimensional recursive cPIR using
secret primes `(p, q)` and ciphertext bit-width `L`. -/
@[expose] def gmRecReconstruct (p q L : ℕ) :
    (d : ℕ) → ((Fin d → Fin L) → Bool) → Bool
  | 0, ans => ans Fin.elim0
  | d + 1, ans =>
    GoldwasserMicali.decryptNat p q
      (bitsToNat L fun ℓ : Fin L =>
        gmRecReconstruct p q L d (fun g => ans (Fin.cons ℓ g)))

/-- Serialize a `d`-dimensional answer function `(Fin d → Fin L) → Bool` into a raw bit string of
exact length `L ^ d` (zero framing overhead). -/
@[expose] def flattenAnswer (L : ℕ) : (d : ℕ) → ((Fin d → Fin L) → Bool) → List Bool
  | 0, f => [f Fin.elim0]
  | d + 1, f =>
    (List.finRange L).flatMap (fun ℓ => flattenAnswer L d (fun g => f (Fin.cons ℓ g)))

/-- Deserialize a raw bit string of length `L ^ d` back into `(Fin d → Fin L) → Bool`. -/
@[expose] def unflattenAnswer (L : ℕ) : (d : ℕ) → List Bool → (Fin d → Fin L) → Bool
  | 0, bs, _ => bs.headD false
  | d + 1, bs, f =>
    unflattenAnswer L d ((bs.drop ((f 0).val * L ^ d)).take (L ^ d)) (Fin.tail f)

/-- `flattenAnswer L d f` has exact length `L ^ d`. -/
@[simp] theorem length_flattenAnswer (L : ℕ) :
    ∀ (d : ℕ) (f : (Fin d → Fin L) → Bool), (flattenAnswer L d f).length = L ^ d
  | 0, _ => by simp [flattenAnswer]
  | d + 1, f => by
    simp only [flattenAnswer, List.length_flatMap, length_flattenAnswer L d,
      List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
    rw [pow_succ']

private theorem take_drop_flatMap_finRange {α : Type*} {L k : ℕ}
    (g : Fin L → List α) (hlen : ∀ i : Fin L, (g i).length = k) (i : Fin L) :
    (((List.finRange L).flatMap g).drop (i.val * k)).take k = g i := by
  induction L with
  | zero => exact i.elim0
  | succ L ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, zero_mul, List.drop_zero]
      exact List.take_left' (hlen 0)
    · intro j
      have hmul : j.succ.val * k = (g 0).length + j.val * k := by
        rw [hlen 0, Fin.val_succ, Nat.add_mul, one_mul, Nat.add_comm]
      rw [hmul, ← List.drop_drop, List.drop_left' rfl]
      exact ih (fun m => g m.succ) (fun m => hlen m.succ) j

/-- Exact round-trip serialization: `unflattenAnswer L d (flattenAnswer L d f) = f`. -/
@[simp] theorem unflattenAnswer_flattenAnswer (L : ℕ) :
    ∀ (d : ℕ) (f : (Fin d → Fin L) → Bool),
      unflattenAnswer L d (flattenAnswer L d f) = f
  | 0, f => by
    funext x
    simp [unflattenAnswer, flattenAnswer, Subsingleton.elim x Fin.elim0]
  | d + 1, f => by
    funext x
    simp only [unflattenAnswer, flattenAnswer]
    rw [take_drop_flatMap_finRange
      (fun ℓ => flattenAnswer L d (fun g => f (Fin.cons ℓ g)))
      (fun ℓ => length_flattenAnswer L d _) (x 0)]
    rw [unflattenAnswer_flattenAnswer L d]
    exact congrArg f (Fin.cons_self_tail x)

/-- **Inductive algebraic correctness of Kushilevitz–Ostrovsky `d`-dimensional recursive cPIR**:
for any valid `KeyDesc` `k` with `k.modulus ≤ 2 ^ L`, if each coordinate query `q m` encrypts
`oneHotBits s (idx m)` under `k`, then `gmRecReconstruct` recovers `x idx` from `gmRecAnswer`. -/
theorem gmRecReconstruct_gmRecAnswer (k : GoldwasserMicali.KeyDesc) {L s : ℕ}
    (hL : k.modulus ≤ 2 ^ L) :
    ∀ (d : ℕ) (x : (Fin d → Fin s) → Bool) (q : Fin d → List ℕ) (idx : Fin d → Fin s)
      (hq_len : ∀ m : Fin d, (q m).length = s),
      (∀ (m : Fin d) (j : ℕ) (hj : j < s),
        ∃ r : ℕ, r.Coprime k.modulus ∧
          (q m)[j]'(hq_len m ▸ hj) =
            GoldwasserMicali.ciphertext k.modulus k.z
              ((oneHotBits s (idx m))[j]'(by simp [hj])) r) →
      gmRecReconstruct k.p k.q L d (gmRecAnswer k.modulus L s d x q) = x idx
  | 0, x, _, idx, _, _ => by
    simp [gmRecReconstruct, gmRecAnswer, Subsingleton.elim idx Fin.elim0]
  | d + 1, x, q, idx, hq_len, hq_enc => by
    let ct : (Fin d → Fin s) → ℕ :=
      fun tail => gmHomDotNat k.modulus (List.ofFn fun j : Fin s => x (Fin.cons j tail)) (q 0)
    have hrec : ∀ ℓ : Fin L,
        gmRecReconstruct k.p k.q L d
          (fun g => gmRecAnswer k.modulus L s (d + 1) x q (Fin.cons ℓ g)) =
          natToBits L (ct (Fin.tail idx)) ℓ := by
      intro ℓ
      have harg : (fun g => gmRecAnswer k.modulus L s (d + 1) x q (Fin.cons ℓ g)) =
          gmRecAnswer k.modulus L s d (fun tail => natToBits L (ct tail) ℓ) (Fin.tail q) := by
        funext g
        simp [gmRecAnswer, ct]
      rw [harg]
      exact gmRecReconstruct_gmRecAnswer k hL d (fun tail => natToBits L (ct tail) ℓ)
        (Fin.tail q) (Fin.tail idx)
        (fun m => hq_len m.succ)
        (fun m j hj => hq_enc m.succ j hj)
    have hct_lt : ct (Fin.tail idx) < 2 ^ L :=
      lt_of_lt_of_le (gmHomDotNat_lt (lt_trans Nat.zero_lt_one k.one_lt_modulus) _ _) hL
    simp only [gmRecReconstruct, hrec, bitsToNat_natToBits hct_lt]
    have hbits_len : (List.ofFn fun j : Fin s => x (Fin.cons j (Fin.tail idx))).length = s :=
      List.length_ofFn
    have hdec := decryptNat_gmHomDotNat_oneHot k hbits_len (idx 0) (hq_len 0) (hq_enc 0)
    simpa [ct, Fin.cons_self_tail] using hdec

/-- **Kushilevitz–Ostrovsky `d`-dimensional recursive single-server cPIR** (KO97, Section 3.2)
over an `s ^ d`-bit hypercube database `x : (Fin d → Fin s) → Bool`, parameterized by a
Goldwasser–Micali key generator `keyGen`.
- `query n idx`: sample `(pk, sk) ← keyGen n`, encrypt `multiOneHotBits idx` (length `d * s`) via
  `GoldwasserMicali.encryptWord`, and return `(sk, encPair encBits encBits (pk, ct))`.
- `answer _ x q`: extract modulus `N`, set `L := N.size`, split the `d * s` ciphertexts into `d`
  blocks of length `s`, run `gmRecAnswer N L s d`, and flatten to `L ^ d` bits.
- `reconstruct _ _ sk ans`: extract `(p, q)` from `sk`, set `L := (p * q).size`, unflatten `ans`,
  and run `gmRecReconstruct p q L d`. -/
@[expose] noncomputable def gmRecursiveCPIR
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s : ℕ) :
    SingleServerCPIR (Fin d → Fin s) Bool where
  query n idx := do
    let keys ← keyGen n
    let ct ← GoldwasserMicali.encryptWord n keys.1 (multiOneHotBits idx)
    return (keys.2, encPair encBits encBits (keys.1, ct))
  answer _ x q :=
    let N := ofBits (unframe (unframe q))
    let L := N.size
    let cts := (frames (dropFrame q)).map ofBits
    let blocks : Fin d → List ℕ := fun m => (cts.drop (m.val * s)).take s
    flattenAnswer L d (gmRecAnswer N L s d x blocks)
  reconstruct _ _ sk ans :=
    let p := ofBits (unframe sk)
    let q := ofBits (dropFrame sk)
    let L := (p * q).size
    gmRecReconstruct p q L d (unflattenAnswer L d ans)

/-- Explicit wire-length bound for `gmRecursiveCPIR` with prime bit-length cap `B`:
`(12 * B + 3) + d * s * (4 * B + 1) + (2 * B) ^ d` bits (framed public key, `d * s` upload
ciphertexts, and `(2 * B) ^ d` raw download bits). -/
@[expose] def gmRecursiveWireBound (d s B : ℕ) : ℕ :=
  (12 * B + 3) + d * s * (4 * B + 1) + (2 * B) ^ d

private theorem gmRecursiveCPIR_reconstruct_answer_of_keyDesc
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s n : ℕ)
    (x : (Fin d → Fin s) → Bool) (idx : Fin d → Fin s) (k : GoldwasserMicali.KeyDesc)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encPair encNat encNat (k.modulus, k.z))
        (multiOneHotBits idx))).support) :
    (gmRecursiveCPIR keyGen d s).reconstruct n idx (encPair encNat encNat (k.p, k.q))
      ((gmRecursiveCPIR keyGen d s).answer n x
        (encPair encBits encBits (encPair encNat encNat (k.modulus, k.z), ct))) = x idx := by
  obtain ⟨ctList, rfl, hfor⟩ := support_encryptWord_spec hct
  let cts : List ℕ := (frames (encList encBits ctList)).map ofBits
  have hlen_list : ctList.length = d * s := by
    have := hfor.length_eq
    simpa using this.symm
  have hcts_len : cts.length = d * s := by
    simp [cts, frames_encList, hlen_list]
  have hblock_len : ∀ m : Fin d, ((cts.drop (m.val * s)).take s).length = s := by
    intro m
    have hmul : (m.val + 1) * s ≤ d * s := Nat.mul_le_mul_right s m.isLt
    have hmul' : m.val * s + s ≤ d * s := by simpa [Nat.add_mul, one_mul] using hmul
    simp only [List.length_take, List.length_drop, hcts_len]
    omega
  have hblock_enc : ∀ (m : Fin d) (j : ℕ) (hj : j < s),
      ∃ r : ℕ, r.Coprime k.modulus ∧
        ((cts.drop (m.val * s)).take s)[j]'(by rw [hblock_len m]; exact hj) =
          GoldwasserMicali.ciphertext k.modulus k.z
            ((oneHotBits s (idx m))[j]'(by simp [hj])) r := by
    intro m j hj
    have hmul : (m.val + 1) * s ≤ d * s := Nat.mul_le_mul_right s m.isLt
    have hpos_ds : m.val * s + j < d * s := by
      have : m.val * s + s ≤ d * s := by simpa [Nat.add_mul, one_mul] using hmul
      omega
    have hpos_m : m.val * s + j < (multiOneHotBits idx).length := by simp [hpos_ds]
    obtain ⟨r, hr, hct_pos⟩ := forall₂_getElem hfor (m.val * s + j) hpos_m (by omega)
    refine ⟨r, hr, ?_⟩
    have hbit : (multiOneHotBits idx)[m.val * s + j]'hpos_m =
        (oneHotBits s (idx m))[j]'(by simp [hj]) := by
      have h1 := getElem_multiOneHotBits idx m ⟨j, hj⟩ hpos_m
      rw [h1, getElem_oneHotBits]
      simp [Fin.ext_iff]
    rw [← hbit]
    simp [cts, frames_encList, hct_pos]
  have hL : k.modulus ≤ 2 ^ k.modulus.size := le_of_lt (Nat.size_le.mp le_rfl)
  have hN : ofBits (unframe (unframe (encPair encBits encBits
      (encPair encNat encNat (k.modulus, k.z), encList encBits ctList)))) = k.modulus := by
    simp only [unframe_encPair, encBits_apply, ofBits_encNat]
  have hp : ofBits (unframe (encPair encNat encNat (k.p, k.q))) = k.p := by
    simp only [unframe_encPair, ofBits_encNat]
  have hq : ofBits (dropFrame (encPair encNat encNat (k.p, k.q))) = k.q := by
    simp only [dropFrame_encPair, ofBits_encNat]
  have hcts_eq : (frames (dropFrame (encPair encBits encBits
      (encPair encNat encNat (k.modulus, k.z), encList encBits ctList)))).map ofBits = cts := by
    simp only [dropFrame_encPair, encBits_apply, cts]
  dsimp only [gmRecursiveCPIR]
  rw [hN, hp, hq, hcts_eq]
  change gmRecReconstruct k.p k.q k.modulus.size d
    (unflattenAnswer k.modulus.size d
      (flattenAnswer k.modulus.size d
        (gmRecAnswer k.modulus k.modulus.size s d x
          fun m => (cts.drop (m.val * s)).take s))) = x idx
  rw [unflattenAnswer_flattenAnswer]
  exact gmRecReconstruct_gmRecAnswer k hL d x
    (fun m => (cts.drop (m.val * s)).take s) idx hblock_len hblock_enc

/-- **Perfect correctness of `gmRecursiveCPIR` under `GoldwasserMicali.keyGen`**. -/
theorem isCorrect_gmRecursiveCPIR_keyGen (gen : ℕ → ProbComp GoldwasserMicali.KeyDesc)
    (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.keyGen gen) d s).IsCorrect :=
  eval_run_eq_pure_of_keyGen (fun _ _ => rfl) fun n x idx k _ hct =>
    gmRecursiveCPIR_reconstruct_answer_of_keyDesc _ d s n x idx k hct

/-- **Perfect correctness of `gmRecursiveCPIR` under `GoldwasserMicali.blumKeyGen`** whenever
`gen` draws Blum moduli. -/
theorem isCorrect_gmRecursiveCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s).IsCorrect :=
  eval_run_eq_pure_of_blumKeyGen hblum (fun _ _ => rfl) fun n x idx k _ hct =>
    gmRecursiveCPIR_reconstruct_answer_of_keyDesc _ d s n x idx k hct

/-- **`1 / 2 ^ n`-statistical correctness of `gmRecursiveCPIR` under
`GoldwasserMicali.textbookKeyGen`** (no Blum restriction required). -/
theorem isStatCorrect_gmRecursiveCPIR_textbook (gen : ℕ → ProbComp ModulusDesc) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s).IsStatCorrect
      (fun n => 1 / 2 ^ n) :=
  isStatCorrect_of_textbookKeyGen (fun _ _ => rfl) fun n x idx k _ hct =>
    gmRecursiveCPIR_reconstruct_answer_of_keyDesc _ d s n x idx k hct

private theorem eval_serverQuery_gmRecursiveCPIR
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s n : ℕ) (idx : Fin d → Fin s) :
    ProbComp.eval ((gmRecursiveCPIR keyGen d s).serverQuery n idx) =
      ProbComp.eval (pkCiphertextQuery keyGen GoldwasserMicali.encryptWord
        (fun _ => multiOneHotBits idx) n) := by
  simp [SingleServerCPIR.serverQuery, gmRecursiveCPIR, pkCiphertextQuery,
    ProbComp.eval_map, ProbComp.eval_bind]

/-- **Computational privacy of `gmRecursiveCPIR` under `blumKeyGen`** (KO97, Section 3.2):
follows from `QuadraticResiduosityHard` on Blum moduli with `n`-bit polynomially bounded
primes. -/
theorem isCompPrivate_gmRecursiveCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s).IsCompPrivate := by
  intro i₀ i₁
  have hIND := GoldwasserMicali.wordINDCPA_blumGoldwasserMicali hbound hblum hsize hupper hQR
  have hpriv := wordINDCPA_pkCiphertextQuery_const_indistinguishable hIND
    (m₀ := multiOneHotBits i₀) (m₁ := multiOneHotBits i₁) (by simp)
  simpa only [eval_serverQuery_gmRecursiveCPIR] using hpriv

/-- **Computational privacy of `gmRecursiveCPIR` under `textbookKeyGen`** (KO97, Section 3.2):
follows from `QuadraticResiduosityHard` without any Blum restriction. -/
theorem isCompPrivate_gmRecursiveCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s).IsCompPrivate := by
  intro i₀ i₁
  have hIND := GoldwasserMicali.wordINDCPA_textbookGoldwasserMicali hbound hsize hupper hQR
  have hpriv := wordINDCPA_pkCiphertextQuery_const_indistinguishable hIND
    (m₀ := multiOneHotBits i₀) (m₁ := multiOneHotBits i₁) (by simp)
  simpa only [eval_serverQuery_gmRecursiveCPIR] using hpriv

/-- **Adaptive chosen-index computational privacy of `gmRecursiveCPIR` under `blumKeyGen`**: holds
for any index encoding `encIdx : (Fin d → Fin s) ↪ List Bool` under `QuadraticResiduosityHard`. -/
theorem isChosenIndexPrivate_gmRecursiveCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (d s : ℕ)
    (encIdx : (Fin d → Fin s) ↪ List Bool) :
    (gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s).IsChosenIndexPrivate encIdx :=
  wordINDCPA_chosenIndexPrivate_of_finite encIdx
    (GoldwasserMicali.wordINDCPA_blumGoldwasserMicali hbound hblum hsize hupper hQR)
    (fun _ _ => by simp)
    (eval_serverQuery_gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s)

/-- **Adaptive chosen-index computational privacy of `gmRecursiveCPIR` under `textbookKeyGen`**:
holds for any index encoding `encIdx : (Fin d → Fin s) ↪ List Bool` under
`QuadraticResiduosityHard` without any Blum restriction. -/
theorem isChosenIndexPrivate_gmRecursiveCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (d s : ℕ)
    (encIdx : (Fin d → Fin s) ↪ List Bool) :
    (gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s).IsChosenIndexPrivate encIdx :=
  wordINDCPA_chosenIndexPrivate_of_finite encIdx
    (GoldwasserMicali.wordINDCPA_textbookGoldwasserMicali hbound hsize hupper hQR)
    (fun _ _ => by simp)
    (eval_serverQuery_gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s)

private theorem gmRecursiveCPIR_wire_le_of_pk
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s n B N z : ℕ)
    (hN_pos : 0 < N) (hN_lt : N < 2 ^ (2 * B))
    (hpk_len : (encPair encNat encNat (N, z)).length ≤ 6 * B + 1)
    (x : (Fin d → Fin s) → Bool) (idx : Fin d → Fin s) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encPair encNat encNat (N, z))
        (multiOneHotBits idx))).support) :
    let q := encPair encBits encBits (encPair encNat encNat (N, z), ct)
    q.length + ((gmRecursiveCPIR keyGen d s).answer n x q).length ≤ gmRecursiveWireBound d s B := by
  obtain ⟨ctList, rfl, hfor⟩ := support_encryptWord_spec hct
  have hmul4 : 2 * (2 * B) + 1 = 4 * B + 1 := by omega
  have hct_len : (encList encBits ctList).length ≤ d * s * (4 * B + 1) := by
    have hlen_ds : ctList.length = d * s := by simpa using hfor.length_eq.symm
    have hmem : ∀ w ∈ ctList, w.length ≤ 2 * B := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨r, _, hweq⟩ :=
        forall₂_getElem hfor j (by rw [length_multiOneHotBits, ← hlen_ds]; exact hj) hj
      rw [hweq]
      exact length_encNat_lt_two_pow (lt_trans (Nat.mod_lt _ hN_pos) hN_lt)
    simpa [hlen_ds, hmul4] using length_encList_bits_le hmem
  have hans_len :
      ((gmRecursiveCPIR keyGen d s).answer n x
        (encPair encBits encBits (encPair encNat encNat (N, z), encList encBits ctList))).length ≤
        (2 * B) ^ d := by
    simp only [gmRecursiveCPIR, unframe_encPair, encBits_apply, ofBits_encNat, length_flattenAnswer]
    exact Nat.pow_le_pow_left (Nat.size_le.mpr hN_lt) d
  have hq_len :
      (encPair encBits encBits (encPair encNat encNat (N, z), encList encBits ctList)).length =
        2 * (encPair encNat encNat (N, z)).length + 1 + (encList encBits ctList).length := by
    simp only [encPair_apply, encBits_apply, List.length_append, length_frame]
  dsimp only
  rw [hq_len, gmRecursiveWireBound]
  omega

/-- **Explicit wire-length communication bound for `gmRecursiveCPIR` under `blumKeyGen`**: when
prime sizes are at most `sizeBound n`, total wire length is at most
`gmRecursiveWireBound d s (sizeBound n) = (12 * B + 3) + d * s * (4 * B + 1) + (2 * B) ^ d`. -/
theorem hasCommBound_gmRecursiveCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s).HasCommBound
      (fun n => gmRecursiveWireBound d s (sizeBound n)) := by
  intro n x idx sk q hsupp
  simp only [gmRecursiveCPIR] at hsupp
  supp_cases hsupp with ⟨keys, hkeys, hct_bind⟩
  obtain ⟨ct, hct, rfl, rfl⟩ := hct_bind
  supp_cases hkeys [GoldwasserMicali.blumKeyGen] with ⟨m, hm, rfl⟩
  obtain ⟨hp, hq⟩ := hupper n m hm
  have hN_pos : 0 < m.p * m.q := lt_trans Nat.zero_lt_one m.one_lt_mul
  have hN_lt : m.p * m.q < 2 ^ (2 * sizeBound n) := mul_lt_two_pow_double hp hq
  have hpk : (GoldwasserMicali.blumPublicKey (m.p * m.q)).length ≤ 6 * sizeBound n + 1 :=
    GoldwasserMicali.length_blumPublicKey_le hp hq
  exact gmRecursiveCPIR_wire_le_of_pk _ d s n (sizeBound n) (m.p * m.q) (m.p * m.q - 1)
    hN_pos hN_lt hpk x idx hct

/-- **Explicit wire-length communication bound for `gmRecursiveCPIR` under `textbookKeyGen`**:
holds for every supported transcript whenever prime sizes are at most `sizeBound n`. -/
theorem hasCommBound_gmRecursiveCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s).HasCommBound
      (fun n => gmRecursiveWireBound d s (sizeBound n)) := by
  intro n x idx sk q hsupp
  simp only [gmRecursiveCPIR] at hsupp
  supp_cases hsupp with ⟨keys, hkeys, hct_bind⟩
  obtain ⟨ct, hct, rfl, rfl⟩ := hct_bind
  obtain ⟨m, hm, z_p, z_q, hkeq⟩ := GoldwasserMicali.exists_of_mem_support_textbookKeyGen hkeys
  rw [hkeq] at hct ⊢
  obtain ⟨hp, hq⟩ := hupper n m hm
  have hN_pos : 0 < m.p * m.q := lt_trans Nat.zero_lt_one m.one_lt_mul
  have hN_lt : m.p * m.q < 2 ^ (2 * sizeBound n) := mul_lt_two_pow_double hp hq
  have hp_pos : 0 < m.p := lt_trans Nat.zero_lt_two m.two_lt_p
  have hq_pos : 0 < m.q := lt_trans Nat.zero_lt_two m.two_lt_q
  have hpk : (GoldwasserMicali.textbookPublicKey m.p m.q z_p z_q).length ≤ 6 * sizeBound n + 1 :=
    GoldwasserMicali.length_textbookPublicKey_le hp_pos hq_pos hp hq z_p z_q
  exact gmRecursiveCPIR_wire_le_of_pk _ d s n (sizeBound n) (m.p * m.q)
    (crtCombine m.p m.q (z_p % m.p) z_q (BinaryGcd.modInv m.p m.q))
    hN_pos hN_lt hpk x idx hct

/-- **Sublinearity of `d`-dimensional recursive wire communication**: for `d ≥ 2`, `1 ≤ s`, and
`(12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)`, the total wire length
`gmRecursiveWireBound d s B` is strictly less than the hypercube database size `s ^ d`. -/
theorem gmRecursiveWireBound_lt_pow {d s B : ℕ} (hd : 2 ≤ d) (hs_pos : 1 ≤ s)
    (hs : (12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)) :
    gmRecursiveWireBound d s B < s ^ d := by
  have hd_eq : d = (d - 1) + 1 := by omega
  have hpow : s ^ d = s ^ (d - 1) * s := by
    conv_lhs => rw [hd_eq, pow_succ]
  have h1 : 12 * B + 3 ≤ (12 * B + 3) * s := Nat.le_mul_of_pos_right _ hs_pos
  have h2 : (2 * B) ^ d ≤ (2 * B) ^ d * s := Nat.le_mul_of_pos_right _ hs_pos
  have h3 : d * s * (4 * B + 1) = d * (4 * B + 1) * s := by ac_rfl
  have hle : gmRecursiveWireBound d s B ≤
      ((12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d) * s := by
    simp only [gmRecursiveWireBound]
    rw [Nat.add_mul, Nat.add_mul, h3]
    omega
  rw [hpow]
  exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_right hs hs_pos)

/-- **Asymptotic sublinearity for every dimension `d ≥ 2`**: for every `d ≥ 2` and prime
bit-length cap `B`, there exists a threshold `S₀` such that for all `s ≥ S₀`,
`gmRecursiveWireBound d s B < s ^ d`. -/
theorem exists_gmRecursiveWireBound_lt {d : ℕ} (hd : 2 ≤ d) (B : ℕ) :
    ∃ S₀ : ℕ, ∀ s ≥ S₀, gmRecursiveWireBound d s B < s ^ d := by
  refine ⟨(12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d + 1, fun s hs => ?_⟩
  have hs_pos : 1 ≤ s := by omega
  have hdm1 : 1 ≤ d - 1 := by omega
  have hs_le_pow : s ≤ s ^ (d - 1) := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ (d - 1) := Nat.pow_le_pow_right hs_pos hdm1
  exact gmRecursiveWireBound_lt_pow hd hs_pos (lt_of_lt_of_le (by omega) hs_le_pow)

/-- **Concrete framed wire-bound IT-PIR vs. cPIR separation (`d`-dimensional recursive GM)**:
for `d ≥ 2`, `1 ≤ s`, and `(12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)`, the full
framed wire bound `gmRecursiveWireBound d s B` (including ephemeral public key, `d * s` upload
ciphertexts, and `(2 * B) ^ d` download bits) of `gmRecursiveCPIR` is strictly less than
`Protocols.PIR.communication S Q A` for every perfectly correct and perfectly private
single-server IT-PIR scheme over `Fin d → Fin s`. -/
theorem gmRecursiveWireBound_lt_itpir_communication {d s B : ℕ} {S R Q A : Type}
    [Fintype S] [Unique S] [Fintype Q] [Fintype A]
    {P : Protocols.PIR.Scheme (Fin d → Fin s) S R Q A}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate)
    (hd : 2 ≤ d) (hs_pos : 1 ≤ s)
    (hs : (12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)) :
    gmRecursiveWireBound d s B < Protocols.PIR.communication S Q A := by
  have hcard : Fintype.card (Fin d → Fin s) = s ^ d := by
    simp [Fintype.card_fin]
  exact (gmRecursiveWireBound_lt_pow hd hs_pos hs).trans_le
    (hcard ▸ P.card_le_communication hcorr hpriv)

/-! ### Part D: Unconditional Non-Vacuity Witnesses (`p = 7, q = 11, N = 77`) -/

private def blumModulus77 : ModulusDesc where
  p := 7
  q := 11
  prime_p := by norm_num
  prime_q := by norm_num
  ne_pq := by decide
  two_lt_p := by decide
  two_lt_q := by decide

private theorem isBlumModulus_77 : IsBlumModulus blumModulus77.p blumModulus77.q :=
  ⟨⟨blumModulus77.prime_p, by decide⟩, ⟨blumModulus77.prime_q, by decide⟩, blumModulus77.ne_pq⟩

private theorem size_blumModulus77 :
    blumModulus77.p.size ≤ 4 ∧ blumModulus77.q.size ≤ 4 := by
  constructor <;> exact Nat.size_le.mpr (by decide)

/-- Unconditional non-vacuity witness for 2D matrix Goldwasser–Micali cPIR (`N = 77`, `r = c = 36`,
database size `1296` bits): perfect correctness under `blumKeyGen`, `1 / 2 ^ n`-statistical
correctness under `textbookKeyGen`, and strictly sublinear wire communication (`1275 < 1296`). -/
example :
    let gen : ℕ → ProbComp ModulusDesc := fun _ => pure blumModulus77
    let Pblum := gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) 36 36
    let Ptext := gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) 36 36
    Pblum.IsCorrect ∧ Pblum.HasCommBound (fun _ => gmMatrixWireBound 36 36 4) ∧
      Ptext.IsStatCorrect (fun n => 1 / 2 ^ n) ∧
      Ptext.HasCommBound (fun _ => gmMatrixWireBound 36 36 4) ∧
      gmMatrixWireBound 36 36 4 < 36 * 36 := by
  intro gen Pblum Ptext
  have hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q := by
    intro n d hd
    simp only [gen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ isBlumModulus_77
  have hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ 4 ∧ d.q.size ≤ 4 := by
    intro n d hd
    simp only [gen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ size_blumModulus77
  exact ⟨isCorrect_gmMatrixCPIR_blum hblum 36 36,
    hasCommBound_gmMatrixCPIR_blum hupper 36 36,
    isStatCorrect_gmMatrixCPIR_textbook gen 36 36,
    hasCommBound_gmMatrixCPIR_textbook hupper 36 36,
    gmMatrixWireBound_lt_sq (by decide)⟩

/-- Unconditional non-vacuity witness for `d = 3` recursive Goldwasser–Micali cPIR (`N = 77`,
`s = 15`, database size `15 ^ 3 = 3375` bits): perfect correctness under `blumKeyGen`,
`1 / 2 ^ n`-statistical correctness under `textbookKeyGen`, and strictly sublinear wire
communication (`1328 < 3375`). -/
example :
    let gen : ℕ → ProbComp ModulusDesc := fun _ => pure blumModulus77
    let Pblum := gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) 3 15
    let Ptext := gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) 3 15
    Pblum.IsCorrect ∧ Pblum.HasCommBound (fun _ => gmRecursiveWireBound 3 15 4) ∧
      Ptext.IsStatCorrect (fun n => 1 / 2 ^ n) ∧
      Ptext.HasCommBound (fun _ => gmRecursiveWireBound 3 15 4) ∧
      gmRecursiveWireBound 3 15 4 < 15 ^ 3 := by
  intro gen Pblum Ptext
  have hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q := by
    intro n d hd
    simp only [gen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ isBlumModulus_77
  have hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ 4 ∧ d.q.size ≤ 4 := by
    intro n d hd
    simp only [gen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ size_blumModulus77
  exact ⟨isCorrect_gmRecursiveCPIR_blum hblum 3 15,
    hasCommBound_gmRecursiveCPIR_blum hupper 3 15,
    isStatCorrect_gmRecursiveCPIR_textbook gen 3 15,
    hasCommBound_gmRecursiveCPIR_textbook hupper 3 15,
    by decide⟩

end PaperLib.InformationTheory.Cryptography.ComputationalPIR
