/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.ElGamal
public import PaperLib.InformationTheory.Cryptography.SecretSharing.Feldman
public import PaperLib.InformationTheory.Cryptography.SecretSharing.FeldmanAsymptotic
public import PaperLib.InformationTheory.Cryptography.ThresholdCrypto.ThresholdBLS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Threshold ElGamal Encryption (Pedersen 1991 / Shoup–Gennaro 2002)

This module formalizes threshold ElGamal public-key encryption (Pedersen, EUROCRYPT 1991;
verifiable decryption via Chaum–Pedersen DLEQ proofs, CRYPTO 1992 / Shoup–Gennaro, J. Cryptology
2002) over Shamir secret sharing (`Cslib.Crypto.Protocols.SecretSharing.Shamir`) and Feldman
verifiable secret sharing (`PaperLib.InformationTheory.Cryptography.SecretSharing.{Feldman,
FeldmanAsymptotic}`), proved under standard Lean axioms. Shared `lagrangeAtZero` and `partyVK`
helpers are imported from `ThresholdBLS` without duplication.

## Protocol overview

Groups are written additively as vector spaces over a field $F$ (so $c \cdot g$ corresponds to
$g^c$). Given Shamir parameters `params : Shamir.Params F Party` of threshold $t$ (any coalition of
size $\ge t + 1$ is authorized), a generator $g \in G$, and a Feldman commitment vector
$C : \mathrm{Fin}(t + 1) \to G$ with master public key $\mathrm{pk} = C_0 = s \cdot g$:
- `encrypt g pk β m` produces the ciphertext `(β • g, β • pk + m)`.
- Party $i$ holding share $s_i$ computes decryption share `partialDecrypt s_i c₁ = s_i • c₁`.
- Any authorized coalition $S$ recovers the plaintext via
  `reconstructMsg params S c₂ d = c₂ - ∑ i : S, lagrangeAtZero params S i • d i`.
- `validPartialDecrypt g vk_i c₁ d_i` is the exact discrete-logarithm equality (DLEQ) relation
  `∃ s_i, s_i • g = vk_i ∧ s_i • c₁ = d_i`, matching `PrimeOrderGroupFamily.chaumPedersenProbFamily`
  on statement `(c₁, vk_i, d_i)`.

## Main definitions

- `encrypt`, `partialDecrypt`, `reconstructMsg`, `validPartialDecrypt`: algebraic threshold
  ElGamal encryption, partial decryption, Lagrange message reconstruction, and DLEQ validity.
- `ThreshElGamalAdversary`, `threshElGamalCPAGame`, `threshElGamalToDDHBit`,
  `threshElGamalToDDH`: fixed-group static `t`-threshold IND-CPA game and zero-loss DDH reduction.
- `threshElGamalWordCPAGame`, `threshElGamalWordToDDHBit`, `threshElGamalWordToDDH`: asymptotic
  word-level static `t`-threshold IND-CPA game and uniform strict-PPT DDH reduction built directly
  on `Feldman.simViewWord`.

## Main results

- `reconstructMsg_honest`, `validPartialDecrypt_honest`, `partialDecrypt_eq_of_validPartialDecrypt`:
  correctness and uniqueness of honest decryption shares.
- `reconstructMsg_eq_sub_of_validPartialDecrypt`, `reconstructMsg_eq_of_validPartialDecrypt`:
  robustness — under `g ≠ 0`, any authorized set of DLEQ-valid decryption shares uniquely recovers
  the encrypted message `m`.
- `chaumPedersen_complete_partialDecrypt`, `validPartialDecrypt_of_two_accepting`,
  `eq_challenge_of_accepting_cheating`, `card_accepting_challenges_le_one`,
  `succProbability_cheatingPartialDecrypt_fixed_le`, `succProbability_cheatingPartialDecrypt_le`:
  interactive Chaum–Pedersen soundness connecting `validPartialDecrypt` to
  `PrimeOrderGroupFamily.efficientSpecialSoundness_chaumPedersenProb` — a cheating partial
  decryptor (`d_i ≠ s_i • c₁`) can answer at most one challenge `c ∈ ZMod (F.order d)` per
  commitment, fooling the honest verifier with probability at most `1 / F.order d`.
- `eval_ddhRealExperiment_threshElGamalToDDHBit`,
  `eval_ddhRandomExperiment_threshElGamalToDDHBit_false_eq_true`,
  `advantage_threshElGamalCPAGame_le_ddh`: fixed-group zero-loss reduction
  `Game.advantage ≤ 2 * ddhAdvantage`.
- `isPPT_threshElGamalWordToDDH`, `closeTo_threshElGamalWordCPAGame_ddhReal`,
  `ddhRandomGame_threshElGamalWordToDDHBit_false_eq_true`,
  `advantage_threshElGamalWordCPAGame_le`, `negligible_threshElGamalWordCPAGame_of_ddh`:
  asymptotic uniform strict-PPT IND-CPA security under `PrimeOrderGroupFamily.DDH setup` with
  concrete bound `Game.advantage ≤ 2 * ddhAdv + 2 / 2 ^ n`.

## Scope and modeling boundaries

- **Trusted Feldman dealing**: key generation samples a uniform secret `s` and tail coefficients
  `r` directly (Pedersen 1991 also presents a distributed key-generation protocol).
- **IND-CPA security (no decryption oracle)**: the security games model static `t`-corruption
  IND-CPA security under DDH (Pedersen 1991; Shoup–Gennaro 2002 treat full CCA2 security via
  non-interactive Fiat–Shamir proofs in the random-oracle model).
- **Interactive Chaum–Pedersen verification**: malicious-decryptor soundness is proved for the
  three-move interactive Chaum–Pedersen Sigma protocol `F.chaumPedersenProbFamily` (per-proof
  soundness error `1 / F.order d`) rather than its Fiat–Shamir NIZK transform.
- **Asymptotic ideal exponent sampling**: `threshElGamalWordCPAGame` draws the master secret `s`,
  Shamir tail vector `r`, and challenge exponent `β` uniformly in `ZMod (F.order d)` at the `PMF`
  level (matching `ElGamal.elGamalMsgCPAGameOn` and `FeldmanAsymptotic.secretRecoveryGame`), while
  the DDH reduction `threshElGamalWordToDDH` is fully uniform strict PPT with fair coins (incurring
  `2 / 2 ^ n` statistical simulation distance from `Feldman.simViewWord`).

## References

- T. P. Pedersen, *A Threshold Cryptosystem without a Trusted Party*, EUROCRYPT 1991, LNCS 547,
  pp. 522–526, doi:10.1007/3-540-46416-6_47.
- D. Chaum and T. P. Pedersen, *Wallet Databases with Observers*, CRYPTO 1992, LNCS 740,
  pp. 89–105, doi:10.1007/3-540-48071-4_7.
- V. Shoup and R. Gennaro, *Securing Threshold Cryptosystems against Chosen Ciphertext Attack*,
  Journal of Cryptology 15(2), pp. 75–96, 2002, doi:10.1007/s00145-001-0020-9.
- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6,
  Exercise 11.5 (ElGamal, p. 459), Section 19.5.2 (Chaum–Pedersen, pp. 777–778), and
  Section 22.5.1 (threshold ElGamal).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ThresholdCrypto

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open PaperLib.InformationTheory.Cryptography.SecretSharing

/-! ### Algebraic Threshold ElGamal and DLEQ Validity -/

section AlgebraicElGamal

variable {F Party G : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- Additive-group ElGamal encryption of `m : G` under public key `pk` with randomness `β`:
`(β • g, β • pk + m)`. -/
@[expose] def encrypt (g pk : G) (β : F) (m : G) : G × G :=
  (β • g, β • pk + m)

/-- `encrypt` matches `PrimeOrderGroupFamily.elGamalEncrypt` up to argument order. -/
theorem encrypt_eq_elGamalEncrypt (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pk m : F.Carrier d) (β : ZMod (F.order d)) :
    encrypt (F.generator d) pk β m = F.elGamalEncrypt d pk m β :=
  rfl

/-- Threshold ElGamal partial decryption share of a party holding secret share `s_i` on ciphertext
component `c₁`: `s_i • c₁`. -/
@[expose] def partialDecrypt (s_i : F) (c₁ : G) : G :=
  s_i • c₁

/-- Reconstruct the encrypted message from `c₂` and decryption shares `d : S → G` of a coalition
`S` via Lagrange interpolation at `0`: `c₂ - ∑ i : S, λ_{S,i} • d_i`. -/
@[expose] noncomputable def reconstructMsg [DecidableEq Party] (params : Shamir.Params F Party)
    (S : Finset Party) (c₂ : G) (d : S → G) : G :=
  c₂ - ∑ i : S, lagrangeAtZero params S i • d i

/-- Chaum–Pedersen discrete-logarithm equality (DLEQ) validity predicate for partial decryption
`d_i` of `c₁` against public verification key `vk_i`: `∃ s_i, s_i • g = vk_i ∧ s_i • c₁ = d_i`. -/
@[expose] def validPartialDecrypt (F : Type*) {G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (g vk_i c₁ d_i : G) : Prop :=
  ∃ s_i : F, s_i • g = vk_i ∧ s_i • c₁ = d_i

/-- Combining honest partial decryptions of `(c₁, c₂)` over any authorized coalition `S` yields
`c₂ - s • c₁`. -/
theorem reconstructMsg_honest_of_pair [DecidableEq Party] (params : Shamir.Params F Party)
    (s : F) (r : Shamir.Randomness params) {S : Finset Party} (hS : Shamir.authorized params S)
    (c₁ c₂ : G) :
    reconstructMsg params S c₂ (fun i : S => partialDecrypt (Shamir.share params r s i) c₁) =
      c₂ - s • c₁ := by
  rw [reconstructMsg]
  congr 1
  calc
    ∑ i : S, lagrangeAtZero params S i • partialDecrypt (Shamir.share params r s i) c₁
        = (∑ i : S, lagrangeAtZero params S i * Shamir.share params r s i) • c₁ := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => by rw [partialDecrypt, smul_smul]
    _ = s • c₁ := by rw [sum_lagrangeAtZero_mul_share_eq_secret params r s hS]

/-- **Decryption completeness** (Pedersen, EUROCRYPT 1991): for any authorized coalition `S`,
combining honest partial decryptions of `encrypt g (s • g) β m` recovers `m` identically. -/
theorem reconstructMsg_honest [DecidableEq Party] (params : Shamir.Params F Party) (g : G)
    (s β : F) (r : Shamir.Randomness params) (m : G)
    {S : Finset Party} (hS : Shamir.authorized params S) :
    reconstructMsg params S (encrypt g (s • g) β m).2
        (fun i : S => partialDecrypt (Shamir.share params r s i) (encrypt g (s • g) β m).1) =
      m := by
  rw [reconstructMsg_honest_of_pair params s r hS]
  simp only [encrypt, smul_smul, mul_comm β s, add_sub_cancel_left]

/-- Every honest partial decryption satisfies `validPartialDecrypt` against its Feldman verification
key. -/
theorem validPartialDecrypt_honest (params : Shamir.Params F Party) (g : G) (s : F)
    (r : Shamir.Randomness params) (i : Party) (c₁ : G) :
    validPartialDecrypt F g (partyVK params (Feldman.commit params g s r) i) c₁
      (partialDecrypt (Shamir.share params r s i) c₁) :=
  ⟨Shamir.share params r s i, (partyVK_commit params g s r i).symm, rfl⟩

/-- When `g ≠ 0` and `vk_i = s_i • g`, the only DLEQ-valid partial decryption of `c₁` is
`s_i • c₁`. -/
theorem partialDecrypt_eq_of_validPartialDecrypt {g : G} (hg : g ≠ 0) {vk_i c₁ d_i : G} {s_i : F}
    (hvk : vk_i = s_i • g) :
    validPartialDecrypt F g vk_i c₁ d_i ↔ d_i = partialDecrypt s_i c₁ := by
  constructor
  · rintro ⟨t, htg, htc⟩
    have hts : t = s_i := smul_left_injective F hg (htg.trans hvk)
    rw [← htc, hts, partialDecrypt]
  · rintro rfl
    exact ⟨s_i, hvk.symm, rfl⟩

/-- **General DLEQ reconstruction robustness**: for **any** commitment vector `C` with `C 0 = s • g`
and `g ≠ 0`, any authorized coalition `S` of DLEQ-valid partial decryptions computes `c₂ - s • c₁`.
-/
theorem reconstructMsg_eq_sub_of_validPartialDecrypt [DecidableEq Party]
    (params : Shamir.Params F Party) {g : G} (hg : g ≠ 0)
    (C : Fin (params.threshold + 1) → G) {s : F} (hC0 : C 0 = s • g)
    {S : Finset Party} (hS : Shamir.authorized params S) (c₁ c₂ : G) (d : S → G)
    (hvalid : ∀ i : S, validPartialDecrypt F g (partyVK params C i) c₁ (d i)) :
    reconstructMsg params S c₂ d = c₂ - s • c₁ := by
  choose t htg htc using hvalid
  have hsum_g : (∑ i : S, lagrangeAtZero params S i * t i) • g = s • g := by
    calc
      (∑ i : S, lagrangeAtZero params S i * t i) • g
          = ∑ i : S, lagrangeAtZero params S i • (t i • g) := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ => (smul_smul ..).symm
      _ = ∑ i : S, lagrangeAtZero params S i • partyVK params C i := by
            refine Finset.sum_congr rfl fun i _ => by rw [htg i]
      _ = C 0 := sum_lagrangeAtZero_smul_partyVK params C hS
      _ = s • g := hC0
  have hsum : ∑ i : S, lagrangeAtZero params S i * t i = s :=
    smul_left_injective F hg hsum_g
  rw [reconstructMsg]
  congr 1
  calc
    ∑ i : S, lagrangeAtZero params S i • d i
        = (∑ i : S, lagrangeAtZero params S i * t i) • c₁ := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => by rw [← htc i, smul_smul]
    _ = s • c₁ := by rw [hsum]

/-- **Robustness of verifiable threshold ElGamal decryption** (Pedersen 1991 / Shoup–Gennaro 2002):
under `g ≠ 0`, any authorized coalition `S` supplying DLEQ-valid partial decryptions against
`partyVK params (Feldman.commit params g s r)` uniquely recovers `m`. -/
theorem reconstructMsg_eq_of_validPartialDecrypt [DecidableEq Party]
    (params : Shamir.Params F Party) {g : G} (hg : g ≠ 0) (s β : F)
    (r : Shamir.Randomness params) (m : G)
    {S : Finset Party} (hS : Shamir.authorized params S) (d : S → G)
    (hvalid : ∀ i : S,
      validPartialDecrypt F g (partyVK params (Feldman.commit params g s r) i)
        (encrypt g (s • g) β m).1 (d i)) :
    reconstructMsg params S (encrypt g (s • g) β m).2 d = m := by
  rw [reconstructMsg_eq_sub_of_validPartialDecrypt params hg
    (Feldman.commit params g s r) (Feldman.commit_zero ..) hS _ _ d hvalid]
  simp only [encrypt, smul_smul, mul_comm β s, add_sub_cancel_left]

end AlgebraicElGamal

/-! ### Interactive Chaum–Pedersen DLEQ Soundness for Malicious Decryptors -/

section ChaumPedersenSoundness

open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)

/-- **Completeness of Chaum–Pedersen proof of partial decryption**: an honest party with
`vk_i = s_i • g` convinces the `chaumPedersenProbFamily` verifier on statement
`(c₁, vk_i, s_i • c₁)` for every challenge `c`. -/
theorem chaumPedersen_complete_partialDecrypt {s_i : ZMod (F.order d)} {vk_i c₁ : F.Carrier d}
    (hvk : vk_i = s_i • F.generator d) (c : ZMod (F.order d))
    {tz : (F.Carrier d × F.Carrier d) × ZMod (F.order d)}
    (htz : tz ∈ ((F.chaumPedersenProbFamily (n, d)).transcript s_i
      (c₁, vk_i, partialDecrypt s_i c₁) c).support) :
    (F.chaumPedersenProbFamily (n, d)).Accepts (c₁, vk_i, partialDecrypt s_i c₁) tz.1 c tz.2 :=
  F.chaumPedersenProbFamily_complete (n, d) s_i (c₁, vk_i, partialDecrypt s_i c₁)
    ⟨hvk.symm, rfl⟩ c tz htz

/-- **Special soundness bridge**: two accepting Chaum–Pedersen transcripts with the same commitment
`a` and distinct challenges `c ≠ c'` extract a witness certifying `validPartialDecrypt`. -/
theorem validPartialDecrypt_of_two_accepting {vk_i c₁ d_i : F.Carrier d}
    {a : F.Carrier d × F.Carrier d} {c c' z z' : ZMod (F.order d)} (hc : c ≠ c')
    (h₁ : (F.chaumPedersenProbFamily (n, d)).Accepts (c₁, vk_i, d_i) a c z)
    (h₂ : (F.chaumPedersenProbFamily (n, d)).Accepts (c₁, vk_i, d_i) a c' z') :
    validPartialDecrypt (ZMod (F.order d)) (F.generator d) vk_i c₁ d_i :=
  ⟨F.chaumPedersenExtract (n, d) (c₁, vk_i, d_i) a c z c' z',
    F.efficientSpecialSoundness_chaumPedersenProb.specialSoundness (n, d)
      (c₁, vk_i, d_i) a c z c' z' hc h₁ h₂⟩

/-- For a cheating partial decryption `d_i ≠ s_i • c₁` (with `vk_i = s_i • g`), any two accepting
Chaum–Pedersen transcripts sharing commitment `a` must have the exact same challenge. -/
theorem eq_challenge_of_accepting_cheating {s_i : ZMod (F.order d)} {vk_i c₁ d_i : F.Carrier d}
    (hvk : vk_i = s_i • F.generator d) (hcheat : d_i ≠ partialDecrypt s_i c₁)
    {a : F.Carrier d × F.Carrier d} {c c' z z' : ZMod (F.order d)}
    (h₁ : (F.chaumPedersenProbFamily (n, d)).Accepts (c₁, vk_i, d_i) a c z)
    (h₂ : (F.chaumPedersenProbFamily (n, d)).Accepts (c₁, vk_i, d_i) a c' z') :
    c = c' := by
  by_contra hc
  have hval := validPartialDecrypt_of_two_accepting F n d hc h₁ h₂
  exact hcheat ((partialDecrypt_eq_of_validPartialDecrypt (F.generator_ne_zero d) hvk).mp hval)

open Classical in
/-- For a cheating partial decryption `d_i ≠ s_i • c₁` (with `vk_i = s_i • g`) and any fixed
commitment `a`, at most **one** challenge `c ∈ ZMod (F.order d)` admits an accepting Chaum–Pedersen
response. -/
theorem card_accepting_challenges_le_one {s_i : ZMod (F.order d)} {vk_i c₁ d_i : F.Carrier d}
    (hvk : vk_i = s_i • F.generator d) (hcheat : d_i ≠ partialDecrypt s_i c₁)
    (a : F.Carrier d × F.Carrier d) :
    ((Finset.univ : Finset (ZMod (F.order d))).filter fun c =>
      ∃ z, (F.chaumPedersenProbFamily (n, d)).Accepts (c₁, vk_i, d_i) a c z).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro c hc c' hc'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
  rcases hc with ⟨z, hz⟩
  rcases hc' with ⟨z', hz'⟩
  exact eq_challenge_of_accepting_cheating F n d hvk hcheat hz hz'

/-- **Fixed-commitment Chaum–Pedersen soundness**: given a cheating partial decryption
`d_i ≠ s_i • c₁` (with `vk_i = s_i • g`) and any fixed commitment `a`, no (even computationally
unbounded, randomized) response strategy convinces the honest verifier with probability exceeding
`1 / F.order d`. -/
theorem succProbability_cheatingPartialDecrypt_fixed_le {s_i : ZMod (F.order d)}
    {vk_i c₁ d_i : F.Carrier d} (hvk : vk_i = s_i • F.generator d)
    (hcheat : d_i ≠ partialDecrypt s_i c₁) (a : F.Carrier d × F.Carrier d)
    (respond : ZMod (F.order d) → PMF (ZMod (F.order d))) :
    Game.succProbability (do
      let c ← PMF.uniformOfFintype (ZMod (F.order d))
      let z ← respond c
      return (F.chaumPedersenProbFamily (n, d)).verify (c₁, vk_i, d_i) a c z) ≤
      (F.order d : ℝ≥0)⁻¹ := by
  have hq : F.order d ≠ 0 := (F.prime_order d).ne_zero
  have : NeZero (F.order d) := ⟨hq⟩
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  simp only [Bind.bind, Pure.pure, PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card]
  have hcoe : (((F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = (F.order d : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.coe_inv (by exact_mod_cast hq), ENNReal.coe_natCast]
  rw [hcoe]
  by_cases hex : ∃ c₀ z₀, (F.chaumPedersenProbFamily (n, d)).Accepts (c₁, vk_i, d_i) a c₀ z₀
  · rcases hex with ⟨c₀, z₀, hacc₀⟩
    rw [tsum_eq_single c₀]
    · have hle : ∑' z, respond c₀ z *
          PMF.pure ((F.chaumPedersenProbFamily (n, d)).verify (c₁, vk_i, d_i) a c₀ z) true ≤
          ∑' z, respond c₀ z :=
        tsum_le_tsum fun z => by
          simpa only [mul_one] using mul_le_mul_right (PMF.coe_le_one _ true) (respond c₀ z)
      calc
        (F.order d : ℝ≥0∞)⁻¹ *
            ∑' z, respond c₀ z *
              PMF.pure ((F.chaumPedersenProbFamily (n, d)).verify (c₁, vk_i, d_i) a c₀ z) true
            ≤ (F.order d : ℝ≥0∞)⁻¹ * ∑' z, respond c₀ z := mul_le_mul_right hle _
        _ = (F.order d : ℝ≥0∞)⁻¹ := by rw [PMF.tsum_coe, mul_one]
    · intro c hc
      have hinner : ∀ z, respond c z *
          PMF.pure ((F.chaumPedersenProbFamily (n, d)).verify (c₁, vk_i, d_i) a c z) true = 0 := by
        intro z
        have hf : (F.chaumPedersenProbFamily (n, d)).verify (c₁, vk_i, d_i) a c z = false := by
          cases hv : (F.chaumPedersenProbFamily (n, d)).verify (c₁, vk_i, d_i) a c z
          · rfl
          · exact (hc (eq_challenge_of_accepting_cheating F n d hvk hcheat hv hacc₀)).elim
        rw [hf, PMF.pure_apply_of_ne _ _ (by decide), mul_zero]
      simp only [hinner, tsum_zero, mul_zero]
  · push Not at hex
    have hzero : ∀ c z, respond c z *
        PMF.pure ((F.chaumPedersenProbFamily (n, d)).verify (c₁, vk_i, d_i) a c z) true = 0 := by
      intro c z
      have hf : (F.chaumPedersenProbFamily (n, d)).verify (c₁, vk_i, d_i) a c z = false := by
        cases hv : (F.chaumPedersenProbFamily (n, d)).verify (c₁, vk_i, d_i) a c z
        · rfl
        · exact (hex c z hv).elim
      rw [hf, PMF.pure_apply_of_ne _ _ (by decide), mul_zero]
    simp only [hzero, tsum_zero, mul_zero, zero_le]

/-- **Full interactive Chaum–Pedersen soundness against cheating partial decryptors**: for any
`d_i ≠ s_i • c₁` (with `vk_i = s_i • g`) and any two-stage randomized cheating prover
`(commit, respond)`, the verifier accepts with probability at most `1 / F.order d`. -/
theorem succProbability_cheatingPartialDecrypt_le {State : Type} {s_i : ZMod (F.order d)}
    {vk_i c₁ d_i : F.Carrier d} (hvk : vk_i = s_i • F.generator d)
    (hcheat : d_i ≠ partialDecrypt s_i c₁)
    (commit : PMF ((F.Carrier d × F.Carrier d) × State))
    (respond : State → ZMod (F.order d) → PMF (ZMod (F.order d))) :
    Game.succProbability (do
      let ast ← commit
      let c ← PMF.uniformOfFintype (ZMod (F.order d))
      let z ← respond ast.2 c
      return (F.chaumPedersenProbFamily (n, d)).verify (c₁, vk_i, d_i) ast.1 c z) ≤
      (F.order d : ℝ≥0)⁻¹ := by
  have hq : F.order d ≠ 0 := (F.prime_order d).ne_zero
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  simp only [Bind.bind, Pure.pure, PMF.bind_apply]
  have hpt : ∀ ast : (F.Carrier d × F.Carrier d) × State,
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
        (respond ast.2 c).bind fun z =>
          PMF.pure ((F.chaumPedersenProbFamily (n, d)).verify (c₁, vk_i, d_i) ast.1 c z)) true ≤
        ((F.order d : ℝ≥0)⁻¹ : ℝ≥0) := by
    intro ast
    rw [← Game.coe_succProbability_ennreal]
    exact ENNReal.coe_le_coe.mpr
      (succProbability_cheatingPartialDecrypt_fixed_le F n d hvk hcheat ast.1 (respond ast.2))
  calc
    ∑' ast, commit ast *
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
          (respond ast.2 c).bind fun z =>
            PMF.pure ((F.chaumPedersenProbFamily (n, d)).verify (c₁, vk_i, d_i) ast.1 c z)) true
        ≤ ∑' ast, commit ast * (((F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
          gcongr with ast
          exact hpt ast
    _ = (∑' ast, commit ast) * (((F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := ENNReal.tsum_mul_right
    _ = (((F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by rw [PMF.tsum_coe, one_mul]

end ChaumPedersenSoundness

/-! ### Fixed-Group Zero-Loss Threshold IND-CPA Reduction under DDH -/

section FixedGroupINDCPA

open scoped NNReal

variable (F : PrimeOrderGroupFamily) (d : F.Desc)
  {Party : Type} [Fintype Party]
  (params : Shamir.Params (ZMod (F.order d)) Party) (I : Finset Party)

/-- Two-stage static-corruption IND-CPA adversary against threshold ElGamal in a fixed prime-order
group `F.Carrier d`. -/
structure ThreshElGamalAdversary where
  /-- Saved state carried from message selection to guessing. -/
  State : Type
  /-- Given the Feldman commitment vector `C` and corrupted shares `s|_I`, pick two challenge
  group elements `(m₀, m₁)` and a saved state. -/
  choose :
    (Fin (params.threshold + 1) → F.Carrier d) × (I → ZMod (F.order d)) →
    ProbComp ((F.Carrier d × F.Carrier d) × State)
  /-- Given the saved state and challenge ciphertext `(c₁, c₂)`, output a guess bit. -/
  guess : State → (F.Carrier d × F.Carrier d) → ProbComp Bool

/-- Fixed-group static `t`-threshold ElGamal IND-CPA game with challenge bit `bit`. -/
noncomputable def threshElGamalCPAGame (A : ThreshElGamalAdversary F d params I)
    (bit : Bool) : Game := do
  let s ← PMF.uniformOfFintype (ZMod (F.order d))
  let view ← Feldman.viewDist params (F.generator d) I s
  let choice ← ProbComp.eval (A.choose view)
  let m := if bit then choice.1.2 else choice.1.1
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  ProbComp.eval (A.guess choice.2 (encrypt (F.generator d) (s • F.generator d) β m))

/-- Fixed-bit DDH distinguisher built from `A` via `Feldman.simProgram`. -/
noncomputable def threshElGamalToDDHBit [DecidableEq Party] (hI : I.card ≤ params.threshold)
    (A : ThreshElGamalAdversary F d params I) (bit : Bool)
    (u v w : F.Carrier d) : ProbComp Bool := do
  let view ← Feldman.simProgram params (F.generator d) I hI u
  let choice ← A.choose view
  let m := if bit then choice.1.2 else choice.1.1
  A.guess choice.2 (v, w + m)

/-- Single hidden-bit DDH distinguisher built from `A`: samples a uniform `bit : Bool`, embeds the
DDH triple `(u, v, w)` via `threshElGamalToDDHBit`, and returns `guess ^^ bit`. -/
noncomputable def threshElGamalToDDH [DecidableEq Party] (hI : I.card ≤ params.threshold)
    (A : ThreshElGamalAdversary F d params I) (u v w : F.Carrier d) : ProbComp Bool := do
  let bit ← ProbComp.uniform Bool
  let guess ← threshElGamalToDDHBit F d params I hI A bit u v w
  return guess ^^ bit

private theorem pmf_bind_congr_support {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).mpr ha)]

private theorem bind_uniform_bool_swap {α : Type} (p : PMF α) (f : α → Bool → Game) :
    (p.bind fun a => (PMF.uniformOfFintype Bool).bind fun bit => (f a bit).map (· ^^ bit)) =
      (PMF.uniformOfFintype Bool).bind fun bit => (p.bind fun a => f a bit).map (· ^^ bit) := by
  rw [PMF.bind_comm]
  refine pmf_bind_congr_support _ fun bit _ => ?_
  simp only [PMF.map, PMF.bind_bind]

/-- In the real DDH experiment, `threshElGamalToDDHBit` simulates `threshElGamalCPAGame` with zero
error by `Feldman.viewDist_eq_simDist`. -/
theorem eval_ddhRealExperiment_threshElGamalToDDHBit [DecidableEq Party]
    (hI : I.card ≤ params.threshold) (A : ThreshElGamalAdversary F d params I) (bit : Bool) :
    ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
        (threshElGamalToDDHBit F d params I hI A bit)) =
      threshElGamalCPAGame F d params I A bit := by
  rw [eval_ddhRealExperiment]
  unfold threshElGamalToDDHBit threshElGamalCPAGame
  simp only [ProbComp.eval_bind, Feldman.eval_simProgram]
  refine pmf_bind_congr_support _ fun s _ => ?_
  rw [← Feldman.viewDist_eq_simDist params (F.generator d) I hI s]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))
    (Feldman.viewDist params (F.generator d) I s)]
  refine pmf_bind_congr_support _ fun view _ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d))) (ProbComp.eval (A.choose view))]
  refine pmf_bind_congr_support _ fun choice _ => ?_
  refine pmf_bind_congr_support _ fun β _ => ?_
  simp only [encrypt, smul_smul, mul_comm β s]

/-- In the random DDH experiment, the uniform mask `c • g` hides the challenge message completely,
so `bit = false` and `bit = true` yield identical output distributions. -/
theorem eval_ddhRandomExperiment_threshElGamalToDDHBit_false_eq_true [DecidableEq Party]
    (hI : I.card ≤ params.threshold) (A : ThreshElGamalAdversary F d params I) :
    ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d)
        (threshElGamalToDDHBit F d params I hI A false)) =
      ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d)
        (threshElGamalToDDHBit F d params I hI A true)) := by
  rw [eval_ddhRandomExperiment, eval_ddhRandomExperiment]
  unfold threshElGamalToDDHBit
  simp only [ProbComp.eval_bind, Feldman.eval_simProgram, Bool.false_eq_true, ↓reduceIte]
  refine pmf_bind_congr_support _ fun s _ => ?_
  refine pmf_bind_congr_support _ fun β _ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))
    (Feldman.simDist params (F.generator d) I hI (s • F.generator d))]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))
    (Feldman.simDist params (F.generator d) I hI (s • F.generator d))]
  refine pmf_bind_congr_support _ fun view _ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d))) (ProbComp.eval (A.choose view))]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d))) (ProbComp.eval (A.choose view))]
  refine pmf_bind_congr_support _ fun choice _ => ?_
  rw [F.uniform_smul_generator_add d choice.1.1
        (fun x => ProbComp.eval (A.guess choice.2 (β • F.generator d, x))),
    F.uniform_smul_generator_add d choice.1.2
        (fun x => ProbComp.eval (A.guess choice.2 (β • F.generator d, x)))]

private theorem eval_ddhRealExperiment_threshElGamalToDDH [DecidableEq Party]
    (hI : I.card ≤ params.threshold) (A : ThreshElGamalAdversary F d params I) :
    ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
        (threshElGamalToDDH F d params I hI A)) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (threshElGamalCPAGame F d params I A bit).map fun guess => guess ^^ bit := by
  simp only [eval_ddhRealExperiment, threshElGamalToDDH, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  trans ((PMF.uniformOfFintype Bool).bind fun bit =>
    (ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
      (threshElGamalToDDHBit F d params I hI A bit))).map fun guess => guess ^^ bit)
  · simp only [eval_ddhRealExperiment]
    calc
      _ = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
            (PMF.uniformOfFintype Bool).bind fun bit =>
              ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
                ProbComp.eval (threshElGamalToDDHBit F d params I hI A bit
                  (a • F.generator d) (b • F.generator d) ((a * b) • F.generator d))).map
                (· ^^ bit) :=
          pmf_bind_congr_support _ fun a _ => bind_uniform_bool_swap _ _
      _ = _ := bind_uniform_bool_swap _ _
  · refine pmf_bind_congr_support _ fun bit _ => ?_
    rw [eval_ddhRealExperiment_threshElGamalToDDHBit]

private theorem eval_ddhRandomExperiment_threshElGamalToDDH [DecidableEq Party]
    (hI : I.card ≤ params.threshold) (A : ThreshElGamalAdversary F d params I) :
    ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d)
        (threshElGamalToDDH F d params I hI A)) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d)
          (threshElGamalToDDHBit F d params I hI A bit))).map fun guess => guess ^^ bit := by
  simp only [eval_ddhRandomExperiment, threshElGamalToDDH, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  calc
    _ = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            (PMF.uniformOfFintype Bool).bind fun bit =>
              ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
                ProbComp.eval (threshElGamalToDDHBit F d params I hI A bit
                  (a • F.generator d) (b • F.generator d) (c • F.generator d))).map
                (· ^^ bit) :=
        pmf_bind_congr_support _ fun a _ =>
          pmf_bind_congr_support _ fun b _ => bind_uniform_bool_swap _ _
    _ = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype Bool).bind fun bit =>
            ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
                ProbComp.eval (threshElGamalToDDHBit F d params I hI A bit
                  (a • F.generator d) (b • F.generator d) (c • F.generator d))).map
              (· ^^ bit) :=
        pmf_bind_congr_support _ fun a _ => bind_uniform_bool_swap _ _
    _ = _ := bind_uniform_bool_swap _ _

/-- **Fixed-group zero-loss threshold ElGamal IND-CPA bound under DDH** (Pedersen 1991): for any
unauthorized static coalition `I` (`|I| ≤ params.threshold`) and any adversary `A`, the threshold
IND-CPA distinguishing advantage is at most `2 * ddhAdvantage` of `threshElGamalToDDH`. -/
theorem advantage_threshElGamalCPAGame_le_ddh [DecidableEq Party]
    (hI : I.card ≤ params.threshold) (A : ThreshElGamalAdversary F d params I) :
    Game.advantage (threshElGamalCPAGame F d params I A false)
        (threshElGamalCPAGame F d params I A true) ≤
      2 * ddhAdvantage (F.order d) (F.generator d)
        (threshElGamalToDDH F d params I hI A) := by
  have h := Game.advantage_le_two_mul_uniform_bool_xor
    (fun bit => threshElGamalCPAGame F d params I A bit)
    (fun bit => ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d)
      (threshElGamalToDDHBit F d params I hI A bit)))
  rw [eval_ddhRandomExperiment_threshElGamalToDDHBit_false_eq_true F d params I hI A] at h
  simp only [Game.advantage, nndist_self, add_zero] at h
  rw [← eval_ddhRealExperiment_threshElGamalToDDH F d params I hI A,
    ← eval_ddhRandomExperiment_threshElGamalToDDH F d params I hI A] at h
  exact h

end FixedGroupINDCPA

/-! ### Asymptotic Uniform Strict-PPT Threshold IND-CPA under `F.DDH setup` -/

section AsymptoticINDCPA

open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-- Asymptotic word-level static `t`-threshold ElGamal IND-CPA game: draws `d ← setup n`, samples
a uniform master secret `s`, generates the real word-level Feldman coalition view via
`Feldman.realWordViewDist`, passes `pk = (d, view)` to `adversary.choose`, checks admissibility
`valid n pk m₀ m₁`, encrypts the selected message `m` with a fresh uniform `β`, and returns
`adversary.guess`. -/
noncomputable def threshElGamalWordCPAGame {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let s ← PMF.uniformOfFintype (ZMod (F.order d))
  let view ← Feldman.realWordViewDist F d (threshold d) (coalition d) s
  let pk := encPair F.encDesc Feldman.encWordView (d, view)
  let choice ← ProbComp.eval (adversary.choose n pk)
  if valid n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
    let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
    let β ← PMF.uniformOfFintype (ZMod (F.order d))
    let ct := encPair encBits encBits
      (F.encode d (β • F.generator d),
        F.add (d, F.encode d ((s * β) • F.generator d), encodeMsg d m))
    ProbComp.eval (adversary.guess n choice.2 ct)
  else
    return false

/-- Fixed-bit strict-PPT DDH distinguisher built from a word-level threshold ElGamal adversary by
simulating the Feldman coalition view with `Feldman.simViewWord`. -/
noncomputable def threshElGamalWordToDDHBit {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) : F.DDHDistinguisher :=
  fun n d u v w => do
    let view ← Feldman.simViewWord F threshold coalition n d (F.encode d u)
    let pk := encPair F.encDesc Feldman.encWordView (d, view)
    let choice ← adversary.choose n pk
    if valid n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
      let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
      let ct := encPair encBits encBits (F.encode d v, F.add (d, F.encode d w, encodeMsg d m))
      adversary.guess n choice.2 ct
    else
      return false

/-- Single hidden-bit uniform strict-PPT DDH distinguisher built from a word-level threshold
ElGamal adversary: flips one fair bit `bit ← ProbComp.uniform Bool`, runs
`threshElGamalWordToDDHBit`, and returns `guess ^^ bit`. -/
noncomputable def threshElGamalWordToDDH {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) : F.DDHDistinguisher :=
  fun n d u v w => do
    let bit ← ProbComp.uniform Bool
    let guess ← threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary bit
      n d u v w
    return guess ^^ bit

/-- `threshElGamalWordToDDHBit` is uniform strict PPT whenever `threshold`, `coalition`, `valid`,
`encodeMsg`, and `adversary` are efficient. -/
theorem isPPT_threshElGamalWordToDDHBit {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encPair F.encDesc encMsg) encBits)
    {threshold : F.Desc → ℕ} {coalition : F.Desc → List ℕ}
    (hthreshold : ComputableInPolyTime threshold F.encDesc encUnary)
    (hcoalition : ComputableInPolyTime coalition F.encDesc (encList encNat))
    {adversary : Encryption.AdversaryOf Msg}
    (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) (bit : Bool) :
    (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary bit).IsPPT := by
  have hid : ComputableInPolyTime (fun x : F.DDHInput => x) F.encDDHInput F.encDDHInput :=
    .id' (encIn := F.encDDHInput)
  have hsim : IsPPTOn F.encDDHInput Feldman.encWordView
      (fun x : F.DDHInput =>
        Feldman.simViewWord F threshold coalition x.secParam x.groupParameters
          (F.encode x.groupParameters x.leftPublic)) :=
    (Feldman.isPPTOn_simViewWord F hthreshold hcoalition).preprocess
      (prepare := fun x : F.DDHInput =>
        (x.secParam, x.groupParameters, F.encode x.groupParameters x.leftPublic))
      (.prod (F.encDDHInput_secParam_polyTime hid)
        (.prod (F.encDDHInput_groupParameters_polyTime hid)
          (F.encDDHInput_leftPublic_polyTime hid)))
  refine hsim.bind_with ?_
  have hp1 : ComputableInPolyTime (fun p : F.DDHInput × Feldman.WordView => p.1)
      (encPair F.encDDHInput Feldman.encWordView) F.encDDHInput := by fun_prop
  have hpk : ComputableInPolyTime
      (fun p : F.DDHInput × Feldman.WordView =>
        encPair F.encDesc Feldman.encWordView (p.1.groupParameters, p.2))
      (encPair F.encDDHInput Feldman.encWordView) encBits :=
    .encoding_comp (.prod (F.encDDHInput_groupParameters_polyTime hp1) (by fun_prop))
  have hchoose : IsPPTOn (encPair F.encDDHInput Feldman.encWordView)
      (Encryption.encChoiceOut encMsg)
      (fun p : F.DDHInput × Feldman.WordView =>
        adversary.choose p.1.secParam
          (encPair F.encDesc Feldman.encWordView (p.1.groupParameters, p.2))) :=
    hA.choose.on.preprocess (.prod (F.encDDHInput_secParam_polyTime hp1) hpk)
  refine hchoose.bind_with ?_
  have hq11 : ComputableInPolyTime
      (fun q : (F.DDHInput × Feldman.WordView) × Encryption.ChoiceOut Msg => q.1.1)
      (encPair (encPair F.encDDHInput Feldman.encWordView) (Encryption.encChoiceOut encMsg))
      F.encDDHInput := by fun_prop
  have hguard : ComputableInPolyTime
      (fun q : (F.DDHInput × Feldman.WordView) × Encryption.ChoiceOut Msg =>
        valid q.1.1.secParam
          (encPair F.encDesc Feldman.encWordView (q.1.1.groupParameters, q.1.2))
          q.2.1.1 q.2.1.2)
      (encPair (encPair F.encDDHInput Feldman.encWordView) (Encryption.encChoiceOut encMsg))
      encBool :=
    hvalid.comp (.prod (F.encDDHInput_secParam_polyTime hq11)
      (.prod (hpk.comp (by fun_prop)) (by fun_prop)))
  refine IsPPTOn.cond hguard ?_ (ComputableInPolyTime.const false).isPPTOn
  exact hA.guess.preprocess
    (prepare := fun q : (F.DDHInput × Feldman.WordView) × Encryption.ChoiceOut Msg =>
      (q.1.1.secParam, q.2.2, encPair encBits encBits
        (F.encode _ q.1.1.rightPublic,
          F.add (q.1.1.groupParameters, F.encode _ q.1.1.candidateShared,
            encodeMsg q.1.1.groupParameters (if bit then q.2.1.2 else q.2.1.1)))))
    (.prod (F.encDDHInput_secParam_polyTime hq11) <|
      .prod (by fun_prop) <|
      .encoding_comp <|
      .prod (F.encDDHInput_rightPublic_polyTime hq11) <|
      F.computableInPolyTime_add.comp <|
      .prod (F.encDDHInput_groupParameters_polyTime hq11) <|
      .prod (F.encDDHInput_candidateShared_polyTime hq11) <|
      hencMsg.comp <|
      .prod (F.encDDHInput_groupParameters_polyTime hq11) <|
      .ite' (encC := encBool) (.const bit) (by fun_prop) (by fun_prop))

/-- `threshElGamalWordToDDH` is uniform strict PPT (`PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`)
whenever `threshold`, `coalition`, `valid`, `encodeMsg`, and `adversary` are efficient. -/
theorem isPPT_threshElGamalWordToDDH {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encPair F.encDesc encMsg) encBits)
    {threshold : F.Desc → ℕ} {coalition : F.Desc → List ℕ}
    (hthreshold : ComputableInPolyTime threshold F.encDesc encUnary)
    (hcoalition : ComputableInPolyTime coalition F.encDesc (encList encNat))
    {adversary : Encryption.AdversaryOf Msg}
    (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) :
    (threshElGamalWordToDDH F valid encodeMsg threshold coalition adversary).IsPPT := by
  have hfalse := isPPT_threshElGamalWordToDDHBit F hvalid hencMsg hthreshold hcoalition hA false
  have htrue := isPPT_threshElGamalWordToDDHBit F hvalid hencMsg hthreshold hcoalition hA true
  refine (isPPTOn_uniform_bool F.encDDHInput).bind_with ?_
  have hbranch : IsPPTOn (encPair F.encDDHInput encBool) encBool
      (fun p : F.DDHInput × Bool =>
        threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary p.2
          p.1.secParam p.1.groupParameters p.1.leftPublic p.1.rightPublic p.1.candidateShared) := by
    have hcond : IsPPTOn (encPair F.encDDHInput encBool) encBool
        (fun p : F.DDHInput × Bool =>
          if p.2 = true then
            threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary true
              p.1.secParam p.1.groupParameters p.1.leftPublic p.1.rightPublic p.1.candidateShared
          else
            threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary false
              p.1.secParam p.1.groupParameters p.1.leftPublic p.1.rightPublic
              p.1.candidateShared) :=
      IsPPTOn.cond (condition := Prod.snd) (by fun_prop)
        (htrue.preprocess (by fun_prop)) (hfalse.preprocess (by fun_prop))
    exact hcond.congr fun p => by cases p.2 <;> rfl
  have hif : ComputableInPolyTime
      (fun p : (F.DDHInput × Bool) × Bool =>
        if p.2 = true then (if p.1.2 = true then false else true) else p.1.2)
      (encPair (encPair F.encDDHInput encBool) encBool) encBool :=
    .ite' (by fun_prop)
      (.ite' (by fun_prop) (.const false) (.const true))
      (by fun_prop)
  have hxor : ComputableInPolyTime (fun p : (F.DDHInput × Bool) × Bool => p.2 ^^ p.1.2)
      (encPair (encPair F.encDDHInput encBool) encBool) encBool :=
    hif.of_enc_eq fun ⟨⟨_, b⟩, g⟩ => by cases g <;> cases b <;> rfl
  exact hbranch.bind_with hxor.isPPTOn

/-- Replacing `Feldman.realWordViewDist` with `Feldman.simViewWord` changes the word-level
threshold IND-CPA game by at most total-variation distance `2⁻ⁿ`. -/
theorem closeTo_threshElGamalWordCPAGame_ddhReal {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (hcoal : ∀ d ∈ (setup n).support, (coalition d).length ≤ threshold d ∧
      ∀ x ∈ coalition d, (x : ZMod (F.order d)) ≠ 0) :
    CloseTo
      (threshElGamalWordCPAGame F valid encodeMsg setup threshold coalition adversary bit n)
      (F.ddhRealGame setup
        (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary bit) n)
      ((2 : ℝ≥0∞)⁻¹ ^ n) := by
  unfold threshElGamalWordCPAGame PrimeOrderGroupFamily.ddhRealGame Game.withSetup
    threshElGamalWordToDDHBit
  refine CloseTo.bind_right _ fun d hd => ?_
  rw [eval_ddhRealExperiment]
  refine CloseTo.bind_right _ fun s _ => ?_
  have hswap :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          ProbComp.eval do
            let view ← Feldman.simViewWord F threshold coalition n d
              (F.encode d (s • F.generator d))
            let pk := encPair F.encDesc Feldman.encWordView (d, view)
            let choice ← adversary.choose n pk
            if valid n pk (Encryption.ChoiceOut.msg₀ choice)
                (Encryption.ChoiceOut.msg₁ choice) then
              let m := if bit then Encryption.ChoiceOut.msg₁ choice
                else Encryption.ChoiceOut.msg₀ choice
              let ct := encPair encBits encBits
                (F.encode d (β • F.generator d),
                  F.add (d, F.encode d ((s * β) • F.generator d), encodeMsg d m))
              adversary.guess n choice.2 ct
            else
              return false) =
        (ProbComp.eval (Feldman.simViewWord F threshold coalition n d
          (F.encode d (s • F.generator d)))).bind fun view =>
          let pk := encPair F.encDesc Feldman.encWordView (d, view)
          (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
            if valid n pk (Encryption.ChoiceOut.msg₀ choice)
                (Encryption.ChoiceOut.msg₁ choice) then
              let m := if bit then Encryption.ChoiceOut.msg₁ choice
                else Encryption.ChoiceOut.msg₀ choice
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
                let ct := encPair encBits encBits
                  (F.encode d (β • F.generator d),
                    F.add (d, F.encode d ((s * β) • F.generator d), encodeMsg d m))
                ProbComp.eval (adversary.guess n choice.2 ct)
            else
              PMF.pure false := by
    simp only [ProbComp.eval_bind]
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
    refine pmf_bind_congr_support _ fun view _ => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
    refine pmf_bind_congr_support _ fun choice _ => ?_
    by_cases hv : valid n (encPair F.encDesc Feldman.encWordView (d, view))
        (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) = true
    · simp only [hv, ↓reduceIte]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      rw [show (pure false : ProbComp Bool).eval = PMF.pure false from ProbComp.eval_pure false]
      exact PMF.bind_const _ _
  rw [hswap]
  exact (Feldman.closeTo_realWordViewDist_simViewWord F threshold coalition n d
    (hcoal d hd).1 (hcoal d hd).2 s).bind_left _

/-- In the random DDH game, when `valid` admits only encoded group elements on `setup n`, the
uniform mask `γ • g` hides both candidate messages identically. -/
theorem ddhRandomGame_threshElGamalWordToDDHBit_false_eq_true {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hsound : ∀ d ∈ (setup n).support, ∀ view m₀ m₁,
      valid n (encPair F.encDesc Feldman.encWordView (d, view)) m₀ m₁ = true →
        (∃ x₀ : F.Carrier d, encodeMsg d m₀ = F.encode d x₀) ∧
          (∃ x₁ : F.Carrier d, encodeMsg d m₁ = F.encode d x₁)) :
    F.ddhRandomGame setup
        (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary false) n =
      F.ddhRandomGame setup
        (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary true) n := by
  unfold PrimeOrderGroupFamily.ddhRandomGame Game.withSetup threshElGamalWordToDDHBit
  refine pmf_bind_congr_support _ fun d hd => ?_
  rw [eval_ddhRandomExperiment, eval_ddhRandomExperiment]
  refine pmf_bind_congr_support _ fun s _ => ?_
  refine pmf_bind_congr_support _ fun β _ => ?_
  simp only [ProbComp.eval_bind, Bool.false_eq_true, ↓reduceIte]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
  refine pmf_bind_congr_support _ fun view _ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
  refine pmf_bind_congr_support _ fun choice _ => ?_
  by_cases hv : valid n (encPair F.encDesc Feldman.encWordView (d, view))
      (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) = true
  · simp only [hv, ↓reduceIte]
    obtain ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩ := hsound d hd view _ _ hv
    simp only [hx₀, hx₁, F.add_encode]
    rw [F.uniform_smul_generator_add d x₀ (fun z =>
          ProbComp.eval (adversary.guess n choice.2
            (encPair encBits encBits (F.encode d (β • F.generator d), F.encode d z)))),
      F.uniform_smul_generator_add d x₁ (fun z =>
          ProbComp.eval (adversary.guess n choice.2
            (encPair encBits encBits (F.encode d (β • F.generator d), F.encode d z))))]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

private theorem ddhRealGame_threshElGamalWordToDDH {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (n : ℕ) :
    F.ddhRealGame setup
        (threshElGamalWordToDDH F valid encodeMsg threshold coalition adversary) n =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (F.ddhRealGame setup
          (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary bit) n).map
          (· ^^ bit) := by
  unfold PrimeOrderGroupFamily.ddhRealGame Game.withSetup threshElGamalWordToDDH
  simp only [eval_ddhRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  have hinner : ∀ d : F.Desc,
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (PMF.uniformOfFintype Bool).bind fun bit =>
            (ProbComp.eval (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition
              adversary bit n d (a • F.generator d) (b • F.generator d)
              ((a * b) • F.generator d))).bind fun guess => PMF.pure (guess ^^ bit)) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            ProbComp.eval (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition
              adversary bit n d (a • F.generator d) (b • F.generator d)
              ((a * b) • F.generator d))).map (· ^^ bit) := by
    intro d
    calc
      _ = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
            (PMF.uniformOfFintype Bool).bind fun bit =>
              ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
                ProbComp.eval (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition
                  adversary bit n d (a • F.generator d) (b • F.generator d)
                  ((a * b) • F.generator d))).map (· ^^ bit) :=
          pmf_bind_congr_support _ fun a _ => bind_uniform_bool_swap _ _
      _ = _ := bind_uniform_bool_swap _ _
  calc
    (setup n).bind (fun d => _)
        = (setup n).bind (fun d =>
            (PMF.uniformOfFintype Bool).bind fun bit =>
              ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
                (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
                  ProbComp.eval (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition
                    adversary bit n d (a • F.generator d) (b • F.generator d)
                    ((a * b) • F.generator d))).map (· ^^ bit)) :=
          pmf_bind_congr_support _ fun d _ => hinner d
    _ = _ := bind_uniform_bool_swap _ _

private theorem ddhRandomGame_threshElGamalWordToDDH {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (n : ℕ) :
    F.ddhRandomGame setup
        (threshElGamalWordToDDH F valid encodeMsg threshold coalition adversary) n =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (F.ddhRandomGame setup
          (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary bit) n).map
          (· ^^ bit) := by
  unfold PrimeOrderGroupFamily.ddhRandomGame Game.withSetup threshElGamalWordToDDH
  simp only [eval_ddhRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  have hinner : ∀ d : F.Desc,
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
            (PMF.uniformOfFintype Bool).bind fun bit =>
              (ProbComp.eval (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition
                adversary bit n d (a • F.generator d) (b • F.generator d)
                (c • F.generator d))).bind fun guess => PMF.pure (guess ^^ bit)) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
              ProbComp.eval (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition
                adversary bit n d (a • F.generator d) (b • F.generator d)
                (c • F.generator d))).map (· ^^ bit) := by
    intro d
    calc
      _ = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
              (PMF.uniformOfFintype Bool).bind fun bit =>
                ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
                  ProbComp.eval (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition
                    adversary bit n d (a • F.generator d) (b • F.generator d)
                    (c • F.generator d))).map (· ^^ bit) :=
          pmf_bind_congr_support _ fun a _ =>
            pmf_bind_congr_support _ fun b _ => bind_uniform_bool_swap _ _
      _ = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
            (PMF.uniformOfFintype Bool).bind fun bit =>
              ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
                (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
                  ProbComp.eval (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition
                    adversary bit n d (a • F.generator d) (b • F.generator d)
                    (c • F.generator d))).map (· ^^ bit) :=
          pmf_bind_congr_support _ fun a _ => bind_uniform_bool_swap _ _
      _ = _ := bind_uniform_bool_swap _ _
  calc
    (setup n).bind (fun d => _)
        = (setup n).bind (fun d =>
            (PMF.uniformOfFintype Bool).bind fun bit =>
              ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
                (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
                  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
                    ProbComp.eval (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition
                      adversary bit n d (a • F.generator d) (b • F.generator d)
                      (c • F.generator d))).map (· ^^ bit)) :=
          pmf_bind_congr_support _ fun d _ => hinner d
    _ = _ := bind_uniform_bool_swap _ _

/-- **Concrete asymptotic-family threshold ElGamal IND-CPA bound**: at every security parameter
`n`, the distinguishing advantage is at most `2 * ddhAdv + 2 / 2 ^ n`, where `2 / 2 ^ n` accounts
for the two fair-coin Feldman view-simulation hops (`bit = false` and `bit = true`). -/
theorem advantage_threshElGamalWordCPAGame_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hcoal : ∀ d ∈ (setup n).support, (coalition d).length ≤ threshold d ∧
      ∀ x ∈ coalition d, (x : ZMod (F.order d)) ≠ 0)
    (hsound : ∀ d ∈ (setup n).support, ∀ view m₀ m₁,
      valid n (encPair F.encDesc Feldman.encWordView (d, view)) m₀ m₁ = true →
        (∃ x₀ : F.Carrier d, encodeMsg d m₀ = F.encode d x₀) ∧
          (∃ x₁ : F.Carrier d, encodeMsg d m₁ = F.encode d x₁)) :
    Game.advantage
        (threshElGamalWordCPAGame F valid encodeMsg setup threshold coalition adversary false n)
        (threshElGamalWordCPAGame F valid encodeMsg setup threshold coalition adversary true n) ≤
      2 * Game.advantage
        (F.ddhRealGame setup
          (threshElGamalWordToDDH F valid encodeMsg threshold coalition adversary) n)
        (F.ddhRandomGame setup
          (threshElGamalWordToDDH F valid encodeMsg threshold coalition adversary) n) +
      2 / (2 : ℝ≥0) ^ n := by
  have hhop : ∀ bit : Bool,
      Game.advantage
        (threshElGamalWordCPAGame F valid encodeMsg setup threshold coalition adversary bit n)
        (F.ddhRealGame setup
          (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary bit) n) ≤
        (2 : ℝ≥0)⁻¹ ^ n := by
    intro bit
    have hc := closeTo_threshElGamalWordCPAGame_ddhReal F valid encodeMsg setup threshold coalition
      adversary bit n hcoal
    rw [Game.closeTo_iff_coe_advantage_le] at hc
    rw [← ENNReal.coe_le_coe]
    simpa [ENNReal.inv_pow] using hc
  have hmid := Game.advantage_le_two_mul_uniform_bool_xor
    (fun bit => F.ddhRealGame setup
      (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary bit) n)
    (fun bit => F.ddhRandomGame setup
      (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary bit) n)
  rw [ddhRandomGame_threshElGamalWordToDDHBit_false_eq_true F valid encodeMsg setup threshold
      coalition adversary n hsound] at hmid
  rw [show Game.advantage
      (F.ddhRandomGame setup
        (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary true) n)
      (F.ddhRandomGame setup
        (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary true) n) = 0
      from nndist_self _,
    add_zero,
    ← ddhRealGame_threshElGamalWordToDDH F valid encodeMsg setup threshold coalition adversary n,
    ← ddhRandomGame_threshElGamalWordToDDH F valid encodeMsg setup threshold coalition adversary n]
    at hmid
  have htri :
      Game.advantage
          (threshElGamalWordCPAGame F valid encodeMsg setup threshold coalition adversary false n)
          (threshElGamalWordCPAGame F valid encodeMsg setup threshold coalition adversary true n) ≤
        Game.advantage
          (threshElGamalWordCPAGame F valid encodeMsg setup threshold coalition adversary false n)
          (F.ddhRealGame setup
            (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary false) n) +
        Game.advantage
          (F.ddhRealGame setup
            (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary false) n)
          (F.ddhRealGame setup
            (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary true) n) +
        Game.advantage
          (F.ddhRealGame setup
            (threshElGamalWordToDDHBit F valid encodeMsg threshold coalition adversary true) n)
          (threshElGamalWordCPAGame F valid encodeMsg setup threshold coalition adversary true n) :=
    (nndist_triangle _ _ _).trans (add_le_add (nndist_triangle _ _ _) le_rfl)
  calc
    _ ≤ (2 : ℝ≥0)⁻¹ ^ n +
          2 * Game.advantage
            (F.ddhRealGame setup
              (threshElGamalWordToDDH F valid encodeMsg threshold coalition adversary) n)
            (F.ddhRandomGame setup
              (threshElGamalWordToDDH F valid encodeMsg threshold coalition adversary) n) +
          (2 : ℝ≥0)⁻¹ ^ n := by
        refine htri.trans (add_le_add (add_le_add (hhop false) hmid) ?_)
        dsimp only [Game.advantage]
        rw [nndist_comm]
        exact hhop true
    _ = 2 * Game.advantage
          (F.ddhRealGame setup
            (threshElGamalWordToDDH F valid encodeMsg threshold coalition adversary) n)
          (F.ddhRandomGame setup
            (threshElGamalWordToDDH F valid encodeMsg threshold coalition adversary) n) +
        2 / (2 : ℝ≥0) ^ n := by
        rw [inv_pow, div_eq_mul_inv]
        ring

/-- **Asymptotic uniform strict-PPT threshold ElGamal IND-CPA security under `F.DDH setup`**:
for polynomial-time threshold and coalition maps (at most `threshold d` nonzero nodes), every
uniform strict-PPT adversary has negligible IND-CPA advantage. -/
theorem negligible_threshElGamalWordCPAGame_of_ddh {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (setup : ℕ → PMF F.Desc) (hDDH : F.DDH setup)
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encPair F.encDesc encMsg) encBits)
    {threshold : F.Desc → ℕ} {coalition : F.Desc → List ℕ}
    (hthreshold : ComputableInPolyTime threshold F.encDesc encUnary)
    (hcoalition : ComputableInPolyTime coalition F.encDesc (encList encNat))
    (hcoal : ∀ n, ∀ d ∈ (setup n).support, (coalition d).length ≤ threshold d ∧
      ∀ x ∈ coalition d, (x : ZMod (F.order d)) ≠ 0)
    (hsound : ∀ n, ∀ d ∈ (setup n).support, ∀ view m₀ m₁,
      valid n (encPair F.encDesc Feldman.encWordView (d, view)) m₀ m₁ = true →
        (∃ x₀ : F.Carrier d, encodeMsg d m₀ = F.encode d x₀) ∧
          (∃ x₁ : F.Carrier d, encodeMsg d m₁ = F.encode d x₁))
    {adversary : Encryption.AdversaryOf Msg}
    (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) :
    Negligible fun n =>
      Game.advantage
        (threshElGamalWordCPAGame F valid encodeMsg setup threshold coalition adversary false n)
        (threshElGamalWordCPAGame F valid encodeMsg setup threshold coalition adversary true n) :=
  by
  have hddh_neg : Negligible fun n =>
      Game.advantage
        (F.ddhRealGame setup
          (threshElGamalWordToDDH F valid encodeMsg threshold coalition adversary) n)
        (F.ddhRandomGame setup
          (threshElGamalWordToDDH F valid encodeMsg threshold coalition adversary) n) :=
    hDDH _ (isPPT_threshElGamalWordToDDH F hvalid hencMsg hthreshold hcoalition hA)
  have hinv : Negligible (fun n : ℕ => ((2 : ℝ≥0) ^ n)⁻¹) := by
    have hg : Negligible (fun n : ℕ => ((2 : ℝ≥0)⁻¹) ^ n) :=
      negligible_geometric (by norm_num : (2 : ℝ≥0)⁻¹ < 1)
    simpa only [inv_pow] using hg
  have hbound : Negligible
      ((fun n => Game.advantage
          (F.ddhRealGame setup
            (threshElGamalWordToDDH F valid encodeMsg threshold coalition adversary) n)
          (F.ddhRandomGame setup
            (threshElGamalWordToDDH F valid encodeMsg threshold coalition adversary) n)) +
        (fun n => Game.advantage
          (F.ddhRealGame setup
            (threshElGamalWordToDDH F valid encodeMsg threshold coalition adversary) n)
          (F.ddhRandomGame setup
            (threshElGamalWordToDDH F valid encodeMsg threshold coalition adversary) n)) +
        ((fun n : ℕ => ((2 : ℝ≥0) ^ n)⁻¹) + (fun n : ℕ => ((2 : ℝ≥0) ^ n)⁻¹))) :=
    (hddh_neg.add hddh_neg).add (hinv.add hinv)
  exact negligible_of_le hbound fun n => by
    have h := advantage_threshElGamalWordCPAGame_le F valid encodeMsg setup threshold coalition
      adversary n (hcoal n) (hsound n)
    simpa only [Pi.add_apply, two_mul, div_eq_mul_inv] using h

end AsymptoticINDCPA

/-! ### Unconditional Non-Vacuity Witness -/

open scoped NNReal in
/-- Concrete instantiation on `Cslib.Crypto.schnorrGroups` with `p = 23`, `q = 11`, `g = 2`,
`Party = Fin 5`, threshold `t = 2`, corrupted coalition `I = {0, 1}` (nodes `[1, 2]`), jointly
witnessing `reconstructMsg_honest`, `reconstructMsg_eq_of_validPartialDecrypt`, Chaum–Pedersen
soundness (`≤ 1 / 11`), fixed-group DDH bound, and asymptotic uniform strict-PPT
`threshElGamalWordToDDH` with concrete `2 * ddhAdv + 2 / 2 ^ n` bound. -/
example :
    ∃ (d : schnorrGroups.Desc)
      (params : Shamir.Params (ZMod (schnorrGroups.order d)) (Fin 5))
      (s β : ZMod (schnorrGroups.order d))
      (r : Shamir.Randomness params)
      (m : schnorrGroups.Carrier d)
      (S I : Finset (Fin 5))
      (hI : I.card ≤ params.threshold)
      (Aword : Encryption.Adversary),
      schnorrGroups.order d = 11 ∧
      reconstructMsg params S
        (encrypt (schnorrGroups.generator d) (s • schnorrGroups.generator d) β m).2
        (fun i : S => partialDecrypt (Shamir.share params r s i)
          (encrypt (schnorrGroups.generator d) (s • schnorrGroups.generator d) β m).1) = m ∧
      (∀ dec : S → schnorrGroups.Carrier d,
        (∀ i : S, validPartialDecrypt (ZMod (schnorrGroups.order d)) (schnorrGroups.generator d)
          (partyVK params (Feldman.commit params (schnorrGroups.generator d) s r) i)
          (encrypt (schnorrGroups.generator d) (s • schnorrGroups.generator d) β m).1 (dec i)) →
        reconstructMsg params S
          (encrypt (schnorrGroups.generator d) (s • schnorrGroups.generator d) β m).2 dec = m) ∧
      (∀ (n : ℕ) (a : schnorrGroups.Carrier d × schnorrGroups.Carrier d)
        (respond : ZMod (schnorrGroups.order d) → PMF (ZMod (schnorrGroups.order d))),
        Game.succProbability (do
          let c ← PMF.uniformOfFintype (ZMod (schnorrGroups.order d))
          let z ← respond c
          return (schnorrGroups.chaumPedersenProbFamily (n, d)).verify
            (schnorrGroups.generator d, s • schnorrGroups.generator d,
              (s + 1) • schnorrGroups.generator d) a c z) ≤ (11 : ℝ≥0)⁻¹) ∧
      (∀ A : ThreshElGamalAdversary schnorrGroups d params I,
        Game.advantage (threshElGamalCPAGame schnorrGroups d params I A false)
            (threshElGamalCPAGame schnorrGroups d params I A true) ≤
          2 * ddhAdvantage (schnorrGroups.order d) (schnorrGroups.generator d)
            (threshElGamalToDDH schnorrGroups d params I hI A)) ∧
      (threshElGamalWordToDDH schnorrGroups (fun _ _ _ _ => true) schnorrGroups.encodeBit
        (fun _ => 2) (fun _ => [1, 2]) Aword).IsPPT ∧
      (∀ n : ℕ,
        Game.advantage
          (threshElGamalWordCPAGame schnorrGroups (fun _ _ _ _ => true) schnorrGroups.encodeBit
            (fun _ => PMF.pure d) (fun _ => 2) (fun _ => [1, 2]) Aword false n)
          (threshElGamalWordCPAGame schnorrGroups (fun _ _ _ _ => true) schnorrGroups.encodeBit
            (fun _ => PMF.pure d) (fun _ => 2) (fun _ => [1, 2]) Aword true n) ≤
        2 * Game.advantage
          (schnorrGroups.ddhRealGame (fun _ => PMF.pure d)
            (threshElGamalWordToDDH schnorrGroups (fun _ _ _ _ => true) schnorrGroups.encodeBit
              (fun _ => 2) (fun _ => [1, 2]) Aword) n)
          (schnorrGroups.ddhRandomGame (fun _ => PMF.pure d)
            (threshElGamalWordToDDH schnorrGroups (fun _ _ _ _ => true) schnorrGroups.encodeBit
              (fun _ => 2) (fun _ => [1, 2]) Aword) n) +
        2 / (2 : ℝ≥0) ^ n) := by
  let d : schnorrGroups.Desc :=
    ⟨(23, 11, 2),
      { prime_modulus := by decide
        prime_order := by decide
        one_lt_generator := by decide
        generator_lt := by decide
        generator_pow := by decide }⟩
  let params : Shamir.Params (ZMod (schnorrGroups.order d)) (Fin 5) :=
    { threshold := 2
      threshold_lt_card := by decide
      point := fun i => (i.val + 1 : ZMod 11)
      point_injective := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | cases hij
      point_nonzero := by
        intro i
        change (i.val + 1 : ZMod 11) ≠ 0
        fin_cases i <;> decide }
  let s : ZMod (schnorrGroups.order d) := (7 : ZMod 11)
  let β : ZMod (schnorrGroups.order d) := (4 : ZMod 11)
  let r : Shamir.Randomness params := ![(3 : ZMod 11), (5 : ZMod 11)]
  let m : schnorrGroups.Carrier d :=
    (6 : ZMod (schnorrGroups.order d)) • schnorrGroups.generator d
  let S : Finset (Fin 5) := {0, 1, 2}
  let I : Finset (Fin 5) := {0, 1}
  let Aword : Encryption.Adversary :=
    { choose := fun _ _ => pure ((false, true), [])
      guess := fun _ _ _ => pure false }
  have hS : Shamir.authorized params S := by rw [Shamir.authorized]; decide
  have hI : I.card ≤ params.threshold := by decide
  have hAword : Aword.IsPPT :=
    { choose := (ComputableInPolyTime.const ((false, true), [])).isPPT
      guess := (ComputableInPolyTime.const false).isPPTOn }
  have hcheat : (s + 1) • schnorrGroups.generator d ≠
      partialDecrypt s (schnorrGroups.generator d) := by
    intro heq
    have h1 : s + 1 = s := schnorrGroups.smul_generator_injective d heq
    simp at h1
  have hcoal : ∀ d' ∈ (PMF.pure d : PMF schnorrGroups.Desc).support,
      ([1, 2] : List ℕ).length ≤ 2 ∧
        ∀ x ∈ ([1, 2] : List ℕ), (x : ZMod (schnorrGroups.order d')) ≠ 0 := by
    intro d' hd'
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd'
    subst hd'
    refine ⟨by decide, fun x hx => ?_⟩
    change (x : ZMod 11) ≠ 0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  have hsound : ∀ (n : ℕ), ∀ d' ∈ (PMF.pure d : PMF schnorrGroups.Desc).support,
      ∀ (_view : Feldman.WordView) (m₀ m₁ : Bool), true = true →
        (∃ x₀ : schnorrGroups.Carrier d', schnorrGroups.encodeBit d' m₀ =
            schnorrGroups.encode d' x₀) ∧
          (∃ x₁ : schnorrGroups.Carrier d', schnorrGroups.encodeBit d' m₁ =
            schnorrGroups.encode d' x₁) :=
    fun _ d' _ _ m₀ m₁ _ =>
      ⟨⟨schnorrGroups.bitElement d' m₀, schnorrGroups.encodeBit_eq_encode_bitElement d' m₀⟩,
        ⟨schnorrGroups.bitElement d' m₁, schnorrGroups.encodeBit_eq_encode_bitElement d' m₁⟩⟩
  refine ⟨d, params, s, β, r, m, S, I, hI, Aword, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact reconstructMsg_honest params (schnorrGroups.generator d) s β r m hS
  · exact fun dec hdec =>
      reconstructMsg_eq_of_validPartialDecrypt params (schnorrGroups.generator_ne_zero d)
        s β r m hS dec hdec
  · intro n a respond
    exact succProbability_cheatingPartialDecrypt_fixed_le schnorrGroups n d rfl hcheat a respond
  · exact fun A => advantage_threshElGamalCPAGame_le_ddh schnorrGroups d params I hI A
  · exact isPPT_threshElGamalWordToDDH schnorrGroups (.const true)
      schnorrGroups.computableInPolyTime_encodeBit (.const 2) (.const _) hAword
  · intro n
    exact advantage_threshElGamalWordCPAGame_le schnorrGroups (fun _ _ _ _ => true)
      schnorrGroups.encodeBit (fun _ => PMF.pure d) (fun _ => 2) (fun _ => [1, 2]) Aword n
      hcoal (hsound n)

end PaperLib.InformationTheory.Cryptography.ThresholdCrypto
