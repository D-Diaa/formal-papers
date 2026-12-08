/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
public import PaperLib.InformationTheory.Cryptography.SecretSharing.Feldman

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Threshold BLS Signatures (Boldyreva, PKC 2003)

This module formalizes Alexandra Boldyreva's non-interactive threshold BLS signature scheme
(PKC 2003), built over Shamir secret sharing (`Cslib.Crypto.Protocols.SecretSharing.Shamir`),
Feldman polynomial commitments (`PaperLib.InformationTheory.Cryptography.SecretSharing.Feldman`),
and bilinear pairings (`CslibFrontier.Crypto.Computational.Pairing.BLS`), proved under standard
Lean axioms.

## Protocol overview

Groups are written additively as vector spaces over a field $F$ (representing cyclic groups of
prime order $q$, so $c \cdot g$ corresponds to $g^c$). Given Shamir parameters
`params : Shamir.Params F Party` of threshold $t$ (any coalition of size $\ge t + 1$ is
authorized), a generator $g_1 \in G_1$, a bilinear pairing $e : G_0 \times G_1 \to G_T$, and a
Feldman commitment vector $C : \mathrm{Fin}(t + 1) \to G_1$:
- The master public key is $\mathrm{pk} = C_0$, and party $i$'s public verification key is
  `partyVK params C i` $= \sum_{j=0}^t x_i^j \cdot C_j$.
- On message hash $h \in G_0$, party $i$ produces partial signature `partialSign s_i h`
  $= s_i \cdot h$.
- Partial verification (`verifyPartial`) checks $e(\sigma_i, g_1) = e(h, \mathrm{vk}_i)$; full
  verification (`verifyFull`) checks $e(\sigma, g_1) = e(h, \mathrm{pk})$.
- Any authorized coalition $S$ aggregates partial signatures via Lagrange interpolation at $0$:
  `aggregateSig params S σ` $= \sum_{i \in S} \lambda_{S,i} \cdot \sigma_i$, where
  `lagrangeAtZero params S i` is the evaluation at $0$ of the Lagrange basis polynomial for $i$
  over $S$.

## Main definitions

- `lagrangeAtZero`: Lagrange interpolation coefficient at $0$ for a party in a coalition `S`
  (shared with `ThresholdElGamal`).
- `partyVK`: per-party public verification key derived from a Feldman commitment vector `C`
  (shared with `ThresholdElGamal`).
- `partialSign`, `verifyPartial`, `verifyFull`, `aggregateSig`: algebraic threshold BLS algorithms.
- `simPartialSig`: zero-error partial-signature simulator reconstructing party $i$'s partial
  signature from a full signature $\sigma = s \cdot h$ and $t$ corrupted shares on $J \cup \{0\}$.
- `ThreshBLSForger`, `ThreshBLSForger.CallBounded`, `threshBLSEufCmaGame`,
  `threshToSingleBLSForger`: static $t$-threshold random-oracle EUF-CMA game and zero-loss
  reduction to single-signer typed BLS (`PairingGroupFamily.blsTypedROMScheme`).

## Main results

- `sum_lagrangeAtZero_mul_eq_reconstruct`, `sum_lagrangeAtZero_mul_share_eq_secret`,
  `sum_lagrangeAtZero_smul_partyVK`: core Lagrange reconstruction identities.
- `verifyPartial_honest`, `partialSign_unique_of_verifyPartial`, `aggregateSig_honest`:
  completeness and uniqueness of honest partial signatures.
- `verifyFull_aggregateSig_of_verifyPartial`, `aggregateSig_eq_of_verifyPartial`,
  `aggregateSig_eq_of_verifyPartial_two`: unconditional robustness and cross-coalition signature
  uniqueness for arbitrary commitment vectors `C` (without assuming honest dealing).
- `simPartialSig_eq_partialSign`, `simPartialSig_mem`: exact algebraic correctness of the Lagrange
  partial-signature simulator.
- `threshBLSEufCmaGame_eq_single`, `succProbability_threshBLSEufCmaGame_eq_single`: exact
  zero-loss equality between static $t$-threshold BLS EUF-CMA and single-signer typed BLS EUF-CMA.
- `succProbability_threshBLSEufCmaGame_le_coCdh`: quantitative Coron co-CDH security bound
  `≤ 2.72 * (Qs + 1) * coCdhSuccProb` with zero additional threshold loss.

## Scope and modeling boundaries

- **Asymmetric pairing generalization**: the algebraic layer and `PairingGroupFamily` reduction
  support general asymmetric bilinear maps $e : G_0 \times G_1 \to G_T$ (type-3 compatible),
  specializing directly to Boldyreva's symmetric setting $G_0 = G_1$.
- **Trusted Feldman dealing**: key generation samples a uniform Shamir secret $s$ and tail
  randomness $r$ directly, rather than executing a distributed key-generation protocol (e.g.,
  GJKR DKG).
- **Static corruption and freshness**: the corrupted set `I` (`|I| ≤ t`) is fixed before key
  generation. Partial-signing queries `(i, m)` with `i ∈ I` are answered without logging `m`,
  while queries with `i ∉ I` log `m` as signed; the forgery `m*` must satisfy `m* ∉ signed`.
  This matches Boldyreva (PKC 2003, §3), where signing oracle queries return honest shares and
  forgeries target unqueried messages (and is exact for worst-case `|I| = t`, where any single
  honest partial signature yields the full signature).
- **Fixed-group typed ROM**: `threshBLSEufCmaGame` reduces to `P.blsTypedROMScheme d` at fixed
  parameters `d` with exact uniform sampling in `ZMod (P.G₀.order d)` and `G₀.Carrier d` (as in
  `PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le`).

## References

- A. Boldyreva, *Threshold Signatures, Multisignatures and Blind Signatures Based on the
  Gap-Diffie-Hellman-Group Signature Scheme*, PKC 2003, LNCS 2567, pp. 31–46,
  doi:10.1007/3-540-36288-6_3.
- D. Boneh, B. Lynn, and H. Shacham, *Short Signatures from the Weil Pairing*,
  ASIACRYPT 2001 / Journal of Cryptology 17(4), pp. 297–319, 2004,
  doi:10.1007/s00145-004-0314-9.
- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6,
  Section 15.5.1 (BLS signatures, pp. 627–629) and Section 22.5.2 (threshold BLS, pp. 977–978).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ThresholdCrypto

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open PaperLib.InformationTheory.Cryptography.SecretSharing

/-! ### Shared Lagrange Weights and Feldman Per-Party Verification Keys -/

section Shared

variable {F Party G : Type*} [Field F] [Fintype Party]

/-- Lagrange interpolation weight at `0` for party `i ∈ S`, defined directly as the evaluation at
`0` of the Lagrange basis polynomial over `S.attach`. -/
@[expose] noncomputable def lagrangeAtZero [DecidableEq Party] (params : Shamir.Params F Party)
    (S : Finset Party) (i : S) : F :=
  (Lagrange.basis S.attach (fun j : S => params.point j) i).eval 0

/-- `lagrangeAtZero` agrees identically with `Shamir.Polynomial.lagrangeWeightAtZero`. -/
theorem lagrangeAtZero_eq_lagrangeWeightAtZero [DecidableEq Party]
    (params : Shamir.Params F Party) (S : Finset Party) (i : S) :
    lagrangeAtZero params S i =
      Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) i := by
  rw [Shamir.Polynomial.lagrangeWeightAtZero_eq_eval_basis, lagrangeAtZero,
    Finset.attach_eq_univ]

/-- The `lagrangeAtZero`-weighted sum of shares equals `Shamir.reconstruct`. -/
theorem sum_lagrangeAtZero_mul_eq_reconstruct [DecidableEq Party]
    (params : Shamir.Params F Party) (S : Finset Party) (σ : S → F) :
    ∑ i : S, lagrangeAtZero params S i * σ i = Shamir.reconstruct params S σ := by
  have hrec : Shamir.reconstruct params S σ =
      ∑ i : S, σ i * Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) i :=
    Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero (fun j : S => params.point j) σ
  rw [hrec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lagrangeAtZero_eq_lagrangeWeightAtZero, mul_comm]

/-- For any authorized coalition `S`, combining honest Shamir shares with `lagrangeAtZero` recovers
the secret `s`. -/
theorem sum_lagrangeAtZero_mul_share_eq_secret [DecidableEq Party]
    (params : Shamir.Params F Party) (r : Shamir.Randomness params) (s : F)
    {S : Finset Party} (hS : Shamir.authorized params S) :
    ∑ i : S, lagrangeAtZero params S i * Shamir.share params r s i = s := by
  rw [sum_lagrangeAtZero_mul_eq_reconstruct]
  exact Shamir.reconstruct_share_eq_secret params r s hS

/-- For any authorized coalition `S` and exponent `j ≤ params.threshold`, the `lagrangeAtZero`
combination of `(params.point i) ^ j` is `1` for `j = 0` and `0` for `j > 0`. -/
theorem sum_lagrangeAtZero_mul_pow [DecidableEq Party] (params : Shamir.Params F Party)
    {S : Finset Party} (hS : Shamir.authorized params S) (j : Fin (params.threshold + 1)) :
    ∑ i : S, lagrangeAtZero params S i * (params.point i) ^ (j : ℕ) =
      if j = 0 then 1 else 0 := by
  let x : S → F := fun i => params.point i
  have hx_inj : Function.Injective x := params.point_injective.comp Subtype.val_injective
  have hdeg : ((Polynomial.X : Polynomial F) ^ (j : ℕ)).degree < Fintype.card S := by
    rw [Polynomial.degree_X_pow, Fintype.card_coe]
    exact_mod_cast lt_of_lt_of_le j.isLt hS
  have hre := Shamir.Polynomial.reconstruct_eq_constantCoeff_of_eval_eq hx_inj hdeg
  rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero] at hre
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hre
  have hsum : ∑ i : S, lagrangeAtZero params S i * (x i) ^ (j : ℕ) =
      ∑ i : S, (x i) ^ (j : ℕ) * Shamir.Polynomial.lagrangeWeightAtZero x i :=
    Finset.sum_congr rfl fun i _ => by rw [lagrangeAtZero_eq_lagrangeWeightAtZero, mul_comm]
  rw [hsum, hre, Polynomial.constantCoeff_apply, Polynomial.coeff_X_pow]
  by_cases hj : j = 0
  · subst hj; simp
  · have hjne : (0 : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
    simp [hjne, hj]

variable [AddCommGroup G] [Module F G]

/-- Per-party public verification key derived from a Feldman commitment vector `C`:
`vk_i = ∑_{j=0}^t x_i^j • C_j`. -/
@[expose] def partyVK (params : Shamir.Params F Party) (C : Fin (params.threshold + 1) → G)
    (i : Party) : G :=
  ∑ j : Fin (params.threshold + 1), (params.point i) ^ (j : ℕ) • C j

/-- Feldman share verification is precisely checking `v • g = partyVK params C i`. -/
theorem verifyShare_iff_eq_partyVK (params : Shamir.Params F Party) (g : G)
    (C : Fin (params.threshold + 1) → G) (i : Party) (v : F) :
    Feldman.verifyShare params g C i v ↔ v • g = partyVK params C i :=
  Iff.rfl

/-- For an honest Feldman commitment vector `C = Feldman.commit params g s r`, party `i`'s
verification key equals `(Shamir.share params r s i) • g`. -/
theorem partyVK_commit (params : Shamir.Params F Party) (g : G) (s : F)
    (r : Shamir.Randomness params) (i : Party) :
    partyVK params (Feldman.commit params g s r) i = Shamir.share params r s i • g :=
  (Feldman.verifyShare_honest params g s r i).symm

/-- For **any** commitment vector `C` (not necessarily from an honest dealing) and any authorized
coalition `S`, the `lagrangeAtZero`-weighted sum of per-party verification keys equals `C 0`. -/
theorem sum_lagrangeAtZero_smul_partyVK [DecidableEq Party] (params : Shamir.Params F Party)
    (C : Fin (params.threshold + 1) → G) {S : Finset Party} (hS : Shamir.authorized params S) :
    ∑ i : S, lagrangeAtZero params S i • partyVK params C i = C 0 := by
  calc
    ∑ i : S, lagrangeAtZero params S i • partyVK params C i
        = ∑ i : S, ∑ j : Fin (params.threshold + 1),
            (lagrangeAtZero params S i * (params.point i) ^ (j : ℕ)) • C j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [partyVK, Finset.smul_sum, smul_smul]
    _ = ∑ j : Fin (params.threshold + 1),
          ∑ i : S, (lagrangeAtZero params S i * (params.point i) ^ (j : ℕ)) • C j :=
          Finset.sum_comm
    _ = ∑ j : Fin (params.threshold + 1),
          (∑ i : S, lagrangeAtZero params S i * (params.point i) ^ (j : ℕ)) • C j := by
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_smul ..).symm
    _ = ∑ j : Fin (params.threshold + 1), (if j = 0 then (1 : F) else 0) • C j := by
          refine Finset.sum_congr rfl fun j _ => by rw [sum_lagrangeAtZero_mul_pow params hS j]
    _ = C 0 := by simp

end Shared

/-! ### Algebraic Threshold BLS Core -/

section AlgebraicBLS

variable {F Party G₀ G₁ Gₜ : Type*} [Field F] [Fintype Party]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Threshold BLS partial signature of a party holding secret share `s_i` on hash point `h`. -/
@[expose] def partialSign (s_i : F) (h : G₀) : G₀ :=
  s_i • h

/-- Verification equation for a threshold BLS partial signature `σ_i` against per-party
verification key `vk_i`: `e(σ_i, g₁) = e(h, vk_i)`. -/
@[expose] def verifyPartial (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (vk_i : G₁) (h σ_i : G₀) :
    Prop :=
  pair σ_i g₁ = pair h vk_i

/-- Verification equation for a full BLS signature `σ` against master public key `pk`:
`e(σ, g₁) = e(h, pk)`. -/
@[expose] def verifyFull (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ pk : G₁) (h σ : G₀) : Prop :=
  pair σ g₁ = pair h pk

/-- Aggregate partial signatures `σ : S → G₀` of a coalition `S` into a full BLS signature via
Lagrange interpolation at `0` in the exponent. -/
@[expose] noncomputable def aggregateSig [DecidableEq Party] (params : Shamir.Params F Party)
    (S : Finset Party) (σ : S → G₀) : G₀ :=
  ∑ i : S, lagrangeAtZero params S i • σ i

/-- **Completeness** (Boldyreva, PKC 2003): an honest party's partial signature verifies against its
Feldman-derived public verification key. -/
theorem verifyPartial_honest (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (params : Shamir.Params F Party) (s : F) (r : Shamir.Randomness params) (i : Party)
    (h : G₀) :
    verifyPartial pair g₁ (partyVK params (Feldman.commit params g₁ s r) i) h
      (partialSign (Shamir.share params r s i) h) := by
  rw [verifyPartial, partialSign, partyVK_commit, LinearMap.map_smul₂, map_smul]

/-- **Partial signature uniqueness**: under right-non-degeneracy of `pair` at `g₁`, if
`vk_i = s_i • g₁`, then `σ` passes `verifyPartial` iff `σ = s_i • h`. -/
theorem partialSign_unique_of_verifyPartial {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : ∀ σ : G₀, pair σ g₁ = 0 → σ = 0) {vk_i : G₁} {s_i : F} (hvk : vk_i = s_i • g₁)
    (h σ : G₀) :
    verifyPartial pair g₁ vk_i h σ ↔ σ = partialSign s_i h := by
  constructor
  · intro hver
    have hdiff : pair (σ - s_i • h) g₁ = 0 := by
      rw [map_sub, LinearMap.sub_apply, hver, hvk, map_smul, LinearMap.map_smul₂, sub_self]
    exact sub_eq_zero.mp (hpair _ hdiff)
  · rintro rfl
    rw [verifyPartial, partialSign, hvk, LinearMap.map_smul₂, map_smul]

/-- Aggregating honest partial signatures over any authorized coalition `S` yields `s • h`. -/
theorem aggregateSig_honest [DecidableEq Party] (params : Shamir.Params F Party)
    (s : F) (r : Shamir.Randomness params) {S : Finset Party} (hS : Shamir.authorized params S)
    (h : G₀) :
    aggregateSig params S (fun i : S => partialSign (Shamir.share params r s i) h) = s • h := by
  calc
    aggregateSig params S (fun i : S => partialSign (Shamir.share params r s i) h)
        = (∑ i : S, lagrangeAtZero params S i * Shamir.share params r s i) • h := by
          rw [aggregateSig, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => by rw [partialSign, smul_smul]
    _ = s • h := by rw [sum_lagrangeAtZero_mul_share_eq_secret params r s hS]

/-- **Robustness** (Boldyreva, PKC 2003): for **any** commitment vector `C` (without assuming an
honest dealing) and any authorized coalition `S`, aggregating verified partial signatures always
produces a signature verifying under the master public key `C 0`. -/
theorem verifyFull_aggregateSig_of_verifyPartial [DecidableEq Party]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (params : Shamir.Params F Party)
    (C : Fin (params.threshold + 1) → G₁) {S : Finset Party} (hS : Shamir.authorized params S)
    (h : G₀) (σ : S → G₀)
    (hver : ∀ i : S, verifyPartial pair g₁ (partyVK params C i) h (σ i)) :
    verifyFull pair g₁ (C 0) h (aggregateSig params S σ) := by
  rw [verifyFull, aggregateSig, map_sum, LinearMap.sum_apply]
  calc
    ∑ i : S, pair (lagrangeAtZero params S i • σ i) g₁
        = ∑ i : S, lagrangeAtZero params S i • pair h (partyVK params C i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [LinearMap.map_smul₂, hver i]
    _ = pair h (∑ i : S, lagrangeAtZero params S i • partyVK params C i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => (map_smul ..).symm
    _ = pair h (C 0) := by rw [sum_lagrangeAtZero_smul_partyVK params C hS]

/-- **Signature uniqueness** (Boldyreva, PKC 2003): under right-non-degeneracy of `pair` at `g₁`,
if `C 0 = s • g₁`, any authorized coalition `S` with verified partial signatures aggregates to the
unique BLS signature `s • h`, independent of `S`. -/
theorem aggregateSig_eq_of_verifyPartial [DecidableEq Party]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁} (hpair : ∀ σ : G₀, pair σ g₁ = 0 → σ = 0)
    (params : Shamir.Params F Party) (C : Fin (params.threshold + 1) → G₁)
    {s : F} (hC0 : C 0 = s • g₁) {S : Finset Party} (hS : Shamir.authorized params S)
    (h : G₀) (σ : S → G₀)
    (hver : ∀ i : S, verifyPartial pair g₁ (partyVK params C i) h (σ i)) :
    aggregateSig params S σ = s • h := by
  have hfull := verifyFull_aggregateSig_of_verifyPartial pair g₁ params C hS h σ hver
  exact (partialSign_unique_of_verifyPartial hpair hC0 h _).mp hfull

/-- **Cross-coalition signature uniqueness**: under right-non-degeneracy, even without knowing the
discrete logarithm of `C 0`, any two authorized coalitions `S₁` and `S₂` with verified partial
signatures against the same commitment vector `C` aggregate to the exact same signature. -/
theorem aggregateSig_eq_of_verifyPartial_two [DecidableEq Party]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁} (hpair : ∀ σ : G₀, pair σ g₁ = 0 → σ = 0)
    (params : Shamir.Params F Party) (C : Fin (params.threshold + 1) → G₁)
    {S₁ S₂ : Finset Party} (hS₁ : Shamir.authorized params S₁) (hS₂ : Shamir.authorized params S₂)
    (h : G₀) (σ₁ : S₁ → G₀) (σ₂ : S₂ → G₀)
    (hver₁ : ∀ i : S₁, verifyPartial pair g₁ (partyVK params C i) h (σ₁ i))
    (hver₂ : ∀ i : S₂, verifyPartial pair g₁ (partyVK params C i) h (σ₂ i)) :
    aggregateSig params S₁ σ₁ = aggregateSig params S₂ σ₂ := by
  have h₁ := verifyFull_aggregateSig_of_verifyPartial pair g₁ params C hS₁ h σ₁ hver₁
  have h₂ := verifyFull_aggregateSig_of_verifyPartial pair g₁ params C hS₂ h σ₂ hver₂
  have hdiff : pair (aggregateSig params S₁ σ₁ - aggregateSig params S₂ σ₂) g₁ = 0 := by
    rw [map_sub, LinearMap.sub_apply, h₁, h₂, sub_self]
  exact sub_eq_zero.mp (hpair _ hdiff)

/-- Every `PairingGroupFamily` satisfies the right-non-degeneracy hypothesis at `P.G₁.generator d`.
-/
theorem pairingGroupFamily_nondegenerate (P : PairingGroupFamily) (d : P.G₀.Desc)
    (σ : P.G₀.Carrier d) (h : P.pair d σ (P.G₁.generator d) = 0) : σ = 0 :=
  P.pair_right_generator_injective d (by dsimp only; rw [h, map_zero, LinearMap.zero_apply])

/-! ### Zero-Error Partial-Signature Simulator -/

/-- Zero-error partial-signature simulator (Boldyreva, PKC 2003): given a full signature
`σ_full = s • h` and scalar shares `σ_J : J → F` on a set `J` of parties, reconstruct party `i`'s
partial signature using the Lagrange basis on `J ∪ {0}`:
`L_0(x_i) • σ_full + ∑_{l ∈ J} L_l(x_i) • (σ_J l • h)`. -/
@[expose] noncomputable def simPartialSig [DecidableEq Party] (params : Shamir.Params F Party)
    (J : Finset Party) (h σ_full : G₀) (σ_J : J → F) (i : Party) : G₀ :=
  (Lagrange.basis (Finset.insertNone J) params.pointOrZero none).eval (params.point i) • σ_full +
    ∑ l : J,
      (Lagrange.basis (Finset.insertNone J) params.pointOrZero (some l.1)).eval (params.point i) •
        (σ_J l • h)

/-- **Exact simulation identity** (Boldyreva, PKC 2003): whenever `params.threshold ≤ J.card`,
`simPartialSig` fed `s • h` and the honest Shamir shares on `J` equals party `i`'s honest partial
signature `(Shamir.share params r s i) • h` for **every** party `i : Party`. -/
theorem simPartialSig_eq_partialSign [DecidableEq Party] (params : Shamir.Params F Party)
    {J : Finset Party} (hJ : params.threshold ≤ J.card) (h : G₀) (s : F)
    (r : Shamir.Randomness params) (i : Party) :
    simPartialSig params J h (s • h) (fun l : J => Shamir.share params r s l) i =
      partialSign (Shamir.share params r s i) h := by
  rw [partialSign, Shamir.share_smul_eq_eval_basis_smul_add_sum params r s hJ i h, simPartialSig]
  congr 1
  exact Finset.sum_attach J fun l =>
    (Lagrange.basis (Finset.insertNone J) params.pointOrZero (some l)).eval (params.point i) •
      (Shamir.share params r s l • h)

/-- On any party `l ∈ J`, `simPartialSig` reproduces `σ_J l • h` unconditionally. -/
theorem simPartialSig_mem [DecidableEq Party] (params : Shamir.Params F Party)
    (J : Finset Party) (h σ_full : G₀) (σ_J : J → F) (l : J) :
    simPartialSig params J h σ_full σ_J l.1 = partialSign (σ_J l) h := by
  have hinj := params.pointOrZero_injective.injOn (s := (Finset.insertNone J : Set (Option Party)))
  have hmem : (some l.1 : Option Party) ∈ Finset.insertNone J := by simp [l.2]
  have hnone : (Lagrange.basis (Finset.insertNone J) params.pointOrZero none).eval
      (params.point l.1) = 0 := by
    rw [← Shamir.Params.pointOrZero_some]
    exact Lagrange.eval_basis_of_ne (by simp : (none : Option Party) ≠ some l.1) hmem
  rw [simPartialSig, hnone, zero_smul, zero_add]
  rw [Finset.sum_eq_single l]
  · have hself : (Lagrange.basis (Finset.insertNone J) params.pointOrZero (some l.1)).eval
        (params.point l.1) = 1 := by
      rw [← Shamir.Params.pointOrZero_some]
      exact Lagrange.eval_basis_self hinj hmem
    rw [hself, one_smul, partialSign]
  · intro k _ hkl
    have hne : (some k.1 : Option Party) ≠ some l.1 := fun heq =>
      hkl (Subtype.ext (Option.some.inj heq))
    have hzero : (Lagrange.basis (Finset.insertNone J) params.pointOrZero (some k.1)).eval
        (params.point l.1) = 0 := by
      rw [← Shamir.Params.pointOrZero_some]
      exact Lagrange.eval_basis_of_ne hne hmem
    rw [hzero, zero_smul]
  · intro hl; exact (hl (Finset.mem_univ l)).elim

end AlgebraicBLS

/-! ### Zero-Loss Static `t`-Threshold EUF-CMA Reduction to Single-Signer BLS / co-CDH -/

section ThresholdEUFCMA

open scoped NNReal

variable (P : PairingGroupFamily) (d : P.G₀.Desc)
  {Party : Type} [Fintype Party] [DecidableEq Party]
  (params : Shamir.Params (ZMod (P.G₀.order d)) Party) (I : Finset Party)

/-- Static-corruption threshold BLS forger in the random-oracle model: given explicit coins, the
Feldman commitment vector `C`, and the corrupted coalition's shares `s|_I`, it makes adaptive
partial-signing queries `(i, m)` and random-oracle hash queries `q`, then outputs a candidate full
forgery `(msg, sig)`. -/
structure ThreshBLSForger where
  /-- The forger's private randomness type. -/
  Coins : Type
  /-- Distribution over the forger's private coins. -/
  coins : PMF Coins
  /-- Adaptive forging program with partial-signing channel `.inl (i, m)` and hash channel
  `.inr q`. -/
  forge :
    (Fin (params.threshold + 1) → P.G₁.Carrier d) × (I → ZMod (P.G₀.order d)) →
    Coins →
    OracleComp (ROMSignature.ForgerSpec (Party × List Bool) (List Bool)
      (P.G₀.Carrier d) (P.G₀.Carrier d)) (List Bool × P.G₀.Carrier d)

variable {P d params I} in
/-- Call budget for a `ThreshBLSForger`: at most `signs` partial-signing queries and at most
`hashes` random-oracle hash queries along every execution path. -/
def ThreshBLSForger.CallBounded (A : ThreshBLSForger P d params I) (signs hashes : ℕ) : Prop :=
  ∀ view coins,
    IsCostBounded ROMSignature.signingCost (A.forge view coins) signs ∧
    IsCostBounded ROMSignature.hashCost (A.forge view coins) hashes

/-- Oracle handler for the static-corruption threshold BLS EUF-CMA experiment with secret `α` and
Shamir tail randomness `r`. Hash queries consult the shared lazy random oracle; partial-signing
queries `(i, m)` return `(share params r α i) • H(m)`, logging `m` whenever `i ∉ I`. -/
noncomputable def threshBLSHandler [Fintype (P.G₀.Carrier d)]
    (α : ZMod (P.G₀.order d)) (r : Shamir.Randomness params) :
    (q : (Party × List Bool) ⊕ List Bool) →
      StateT (List (List Bool × P.G₀.Carrier d) × List (List Bool)) PMF
        (ROMSignature.ForgerSpec (Party × List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d) q)
  | .inl (i, m) => fun state => do
      let res ← (ROMSignature.oracle (P.G₀.Carrier d) m).run state.1
      let signed' := if i ∈ I then state.2 else m :: state.2
      return (partialSign (Shamir.share params r α i) res.1, (res.2, signed'))
  | .inr q => fun state => do
      let res ← (ROMSignature.oracle (P.G₀.Carrier d) q).run state.1
      return (res.1, (res.2, state.2))

/-- **Static `t`-threshold BLS EUF-CMA game** (Boldyreva, PKC 2003, §3) over `P` at parameters `d`:
sample a uniform master secret `α` and Shamir tail randomness `r`, publish the Feldman commitment
vector `C` (`C 0 = α • g₁`) together with the corrupted shares `s|_I`, run `A` with adaptive
partial-signing and random-oracle queries, and accept iff `A`'s output `(msg, sig)` verifies under
`C 0` on the shared random oracle and `msg` was never queried to an honest partial signer
(`i ∉ I`). -/
noncomputable def threshBLSEufCmaGame [Fintype (P.G₀.Carrier d)]
    (A : ThreshBLSForger P d params I) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let r ← PMF.uniformOfFintype (Shamir.Randomness params)
  let view := (Feldman.commit params (P.G₁.generator d) α r,
    fun i : I => Shamir.share params r α i)
  let c ← A.coins
  let forged ← (interpret (threshBLSHandler P d params I α r) (A.forge view c)).run ([], [])
  let ⟨⟨msg, sig⟩, cache, signed⟩ := forged
  let verified ← (interpret (ROMSignature.oracle (P.G₀.Carrier d))
    ((P.blsTypedROMScheme d).verify (view.1 0) msg sig)).run cache
  return (verified.1 && !(signed.contains msg))

private theorem pmf_bind_congr_support {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).mpr ha)]

omit [DecidableEq Party] in
private noncomputable def extendCoalition (hI : I.card ≤ params.threshold) : Finset Party :=
  Classical.choose (Finset.exists_superset_card_eq hI (le_of_lt params.threshold_lt_card))

omit [DecidableEq Party] in
private theorem subset_extendCoalition (hI : I.card ≤ params.threshold) :
    I ⊆ extendCoalition P d params I hI :=
  (Classical.choose_spec
    (Finset.exists_superset_card_eq hI (le_of_lt params.threshold_lt_card))).1

omit [DecidableEq Party] in
private theorem card_extendCoalition (hI : I.card ≤ params.threshold) :
    (extendCoalition P d params I hI).card = params.threshold :=
  (Classical.choose_spec
    (Finset.exists_superset_card_eq hI (le_of_lt params.threshold_lt_card))).2

omit [DecidableEq Party] in
private theorem share_restrict_bijective {J : Finset Party} (hJ : J.card = params.threshold)
    (α : ZMod (P.G₀.order d)) :
    Function.Bijective (fun (r : Shamir.Randomness params) (l : J) =>
      Shamir.share params r α l) := by
  classical
  have hsurj : Function.Surjective (fun (r : Shamir.Randomness params) (l : J) =>
      Shamir.share params r α l) := fun σ =>
    ⟨Shamir.interpCoeffs params J hJ.le α σ,
      funext (Shamir.share_interpCoeffs params J hJ.le α σ)⟩
  have hcard : Fintype.card (Shamir.Randomness params) =
      Fintype.card (J → ZMod (P.G₀.order d)) := by
    simp [Shamir.Randomness, hJ]
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩

/-- Deterministic oracle translator turning threshold partial-signing queries into single-signer
BLS signing and hash queries using simulated shares `σ_J` on an extended `t`-subset `J ⊇ I`. -/
private noncomputable def simOracleMorphism (J : Finset Party) (hIJ : I ⊆ J)
    (σ_J : J → ZMod (P.G₀.order d)) :
    (q : (Party × List Bool) ⊕ List Bool) →
      OracleComp (ROMSignature.ForgerSpec (List Bool) (List Bool)
        (P.G₀.Carrier d) (P.G₀.Carrier d))
        (ROMSignature.ForgerSpec (Party × List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d) q)
  | .inl (i, m) =>
      if hi : i ∈ I then do
        let h ← OracleComp.query (spec := ROMSignature.ForgerSpec (List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inr m)
        return partialSign (σ_J ⟨i, hIJ hi⟩) h
      else do
        let σ_full ← OracleComp.query (spec := ROMSignature.ForgerSpec (List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inl m)
        let h ← OracleComp.query (spec := ROMSignature.ForgerSpec (List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inr m)
        return simPartialSig params J h σ_full σ_J i
  | .inr q =>
      OracleComp.query (spec := ROMSignature.ForgerSpec (List Bool) (List Bool)
        (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inr q)

/-- **Zero-loss reduction from static `t`-threshold BLS to single-signer BLS** (Boldyreva, PKC
2003, Theorem 3.2): extend `I` to `J` of size `params.threshold`, sample uniform shares
`σ_J : J → ZMod q`, interpolate the simulated Feldman commitment vector `simCommitFull` from the
challenge public key `pk`, and simulate every honest partial-signing query `(i, m)` via
`simPartialSig` using a single call to the single-signer BLS signing oracle on `m`. -/
noncomputable def threshToSingleBLSForger (hI : I.card ≤ params.threshold)
    (A : ThreshBLSForger P d params I) :
    ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d) where
  Coins := A.Coins × (extendCoalition P d params I hI → ZMod (P.G₀.order d))
  coins := A.coins.bind fun c =>
    (PMF.uniformOfFintype (extendCoalition P d params I hI → ZMod (P.G₀.order d))).map fun σ_J =>
      (c, σ_J)
  forge pk coins :=
    let J := extendCoalition P d params I hI
    let hIJ := subset_extendCoalition P d params I hI
    let C := Feldman.simCommitFull params (P.G₁.generator d) J pk coins.2
    let view := (C, fun i : I => coins.2 ⟨i.1, hIJ i.2⟩)
    interpret (simOracleMorphism P d params I J hIJ coins.2) (A.forge view coins.1)

private theorem isCostBounded_interpret_simOracleMorphism_sign
    (J : Finset Party) (hIJ : I ⊆ J) (σ_J : J → ZMod (P.G₀.order d))
    {α : Type} (prog : OracleComp (ROMSignature.ForgerSpec (Party × List Bool) (List Bool)
      (P.G₀.Carrier d) (P.G₀.Carrier d)) α) {Qs : ℕ}
    (hs : IsCostBounded ROMSignature.signingCost prog Qs) :
    IsCostBounded ROMSignature.signingCost
      (interpret (simOracleMorphism P d params I J hIJ σ_J) prog) Qs := by
  let S := ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)
  induction hs with
  | pure a n =>
      simpa only [interpret_pure] using IsCostBounded.pure a n
  | liftBind q cont n _ ih =>
      rw [interpret_bind, interpret_query]
      cases q with
      | inl im =>
          rcases im with ⟨i, m⟩
          simp only [ROMSignature.signingCost, simOracleMorphism]
          split_ifs with hi
          · have hq : IsCostBounded (spec := S) ROMSignature.signingCost
                (do
                  let h ← OracleComp.query (spec := S) (Sum.inr m)
                  return partialSign (σ_J ⟨i, hIJ hi⟩) h) 1 :=
              ((IsCostBounded.query (spec := S) (Sum.inr m)).bind fun _ =>
                IsCostBounded.pure _ 1).mono (by simp [ROMSignature.signingCost])
            exact (hq.bind ih).mono (by omega)
          · have hq : IsCostBounded (spec := S) ROMSignature.signingCost
                (do
                  let σ_full ← OracleComp.query (spec := S) (Sum.inl m)
                  let h ← OracleComp.query (spec := S) (Sum.inr m)
                  return simPartialSig params J h σ_full σ_J i) 1 := by
              refine ((IsCostBounded.query (spec := S) (Sum.inl m)).bind fun _ =>
                (IsCostBounded.query (spec := S) (Sum.inr m)).bind fun _ =>
                  IsCostBounded.pure _ 0).mono ?_
              simp [ROMSignature.signingCost]
            exact (hq.bind ih).mono (by omega)
      | inr x =>
          simp only [ROMSignature.signingCost, simOracleMorphism, add_zero]
          exact ((IsCostBounded.query (spec := S) (Sum.inr x)).bind ih).mono
            (by simp [ROMSignature.signingCost])

private theorem isCostBounded_interpret_simOracleMorphism_hash
    (J : Finset Party) (hIJ : I ⊆ J) (σ_J : J → ZMod (P.G₀.order d))
    {α : Type} (prog : OracleComp (ROMSignature.ForgerSpec (Party × List Bool) (List Bool)
      (P.G₀.Carrier d) (P.G₀.Carrier d)) α) {Q : ℕ}
    (hq : IsQueryBounded prog Q) :
    IsCostBounded ROMSignature.hashCost
      (interpret (simOracleMorphism P d params I J hIJ σ_J) prog) Q := by
  let S := ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)
  induction hq with
  | pure a n =>
      simpa only [interpret_pure] using IsCostBounded.pure a n
  | liftBind q cont n _ ih =>
      rw [interpret_bind, interpret_query]
      cases q with
      | inl im =>
          rcases im with ⟨i, m⟩
          simp only [simOracleMorphism]
          split_ifs with hi
          · have hstep : IsCostBounded (spec := S) ROMSignature.hashCost
                (do
                  let h ← OracleComp.query (spec := S) (Sum.inr m)
                  return partialSign (σ_J ⟨i, hIJ hi⟩) h) 1 :=
              ((IsCostBounded.query (spec := S) (Sum.inr m)).bind fun _ =>
                IsCostBounded.pure _ 0).mono (by simp [ROMSignature.hashCost])
            exact (hstep.bind ih).mono (by omega)
          · have hstep : IsCostBounded (spec := S) ROMSignature.hashCost
                (do
                  let σ_full ← OracleComp.query (spec := S) (Sum.inl m)
                  let h ← OracleComp.query (spec := S) (Sum.inr m)
                  return simPartialSig params J h σ_full σ_J i) 1 := by
              refine ((IsCostBounded.query (spec := S) (Sum.inl m)).bind fun _ =>
                (IsCostBounded.query (spec := S) (Sum.inr m)).bind fun _ =>
                  IsCostBounded.pure _ 0).mono ?_
              simp [ROMSignature.hashCost]
            exact (hstep.bind ih).mono (by omega)
      | inr x =>
          simp only [simOracleMorphism]
          exact ((IsCostBounded.query (spec := S) (Sum.inr x)).bind ih).mono
            (by simp [ROMSignature.hashCost]; omega)

/-- `threshToSingleBLSForger` preserves the exact signing-query budget `Qs` (zero extra signing
calls!) and increases the hash-query budget to at most `Qs + Qro`. -/
theorem callBounded_threshToSingleBLSForger (hI : I.card ≤ params.threshold)
    {A : ThreshBLSForger P d params I} {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (threshToSingleBLSForger P d params I hI A).CallBounded Qs (Qs + Qro) := by
  intro pk coins
  let J := extendCoalition P d params I hI
  let hIJ := subset_extendCoalition P d params I hI
  let view := (Feldman.simCommitFull params (P.G₁.generator d) J pk coins.2,
    fun i : I => coins.2 ⟨i.1, hIJ i.2⟩)
  have ⟨hs, hh⟩ := hA view coins.1
  have htot : IsQueryBounded (A.forge view coins.1) (Qs + Qro) :=
    (hs.add hh).of_le fun q => by cases q <;> simp [ROMSignature.signingCost, ROMSignature.hashCost]
  exact ⟨isCostBounded_interpret_simOracleMorphism_sign P d params I J hIJ coins.2 _ hs,
    isCostBounded_interpret_simOracleMorphism_hash P d params I J hIJ coins.2 _ htot⟩

private theorem run_interpret_simOracleMorphism [Fintype (P.G₀.Carrier d)]
    (J : Finset Party) (hIJ : I ⊆ J) (hJ : params.threshold ≤ J.card)
    (α : ZMod (P.G₀.order d)) (r : Shamir.Randomness params)
    {γ : Type} (prog : OracleComp (ROMSignature.ForgerSpec (Party × List Bool) (List Bool)
      (P.G₀.Carrier d) (P.G₀.Carrier d)) γ)
    (st : List (List Bool × P.G₀.Carrier d) × List (List Bool)) :
    (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        (interpret (simOracleMorphism P d params I J hIJ
          (fun l : J => Shamir.share params r α l)) prog)).run st =
      (interpret (threshBLSHandler P d params I α r) prog).run st := by
  induction prog generalizing st with
  | pure a =>
      rfl
  | liftBind q cont ih =>
      change (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
          (interpret (simOracleMorphism P d params I J hIJ
            (fun l : J => Shamir.share params r α l))
            (OracleComp.query q >>= cont))).run st =
        (interpret (threshBLSHandler P d params I α r)
          (OracleComp.query q >>= cont)).run st
      simp only [interpret_bind, interpret_query, StateT.run_bind]
      have hstep :
          (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
              (simOracleMorphism P d params I J hIJ
                (fun l : J => Shamir.share params r α l) q)).run st =
            (threshBLSHandler P d params I α r q).run st := by
        cases q with
        | inl im =>
            rcases im with ⟨i, m⟩
            simp only [simOracleMorphism, threshBLSHandler]
            split_ifs with hi
            · simp only [interpret_bind, interpret_query, interpret_pure, StateT.run_bind,
                StateT.run_pure, ROMSignature.handler]
              dsimp only [StateT.run]
              simp only [Bind.bind, Pure.pure, PMF.bind_bind, PMF.pure_bind]
            · simp only [interpret_bind, interpret_query, interpret_pure, StateT.run_bind,
                StateT.run_pure, ROMSignature.handler, PairingGroupFamily.blsTypedROMScheme,
                interpret_map, StateT.run_map]
              dsimp only [StateT.run]
              simp only [Bind.bind, Pure.pure, Functor.map, Function.comp_apply,
                PMF.bind_bind, PMF.pure_bind]
              refine pmf_bind_congr_support _ fun res hres => ?_
              have hlookup := ROMSignature.lookup_of_mem_support_oracle hres
              have hhit := ROMSignature.run_oracle_of_lookup_eq_some hlookup
              change ((ROMSignature.oracle (P.G₀.Carrier d) m).run res.2).bind _ = _
              rw [hhit, PMF.pure_bind]
              congr 1
              exact Prod.ext
                (simPartialSig_eq_partialSign params hJ res.1 α r i) rfl
        | inr x =>
            simp only [simOracleMorphism, threshBLSHandler, interpret_query,
              ROMSignature.handler]
            rfl
      rw [hstep]
      exact pmf_bind_congr_support _ fun res _ => ih res.1 res.2

/-- **Exact distribution equality** (Boldyreva, PKC 2003, Theorem 3.2): the output law of the
static `t`-threshold BLS EUF-CMA game equals identically the output law of the single-signer typed
BLS EUF-CMA game against `threshToSingleBLSForger`. -/
theorem threshBLSEufCmaGame_eq_single [Fintype (P.G₀.Carrier d)]
    (hI : I.card ≤ params.threshold) (A : ThreshBLSForger P d params I) :
    threshBLSEufCmaGame P d params I A =
      ROMSignature.eufCmaGame (P.blsTypedROMScheme d)
        (threshToSingleBLSForger P d params I hI A) := by
  let J := extendCoalition P d params I hI
  have hIJ : I ⊆ J := subset_extendCoalition P d params I hI
  have hJcard : J.card = params.threshold := card_extendCoalition P d params I hI
  unfold threshBLSEufCmaGame ROMSignature.eufCmaGame threshToSingleBLSForger
  simp only [PairingGroupFamily.blsTypedROMScheme, Bind.bind, Pure.pure,
    PMF.bind_map, PMF.bind_bind]
  refine pmf_bind_congr_support _ fun α _ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (Shamir.Randomness params)) A.coins]
  refine pmf_bind_congr_support _ fun c _ => ?_
  have hbij := share_restrict_bijective P d params hJcard α
  refine PMF.uniformOfFintype_bind_bijective hbij fun r => ?_
  have hC : Feldman.simCommitFull params (P.G₁.generator d) (extendCoalition P d params I hI)
      (α • P.G₁.generator d) (fun l => Shamir.share params r α l) =
      Feldman.commit params (P.G₁.generator d) α r :=
    Feldman.simCommitFull_eq_commit params (P.G₁.generator d) hJcard.ge α r
  have hrun := run_interpret_simOracleMorphism P d params I J hIJ hJcard.ge α r
    (A.forge (Feldman.commit params (P.G₁.generator d) α r,
      fun i : I => Shamir.share params r α i) c) ([], [])
  dsimp only [Function.comp_apply]
  rw [Feldman.commit_zero, hC, ← hrun]
  refine pmf_bind_congr_support _ fun forged _ => ?_
  refine pmf_bind_congr_support _ fun verified _ => ?_
  by_cases hm : forged.1.1 ∈ forged.2.2 <;> simp [List.contains_eq_mem, hm]

/-- **Zero-loss static `t`-threshold BLS EUF-CMA equivalence** (Boldyreva, PKC 2003, Theorem 3.2):
the threshold forging success probability equals the single-signer BLS forging success probability
with zero reduction loss. -/
theorem succProbability_threshBLSEufCmaGame_eq_single [Fintype (P.G₀.Carrier d)]
    (hI : I.card ≤ params.threshold) (A : ThreshBLSForger P d params I) :
    Game.succProbability (threshBLSEufCmaGame P d params I A) =
      Game.succProbability (ROMSignature.eufCmaGame (P.blsTypedROMScheme d)
        (threshToSingleBLSForger P d params I hI A)) :=
  congrArg Game.succProbability (threshBLSEufCmaGame_eq_single P d params I hI A)

/-- **Quantitative co-CDH security of static `t`-threshold BLS** (Boldyreva, PKC 2003 + Coron /
Boneh–Shoup Theorem 15.1): for any `ThreshBLSForger` making at most `Qs` partial-signing queries
and `Qro` hash queries against `|I| ≤ t` corrupted parties, its forging probability is at most
`2.72 * (Qs + 1)` times the co-CDH success probability of Coron's banked reduction — **with zero
additional threshold loss**. -/
theorem succProbability_threshBLSEufCmaGame_le_coCdh [Fintype (P.G₀.Carrier d)]
    (hI : I.card ≤ params.threshold) (A : ThreshBLSForger P d params I)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (threshBLSEufCmaGame P d params I A) : ℝ) ≤
      2.72 * (Qs + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d (threshToSingleBLSForger P d params I hI A)
          (Qs + (Qs + Qro) + 1)
          ((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0))
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) := by
  rw [succProbability_threshBLSEufCmaGame_eq_single P d params I hI A]
  exact P.succProbability_eufCmaGame_blsTypedROMScheme_le d
    (threshToSingleBLSForger P d params I hI A)
    (callBounded_threshToSingleBLSForger P d params I hI hA)

end ThresholdEUFCMA

/-! ### Unconditional Non-Vacuity Witness -/

section NonVacuity

open Turing.MultiTapeTM

/-- Concrete instantiation on the symmetric self-pairing over `ZMod 11` with `Party = Fin 5`,
threshold `t = 2`, evaluation points `1, 2, 3, 4, 5`, authorized coalitions `S₁ = {0, 1, 2}` and
`S₂ = {2, 3, 4}`, and corrupted coalition `I = {0, 1}`, jointly witnessing `verifyPartial_honest`,
`aggregateSig_eq_of_verifyPartial` (`agg S₁ = agg S₂ = s • h`), `simPartialSig_eq_partialSign`,
and `succProbability_threshBLSEufCmaGame_eq_single`. -/
example :
    ∃ (P : PairingGroupFamily)
      (d : P.G₀.Desc)
      (params : Shamir.Params (ZMod (P.G₀.order d)) (Fin 5))
      (s : ZMod (P.G₀.order d))
      (r : Shamir.Randomness params)
      (h : P.G₀.Carrier d)
      (S₁ S₂ I : Finset (Fin 5))
      (hI : I.card ≤ params.threshold),
      P.G₀.order d = 11 ∧
      (∀ i : Fin 5,
        verifyPartial (P.pair d) (P.G₁.generator d)
          (partyVK params (Feldman.commit params (P.G₁.generator d) s r) i) h
          (partialSign (Shamir.share params r s i) h)) ∧
      aggregateSig params S₁ (fun i : S₁ => partialSign (Shamir.share params r s i) h) = s • h ∧
      aggregateSig params S₂ (fun i : S₂ => partialSign (Shamir.share params r s i) h) = s • h ∧
      (∀ i : Fin 5,
        simPartialSig params I h (s • h) (fun l : I => Shamir.share params r s l) i =
          partialSign (Shamir.share params r s i) h) ∧
      (∀ [Fintype (P.G₀.Carrier d)] (A : ThreshBLSForger P d params I),
        Game.succProbability (threshBLSEufCmaGame P d params I A) =
          Game.succProbability (ROMSignature.eufCmaGame (P.blsTypedROMScheme d)
            (threshToSingleBLSForger P d params I hI A))) := by
  let encP : {p : ℕ // p.Prime} ↪ List Bool := (Function.Embedding.subtype _).trans encNat
  have hval : ComputableInPolyTime (Subtype.val : {p : ℕ // p.Prime} → ℕ) encP encNat :=
    ComputableInPolyTime.of_eq fun _ => rfl
  let zmodFields : PrimeOrderGroupFamily :=
    { Desc := {p : ℕ // p.Prime}
      encDesc := encP
      order := fun p => p.1
      prime_order := fun p => p.2
      Carrier := fun p => ZMod p.1
      generator := fun _ => 1
      card_carrier := fun p => Nat.card_zmod p.1
      generator_ne_zero := fun p => by
        have := Fact.mk p.2
        exact one_ne_zero
      encode := fun _ x => x.val.bits
      encode_injective := fun p x y h => by
        have : NeZero p.1 := ⟨p.2.ne_zero⟩
        exact ZMod.val_injective _ (encNat.injective h)
      add := fun (p, x, y) => ((ofBits x + ofBits y) % p.1).bits
      add_encode := fun p x y => by
        have : NeZero p.1 := ⟨p.2.ne_zero⟩
        simp only [ofBits_bits, ZMod.val_add]
      smul := fun (p, a, x) => (a * ofBits x % p.1).bits
      smul_encode := fun p a x => by
        have : NeZero p.1 := ⟨p.2.ne_zero⟩
        simp only [ofBits_bits, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
      computableInPolyTime_order := hval
      computableInPolyTime_generator := by
        simp only [ZMod.val_one_eq_one_mod]
        exact (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1) hval).encoding_comp
      computableInPolyTime_add := by
        have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encP)
        exact (ComputableInPolyTime.binary_mod'
          (ComputableInPolyTime.binary_add'
            (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
            (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
          (hval.comp hp.fst')).encoding_comp
      computableInPolyTime_smul := by
        have hp := ComputableInPolyTime.id' (encIn := encPair encP (encPair encNat encBits))
        exact (ComputableInPolyTime.binary_mod'
          (ComputableInPolyTime.binary_mul' hp.snd'.fst'
            (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
          (hval.comp hp.fst')).encoding_comp }
  let zmodSelfPairing : PairingGroupFamily :=
    PairingGroupFamily.ofSmulGenerator zmodFields zmodFields.self zmodFields.self
      (fun _ u v => u * v)
      (fun _ α β => by simp [zmodFields, PrimeOrderGroupFamily.self])
      (fun (p, x, y) => ((ofBits x * ofBits y) % p.1).bits)
      (fun p u v => by
        have : NeZero p.1 := ⟨p.2.ne_zero⟩
        simp only [zmodFields, PrimeOrderGroupFamily.self, ofBits_bits, ZMod.val_mul])
      (by
        have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encP)
        exact (ComputableInPolyTime.binary_mod'
          (ComputableInPolyTime.binary_mul'
            (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
            (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
          (hval.comp hp.fst')).encoding_comp)
  let d : zmodSelfPairing.G₀.Desc := ⟨11, by decide⟩
  have hnz11 : ∀ i : Fin 5, (i.val + 1 : ZMod 11) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let params : Shamir.Params (ZMod (zmodSelfPairing.G₀.order d)) (Fin 5) :=
    { threshold := 2
      threshold_lt_card := by decide
      point := fun i => (i.val + 1 : ZMod 11)
      point_injective := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | cases hij
      point_nonzero := hnz11 }
  let s : ZMod (zmodSelfPairing.G₀.order d) := (7 : ZMod 11)
  let r : Shamir.Randomness params := ![(3 : ZMod 11), (5 : ZMod 11)]
  let h : zmodSelfPairing.G₀.Carrier d := (4 : ZMod 11)
  let S₁ : Finset (Fin 5) := {0, 1, 2}
  let S₂ : Finset (Fin 5) := {2, 3, 4}
  let I : Finset (Fin 5) := {0, 1}
  have hS₁ : Shamir.authorized params S₁ := by
    rw [Shamir.authorized]; change 2 + 1 ≤ ({0, 1, 2} : Finset (Fin 5)).card; decide
  have hS₂ : Shamir.authorized params S₂ := by
    rw [Shamir.authorized]; change 2 + 1 ≤ ({2, 3, 4} : Finset (Fin 5)).card; decide
  have hI : I.card ≤ params.threshold := by
    change ({0, 1} : Finset (Fin 5)).card ≤ 2; decide
  have hIge : params.threshold ≤ I.card := by
    change 2 ≤ ({0, 1} : Finset (Fin 5)).card; decide
  have hhonest : ∀ i : Fin 5,
      verifyPartial (zmodSelfPairing.pair d) (zmodSelfPairing.G₁.generator d)
        (partyVK params (Feldman.commit params (zmodSelfPairing.G₁.generator d) s r) i) h
        (partialSign (Shamir.share params r s i) h) :=
    fun i => verifyPartial_honest (zmodSelfPairing.pair d) (zmodSelfPairing.G₁.generator d)
      params s r i h
  refine ⟨zmodSelfPairing, d, params, s, r, h, S₁, S₂, I, hI,
    rfl, hhonest, ?_, ?_, ?_, ?_⟩
  · exact aggregateSig_eq_of_verifyPartial (pairingGroupFamily_nondegenerate zmodSelfPairing d)
      params (Feldman.commit params (zmodSelfPairing.G₁.generator d) s r)
      (Feldman.commit_zero ..) hS₁ h _ (fun i => hhonest i.1)
  · exact aggregateSig_eq_of_verifyPartial (pairingGroupFamily_nondegenerate zmodSelfPairing d)
      params (Feldman.commit params (zmodSelfPairing.G₁.generator d) s r)
      (Feldman.commit_zero ..) hS₂ h _ (fun i => hhonest i.1)
  · exact fun i => simPartialSig_eq_partialSign params hIge h s r i
  · intro _ A
    exact succProbability_threshBLSEufCmaGame_eq_single zmodSelfPairing d params I hI A

end NonVacuity

end PaperLib.InformationTheory.Cryptography.ThresholdCrypto
