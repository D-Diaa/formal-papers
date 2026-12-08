/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Computational.Signature.Aggregate

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind

/-!
# BGLS aggregate signatures (Boneh–Gentry–Lynn–Shacham, EUROCRYPT 2003)

This module formalizes the Boneh–Gentry–Lynn–Shacham (BGLS) aggregate signature scheme built on
BLS signatures, over an arbitrary (asymmetric, type-3 compatible) bilinear map
$e : G_0 \times G_1 \to G_T$ written additively as $F$-modules.

* Signing a hash point $h \in G_0$ under $\mathrm{sk}$ gives $\sigma = \mathrm{sk} \cdot h$
  (`bglsSign`); aggregation sums the signatures (`bglsAggregate`).
* Verification of $\sigma$ for keys $(\mathrm{pk}_i)$ and hashes $(h_i)$ of equal length checks
  $e(\sigma, g_1) = \sum_i e(h_i, \mathrm{pk}_i)$ (`bglsVerify`, `bglsVerifyBool`).

## Main definitions

* `bglsSign`, `bglsAggregate`, `bglsVerify`, `bglsVerifyBool`: the algebraic scheme.
* `BGLSForger`, `bglsUnrestrictedGame`, `bglsRogueKeyForger`: the random-oracle aggregate
  EUF-CMA game without distinct-message or key-registration restrictions (Boneh–Shoup Attack
  Game 15.2 for plain BGLS) and an explicit zero-query rogue-key forger.
* `BGLSKOSKForger`, `bglsKoskAdmissible`, `bglsKoskGame`, `bglsKoskToSingleForger`: the
  knowledge-of-secret-key (KOSK) aggregate game and its reduction to single-signer typed BLS
  (`PairingGroupFamily.blsTypedROMScheme`).
* `bglsWordAggregate`, `bglsWordAggregateVerify`: word-level aggregation over a
  `DecodablePairingGroupFamily`, with canonical-encoding checks.

## Main results

* `bglsVerify_aggregate_of_verify`, `bglsVerify_aggregate_honest`: correctness of aggregation.
* `bglsAggregate_append`, `bglsAggregate_flatten`, `bglsVerify_append`: incremental and tree
  aggregation; `bglsAggregate_perm`, `bglsVerify_perm`: order invariance;
  `bglsVerify_unique`: uniqueness under a non-degenerate pairing.
* `bgls_rogueKey_attack`, `bgls_rogueKey_zero_attack`: the rogue-key attack on plain aggregation
  with repeated messages, and `succProbability_bglsUnrestrictedGame_rogueKeyForger_eq_one`: the
  rogue-key forger wins the unrestricted game with probability one.
* `bglsKoskGame_apply_true_le_single`, `succProbability_bglsKoskGame_le_single`: zero-loss
  reduction from single-occurrence KOSK aggregate forging to single-signer BLS forging (no extra
  signing calls, at most `N` extra hash calls), and `succProbability_bglsKoskGame_le_coCdh`.
* `bglsGenKoskAdmissible`, `bglsGenKoskGame`, `bglsGenKoskToSingleForger`,
  `asigFresh_of_bglsGenKoskAdmissible`, `bglsGenKoskAdmissible_of_bglsKoskAdmissible`,
  `succProbability_bglsGenKoskGame_le_single`, `succProbability_bglsGenKoskGame_le_coCdh`:
  generalized KOSK aggregate security allowing arbitrary repeated occurrences of the challenge key
  on already-signed messages alongside a unique fresh occurrence, with the same `2.72 * (Qs + 1)`
  co-CDH bound for any pairing group family (no isomorphism `ψ`).
* `bglsWordAggregate_correct`, `bglsWordAggregateVerify_encode`: word-level correctness.

## Scope and modeling boundaries

* **KOSK admissibility**: `bglsKoskAdmissible` requires the challenge key to occur exactly once in
  the forgery; `bglsGenKoskAdmissible` strictly generalizes it to allow arbitrary extra occurrences
  of the challenge key on already-signed messages alongside a unique fresh `(pk*, m*)`.
* **Fixed-group typed random-oracle model**: games are stated at fixed parameters `d` with exact
  uniform sampling in `ZMod (P.G₀.order d)`, as in
  `PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le`.
* The distinct-message (non-KOSK) security theorem of BGLS (Theorem 3.2, with a pairing
  homomorphism `ψ : G₁ →ₗ[ZMod q] G₀`) is formalized in the companion module
  `PaperLib.InformationTheory.Cryptography.AggregateSignature.BGLSDistinct`.

## References

* D. Boneh, C. Gentry, B. Lynn, and H. Shacham, *Aggregate and Verifiably Encrypted Signatures
  from Bilinear Maps*, EUROCRYPT 2003, LNCS 2656, pp. 416–432, doi:10.1007/3-540-39200-9_26.
* D. Boneh, B. Lynn, and H. Shacham, *Short Signatures from the Weil Pairing*, Journal of
  Cryptology 17(4), pp. 297–319, 2004, doi:10.1007/s00145-004-0314-9.
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, Section 15.5
  (BLS and aggregate signatures).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.AggregateSignature

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.Protocols

/-! ### Algebraic layer -/

section Algebraic

variable {F G₀ G₁ GT : Type*} [CommRing F] [AddCommGroup G₀] [AddCommGroup G₁]
  [AddCommGroup GT] [Module F G₀] [Module F G₁] [Module F GT]

/-- BLS signing of a hash point `h` under secret key `sk`: `σ = sk • h`. -/
@[expose] def bglsSign (sk : F) (h : G₀) : G₀ := sk • h

/-- BGLS aggregation: the sum of the individual signatures. -/
@[expose] def bglsAggregate (sigs : List G₀) : G₀ := sigs.sum

/-- BGLS aggregate verification: the key and hash vectors have equal length and
`e(σ, g₁) = ∑ᵢ e(hᵢ, pkᵢ)`. -/
@[expose] def bglsVerify (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) (pks : List G₁) (hs : List G₀)
    (σ : G₀) : Prop :=
  pks.length = hs.length ∧ e σ g₁ = (List.zipWith (fun h pk => e h pk) hs pks).sum

/-- Boolean BGLS aggregate verification. -/
@[expose] def bglsVerifyBool [DecidableEq GT] (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁)
    (pks : List G₁) (hs : List G₀) (σ : G₀) : Bool :=
  decide (pks.length = hs.length) &&
    decide (e σ g₁ = (List.zipWith (fun h pk => e h pk) hs pks).sum)

theorem bglsVerifyBool_eq_true_iff [DecidableEq GT] (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁)
    (pks : List G₁) (hs : List G₀) (σ : G₀) :
    bglsVerifyBool e g₁ pks hs σ = true ↔ bglsVerify e g₁ pks hs σ := by
  simp [bglsVerifyBool, bglsVerify]

private theorem zipWith_eq_map_zip (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (hs : List G₀) (pks : List G₁) :
    List.zipWith (fun h pk => e h pk) hs pks = (pks.zip hs).map (fun p => e p.2 p.1) := by
  induction hs generalizing pks with
  | nil => simp
  | cons h hs ih => cases pks <;> simp [ih]

private theorem pair_sum_left (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) (sigs : List G₀) :
    e sigs.sum g₁ = (sigs.map fun s => e s g₁).sum := by
  induction sigs with
  | nil => simp
  | cons s sigs ih => simp [ih]

/-- **Correctness of aggregation**: if each individual signature satisfies
`e(σᵢ, g₁) = e(hᵢ, pkᵢ)`, the aggregate verifies. -/
theorem bglsVerify_aggregate_of_verify (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) {pks : List G₁}
    {hs sigs : List G₀} (hpk : pks.length = hs.length) (hsig : sigs.length = hs.length)
    (hver : ∀ (i : ℕ) (hi : i < hs.length),
      e (sigs[i]'(hsig ▸ hi)) g₁ = e hs[i] (pks[i]'(hpk ▸ hi))) :
    bglsVerify e g₁ pks hs (bglsAggregate sigs) := by
  refine ⟨hpk, ?_⟩
  rw [bglsAggregate, pair_sum_left]
  congr 1
  refine List.ext_getElem (by simp [hpk, hsig]) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_zipWith]
  exact hver i (by simpa [hsig] using h₁)

/-- **Honest BGLS aggregation verifies**: with `pkᵢ = skᵢ • g₁` and `σᵢ = skᵢ • hᵢ`. -/
theorem bglsVerify_aggregate_honest (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) {sks : List F}
    {hs : List G₀} (hlen : sks.length = hs.length) :
    bglsVerify e g₁ (sks.map (· • g₁)) hs (bglsAggregate (List.zipWith bglsSign sks hs)) := by
  refine bglsVerify_aggregate_of_verify e g₁ (by simp [hlen]) (by simp [hlen]) fun i hi => ?_
  simp [bglsSign]

/-- Aggregation of concatenated signature lists is the sum of the aggregates. -/
theorem bglsAggregate_append (sigs₁ sigs₂ : List G₀) :
    bglsAggregate (sigs₁ ++ sigs₂) = bglsAggregate sigs₁ + bglsAggregate sigs₂ :=
  List.sum_append

/-- **Tree aggregation**: aggregating a flattened list of lists equals aggregating the partial
aggregates. -/
theorem bglsAggregate_flatten (L : List (List G₀)) :
    bglsAggregate L.flatten = bglsAggregate (L.map bglsAggregate) := by
  exact List.sum_flatten

/-- **Incremental aggregation**: two valid aggregates combine into a valid aggregate of the
concatenated key and hash vectors. -/
theorem bglsVerify_append {e : G₀ →ₗ[F] G₁ →ₗ[F] GT} {g₁ : G₁} {pks₁ pks₂ : List G₁}
    {hs₁ hs₂ : List G₀} {σ₁ σ₂ : G₀} (h₁ : bglsVerify e g₁ pks₁ hs₁ σ₁)
    (h₂ : bglsVerify e g₁ pks₂ hs₂ σ₂) :
    bglsVerify e g₁ (pks₁ ++ pks₂) (hs₁ ++ hs₂) (σ₁ + σ₂) := by
  refine ⟨by simp [h₁.1, h₂.1], ?_⟩
  rw [List.zipWith_append (by rw [h₁.1]), List.sum_append, map_add, LinearMap.add_apply,
    h₁.2, h₂.2]

/-- **Order invariance of aggregation**. -/
theorem bglsAggregate_perm {sigs₁ sigs₂ : List G₀} (h : sigs₁.Perm sigs₂) :
    bglsAggregate sigs₁ = bglsAggregate sigs₂ :=
  h.sum_eq

/-- **Order invariance of verification**: permuting the (key, hash) pairs does not change the
verdict. -/
theorem bglsVerify_perm (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) {pks₁ pks₂ : List G₁}
    {hs₁ hs₂ : List G₀} (σ : G₀) (hl₁ : pks₁.length = hs₁.length)
    (hl₂ : pks₂.length = hs₂.length) (hperm : (pks₁.zip hs₁).Perm (pks₂.zip hs₂)) :
    bglsVerify e g₁ pks₁ hs₁ σ ↔ bglsVerify e g₁ pks₂ hs₂ σ := by
  have hsum : (List.zipWith (fun h pk => e h pk) hs₁ pks₁).sum =
      (List.zipWith (fun h pk => e h pk) hs₂ pks₂).sum := by
    rw [zipWith_eq_map_zip, zipWith_eq_map_zip]
    exact (hperm.map _).sum_eq
  simp only [bglsVerify, hl₁, hl₂, hsum, true_and]

/-- **Uniqueness of aggregate signatures** under a non-degenerate pairing. -/
theorem bglsVerify_unique {e : G₀ →ₗ[F] G₁ →ₗ[F] GT} {g₁ : G₁}
    (hinj : Function.Injective fun σ : G₀ => e σ g₁) {pks : List G₁} {hs : List G₀}
    {σ₁ σ₂ : G₀} (h₁ : bglsVerify e g₁ pks hs σ₁) (h₂ : bglsVerify e g₁ pks hs σ₂) :
    σ₁ = σ₂ :=
  hinj (h₁.2.trans h₂.2.symm)

/-- **Rogue-key attack** on plain BGLS aggregation with repeated messages: for any honest key
`pk₁`, hash point `h`, and scalar `β`, the rogue key `pk₂ = β • g₁ - pk₁` and `σ = β • h` give a
valid aggregate on `([pk₁, pk₂], [h, h])` without any knowledge of the secret key of `pk₁`. -/
theorem bgls_rogueKey_attack (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ pk₁ : G₁) (h : G₀) (β : F) :
    bglsVerify e g₁ [pk₁, β • g₁ - pk₁] [h, h] (β • h) := by
  refine ⟨rfl, ?_⟩
  simp [map_sub]

/-- Zero-scalar rogue-key attack: `pk₂ = -pk₁` and `σ = 0` verify on `([pk₁, pk₂], [h, h])`. -/
theorem bgls_rogueKey_zero_attack (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ pk₁ : G₁) (h : G₀) :
    bglsVerify e g₁ [pk₁, -pk₁] [h, h] 0 := by
  simpa using bgls_rogueKey_attack e g₁ pk₁ h (0 : F)

/-! #### Knowledge-of-secret-key (KOSK) bookkeeping -/

variable [DecidableEq G₁]

/-- KOSK certification of one aggregate entry `(pkᵢ, skᵢ?)` relative to the challenge key `pk`:
either `pkᵢ = pk`, or the forger exhibits `skᵢ` with `skᵢ • g₁ = pkᵢ`. -/
@[expose] def bglsKoskCertified (g₁ pk : G₁) (p : G₁ × Option F) : Bool :=
  decide (p.1 = pk) || p.2.any fun sk => decide (sk • g₁ = p.1)

/-- The KOSK correction term `∑_{i : pkᵢ ≠ pk} skᵢ • hᵢ`, i.e. the part of an aggregate signature
contributed by the certified (non-challenge) keys. -/
@[expose] def bglsKoskCorrection (pk : G₁) (pks : List G₁) (sks : List (Option F))
    (hs : List G₀) : G₀ :=
  (List.zipWith3 (fun pk' sk h => if pk' = pk then 0 else sk.getD 0 • h) pks sks hs).sum

private theorem kosk_sum_sub_correction (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ pk : G₁) :
    ∀ (pks : List G₁) (sks : List (Option F)) (hs : List G₀), pks.length = sks.length →
      (pks.zip sks).all (bglsKoskCertified g₁ pk) = true →
      (List.zipWith (fun h pk => e h pk) hs pks).sum - e (bglsKoskCorrection pk pks sks hs) g₁ =
        (List.zipWith (fun h pk' => if pk' = pk then e h pk else 0) hs pks).sum
  | [], _, _, _, _ => by simp [bglsKoskCorrection, List.zipWith3]
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _ => by simp [bglsKoskCorrection, List.zipWith3]
  | pk₀ :: pks, sk₀ :: sks, h₀ :: hs, hl, hall => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    have ih := kosk_sum_sub_correction e g₁ pk pks sks hs (by simpa using hl) hall.2
    simp only [bglsKoskCorrection, List.zipWith3, List.zipWith_cons_cons, List.sum_cons,
      map_add, LinearMap.add_apply] at ih ⊢
    by_cases hpk : pk₀ = pk
    · subst hpk
      simp only [ite_true, map_zero, LinearMap.zero_apply, zero_add]
      rw [← ih]; abel
    · have hcert := hall.1
      simp only [bglsKoskCertified, hpk, decide_false, Bool.false_or, Option.any_eq_true,
        decide_eq_true_eq] at hcert
      obtain ⟨sk, rfl, hsk⟩ := hcert
      simp only [hpk, ite_false, Option.getD_some, LinearMap.map_smul₂]
      rw [← ih, ← hsk, map_smul]
      abel

private theorem kosk_sum_count_zero (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (pk : G₁) :
    ∀ (pks : List G₁) (hs : List G₀), pks.count pk = 0 →
      (List.zipWith (fun h pk' => if pk' = pk then e h pk else 0) hs pks).sum = 0
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | pk₀ :: pks, h₀ :: hs, hc => by
    have hne : pk₀ ≠ pk := by
      intro h; subst h; simp at hc
    have hc' : pks.count pk = 0 := by
      simpa [List.count_cons, beq_iff_eq, hne] using hc
    simp [hne, kosk_sum_count_zero e pk pks hs hc']

private theorem kosk_sum_count_one (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (pk : G₁) :
    ∀ (pks : List G₁) (hs : List G₀), pks.length = hs.length → pks.count pk = 1 →
      (List.zipWith (fun h pk' => if pk' = pk then e h pk else 0) hs pks).sum =
        e (hs.getD (pks.idxOf pk) 0) pk
  | [], _, _, hc => by simp at hc
  | _ :: _, [], hl, _ => by simp at hl
  | pk₀ :: pks, h₀ :: hs, hl, hc => by
    by_cases hpk : pk₀ = pk
    · subst hpk
      have hc' : pks.count pk₀ = 0 := by simpa [List.count_cons] using hc
      simp [kosk_sum_count_zero e pk₀ pks hs hc', List.idxOf_cons_self]
    · have hc' : pks.count pk = 1 := by
        simpa [List.count_cons, beq_iff_eq, hpk] using hc
      rw [List.idxOf_cons_ne _ (by simpa [beq_iff_eq] using hpk)]
      simp [hpk, kosk_sum_count_one e pk pks hs (by simpa using hl) hc']

private theorem idxOf_eq_of_count_eq_one {α : Type*} [DecidableEq α] (a : α) :
    ∀ (l : List α) (j : ℕ) (hj : j < l.length), l.count a = 1 → l[j] = a → l.idxOf a = j
  | [], _, hj, _, _ => by simp at hj
  | b :: l, 0, _, _, hb => by simp only [List.getElem_cons_zero] at hb; subst hb; simp
  | b :: l, j + 1, hj, hc, hb => by
    simp only [List.getElem_cons_succ] at hb
    have hba : b ≠ a := by
      intro h; subst h
      have : 1 ≤ l.count b := List.count_pos_iff.mpr (hb ▸ List.getElem_mem _)
      simp at hc; omega
    have hc' : l.count a = 1 := by simpa [List.count_cons, beq_iff_eq, hba] using hc
    rw [List.idxOf_cons_ne _ (by simpa [beq_iff_eq] using hba),
      idxOf_eq_of_count_eq_one a l j (by simpa using hj) hc' hb]

end Algebraic

/-! ### Random-oracle aggregate games over a pairing group family -/

section Games

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- A BGLS aggregate forger in the random-oracle model: given the challenge public key and its
explicit coins, it makes signing calls `.inl m` (answered by the challenge signer) and hash calls
`.inr q`, then outputs a key vector, a message vector, and a candidate aggregate signature. -/
structure BGLSForger where
  /-- The forger's coins. -/
  Coins : Type
  /-- Distribution of the forger's coins. -/
  coins : PMF Coins
  /-- Forging program. -/
  forge : P.G₁.Carrier d → Coins →
    OracleComp (ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List (P.G₁.Carrier d) × List (List Bool) × P.G₀.Carrier d)

variable {P d} in
/-- At most `signs` signing calls and `hashes` hash calls on every path. -/
@[expose] def BGLSForger.CallBounded (A : BGLSForger P d) (signs hashes : ℕ) : Prop :=
  ∀ pk coins, IsCostBounded ROMSignature.signingCost (A.forge pk coins) signs ∧
    IsCostBounded ROMSignature.hashCost (A.forge pk coins) hashes

/-- Hash every message of a message vector with the random oracle `H : List Bool → G₀`. -/
@[expose] def bglsHashAll (ms : List (List Bool)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) (List (P.G₀.Carrier d)) :=
  ms.mapM fun m => OracleComp.query (spec := fun _ : List Bool => P.G₀.Carrier d) m

/-- **Unrestricted BGLS aggregate EUF-CMA game** (Boneh–Shoup Attack Game 15.2 for plain BGLS,
without distinct-message or key-registration restrictions): sample `α`, give `pk = α • g₁` to the
forger, answer signing calls with `α • H(m)`, and accept iff `asigFresh pk pks ms signed` and the
aggregate verifies on the hashes of `ms` under the shared random oracle. -/
noncomputable def bglsUnrestrictedGame [Fintype (P.G₀.Carrier d)] (A : BGLSForger P d) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let pk := α • P.G₁.generator d
  let c ← A.coins
  let forged ← (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α) (A.forge pk c)).run
    ([], [])
  let ⟨⟨pks, ms, σ⟩, cache, signed⟩ := forged
  let hs ← (interpret (ROMSignature.oracle (P.G₀.Carrier d)) (bglsHashAll P d ms)).run cache
  return (AggregateSignature.asigFresh pk pks ms signed &&
    bglsVerifyBool (P.pair d) (P.G₁.generator d) pks hs.1 σ)

/-- The explicit zero-query rogue-key forger: output keys `[pk, -pk]`, messages `[[], []]`, and
aggregate `0`. -/
@[expose] noncomputable def bglsRogueKeyForger : BGLSForger P d where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := pure ([pk, -pk], [[], []], 0)

/-- **The rogue-key forger wins the unrestricted BGLS game with probability one.** -/
theorem succProbability_bglsUnrestrictedGame_rogueKeyForger_eq_one [Fintype (P.G₀.Carrier d)] :
    Game.succProbability (bglsUnrestrictedGame P d (bglsRogueKeyForger P d)) = 1 := by
  have h₁ : (ROMSignature.oracle (P.G₀.Carrier d) ([] : List Bool)).run [] =
      (PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun c => PMF.pure (c, [([], c)]) :=
    ROMSignature.run_oracle_of_lookup_eq_none rfl
  have h₂ : ∀ c : P.G₀.Carrier d,
      (ROMSignature.oracle (P.G₀.Carrier d) ([] : List Bool)).run [([], c)] =
        PMF.pure (c, [([], c)]) :=
    fun c => ROMSignature.run_oracle_of_lookup_eq_some (by simp)
  have hgame : bglsUnrestrictedGame P d (bglsRogueKeyForger P d) = PMF.pure true := by
    simp [bglsUnrestrictedGame, bglsRogueKeyForger, bglsHashAll]
    simp [AggregateSignature.asigFresh, bglsVerifyBool, Function.comp_def, h₁, h₂]
  rw [hgame]
  simp [Game.succProbability]

/-! #### KOSK aggregate security: zero-loss reduction to single-signer BLS -/

/-- A KOSK BGLS aggregate forger: like `BGLSForger`, but it additionally outputs a vector of
optional secret keys `sks`, certifying every non-challenge key of its forgery. -/
structure BGLSKOSKForger where
  /-- The forger's coins. -/
  Coins : Type
  /-- Distribution of the forger's coins. -/
  coins : PMF Coins
  /-- Forging program, outputting `(pks, ms, sks, σ)`. -/
  forge : P.G₁.Carrier d → Coins →
    OracleComp (ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List (P.G₁.Carrier d) × List (List Bool) × List (Option (ZMod (P.G₀.order d))) ×
        P.G₀.Carrier d)

variable {P d} in
/-- At most `signs` signing calls and `hashes` hash calls on every path. -/
@[expose] def BGLSKOSKForger.CallBounded (A : BGLSKOSKForger P d) (signs hashes : ℕ) : Prop :=
  ∀ pk coins, IsCostBounded ROMSignature.signingCost (A.forge pk coins) signs ∧
    IsCostBounded ROMSignature.hashCost (A.forge pk coins) hashes

/-- KOSK admissibility of a forgery `(pks, sks)` against the challenge key `pk`: the key and
secret-key vectors have equal lengths, the challenge key occurs exactly once, and every other key
`pkᵢ` is certified by `skᵢ • g₁ = pkᵢ`. -/
@[expose] def bglsKoskAdmissible (pk : P.G₁.Carrier d) (pks : List (P.G₁.Carrier d))
    (sks : List (Option (ZMod (P.G₀.order d)))) : Bool :=
  decide (pks.length = sks.length) && decide (pks.count pk = 1) &&
    (pks.zip sks).all (bglsKoskCertified (P.G₁.generator d) pk)

/-- **KOSK BGLS aggregate EUF-CMA game** with at most `N` signers: as `bglsUnrestrictedGame`, but
the forgery must also be KOSK-admissible (`bglsKoskAdmissible`) and have `pks.length ≤ N`. -/
noncomputable def bglsKoskGame [Fintype (P.G₀.Carrier d)] (N : ℕ) (A : BGLSKOSKForger P d) :
    Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let pk := α • P.G₁.generator d
  let c ← A.coins
  let forged ← (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α) (A.forge pk c)).run
    ([], [])
  let ⟨⟨pks, ms, sks, σ⟩, cache, signed⟩ := forged
  let hs ← (interpret (ROMSignature.oracle (P.G₀.Carrier d)) (bglsHashAll P d ms)).run cache
  return (decide (pks.length ≤ N) && bglsKoskAdmissible P d pk pks sks &&
    AggregateSignature.asigFresh pk pks ms signed &&
    bglsVerifyBool (P.pair d) (P.G₁.generator d) pks hs.1 σ)

/-- Hash every message through the forger's hash channel `.inr`. -/
@[expose] def bglsHashAllForger (ms : List (List Bool)) :
    OracleComp (ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List (P.G₀.Carrier d)) :=
  ms.mapM fun m => OracleComp.query
    (spec := ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
    (.inr m)

/-- Post-processing of `bglsKoskToSingleForger` on a KOSK forgery `out = (pks, ms, sks, σ)`: if
`ms.length ≤ N`, hash all of `ms` and output the challenge entry's message together with
`σ - ∑_{i : pkᵢ ≠ pk} skᵢ • H(mᵢ)`; otherwise give up. -/
@[expose] def bglsKoskPost (N : ℕ) (pk : P.G₁.Carrier d)
    (out : List (P.G₁.Carrier d) × List (List Bool) × List (Option (ZMod (P.G₀.order d))) ×
      P.G₀.Carrier d) :
    OracleComp (ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d) :=
  if out.2.1.length ≤ N then
    (fun hs => (out.2.1.getD (out.1.idxOf pk) [],
      out.2.2.2 - bglsKoskCorrection pk out.1 out.2.2.1 hs)) <$> bglsHashAllForger P d out.2.1
  else
    pure ([], 0)

/-- **Zero-loss KOSK-to-BLS reduction**: run the KOSK forger, then `bglsKoskPost`. It makes no
extra signing calls and at most `N` extra hash calls. -/
noncomputable def bglsKoskToSingleForger (N : ℕ) (A : BGLSKOSKForger P d) :
    ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d) where
  Coins := A.Coins
  coins := A.coins
  forge pk c := A.forge pk c >>= bglsKoskPost P d N pk

private theorem isCostBounded_bglsHashAllForger_sign (ms : List (List Bool)) :
    IsCostBounded ROMSignature.signingCost (bglsHashAllForger P d ms) 0 := by
  induction ms with
  | nil => exact IsCostBounded.pure _ 0
  | cons m ms ih =>
    have h := (IsCostBounded.query (cost := ROMSignature.signingCost)
      (spec := ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d)
        (P.G₀.Carrier d)) (.inr m)).bind fun a =>
      ih.bind fun as => IsCostBounded.pure (a :: as) 0
    simpa [bglsHashAllForger, ROMSignature.signingCost] using h

private theorem isCostBounded_bglsHashAllForger_hash (ms : List (List Bool)) :
    IsCostBounded ROMSignature.hashCost (bglsHashAllForger P d ms) ms.length := by
  induction ms with
  | nil => exact IsCostBounded.pure _ 0
  | cons m ms ih =>
    have h := (IsCostBounded.query (cost := ROMSignature.hashCost)
      (spec := ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d)
        (P.G₀.Carrier d)) (.inr m)).bind fun a =>
      ih.bind fun as => IsCostBounded.pure (a :: as) 0
    refine (by simpa [bglsHashAllForger, ROMSignature.hashCost] using h :
      IsCostBounded ROMSignature.hashCost (bglsHashAllForger P d (m :: ms)) (1 + ms.length)).mono
      ?_
    simp; omega

/-- `bglsKoskToSingleForger` keeps the signing budget `Qs` and uses at most `Qro + N` hash
calls. -/
theorem callBounded_bglsKoskToSingleForger (N : ℕ) {A : BGLSKOSKForger P d} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) :
    (bglsKoskToSingleForger P d N A).CallBounded Qs (Qro + N) := by
  intro pk c
  refine ⟨((hA pk c).1.bind (m := 0) fun out => ?_).mono (by omega),
    (hA pk c).2.bind fun out => ?_⟩
  · unfold bglsKoskPost
    split_ifs
    · rw [map_eq_bind_pure_comp]
      exact ((isCostBounded_bglsHashAllForger_sign P d _).bind fun _ =>
        IsCostBounded.pure _ 0)
    · exact IsCostBounded.pure _ 0
  · unfold bglsKoskPost
    split_ifs with hN
    · rw [map_eq_bind_pure_comp]
      exact ((isCostBounded_bglsHashAllForger_hash P d _).bind fun _ =>
        IsCostBounded.pure _ 0).mono (by omega)
    · exact IsCostBounded.pure _ N

private theorem bind_apply_mono {α β : Type*} (p : PMF α) {f g : α → PMF β} {b : β}
    (h : ∀ a ∈ p.support, f a b ≤ g a b) : p.bind f b ≤ p.bind g b := by
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · have := h a ((PMF.mem_support_iff p a).mpr ha)
    gcongr

variable [Fintype (P.G₀.Carrier d)]

private theorem run_hashAll_cons (m : List Bool) (ms : List (List Bool))
    (cache : List (List Bool × P.G₀.Carrier d)) :
    (interpret (ROMSignature.oracle (P.G₀.Carrier d)) (bglsHashAll P d (m :: ms))).run cache =
      ((ROMSignature.oracle (P.G₀.Carrier d) m).run cache).bind fun a =>
        ((interpret (ROMSignature.oracle (P.G₀.Carrier d)) (bglsHashAll P d ms)).run a.2).map
          fun r => (a.1 :: r.1, r.2) := by
  simp [bglsHashAll, List.mapM_cons, interp_norm]

private theorem run_handler_hashAllForger (α : ZMod (P.G₀.order d)) (ms : List (List Bool))
    (cache : List (List Bool × P.G₀.Carrier d)) (signed : List (List Bool)) :
    (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        (bglsHashAllForger P d ms)).run (cache, signed) =
      ((interpret (ROMSignature.oracle (P.G₀.Carrier d)) (bglsHashAll P d ms)).run cache).map
        fun r => (r.1, (r.2, signed)) := by
  induction ms generalizing cache with
  | nil => simp [bglsHashAllForger, bglsHashAll, interp_norm]
  | cons m ms ih =>
    rw [run_hashAll_cons]
    simp only [bglsHashAllForger, bglsHashAll] at ih ⊢
    simp only [List.mapM_cons, interp_norm, StateT.run_bind]
    simp only [ROMSignature.handler, StateT.run, PMF.map_bind, PMF.map_comp, Function.comp_def,
      PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind]
    congr 1; funext a
    have h := ih a.2
    simp only [StateT.run] at h
    rw [h]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem beq_list_bool : (instBEqOfDecidableEq : BEq (List Bool)) = List.instBEq :=
  lawful_beq_subsingleton _ _

private theorem lookup_preserve_oracle {x q : List Bool}
    {cache : List (List Bool × P.G₀.Carrier d)} {c : P.G₀.Carrier d}
    {r : P.G₀.Carrier d × List (List Bool × P.G₀.Carrier d)}
    (hr : r ∈ ((ROMSignature.oracle (P.G₀.Carrier d) x).run cache).support)
    (hq : cache.lookup q = some c) : r.2.lookup q = some c := by
  cases hx : cache.lookup x with
  | some c' =>
    rw [ROMSignature.run_oracle_of_lookup_eq_some (by rw [beq_list_bool]; exact hx)] at hr
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact hq
  | none =>
    rw [ROMSignature.run_oracle_of_lookup_eq_none (by rw [beq_list_bool]; exact hx)] at hr
    simp only [PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
    obtain ⟨c', _, rfl⟩ := hr
    have hne : q ≠ x := by rintro rfl; simp [hx] at hq
    have hb : (q == x) = false := beq_eq_false_iff_ne.mpr hne
    simp [List.lookup_cons, hb, hq]

private theorem mem_support_hashAll {ms : List (List Bool)}
    {cache : List (List Bool × P.G₀.Carrier d)}
    {r : List (P.G₀.Carrier d) × List (List Bool × P.G₀.Carrier d)}
    (hr : r ∈ ((interpret (ROMSignature.oracle (P.G₀.Carrier d)) (bglsHashAll P d ms)).run
      cache).support) :
    r.1.length = ms.length ∧
      (∀ q c, cache.lookup q = some c → r.2.lookup q = some c) ∧
      ∀ (i : ℕ) (hi : i < ms.length) (hi' : i < r.1.length), r.2.lookup ms[i] = some r.1[i] := by
  induction ms generalizing cache r with
  | nil =>
    simp only [bglsHashAll, List.mapM_nil, interp_norm] at hr
    rw [show (pure ([], cache) : PMF _) = PMF.pure ([], cache) from rfl, PMF.support_pure,
      Set.mem_singleton_iff] at hr
    subst hr
    simp
  | cons m ms ih =>
    rw [run_hashAll_cons] at hr
    simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hr
    obtain ⟨a, ha, r', hr', rfl⟩ := hr
    obtain ⟨hlen, hpres, hlook⟩ := ih hr'
    have ha' := ROMSignature.lookup_of_mem_support_oracle ha
    rw [beq_list_bool] at ha'
    refine ⟨by simp [hlen], fun q c hq => hpres q c (lookup_preserve_oracle P d ha hq), ?_⟩
    intro i hi hi'
    cases i with
    | zero => simpa using hpres _ _ ha'
    | succ i => simpa using hlook i (by simpa using hi) (by simpa using hi')

private theorem run_bglsKoskPost (α : ZMod (P.G₀.order d)) (N : ℕ) (pk : P.G₁.Carrier d)
    (out : List (P.G₁.Carrier d) × List (List Bool) × List (Option (ZMod (P.G₀.order d))) ×
      P.G₀.Carrier d)
    (cache : List (List Bool × P.G₀.Carrier d)) (signed : List (List Bool)) :
    (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        (bglsKoskPost P d N pk out)).run (cache, signed) =
      if out.2.1.length ≤ N then
        ((interpret (ROMSignature.oracle (P.G₀.Carrier d)) (bglsHashAll P d out.2.1)).run
          cache).map fun r => ((out.2.1.getD (out.1.idxOf pk) [],
            out.2.2.2 - bglsKoskCorrection pk out.1 out.2.2.1 r.1), (r.2, signed))
      else PMF.pure (([], 0), (cache, signed)) := by
  unfold bglsKoskPost
  split_ifs
  · simp only [interp_norm, StateT.run_map, run_handler_hashAllForger]
    simp [PMF.map_comp, Function.comp_def]
  · rfl

/-- **Zero-loss KOSK reduction** (pointwise form): the KOSK aggregate game's success mass is at
most the single-signer typed BLS EUF-CMA success mass of `bglsKoskToSingleForger`. -/
theorem bglsKoskGame_apply_true_le_single (N : ℕ) (A : BGLSKOSKForger P d) :
    bglsKoskGame P d N A true ≤
      ROMSignature.eufCmaGame (P.blsTypedROMScheme d) (bglsKoskToSingleForger P d N A) true := by
  unfold bglsKoskGame ROMSignature.eufCmaGame
  simp only [bglsKoskToSingleForger, interpret_bind, StateT.run_bind]
  simp only [PairingGroupFamily.blsTypedROMScheme, Bind.bind, Pure.pure, PMF.bind_map,
    Function.comp_def]
  refine bind_apply_mono _ fun α _ => ?_
  refine bind_apply_mono _ fun c _ => ?_
  rw [PMF.bind_bind]
  refine bind_apply_mono _ fun x _ => ?_
  obtain ⟨⟨pks, ms, sks, σ⟩, cache, signed⟩ := x
  have hpost := run_bglsKoskPost P d α N (α • P.G₁.generator d) (pks, ms, sks, σ) cache signed
  simp only [PairingGroupFamily.blsTypedROMScheme] at hpost
  rw [hpost]
  dsimp only
  split_ifs with hN
  · rw [PMF.bind_map]
    refine bind_apply_mono _ fun r hr => ?_
    by_cases hc : (decide (pks.length ≤ N) &&
        bglsKoskAdmissible P d (α • P.G₁.generator d) pks sks &&
        AggregateSignature.asigFresh (α • P.G₁.generator d) pks ms signed &&
        bglsVerifyBool (P.pair d) (P.G₁.generator d) pks r.1 σ) = true
    swap
    · rw [Bool.not_eq_true] at hc
      rw [hc]
      simp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨-, hadm⟩, hfresh⟩, hver⟩ := hc
    simp only [bglsKoskAdmissible, Bool.and_eq_true, decide_eq_true_eq] at hadm
    obtain ⟨⟨hlsk, hcount⟩, hall⟩ := hadm
    rw [AggregateSignature.asigFresh_eq_true_iff] at hfresh
    obtain ⟨hlms, j, hj, hj', hpkj, hmj⟩ := hfresh
    rw [bglsVerifyBool_eq_true_iff] at hver
    obtain ⟨hlr, heq⟩ := hver
    obtain ⟨hrlen, -, hlook⟩ := mem_support_hashAll P d hr
    have hidx : pks.idxOf (α • P.G₁.generator d) = j :=
      idxOf_eq_of_count_eq_one _ pks j hj hcount hpkj
    have hjr : j < r.1.length := by omega
    have hlk : @List.lookup _ _ instBEqOfDecidableEq ms[j] r.2 = some r.1[j] := by
      rw [beq_list_bool]; exact hlook j hj' hjr
    have hgetD : ms.getD j [] = ms[j] := by simp [hj']
    have halg : P.pair d r.1[j] (α • P.G₁.generator d) =
        P.pair d (σ - bglsKoskCorrection (α • P.G₁.generator d) pks sks r.1)
          (P.G₁.generator d) := by
      rw [map_sub, LinearMap.sub_apply, heq,
        kosk_sum_sub_correction _ _ _ pks sks r.1 hlsk hall,
        kosk_sum_count_one _ _ pks r.1 hlr hcount, hidx]
      simp [hjr]
    have halg' : α • P.pair d r.1[j] (P.G₁.generator d) =
        P.pair d σ (P.G₁.generator d) -
          P.pair d (bglsKoskCorrection (α • P.G₁.generator d) pks sks r.1) (P.G₁.generator d) := by
      simpa [map_sub] using halg
    refine le_trans (PMF.coe_le_one _ true) (le_of_eq ?_)
    simp only [Function.comp_apply, hidx, hgetD, interp_norm, StateT.run_map,
      ROMSignature.run_oracle_of_lookup_eq_some hlk]
    simp [halg', List.contains_eq_mem, hmj]
  · have hf : ∀ hs : List (P.G₀.Carrier d),
        (decide (pks.length ≤ N) && bglsKoskAdmissible P d (α • P.G₁.generator d) pks sks &&
          AggregateSignature.asigFresh (α • P.G₁.generator d) pks ms signed &&
          bglsVerifyBool (P.pair d) (P.G₁.generator d) pks hs σ) = false := by
      intro hs
      by_contra h
      simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hl, -⟩, hfr⟩, -⟩ := h
      rw [AggregateSignature.asigFresh_eq_true_iff] at hfr
      omega
    simp only [hf, PMF.bind_const]
    simp

/-- **Zero-loss KOSK reduction**: KOSK aggregate forging is no easier than single-signer typed BLS
forging against `bglsKoskToSingleForger`. -/
theorem succProbability_bglsKoskGame_le_single (N : ℕ) (A : BGLSKOSKForger P d) :
    Game.succProbability (bglsKoskGame P d N A) ≤
      Game.succProbability
        (ROMSignature.eufCmaGame (P.blsTypedROMScheme d) (bglsKoskToSingleForger P d N A)) :=
  Game.succProbability_mono (bglsKoskGame_apply_true_le_single P d N A)

/-- **KOSK BGLS aggregate security from co-CDH** (any asymmetric pairing, no `ψ`): a KOSK forger
making at most `Qs` signing and `Qro` hash calls against at most `N` signers wins with probability
at most `2.72 * (Qs + 1)` times the co-CDH success probability of Coron's banked reduction run on
`bglsKoskToSingleForger`. -/
theorem succProbability_bglsKoskGame_le_coCdh (N : ℕ) (A : BGLSKOSKForger P d) {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (bglsKoskGame P d N A) : ℝ) ≤
      2.72 * (Qs + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d (bglsKoskToSingleForger P d N A) (Qs + (Qro + N) + 1)
          ((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0))
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) :=
  le_trans (NNReal.coe_le_coe.mpr (succProbability_bglsKoskGame_le_single P d N A))
    (P.succProbability_eufCmaGame_blsTypedROMScheme_le d (bglsKoskToSingleForger P d N A)
      (callBounded_bglsKoskToSingleForger P d N hA))

end Games

/-! ### Generalized KOSK aggregate security (repeated challenge keys on signed messages) -/

section GeneralizedKOSK

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- **Generalized KOSK admissibility**: `pks`, `ms`, `sks` have equal length; every non-challenge
key `pkᵢ ≠ pk` is certified by `skᵢ • g₁ = pkᵢ`; and there is a unique index `i` where
`pkᵢ = pk ∧ mᵢ ∉ signed` (any other occurrences of `pk` carry already-signed messages). -/
@[expose] def bglsGenKoskAdmissible (pk : P.G₁.Carrier d) (pks : List (P.G₁.Carrier d))
    (ms : List (List Bool)) (sks : List (Option (ZMod (P.G₀.order d))))
    (signed : List (List Bool)) : Bool :=
  decide (pks.length = ms.length) && decide (pks.length = sks.length) &&
    decide ((pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ signed)) = 1) &&
    (pks.zip sks).all (bglsKoskCertified (P.G₁.generator d) pk)

/-- Generalized KOSK admissibility implies Boneh–Shoup aggregate freshness `asigFresh`. -/
theorem asigFresh_of_bglsGenKoskAdmissible {pk : P.G₁.Carrier d} {pks : List (P.G₁.Carrier d)}
    {ms : List (List Bool)} {sks : List (Option (ZMod (P.G₀.order d)))}
    {signed : List (List Bool)}
    (h : bglsGenKoskAdmissible P d pk pks ms sks signed = true) :
    AggregateSignature.asigFresh pk pks ms signed = true := by
  simp only [bglsGenKoskAdmissible, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [AggregateSignature.asigFresh, Bool.and_eq_true, beq_iff_eq]
  have hcnt : (pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ signed)) = 1 := h.1.2
  refine ⟨h.1.1.1, List.any_eq_true.mpr ?_⟩
  obtain ⟨x, hx, hxp⟩ := List.countP_pos_iff.mp (by rw [hcnt]; exact Nat.zero_lt_one)
  exact ⟨x, hx, by simpa only [decide_eq_true_eq] using hxp⟩

/-- `bglsGenKoskAdmissible` strictly generalizes `bglsKoskAdmissible ∧ asigFresh`. -/
theorem bglsGenKoskAdmissible_of_bglsKoskAdmissible {pk : P.G₁.Carrier d}
    {pks : List (P.G₁.Carrier d)} {ms : List (List Bool)}
    {sks : List (Option (ZMod (P.G₀.order d)))} {signed : List (List Bool)}
    (hk : bglsKoskAdmissible P d pk pks sks = true)
    (hf : AggregateSignature.asigFresh pk pks ms signed = true) :
    bglsGenKoskAdmissible P d pk pks ms sks signed = true := by
  simp only [bglsKoskAdmissible, Bool.and_eq_true, decide_eq_true_eq] at hk
  simp only [AggregateSignature.asigFresh, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hf
  have hpos : 0 < (pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ signed)) := by
    obtain ⟨x, hx, hxp⟩ := hf.2
    exact List.countP_pos_iff.mpr ⟨x, hx, by simpa only [decide_eq_true_eq] using hxp⟩
  have hle : (pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ signed)) ≤ pks.count pk := by
    have h1 : (pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ signed)) ≤
        (pks.zip ms).countP (fun p => p.1 == pk) :=
      List.countP_mono_left fun x _ hx => by
        simp only [decide_eq_true_eq] at hx; simp [hx.1]
    have h2 : (pks.zip ms).countP (fun p => p.1 == pk) = ((pks.zip ms).map Prod.fst).count pk := by
      rw [List.count, List.countP_map]; rfl
    rw [h2, List.map_fst_zip (by omega)] at h1; exact h1
  simp only [bglsGenKoskAdmissible, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hf.1, hk.1.1⟩, by omega⟩, hk.2⟩

/-- **Generalized KOSK BGLS aggregate EUF-CMA game** (arbitrary asymmetric Type-3 pairing, no `ψ`):
allows repeated occurrences of `pk` on already-signed messages alongside a unique fresh occurrence
`(pk, m*)` with `m* ∉ signed`. -/
noncomputable def bglsGenKoskGame [Fintype (P.G₀.Carrier d)] (N : ℕ) (A : BGLSKOSKForger P d) :
    Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let pk := α • P.G₁.generator d
  let c ← A.coins
  let forged ← (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α) (A.forge pk c)).run
    ([], [])
  let ⟨⟨pks, ms, sks, σ⟩, cache, signed⟩ := forged
  let hs ← (interpret (ROMSignature.oracle (P.G₀.Carrier d)) (bglsHashAll P d ms)).run cache
  return (decide (pks.length ≤ N) && bglsGenKoskAdmissible P d pk pks ms sks signed &&
    bglsVerifyBool (P.pair d) (P.G₁.generator d) pks hs.1 σ)

/-- Generalized KOSK correction subtracting both `skᵢ • hᵢ` (for non-challenge keys) and logged
challenge signatures `σ_m` (for repeated challenge keys on already-signed messages). -/
@[expose] def bglsGenKoskCorrection (pk : P.G₁.Carrier d)
    (pairs : List (List Bool × P.G₀.Carrier d)) :
    List (P.G₁.Carrier d) → List (List Bool) →
      List (Option (ZMod (P.G₀.order d))) → List (P.G₀.Carrier d) → P.G₀.Carrier d
  | pk' :: pks, m :: ms, sk :: sks, h :: hs =>
    (if pk' = pk then (pairs.lookup m).getD 0 else sk.getD 0 • h) +
      bglsGenKoskCorrection pk pairs pks ms sks hs
  | _, _, _, _ => 0

private abbrev BGLSFSpec (P : PairingGroupFamily) (d : P.G₀.Desc) :=
  ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)

private abbrev BGLSKOSKOut (P : PairingGroupFamily) (d : P.G₀.Desc) :=
  List (P.G₁.Carrier d) × List (List Bool) × List (Option (ZMod (P.G₀.order d))) × P.G₀.Carrier d

private def bglsLogSignHandler : (q : List Bool ⊕ List Bool) →
    StateT (List (List Bool × P.G₀.Carrier d)) (OracleComp (BGLSFSpec P d)) (BGLSFSpec P d q)
  | .inl m => fun pairs => (fun σ => (σ, (m, σ) :: pairs)) <$>
      OracleComp.query (spec := BGLSFSpec P d) (.inl m)
  | .inr q => fun pairs => (fun h => (h, pairs)) <$>
      OracleComp.query (spec := BGLSFSpec P d) (.inr q)

/-- Post-processing for `bglsGenKoskToSingleForger`. -/
@[expose] def bglsGenKoskPost (N : ℕ) (pk : P.G₁.Carrier d)
    (res : (List (P.G₁.Carrier d) × List (List Bool) × List (Option (ZMod (P.G₀.order d))) ×
      P.G₀.Carrier d) × List (List Bool × P.G₀.Carrier d)) :
    OracleComp (ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d) :=
  if res.1.2.1.length ≤ N then
    let j := (res.1.1.zip res.1.2.1).findIdx
      fun p => decide (p.1 = pk ∧ p.2 ∉ res.2.map Prod.fst)
    (fun hs => (res.1.2.1.getD j [],
      res.1.2.2.2 - bglsGenKoskCorrection P d pk res.2 res.1.1 res.1.2.1 res.1.2.2.1 hs)) <$>
      bglsHashAllForger P d res.1.2.1
  else pure ([], 0)

/-- **Zero-loss generalized KOSK-to-BLS reduction**: logs `(m, σ_m)` pairs returned by the signing
oracle, hashes all forged messages (`≤ N`), and outputs `(m*, σ - corr)` stripping both certified
non-challenge entries and logged repeated challenge entries. -/
noncomputable def bglsGenKoskToSingleForger (N : ℕ) (A : BGLSKOSKForger P d) :
    ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d) where
  Coins := A.Coins
  coins := A.coins
  forge pk c :=
    (OracleComp.interpret (bglsLogSignHandler P d) (A.forge pk c)).run [] >>=
      bglsGenKoskPost P d N pk

/-- `bglsGenKoskToSingleForger` preserves the exact signing budget `Qs` and uses at most
`Qro + N` hash queries. -/
theorem callBounded_bglsGenKoskToSingleForger (N : ℕ) {A : BGLSKOSKForger P d} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) :
    (bglsGenKoskToSingleForger P d N A).CallBounded Qs (Qro + N) := by
  intro pk c
  have hlog_s : IsCostBounded ROMSignature.signingCost
      ((OracleComp.interpret (bglsLogSignHandler P d) (A.forge pk c)).run []) Qs :=
    IsCostBounded.run_interpret (fun q _ => by
      cases q <;> exact (isCostBounded_map_iff _ _ _).mpr
        (IsCostBounded.query (spec := BGLSFSpec P d) _)) (hA pk c).1 []
  have hlog_h : IsCostBounded ROMSignature.hashCost
      ((OracleComp.interpret (bglsLogSignHandler P d) (A.forge pk c)).run []) Qro :=
    IsCostBounded.run_interpret (fun q _ => by
      cases q <;> exact (isCostBounded_map_iff _ _ _).mpr
        (IsCostBounded.query (spec := BGLSFSpec P d) _)) (hA pk c).2 []
  refine ⟨(hlog_s.bind (m := 0) fun res => ?_).mono (by omega), hlog_h.bind fun res => ?_⟩
  · unfold bglsGenKoskPost; split_ifs
    · rw [map_eq_bind_pure_comp]
      exact (isCostBounded_bglsHashAllForger_sign P d _).bind fun _ => IsCostBounded.pure _ 0
    · exact IsCostBounded.pure _ 0
  · unfold bglsGenKoskPost; split_ifs with hN
    · rw [map_eq_bind_pure_comp]
      exact ((isCostBounded_bglsHashAllForger_hash P d _).bind fun _ =>
        IsCostBounded.pure _ 0).mono (by omega)
    · exact IsCostBounded.pure _ N

private theorem genKosk_sum_sub_zero (pk : P.G₁.Carrier d)
    (pairs : List (List Bool × P.G₀.Carrier d)) :
    ∀ (pks : List (P.G₁.Carrier d)) (ms : List (List Bool))
      (sks : List (Option (ZMod (P.G₀.order d)))) (hs : List (P.G₀.Carrier d)),
      pks.length = ms.length → pks.length = sks.length → pks.length = hs.length →
      (pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)) = 0 →
      (pks.zip sks).all (bglsKoskCertified (P.G₁.generator d) pk) = true →
      (∀ (m : List Bool) (h : P.G₀.Carrier d), (m, h) ∈ ms.zip hs → m ∈ pairs.map Prod.fst →
        ∃ σ_m, pairs.lookup m = some σ_m ∧ P.pair d σ_m (P.G₁.generator d) = P.pair d h pk) →
      (List.zipWith (fun h pk' => P.pair d h pk') hs pks).sum -
        P.pair d (bglsGenKoskCorrection P d pk pairs pks ms sks hs) (P.G₁.generator d) = 0
  | [], [], [], [], _, _, _, _, _, _ => by simp [bglsGenKoskCorrection]
  | pk₀ :: pks, m₀ :: ms, sk₀ :: sks, h₀ :: hs, hlm, hls, hlh, hcnt, hall, hlog => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    simp only [List.zip_cons_cons, List.countP_cons] at hcnt
    have hcnt_tl : (pks.zip ms).countP
        (fun p => decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)) = 0 := by omega
    have hhead : P.pair d h₀ pk₀ =
        P.pair d (if pk₀ = pk then (pairs.lookup m₀).getD 0 else sk₀.getD 0 • h₀)
          (P.G₁.generator d) := by
      by_cases hpk : pk₀ = pk
      · subst hpk
        have hm : m₀ ∈ pairs.map Prod.fst := by
          by_contra hn; simp only [hn, not_false_eq_true, and_self, decide_true, ↓reduceIte] at hcnt
          omega
        obtain ⟨σm, hlk, hpeq⟩ := hlog m₀ h₀ (by simp) hm
        simp [hlk, hpeq]
      · have hc := hall.1
        simp only [bglsKoskCertified, hpk, decide_false, Bool.false_or, Option.any_eq_true,
          decide_eq_true_eq] at hc
        obtain ⟨sk, rfl, hsk⟩ := hc
        rw [ite_eq_right_iff.mpr (fun h => absurd h hpk), Option.getD_some, ← hsk,
          map_smul, map_smul, LinearMap.smul_apply]
    simp only [bglsGenKoskCorrection, List.zipWith_cons_cons, List.sum_cons, map_add,
      LinearMap.add_apply]
    rw [hhead, add_sub_add_left_eq_sub]
    exact genKosk_sum_sub_zero pk pairs pks ms sks hs (by simpa using hlm) (by simpa using hls)
      (by simpa using hlh) hcnt_tl hall.2 (fun m h hm => hlog m h (List.mem_cons_of_mem _ hm))

private theorem genKosk_sum_sub_one (pk : P.G₁.Carrier d)
    (pairs : List (List Bool × P.G₀.Carrier d)) :
    ∀ (pks : List (P.G₁.Carrier d)) (ms : List (List Bool))
      (sks : List (Option (ZMod (P.G₀.order d)))) (hs : List (P.G₀.Carrier d)),
      pks.length = ms.length → pks.length = sks.length → pks.length = hs.length →
      (pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)) = 1 →
      (pks.zip sks).all (bglsKoskCertified (P.G₁.generator d) pk) = true →
      (∀ (m : List Bool) (h : P.G₀.Carrier d), (m, h) ∈ ms.zip hs → m ∈ pairs.map Prod.fst →
        ∃ σ_m, pairs.lookup m = some σ_m ∧ P.pair d σ_m (P.G₁.generator d) = P.pair d h pk) →
      let j := (pks.zip ms).findIdx fun p => decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)
      j < ms.length ∧ (∀ hj : j < ms.length, ms[j] ∉ pairs.map Prod.fst) ∧
        (List.zipWith (fun h pk' => P.pair d h pk') hs pks).sum -
          P.pair d (bglsGenKoskCorrection P d pk pairs pks ms sks hs) (P.G₁.generator d) =
          P.pair d (hs.getD j 0) pk
  | [], [], [], [], _, _, _, hcnt, _, _ => by simp at hcnt
  | pk₀ :: pks, m₀ :: ms, sk₀ :: sks, h₀ :: hs, hlm, hls, hlh, hcnt, hall, hlog => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    simp only [List.zip_cons_cons, List.countP_cons] at hcnt
    by_cases hfresh0 : pk₀ = pk ∧ m₀ ∉ pairs.map Prod.fst
    · have hlk0 : pairs.lookup m₀ = none := by
        cases h : pairs.lookup m₀ with
        | none => rfl
        | some σm =>
          exact absurd (List.mem_map.mpr ⟨(m₀, σm), List.mem_of_lookup_eq_some h, rfl⟩) hfresh0.2
      have hcnt' : (pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)) =
          0 := by
        simp only [hfresh0.1, hfresh0.2, not_false_eq_true, and_self, decide_true,
          ↓reduceIte] at hcnt
        omega
      have htail := genKosk_sum_sub_zero P d pk pairs pks ms sks hs (by simpa using hlm)
        (by simpa using hls) (by simpa using hlh) hcnt' hall.2
        (fun m h hm => hlog m h (List.mem_cons_of_mem _ hm))
      have hj0 : ((pk₀ :: pks).zip (m₀ :: ms)).findIdx
          (fun p => decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)) = 0 := by
        rw [List.zip_cons_cons, List.findIdx_cons]
        simp only [hfresh0.1, hfresh0.2, not_false_eq_true, and_self, decide_true, ↓reduceIte]
      refine ⟨by rw [hj0]; exact Nat.succ_pos _, fun _ => ?_, ?_⟩
      · simp only [hj0, List.getElem_cons_zero]; exact hfresh0.2
      · rw [hj0]
        simp only [bglsGenKoskCorrection, hfresh0.1, ↓reduceIte, hlk0, Option.getD_none,
          zero_add, List.zipWith_cons_cons, List.sum_cons, List.getD_cons_zero]
        rw [add_sub_assoc, htail, add_zero]
    · have hcnt' : (pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)) =
          1 := by
        simp only [decide_eq_false hfresh0, Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
        exact hcnt
      obtain ⟨hj, hmn, hsub⟩ := genKosk_sum_sub_one pk pairs pks ms sks hs (by simpa using hlm)
        (by simpa using hls) (by simpa using hlh) hcnt' hall.2
        (fun m h hm => hlog m h (List.mem_cons_of_mem _ hm))
      have hjs : ((pk₀ :: pks).zip (m₀ :: ms)).findIdx
          (fun p => decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)) =
          (pks.zip ms).findIdx (fun p => decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)) + 1 := by
        rw [List.zip_cons_cons, List.findIdx_cons]
        simp only [decide_eq_false hfresh0, Bool.false_eq_true, ↓reduceIte]
      have hhead : P.pair d h₀ pk₀ =
          P.pair d (if pk₀ = pk then (pairs.lookup m₀).getD 0 else sk₀.getD 0 • h₀)
            (P.G₁.generator d) := by
        by_cases hpk : pk₀ = pk
        · subst hpk
          have hm : m₀ ∈ pairs.map Prod.fst := by by_contra hn; exact hfresh0 ⟨rfl, hn⟩
          obtain ⟨σm, hlk, hpeq⟩ := hlog m₀ h₀ (by simp) hm; simp [hlk, hpeq]
        · have hc := hall.1
          simp only [bglsKoskCertified, hpk, decide_false, Bool.false_or, Option.any_eq_true,
            decide_eq_true_eq] at hc
          obtain ⟨sk, rfl, hsk⟩ := hc
          rw [ite_eq_right_iff.mpr (fun h => absurd h hpk), Option.getD_some, ← hsk,
          map_smul, map_smul, LinearMap.smul_apply]
      refine ⟨by rw [hjs]; exact Nat.succ_lt_succ hj, fun _ => ?_, ?_⟩
      · simp only [hjs, List.getElem_cons_succ]; exact hmn hj
      · rw [hjs]
        simp only [bglsGenKoskCorrection, List.zipWith_cons_cons, List.sum_cons,
          map_add, LinearMap.add_apply, List.getD_cons_succ]
        rw [hhead, add_sub_add_left_eq_sub]; exact hsub

private theorem run_handler_logSign [Fintype (P.G₀.Carrier d)] (α : ZMod (P.G₀.order d))
    {γ : Type} (prog : OracleComp (BGLSFSpec P d) γ)
    (cache : List (List Bool × P.G₀.Carrier d)) (pairs : List (List Bool × P.G₀.Carrier d)) :
    ((interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        ((interpret (bglsLogSignHandler P d) prog).run pairs)).run
          (cache, pairs.map Prod.fst)).map (fun ((a, _), st) => (a, st)) =
      (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α) prog).run
        (cache, pairs.map Prod.fst) := by
  induction prog using OracleComp.induction generalizing cache pairs with
  | pure a => simp [interp_norm, pmf_norm]
  | query_bind q cont ih =>
    change ((interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        ((interpret (bglsLogSignHandler P d) (OracleComp.query q >>= cont)).run pairs)).run
          (cache, pairs.map Prod.fst)).map (fun ((a, _), st) => (a, st)) =
      (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        (OracleComp.query q >>= cont)).run (cache, pairs.map Prod.fst)
    cases q with
    | inl m =>
      simp only [interpret_bind, interpret_query, bglsLogSignHandler, StateT.run_bind]
      dsimp only [StateT.run]
      simp only [interpret_map, interpret_query, ROMSignature.handler,
        PairingGroupFamily.blsTypedROMScheme]
      dsimp only [Functor.map, StateT.map, StateT.run]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.map_bind]
      exact PMF.bind_congr_on_support _ _ _ fun hc _ => ih (α • hc.1) hc.2 ((m, α • hc.1) :: pairs)
    | inr x =>
      simp only [interpret_bind, interpret_query, bglsLogSignHandler, StateT.run_bind]
      dsimp only [StateT.run]
      simp only [interpret_map, interpret_query, ROMSignature.handler]
      dsimp only [Functor.map, StateT.map, StateT.run]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.map_bind]
      exact PMF.bind_congr_on_support _ _ _ fun hc _ => ih hc.1 hc.2 pairs

private theorem support_handler_logSign [Fintype (P.G₀.Carrier d)] (α : ZMod (P.G₀.order d))
    {γ : Type} (prog : OracleComp (BGLSFSpec P d) γ)
    {cache : List (List Bool × P.G₀.Carrier d)} {pairs : List (List Bool × P.G₀.Carrier d)}
    (hinv : ∀ m σ, (m, σ) ∈ pairs → ∃ h, cache.lookup m = some h ∧ σ = α • h)
    {res : (γ × List (List Bool × P.G₀.Carrier d)) ×
      (List (List Bool × P.G₀.Carrier d) × List (List Bool))}
    (hres : res ∈ ((interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        ((interpret (bglsLogSignHandler P d) prog).run pairs)).run
          (cache, pairs.map Prod.fst)).support) :
    res.1.2.map Prod.fst = res.2.2 ∧
      ∀ m σ, (m, σ) ∈ res.1.2 → ∃ h, res.2.1.lookup m = some h ∧ σ = α • h := by
  induction prog using OracleComp.induction generalizing cache pairs with
  | pure a =>
    simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hres
    subst hres; exact ⟨rfl, hinv⟩
  | query_bind q cont ih =>
    change res ∈ ((interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
      ((interpret (bglsLogSignHandler P d) (OracleComp.query q >>= cont)).run pairs)).run
        (cache, pairs.map Prod.fst)).support at hres
    cases q with
    | inl m =>
      simp only [interpret_bind, interpret_query, bglsLogSignHandler, StateT.run_bind] at hres
      dsimp only [StateT.run] at hres
      simp only [interpret_map, interpret_query, ROMSignature.handler,
        PairingGroupFamily.blsTypedROMScheme] at hres
      dsimp only [Functor.map, StateT.map, StateT.run] at hres
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.support_bind, Set.mem_iUnion] at hres
      obtain ⟨hc, hhc, hrest⟩ := hres
      have hlk := ROMSignature.lookup_of_mem_support_oracle hhc; rw [beq_list_bool] at hlk
      refine ih (α • hc.1) ?_ hrest
      rintro m' σ' hm'; rcases List.mem_cons.mp hm' with ⟨rfl, rfl⟩ | htl
      · exact ⟨hc.1, hlk, rfl⟩
      · obtain ⟨h, hh, rfl⟩ := hinv m' σ' htl; exact ⟨h, lookup_preserve_oracle P d hhc hh, rfl⟩
    | inr x =>
      simp only [interpret_bind, interpret_query, bglsLogSignHandler, StateT.run_bind] at hres
      dsimp only [StateT.run] at hres
      simp only [interpret_map, interpret_query, ROMSignature.handler] at hres
      dsimp only [Functor.map, StateT.map, StateT.run] at hres
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.support_bind, Set.mem_iUnion] at hres
      obtain ⟨hc, hhc, hrest⟩ := hres
      refine ih hc.1 (fun m' σ' hm' => ?_) hrest
      obtain ⟨h, hh, rfl⟩ := hinv m' σ' hm'; exact ⟨h, lookup_preserve_oracle P d hhc hh, rfl⟩

/-- **Zero-loss generalized KOSK reduction (pointwise mass form)**. -/
theorem bglsGenKoskGame_apply_true_le_single [Fintype (P.G₀.Carrier d)]
    (N : ℕ) (A : BGLSKOSKForger P d) :
    bglsGenKoskGame P d N A true ≤
      ROMSignature.eufCmaGame (P.blsTypedROMScheme d) (bglsGenKoskToSingleForger P d N A) true := by
  unfold bglsGenKoskGame ROMSignature.eufCmaGame
  simp only [bglsGenKoskToSingleForger, interpret_bind, StateT.run_bind]
  simp only [PairingGroupFamily.blsTypedROMScheme, Bind.bind, Pure.pure, PMF.bind_map,
    Function.comp_def]
  refine bind_apply_mono _ fun α _ => bind_apply_mono _ fun c _ => ?_
  have hlog := run_handler_logSign P d α (A.forge (α • P.G₁.generator d) c) [] []
  simp only [PairingGroupFamily.blsTypedROMScheme, List.map_nil] at hlog
  rw [← hlog, PMF.bind_map, PMF.bind_bind]
  refine bind_apply_mono _ fun x hx => ?_
  obtain ⟨hpfst, hpinv⟩ := support_handler_logSign P d α (A.forge (α • P.G₁.generator d) c)
    (fun _ _ h => by cases h) hx
  obtain ⟨⟨⟨pks, ms, sks, σ⟩, pairs⟩, cache, signed⟩ := x
  dsimp only at hpfst hpinv ⊢
  have hpost : (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
      (bglsGenKoskPost P d N (α • P.G₁.generator d) ((pks, ms, sks, σ), pairs))).run
        (cache, signed) =
      if ms.length ≤ N then
        let j := (pks.zip ms).findIdx fun p =>
          decide (p.1 = α • P.G₁.generator d ∧ p.2 ∉ pairs.map Prod.fst)
        ((interpret (ROMSignature.oracle (P.G₀.Carrier d)) (bglsHashAll P d ms)).run cache).map
          fun r => ((ms.getD j [],
            σ - bglsGenKoskCorrection P d (α • P.G₁.generator d) pairs pks ms sks r.1),
            (r.2, signed))
      else PMF.pure (([], 0), (cache, signed)) := by
    unfold bglsGenKoskPost; split_ifs
    · simp only [interp_norm, StateT.run_map, run_handler_hashAllForger]
      simp [PMF.map_comp, Function.comp_def]
    · rfl
  simp only [PairingGroupFamily.blsTypedROMScheme] at hpost; rw [hpost]
  split_ifs with hN
  · rw [PMF.bind_map]; refine bind_apply_mono _ fun r hr => ?_
    by_cases hc : (decide (pks.length ≤ N) &&
        bglsGenKoskAdmissible P d (α • P.G₁.generator d) pks ms sks signed &&
        bglsVerifyBool (P.pair d) (P.G₁.generator d) pks r.1 σ) = true
    swap; · rw [Bool.not_eq_true] at hc; rw [hc]; simp
    simp only [Bool.and_eq_true, decide_eq_true_eq, bglsGenKoskAdmissible] at hc
    obtain ⟨⟨-, ⟨⟨⟨hlm, hls⟩, hcnt⟩, hall⟩⟩, hver⟩ := hc
    rw [bglsVerifyBool_eq_true_iff] at hver
    obtain ⟨hrlen, hpres, hget⟩ := mem_support_hashAll P d hr
    rw [← hpfst] at hcnt
    have hlog_eq : ∀ m h, (m, h) ∈ ms.zip r.1 → m ∈ pairs.map Prod.fst →
        ∃ σm, pairs.lookup m = some σm ∧
          P.pair d σm (P.G₁.generator d) = P.pair d h (α • P.G₁.generator d) := by
      intro m h hm hmp
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hm
      simp only [List.length_zip, hrlen, min_self] at hk
      simp only [List.getElem_zip, Prod.mk.injEq] at hkeq
      obtain ⟨rfl, rfl⟩ := hkeq
      cases hlk : pairs.lookup ms[k] with
      | none =>
        exact absurd hmp (fun h' => by
          obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp h'
          have hb := List.lookup_eq_none_iff.mp hlk p hp
          simp [hpeq] at hb)
      | some σm =>
        obtain ⟨h', hh', rfl⟩ := hpinv ms[k] σm (List.mem_of_lookup_eq_some hlk)
        have h1 := hpres ms[k] h' hh'
        have hk' : k < r.1.length := hrlen.symm ▸ hk
        have h2 := hget k hk hk'
        rw [h1, Option.some.injEq] at h2; rw [← h2]
        exact ⟨α • h', rfl, by simp⟩
    obtain ⟨hj, hmn, hsub⟩ := genKosk_sum_sub_one P d (α • P.G₁.generator d) pairs pks ms sks r.1
      hlm hls hver.1 hcnt hall hlog_eq
    set j := (pks.zip ms).findIdx fun p =>
      decide (p.1 = α • P.G₁.generator d ∧ p.2 ∉ pairs.map Prod.fst)
    have hjr : j < r.1.length := hrlen.symm ▸ hj
    have hlk : @List.lookup _ _ instBEqOfDecidableEq ms[j] r.2 = some r.1[j] := by
      rw [beq_list_bool]; exact hget j hj hjr
    have halg : α • P.pair d r.1[j] (P.G₁.generator d) =
        P.pair d σ (P.G₁.generator d) -
          P.pair d (bglsGenKoskCorrection P d (α • P.G₁.generator d) pairs pks ms sks r.1)
            (P.G₁.generator d) := by
      rw [hver.2, hsub]; simp [hjr]
    have hns : ms[j] ∉ signed := by rw [← hpfst]; exact hmn hj
    refine le_trans (PMF.coe_le_one _ true) (le_of_eq ?_)
    have hgd : ms.getD j [] = ms[j] := by simp [hj]
    simp only [Function.comp_apply, hgd, interp_norm, StateT.run_map,
      ROMSignature.run_oracle_of_lookup_eq_some hlk]
    simp [halg, List.contains_eq_mem, hns]
  · have hf : ∀ hs : List (P.G₀.Carrier d),
        (decide (pks.length ≤ N) &&
          bglsGenKoskAdmissible P d (α • P.G₁.generator d) pks ms sks signed &&
          bglsVerifyBool (P.pair d) (P.G₁.generator d) pks hs σ) = false := fun hs => by
      by_contra h
      simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
        bglsGenKoskAdmissible] at h
      omega
    simp only [Function.comp_apply, hf, PMF.bind_const]; simp

/-- **Zero-loss generalized KOSK reduction** to single-signer typed BLS. -/
theorem succProbability_bglsGenKoskGame_le_single [Fintype (P.G₀.Carrier d)]
    (N : ℕ) (A : BGLSKOSKForger P d) :
    Game.succProbability (bglsGenKoskGame P d N A) ≤
      Game.succProbability
        (ROMSignature.eufCmaGame (P.blsTypedROMScheme d) (bglsGenKoskToSingleForger P d N A)) :=
  Game.succProbability_mono (bglsGenKoskGame_apply_true_le_single P d N A)

/-- **Generalized KOSK BGLS aggregate security from co-CDH** (any asymmetric Type-3 pairing, no
`ψ`): allows arbitrary repeated occurrences of `pk*` on already-signed messages alongside a unique
fresh `(pk*, m*)`, with the same `2.72 * (Qs + 1)` Coron factor as single-signer BLS. -/
theorem succProbability_bglsGenKoskGame_le_coCdh [Fintype (P.G₀.Carrier d)]
    (N : ℕ) (A : BGLSKOSKForger P d) {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (bglsGenKoskGame P d N A) : ℝ) ≤
      2.72 * (Qs + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d (bglsGenKoskToSingleForger P d N A) (Qs + (Qro + N) + 1)
          ((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0))
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) :=
  le_trans (NNReal.coe_le_coe.mpr (succProbability_bglsGenKoskGame_le_single P d N A))
    (P.succProbability_eufCmaGame_blsTypedROMScheme_le d (bglsGenKoskToSingleForger P d N A)
      (callBounded_bglsGenKoskToSingleForger P d N hA))

end GeneralizedKOSK

/-! ### Native word-level BGLS aggregation -/

section Word

variable (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)

/-- Native word-level BGLS aggregation: fold the encoded signatures with the polynomial-time
encoded addition `P.G₀.add`, starting from the encoding of `0`. -/
@[expose] def bglsWordAggregate (sigs : List (List Bool)) : List Bool :=
  sigs.foldr (fun s acc => P.G₀.add (d, s, acc)) (P.G₀.encode d 0)

/-- **Correctness of word-level aggregation**: aggregating canonical encodings yields the
canonical encoding of the group-level aggregate `bglsAggregate`. -/
theorem bglsWordAggregate_correct (sigs : List (P.G₀.Carrier d)) :
    bglsWordAggregate P d (sigs.map (P.G₀.encode d)) = P.G₀.encode d (bglsAggregate sigs) := by
  induction sigs with
  | nil => rfl
  | cons s sigs ih =>
    simp only [bglsWordAggregate, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, P.G₀.add_encode]
    simp [bglsAggregate]

/-- Native word-level BGLS aggregate verification: hash every message with the random oracle,
check that the aggregate word is a canonical `G₀` encoding (`P.isElem₀`), decode it, and test the
group-level verification equation. -/
@[expose] noncomputable def bglsWordAggregateVerify
    (pks : List (P.G₁.Carrier d)) (ms : List (List Bool)) (sig : List Bool) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) Bool :=
  (fun hs => match P.decode₀ d sig with
    | some σ => bglsVerifyBool (P.pair d) (P.G₁.generator d) pks hs σ
    | none => false) <$> bglsHashAll P.toPairingGroupFamily d ms

/-- The word-level verifier accepts the canonical encoding of `σ` exactly when the group-level
verifier accepts `σ`. -/
theorem bglsWordAggregateVerify_encode
    (pks : List (P.G₁.Carrier d)) (ms : List (List Bool)) (σ : P.G₀.Carrier d) :
    bglsWordAggregateVerify P d pks ms (P.G₀.encode d σ) =
      (fun hs => bglsVerifyBool (P.pair d) (P.G₁.generator d) pks hs σ) <$>
        bglsHashAll P.toPairingGroupFamily d ms := by
  simp only [bglsWordAggregateVerify, P.decode₀_encode]

end Word

/-! ### Unconditional non-vacuity witnesses -/

section NonVacuity

open Turing.MultiTapeTM

/-- Concrete instantiation on the symmetric self-pairing `e(u, v) = u * v` over `ZMod 11`,
jointly witnessing: honest 3-signer aggregation (`sks = [2, 3, 7]`, `hs = [4, 5, 6]`), a
non-degenerate rogue-key forgery (`pk₁ = 3`, `β = 5`, so `pk₂ = 2 ≠ 0`, `pk₂ ≠ pk₁`, `h = 4`,
`σ = 9 ≠ 0`), the probability-one win of `bglsRogueKeyForger` in `bglsUnrestrictedGame`, and the
zero-loss KOSK reduction `succProbability_bglsKoskGame_le_single`. -/
example :
    ∃ (P : PairingGroupFamily) (d : P.G₀.Desc) (sks : List (ZMod (P.G₀.order d)))
      (hs : List (P.G₀.Carrier d)) (pk₁ pk₂ : P.G₁.Carrier d) (h σ : P.G₀.Carrier d),
      P.G₀.order d = 11 ∧ sks.length = 3 ∧ hs.length = 3 ∧
      bglsVerify (P.pair d) (P.G₁.generator d) (sks.map (· • P.G₁.generator d)) hs
        (bglsAggregate (List.zipWith bglsSign sks hs)) ∧
      pk₂ ≠ 0 ∧ pk₂ ≠ pk₁ ∧ h ≠ 0 ∧ σ ≠ 0 ∧
      bglsVerify (P.pair d) (P.G₁.generator d) [pk₁, pk₂] [h, h] σ ∧
      (∀ [Fintype (P.G₀.Carrier d)],
        Game.succProbability (bglsUnrestrictedGame P d (bglsRogueKeyForger P d)) = 1) ∧
      (∀ [Fintype (P.G₀.Carrier d)] (A : BGLSKOSKForger P d),
        Game.succProbability (bglsKoskGame P d 3 A) ≤
          Game.succProbability (ROMSignature.eufCmaGame (P.blsTypedROMScheme d)
            (bglsKoskToSingleForger P d 3 A))) := by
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
  have h₁ : (5 : ZMod 11) * 1 - 3 ≠ 0 := by decide
  have h₂ : (5 : ZMod 11) * 1 - 3 ≠ 3 := by decide
  have h₃ : (4 : ZMod 11) ≠ 0 := by decide
  have h₄ : (5 : ZMod 11) * 4 ≠ 0 := by decide
  refine ⟨zmodSelfPairing, d, [(2 : ZMod 11), 3, 7], [(4 : ZMod 11), 5, 6],
    (3 : ZMod 11), (5 : ZMod 11) • (1 : ZMod 11) - 3, (4 : ZMod 11),
    (5 : ZMod 11) • (4 : ZMod 11), rfl, rfl, rfl, bglsVerify_aggregate_honest _ _ rfl,
    h₁, h₂, h₃, h₄,
    bgls_rogueKey_attack (zmodSelfPairing.pair d) (zmodSelfPairing.G₁.generator d)
      (3 : ZMod 11) (4 : ZMod 11) (5 : ZMod 11), ?_, ?_⟩
  · intro _
    exact succProbability_bglsUnrestrictedGame_rogueKeyForger_eq_one zmodSelfPairing d
  · intro _ A
    exact succProbability_bglsKoskGame_le_single zmodSelfPairing d 3 A

end NonVacuity

end PaperLib.InformationTheory.Cryptography.AggregateSignature

