/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.AggregateSignature.BGLS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.IID.Marked
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# BGLS distinct-message aggregate security (Boneh–Gentry–Lynn–Shacham, EUROCRYPT 2003)

This module complements `PaperLib.InformationTheory.Cryptography.AggregateSignature.BGLS` by
formalizing **BGLS '03 Theorem 3.2 (distinct-message aggregate EUF-CMA security without KOSK)**:
given a `ZMod q`-linear pairing homomorphism `ψ : G₁ →ₗ[ZMod q] G₀` satisfying `ψ g₁ = g₀`
(strictly generalizing symmetric pairings `G₁ = G₀` with `ψ = LinearMap.id`), any call-bounded
aggregate forger making at most `Qs` signing queries and `Qro` random-oracle hash queries and
outputting at most `N ≥ 1` keys on pairwise distinct messages (`ms.Nodup`) satisfies
`succProbability (bglsDistinctGame P d N A) ≤ 2.72 * (Qs + N) * coCdhSuccProb`
against the explicit banked Coron co-CDH reduction `bglsBankedReduction`.

The algebraic scheme, rogue-key attack, single-occurrence KOSK reduction, and generalized KOSK
reduction (allowing repeated challenge keys on already-signed messages over arbitrary asymmetric
Type-3 pairings without `ψ`) live in `BGLS.lean`
and are jointly witnessed here on the concrete self-pairing over `ZMod 11`.

## Main definitions

* `bglsDistinctGame`: distinct-message random-oracle aggregate EUF-CMA game (`ms.Nodup`, no KOSK).
* `bglsBankedLookupList`, `bglsBankedReductionFinish`, `bglsBankedReduction`: explicit presampled
  Coron co-CDH reduction for distinct-message BGLS aggregate forgers.

## Main results

* `succProbability_bglsDistinctGame_le_of_banked`, `succProbability_bglsDistinctGame_le_coCdh`:
  quantitative Coron co-CDH bounds for distinct-message BGLS (Theorem 3.2).

## Scope and modeling boundaries

* **Pairing homomorphism `ψ`**: distinct-message security assumes a `ZMod q`-linear map
  `ψ : G₁ →ₗ[ZMod q] G₀` with `ψ g₁ = g₀` (Type-1 / Type-2 pairings, as in BGLS '03). For
  arbitrary asymmetric (Type-3) pairings without `ψ`, use `bglsGenKoskGame` in `BGLS.lean`.
* **Fixed-group typed random-oracle model**: as in `BGLS.lean` and
  `PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le`, games are stated at fixed
  parameters `d` with exact uniform sampling in `ZMod (P.G₀.order d)` and `P.G₀.Carrier d`.

## References

* D. Boneh, C. Gentry, B. Lynn, and H. Shacham, *Aggregate and Verifiably Encrypted Signatures
  from Bilinear Maps*, EUROCRYPT 2003, LNCS 2656, pp. 416–432, doi:10.1007/3-540-39200-9_26.
* D. Boneh, B. Lynn, and H. Shacham, *Short Signatures from the Weil Pairing*, Journal of
  Cryptology 17(4), pp. 297–319, 2004, doi:10.1007/s00145-004-0314-9.
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, Section 15.5.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.AggregateSignature

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.Protocols
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Shared helpers -/

private abbrev FSpec (P : PairingGroupFamily) (d : P.G₀.Desc) :=
  ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)

private abbrev BGLSOut (P : PairingGroupFamily) (d : P.G₀.Desc) :=
  List (P.G₁.Carrier d) × List (List Bool) × P.G₀.Carrier d

private abbrev BankTable (Val : Type) := List (List Bool × (Val × ℕ))

private def TblInv {Val : Type} (table : BankTable Val) (count : ℕ) : Prop :=
  (∀ q v i, (q, (v, i)) ∈ table → i < count) ∧
    (∀ q₁ v₁ q₂ v₂ i, table.lookup q₁ = some (v₁, i) →
      table.lookup q₂ = some (v₂, i) → q₁ = q₂)

private theorem beq_list_bool_eq : (instBEqOfDecidableEq : BEq (List Bool)) = List.instBEq :=
  lawful_beq_subsingleton _ _

private theorem mul_bind_apply_le {α β : Type} (c : ℝ≥0∞) (p : PMF α) (f g : α → PMF β) (y : β)
    (h : ∀ x, c * f x y ≤ g x y) : c * (p.bind f) y ≤ (p.bind g) y := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  rw [← mul_assoc, mul_comm c, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) zero_le

private theorem isQueryBounded_bglsHashAll (P : PairingGroupFamily) (d : P.G₀.Desc)
    (ms : List (List Bool)) : (bglsHashAll P d ms).IsQueryBounded ms.length := by
  induction ms with
  | nil => exact IsCostBounded.pure _ 0
  | cons m ms ih =>
    have h := (IsCostBounded.query (spec := fun _ : List Bool => P.G₀.Carrier d)
      (cost := fun _ => 1) m).bind fun a => ih.bind fun as => IsCostBounded.pure (a :: as) 0
    have h' : IsCostBounded (fun _ => 1) (bglsHashAll P d (m :: ms)) (1 + (ms.length + 0)) := by
      simpa only [bglsHashAll, List.mapM_cons] using h
    exact h'.mono (by simp only [List.length_cons, Nat.add_zero]; omega)

/-! ### Part 1: BGLS '03 Theorem 3.2 — Distinct-Message Aggregate Security (No KOSK) -/

section DistinctMessage

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- **Distinct-message BGLS aggregate EUF-CMA game** (BGLS '03, Section 3.1; no KOSK): sample
`α ← ZMod q`, give `pk = α • g₁` to the forger, answer signing queries with `α • H(m)`, and accept
iff `pks.length ≤ N`, the messages `ms` are pairwise distinct (`ms.Nodup`),
`asigFresh pk pks ms signed = true`, and `bglsVerifyBool` accepts under the shared random
oracle. -/
noncomputable def bglsDistinctGame [Fintype (P.G₀.Carrier d)] (N : ℕ) (A : BGLSForger P d) :
    Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let pk := α • P.G₁.generator d
  let c ← A.coins
  let forged ← (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α) (A.forge pk c)).run
    ([], [])
  let ⟨⟨pks, ms, σ⟩, cache, signed⟩ := forged
  let hs ← (interpret (ROMSignature.oracle (P.G₀.Carrier d)) (bglsHashAll P d ms)).run cache
  return (decide (pks.length ≤ N) && decide ms.Nodup &&
    AggregateSignature.asigFresh pk pks ms signed &&
    bglsVerifyBool (P.pair d) (P.G₁.generator d) pks hs.1 σ)

/-- Sequentially look up (or allocate from `samples`) the banked Coron sample `(c, ρ)` for each
message in `ms`, advancing the step counter by `1` per entry. -/
@[expose] def bglsBankedLookupList (samples : List (Bool × ZMod (P.G₀.order d))) :
    List (List Bool) →
    List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ)) × ℕ →
    List (Bool × ZMod (P.G₀.order d))
  | [], _ => []
  | m :: ms, (table, count) =>
    match table.lookup m with
    | some (val, _) => val :: bglsBankedLookupList samples ms (table, count + 1)
    | none =>
      let val := samples.getD count (false, 0)
      val :: bglsBankedLookupList samples ms ((m, (val, count)) :: table, count + 1)

/-- Finish the banked Coron co-CDH reduction for a distinct-message BGLS aggregate forger:
if un-aborted and `pks.length = ms.length ≤ N`, look up the Coron samples `(cᵢ, ρᵢ)` of `ms` and
return `σ - ∑ᵢ (if cᵢ then ρᵢ • u₀ else ρᵢ • ψ pkᵢ)`. -/
@[expose] def bglsBankedReductionFinish
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d) (N : ℕ)
    (u₀ : P.G₀.Carrier d) (samples : List (Bool × ZMod (P.G₀.order d)))
    (out : List (P.G₁.Carrier d) × List (List Bool) × P.G₀.Carrier d) :
    List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ)) × Bool × ℕ → P.G₀.Carrier d
  | (table, aborted, count) =>
    if aborted then 0
    else if out.1.length = out.2.1.length ∧ out.2.1.length ≤ N then
      let entries := bglsBankedLookupList P d samples out.2.1 (table, count)
      out.2.2 - (List.zipWith
        (fun e pk => if e.1 then e.2 • u₀ else e.2 • ψ pk) entries out.1).sum
    else 0

/-- **Explicit banked Coron co-CDH reduction** for distinct-message BGLS (BGLS '03, Theorem 3.2):
samples `K` i.i.d. coins `cs ~ coin` and scalars `rhos ~ Unif(ZMod q)`, runs `A` under
`PairingGroupFamily.blsBankedReductionStep`, and extracts `(α * β) • g₀` via
`bglsBankedReductionFinish`. -/
@[expose] noncomputable def bglsBankedReduction
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d) (N : ℕ)
    (A : BGLSForger P d) (K : ℕ) (coin : PMF Bool)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) :
    PMF (P.G₀.Carrier d) :=
  A.coins.bind fun s =>
    (PMF.iid coin K).bind fun cs =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) K).map fun rhos =>
        let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
        let res := (OracleComp.interpret (P.blsBankedReductionStep d u₀ v₀ samples)
          (A.forge u₁ s)).run ([], false, 0)
        bglsBankedReductionFinish P d ψ N u₀ samples res.1 res.2

/-! #### Algebraic extraction using `ψ : G₁ →ₗ[ZMod q] G₀` -/

private theorem pair_psi_eq (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) (pk : P.G₁.Carrier d) :
    P.pair d (ψ pk) (P.G₁.generator d) = P.pair d (P.G₀.generator d) pk := by
  obtain ⟨x, hx⟩ := P.G₁.toFamily.smul_generator_surjective d pk
  let x' : ZMod (P.G₀.order d) := x
  have hx' : x' • P.G₁.generator d = pk := hx
  rw [← hx', map_smul, hψ, map_smul, LinearMap.smul_apply, map_smul]

private theorem pair_sub_false (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) (α β : ZMod (P.G₀.order d)) :
    ∀ (es : List (Bool × ZMod (P.G₀.order d))) (pks : List (P.G₁.Carrier d)),
      es.length = pks.length → (∀ (i : ℕ) (hi : i < es.length), es[i].1 = false) →
      (List.zipWith (fun e pk => P.pair d (P.coronSampleElem d (β • P.G₀.generator d) e) pk)
        es pks).sum - P.pair d (List.zipWith (fun e pk => if e.1 then e.2 • (α • P.G₀.generator d)
          else e.2 • ψ pk) es pks).sum (P.G₁.generator d) = 0
  | [], [], _, _ => by simp
  | e :: es, pk :: pks, hlen, hf => by
    have he : e.1 = false := hf 0 (Nat.succ_pos _)
    have hh : P.pair d (P.coronSampleElem d (β • P.G₀.generator d) e) pk =
        P.pair d (if e.1 then e.2 • (α • P.G₀.generator d) else e.2 • ψ pk) (P.G₁.generator d) := by
      simp only [PairingGroupFamily.coronSampleElem, he, Bool.false_eq_true, ↓reduceIte,
        map_smul, LinearMap.smul_apply, pair_psi_eq P d ψ hψ pk]
    simp only [List.zipWith_cons_cons, List.sum_cons, map_add, LinearMap.add_apply]
    rw [hh, add_sub_add_left_eq_sub]
    exact pair_sub_false ψ hψ α β es pks (by simpa using hlen)
      fun i hi => hf (i + 1) (Nat.succ_lt_succ hi)

private theorem pair_sub_banked_eq (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) (α β : ZMod (P.G₀.order d)) :
    ∀ (es : List (Bool × ZMod (P.G₀.order d))) (pks : List (P.G₁.Carrier d)) (j : ℕ)
      (hlen : es.length = pks.length) (hj : j < pks.length),
      pks[j] = α • P.G₁.generator d → (es[j]'(by omega)).1 = true →
      (∀ (i : ℕ) (hi : i < es.length), i ≠ j → es[i].1 = false) →
      (List.zipWith (fun e pk => P.pair d (P.coronSampleElem d (β • P.G₀.generator d) e) pk)
        es pks).sum - P.pair d (List.zipWith (fun e pk => if e.1 then e.2 • (α • P.G₀.generator d)
          else e.2 • ψ pk) es pks).sum (P.G₁.generator d) =
        P.pair d ((α * β) • P.G₀.generator d) (P.G₁.generator d)
  | [], _, _, hlen, hj, _, _, _ => by simp only [List.length_nil] at hlen; omega
  | _ :: _, [], _, _, hj, _, _, _ => by simp at hj
  | e :: es, pk :: pks, 0, hlen, _, hpk, ht, hf => by
    simp only [List.getElem_cons_zero] at hpk ht; subst hpk
    have hh : P.pair d (P.coronSampleElem d (β • P.G₀.generator d) e) (α • P.G₁.generator d) -
        P.pair d (if e.1 then e.2 • (α • P.G₀.generator d) else e.2 • ψ (α • P.G₁.generator d))
          (P.G₁.generator d) = P.pair d ((α * β) • P.G₀.generator d) (P.G₁.generator d) := by
      simp only [PairingGroupFamily.coronSampleElem, ht, ↓reduceIte, map_add, LinearMap.add_apply,
        map_smul, LinearMap.smul_apply, smul_add, smul_smul, mul_comm e.2 α, add_sub_cancel_right]
    simp only [List.zipWith_cons_cons, List.sum_cons, map_add, LinearMap.add_apply]
    rw [add_sub_add_comm, hh, pair_sub_false P d ψ hψ α β es pks (by simpa using hlen)
      (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_ne_zero _)), add_zero]
  | e :: es, pk :: pks, j + 1, hlen, hj, hpk, ht, hf => by
    have he : e.1 = false := hf 0 (Nat.succ_pos _) (Nat.zero_ne_add_one _)
    have hh : P.pair d (P.coronSampleElem d (β • P.G₀.generator d) e) pk =
        P.pair d (if e.1 then e.2 • (α • P.G₀.generator d) else e.2 • ψ pk) (P.G₁.generator d) := by
      simp only [PairingGroupFamily.coronSampleElem, he, Bool.false_eq_true, ↓reduceIte,
        map_smul, LinearMap.smul_apply, pair_psi_eq P d ψ hψ pk]
    simp only [List.zipWith_cons_cons, List.sum_cons, map_add, LinearMap.add_apply]
    rw [hh, add_sub_add_left_eq_sub]
    exact pair_sub_banked_eq ψ hψ α β es pks j (by simpa using hlen) (by simpa using hj)
      (by simpa using hpk) (by simpa using ht)
      (fun i hi hne => hf (i + 1) (Nat.succ_lt_succ hi) (by omega))

/-! #### Banked presampling infrastructure -/

private def bglsCoreHandler (α : ZMod (P.G₀.order d)) : (q : List Bool ⊕ List Bool) →
    StateT (List (List Bool)) (OracleComp (fun _ : List Bool => P.G₀.Carrier d)) (FSpec P d q)
  | .inl m => fun signed => (fun h => (α • h, m :: signed)) <$>
      OracleComp.query (spec := fun _ : List Bool => P.G₀.Carrier d) m
  | .inr q => fun signed => (fun h => (h, signed)) <$>
      OracleComp.query (spec := fun _ : List Bool => P.G₀.Carrier d) q

private def bglsRunCore (N : ℕ) (α : ZMod (P.G₀.order d))
    (prog : OracleComp (FSpec P d) (BGLSOut P d)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d)
      (BGLSOut P d × List (List Bool) × List (P.G₀.Carrier d)) := do
  let res ← (OracleComp.interpret (bglsCoreHandler P d α) prog).run []
  if res.1.2.1.length ≤ N then
    let hs ← bglsHashAll P d res.1.2.1
    return (res.1, res.2, hs)
  else return (res.1, res.2, [])

private def bglsDistinctWonPred (N : ℕ) (α : ZMod (P.G₀.order d))
    (x : BGLSOut P d × List (List Bool) × List (P.G₀.Carrier d)) : Bool :=
  decide (x.1.1.length ≤ N) && decide x.1.2.1.Nodup &&
    AggregateSignature.asigFresh (α • P.G₁.generator d) x.1.1 x.1.2.1 x.2.1 &&
    bglsVerifyBool (P.pair d) (P.G₁.generator d) x.1.1 x.2.2 x.1.2.2

private theorem isQueryBounded_bglsRunCore (N : ℕ) (α : ZMod (P.G₀.order d))
    {prog : OracleComp (FSpec P d) (BGLSOut P d)} {Qs Qro : ℕ}
    (hs : prog.IsCostBounded ROMSignature.signingCost Qs)
    (hh : prog.IsCostBounded ROMSignature.hashCost Qro) :
    (bglsRunCore P d N α prog).IsQueryBounded (Qs + Qro + N) := by
  have htot : prog.IsQueryBounded (Qs + Qro) :=
    (hs.add hh).of_le fun q => by cases q <;> simp [ROMSignature.signingCost, ROMSignature.hashCost]
  have hrun : ((OracleComp.interpret (bglsCoreHandler P d α) prog).run []).IsQueryBounded
      (Qs + Qro) := IsCostBounded.run_interpret (cost' := fun _ => 1)
    (fun q _ => by cases q <;> exact (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _))
    htot []
  refine IsCostBounded.bind hrun fun res => ?_
  split_ifs with hlen
  · exact (IsCostBounded.bind (isQueryBounded_bglsHashAll P d res.1.2.1)
      fun _ => IsCostBounded.pure _ 0).mono (by omega)
  · exact IsCostBounded.pure _ N

private theorem run_interpret_bglsRunCore [Fintype (P.G₀.Carrier d)] (N : ℕ)
    (α : ZMod (P.G₀.order d)) (prog : OracleComp (FSpec P d) (BGLSOut P d))
    (cache : List (List Bool × P.G₀.Carrier d)) :
    ((interpret (ROMSignature.oracle (P.G₀.Carrier d))
        (bglsRunCore P d N α prog)).run cache).map (bglsDistinctWonPred P d N α ∘ Prod.fst) =
      (do
        let forged ← (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α) prog).run
          (cache, [])
        let hs ← (interpret (ROMSignature.oracle (P.G₀.Carrier d))
          (bglsHashAll P d forged.1.2.1)).run forged.2.1
        return bglsDistinctWonPred P d N α (forged.1, forged.2.2, hs.1)) := by
  have hinner : ∀ (p : OracleComp (FSpec P d) (BGLSOut P d)) c signed,
      (interpret (ROMSignature.oracle (P.G₀.Carrier d))
        ((interpret (bglsCoreHandler P d α) p).run signed)).run c =
      ((interpret (ROMSignature.handler (P.blsTypedROMScheme d) α) p).run (c, signed)).map
        fun (res, c', s') => ((res, s'), c') := by
    intro p; induction p using OracleComp.induction with
    | pure a => intro c s; simp [interp_norm, pmf_norm]
    | query_bind q cont ih =>
      intro c s
      change (interpret (ROMSignature.oracle (P.G₀.Carrier d))
        ((interpret (bglsCoreHandler P d α) (OracleComp.query q >>= cont)).run s)).run c =
        ((interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
          (OracleComp.query q >>= cont)).run (c, s)).map fun (res, c', s') => ((res, s'), c')
      cases q <;> (
        simp only [interpret_bind, interpret_query, bglsCoreHandler, ROMSignature.handler,
          PairingGroupFamily.blsTypedROMScheme, StateT.run_bind]
        dsimp only [StateT.run]; simp only [interpret_map, interpret_query]
        dsimp only [Functor.map, StateT.map]
        simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
          PMF.map_bind]
        exact PMF.bind_congr_on_support _ _ _ fun hc _ => ih _ hc.2 _)
  simp only [bglsRunCore, StateT.run_bind, interpret_bind, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map_bind, hinner, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨out, c', s'⟩ _ => ?_
  dsimp only [Function.comp_apply]
  split_ifs with hlen
  · simp only [interpret_bind, interpret_pure, StateT.run_bind, StateT.run_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]; rfl
  · have hf : ∀ hs : List (P.G₀.Carrier d), bglsDistinctWonPred P d N α (out, s', hs) = false := by
      intro hs; by_contra h
      simp only [bglsDistinctWonPred, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h
      have hfr := (AggregateSignature.asigFresh_eq_true_iff _ _ _ _).mp h.1.2; omega
    simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map,
      Function.comp_apply, hf, PMF.bind_const]

private def bankStep {Val H : Type} (proj : Val → H) (fallback : Val) (vals : List Val)
    (q : List Bool) (st : BankTable Val × ℕ) : H × (BankTable Val × ℕ) :=
  match st.1.lookup q with
  | some entry => (proj entry.1, (st.1, st.2 + 1))
  | none =>
    let val := vals.getD st.2 fallback
    (proj val, ((q, (val, st.2)) :: st.1, st.2 + 1))

private def bankHandler {Val H : Type} (proj : Val → H) (fallback : Val) (vals : List Val)
    (q : List Bool) : StateT (BankTable Val × ℕ) Id H :=
  fun st => bankStep proj fallback vals q st

private def bankLookupList {Val : Type} (fallback : Val) (vals : List Val) :
    List (List Bool) → BankTable Val × ℕ → List Val
  | [], _ => []
  | m :: ms, (table, count) =>
    match table.lookup m with
    | some (val, _) => val :: bankLookupList fallback vals ms (table, count + 1)
    | none =>
      let val := vals.getD count fallback
      val :: bankLookupList fallback vals ms ((m, (val, count)) :: table, count + 1)

private theorem bankStep_bounds {Val H : Type} (proj : Val → H) (fallback : Val) (vals : List Val)
    (x : List Bool) (table : BankTable Val) (count : ℕ) (hinv : TblInv table count) :
    let r := bankStep proj fallback vals x (table, count)
    let vstar := match table.lookup x with | some (v, _) => v | none => vals.getD count fallback
    TblInv r.2.1 (count + 1) ∧
      (∀ q v i, table.lookup q = some (v, i) → r.2.1.lookup q = some (v, i)) ∧
      (∃ i, r.2.1.lookup x = some (vstar, i) ∧ r.1 = proj vstar ∧ i < count + 1) ∧
      r.2.2 = count + 1 := by
  obtain ⟨hidx, hnodup⟩ := hinv
  dsimp only [bankStep]
  cases hlook : table.lookup x with
  | some e =>
    exact ⟨⟨fun q v i h => Nat.lt_succ_of_lt (hidx q v i h), hnodup⟩, fun _ _ _ h => h,
      ⟨e.2, hlook, rfl, Nat.lt_succ_of_lt (hidx x e.1 e.2 (List.mem_of_lookup_eq_some hlook))⟩, rfl⟩
  | none =>
    refine ⟨⟨?_, ?_⟩, ?_, ⟨count, by simp, rfl, Nat.lt_succ_self _⟩, rfl⟩
    · rintro q v i h
      rcases List.mem_cons.mp h with ⟨_, _, rfl⟩ | htail
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hidx q v i htail)
    · intro q₁ v₁ q₂ v₂ i h1 h2
      rw [List.lookup_cons_eq_ite] at h1 h2
      split_ifs at h1 h2 with eq1 eq2 eq2
      · exact eq1.trans eq2.symm
      · cases h1; exact absurd (hidx q₂ v₂ count (List.mem_of_lookup_eq_some h2)) (lt_irrefl _)
      · cases h2; exact absurd (hidx q₁ v₁ count (List.mem_of_lookup_eq_some h1)) (lt_irrefl _)
      · exact hnodup q₁ v₁ q₂ v₂ i h1 h2
    · intro q v i hq
      have hne : q ≠ x := fun h => by simp [h, hlook] at hq
      simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, hq]

private theorem bankStep_hashAll_spec {Val : Type} (proj : Val → P.G₀.Carrier d) (fallback : Val)
    (vals : List Val) (ms : List (List Bool)) (table : BankTable Val) (count : ℕ)
    (hinv : TblInv table count) :
    let es := bankLookupList fallback vals ms (table, count)
    let r := (OracleComp.interpret (bankHandler proj fallback vals)
      (bglsHashAll P d ms)).run (table, count)
    es.length = ms.length ∧ r.1 = es.map proj ∧ r.2.2 = count + ms.length ∧
      TblInv r.2.1 r.2.2 ∧
      (∀ q v i, table.lookup q = some (v, i) → r.2.1.lookup q = some (v, i)) ∧
      (∀ (j : ℕ) (hj : j < ms.length) (hj' : j < es.length),
        ∃ slot, r.2.1.lookup ms[j] = some (es[j], slot) ∧ slot < r.2.2) := by
  induction ms generalizing table count with
  | nil => exact ⟨rfl, rfl, rfl, hinv, fun _ _ _ h => h, fun _ hj => by simp at hj⟩
  | cons m ms ih =>
    have hcons : (OracleComp.interpret (bankHandler proj fallback vals)
        (bglsHashAll P d (m :: ms))).run (table, count) =
        let s := bankStep proj fallback vals m (table, count)
        let t := (OracleComp.interpret (bankHandler proj fallback vals)
          (bglsHashAll P d ms)).run s.2
        (s.1 :: t.1, t.2) := by
      simp only [bglsHashAll, List.mapM_cons, interpret_bind, interpret_query, StateT.run_bind]; rfl
    dsimp only; rw [hcons]; dsimp only [bankLookupList, bankStep]
    obtain ⟨hinv1, hpres1, ⟨im, hmlook, _, hmlt⟩, hcnt1⟩ :=
      bankStep_bounds proj fallback vals m table count hinv
    cases hlook : table.lookup m with
    | some e =>
      simp only [bankStep, hlook] at hinv1 hpres1 hmlook hmlt hcnt1
      obtain ⟨hl, hm, hc, hi, hp, hg⟩ := ih table (count + 1) hinv1
      refine ⟨by simp [hl], by simp [hm], by rw [hc]; simp; omega, hi, hp, fun j hj hj' => ?_⟩
      cases j with
      | zero =>
        have hlt := hinv.1 m e.1 e.2 (List.mem_of_lookup_eq_some hlook)
        exact ⟨e.2, hp m e.1 e.2 hlook, by rw [hc]; omega⟩
      | succ j => exact hg j (by simpa using hj) (by simpa using hj')
    | none =>
      simp only [bankStep, hlook] at hinv1 hpres1 hmlook hmlt hcnt1
      set val := vals.getD count fallback
      obtain ⟨hl, hm, hc, hi, hp, hg⟩ := ih ((m, (val, count)) :: table) (count + 1) hinv1
      refine ⟨by simp [hl], by simp [hm], by rw [hc]; simp; omega, hi,
        fun q v i h => hp q v i (hpres1 q v i h), fun j hj hj' => ?_⟩
      cases j with
      | zero => exact ⟨im, hp m val im hmlook, by rw [hc]; omega⟩
      | succ j => exact hg j (by simpa using hj) (by simpa using hj')

private theorem bankStep_eq_withSampleList {Val H : Type} (proj : Val → H) (fallback : Val)
    (all : List Val) {γ : Type} (prog : OracleComp (fun _ : List Bool => H) γ)
    (table : BankTable Val) (k : ℕ) :
    PMF.pure ((OracleComp.interpret (bankHandler proj fallback all) prog).run (table, k)) =
      ((OracleComp.interpret (withSampleList (spec := fun _ : List Bool => H) (m := PMF)
          fallback fun val q (st : BankTable Val × ℕ) => match st.1.lookup q with
          | some entry => PMF.pure (proj entry.1, (st.1, st.2 + 1))
          | none => PMF.pure (proj val, ((q, (val, st.2)) :: st.1, st.2 + 1)))
        prog).run ((table, k), all.drop k)).map fun (a, st, _) => (a, st) := by
  induction prog using OracleComp.induction generalizing table k with
  | pure a => simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map]; rfl
  | query_bind q cont ih =>
    change PMF.pure ((OracleComp.interpret (bankHandler proj fallback all)
        (OracleComp.query q >>= cont)).run (table, k)) =
      ((OracleComp.interpret (withSampleList (spec := fun _ : List Bool => H) (m := PMF)
          fallback fun val q (st : BankTable Val × ℕ) => match st.1.lookup q with
          | some entry => PMF.pure (proj entry.1, (st.1, st.2 + 1))
          | none => PMF.pure (proj val, ((q, (val, st.2)) :: st.1, st.2 + 1)))
        (OracleComp.query q >>= cont)).run ((table, k), all.drop k)).map fun (a, st, _) => (a, st)
    simp only [StateT.run_bind, interpret_bind, interpret_query]
    dsimp only [bankHandler, withSampleList, StateT.run, bankStep]
    simp only [PMF.monad_map_eq_map, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map,
      Function.comp_def]
    have hhead : (all.drop k).headD fallback = all.getD k fallback := by
      rw [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]
    have hdrop : (all.drop k).tail = all.drop (k + 1) := by simp [List.tail_drop]
    cases table.lookup q with
    | some e => simp only [PMF.pure_bind, hdrop]; exact ih (proj e.1) table (k + 1)
    | none =>
      simp only [hhead, hdrop, PMF.pure_bind]
      exact ih (proj (all.getD k fallback)) ((q, (all.getD k fallback, k)) :: table) (k + 1)

private noncomputable def bankOnline [Fintype (P.G₀.Carrier d)] (q : List Bool) :
    StateT (BankTable (P.G₀.Carrier d) × ℕ) PMF (P.G₀.Carrier d) :=
  fun st => (PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun val =>
    match st.1.lookup q with
    | some entry => PMF.pure (entry.1, (st.1, st.2 + 1))
    | none => PMF.pure (val, ((q, (val, st.2)) :: st.1, st.2 + 1))

private theorem interpret_bankOnline_eq_oracle [Fintype (P.G₀.Carrier d)]
    {γ : Type} (prog : OracleComp (fun _ : List Bool => P.G₀.Carrier d) γ)
    (table : BankTable (P.G₀.Carrier d)) (k : ℕ) :
    ((interpret (bankOnline P d) prog).run (table, k)).map
        (fun (a, st) => (a, st.1.map fun (key, v, _) => (key, v))) =
      (interpret (ROMSignature.oracle (P.G₀.Carrier d)) prog).run
        (table.map fun (key, v, _) => (key, v)) := by
  induction prog using OracleComp.induction generalizing table k with
  | pure a => simp [interp_norm, pmf_norm]
  | query_bind q cont ih =>
    change ((interpret (bankOnline P d) (OracleComp.query q >>= cont)).run (table, k)).map _ =
      (interpret (ROMSignature.oracle (P.G₀.Carrier d)) (OracleComp.query q >>= cont)).run _
    simp only [StateT.run_bind, interpret_bind, interpret_query,
      PMF.monad_bind_eq_bind, PMF.map_bind]
    have hlook : @List.lookup _ _ instBEqOfDecidableEq q
        (table.map fun (key, v, _) => (key, v)) = (table.lookup q).map Prod.fst := by
      rw [beq_list_bool_eq]; exact List.lookup_map_snd table Prod.fst q
    cases htab : table.lookup q with
    | some entry =>
      rw [htab] at hlook; rw [ROMSignature.run_oracle_of_lookup_eq_some hlook, PMF.pure_bind]
      dsimp only [bankOnline, StateT.run]; rw [htab]; simp only [PMF.pure_bind, PMF.bind_const]
      exact ih entry.1 table (k + 1)
    | none =>
      rw [htab] at hlook; rw [ROMSignature.run_oracle_of_lookup_eq_none hlook]
      dsimp only [bankOnline, StateT.run]; rw [htab]; simp only [PMF.bind_bind]
      refine PMF.bind_congr_on_support _ _ _ fun val _ => ?_
      simp only [PMF.pure_bind]; exact ih val ((q, (val, k)) :: table) (k + 1)

private def runBankForge {Val : Type} (α : ZMod (P.G₀.order d))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    (prog : OracleComp (FSpec P d) (BGLSOut P d))
    (signed : List (List Bool)) (table : BankTable Val) (count : ℕ) :
    (BGLSOut P d × List (List Bool)) × (BankTable Val × ℕ) :=
  (OracleComp.interpret (bankHandler proj fallback vals)
    ((OracleComp.interpret (bglsCoreHandler P d α) prog).run signed)).run (table, count)

private theorem runBankForge_inl {Val : Type} (α : ZMod (P.G₀.order d))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val) (m : List Bool)
    (cont : P.G₀.Carrier d → OracleComp (FSpec P d) (BGLSOut P d))
    (signed : List (List Bool)) (table : BankTable Val) (count : ℕ) :
    runBankForge P d α proj fallback vals (PFunctor.FreeM.liftBind (.inl m) cont)
        signed table count =
      let r := bankStep proj fallback vals m (table, count)
      runBankForge P d α proj fallback vals (cont (α • r.1)) (m :: signed) r.2.1 r.2.2 := by
  change runBankForge P d α proj fallback vals (OracleComp.query (.inl m) >>= cont) _ _ _ = _
  simp only [runBankForge, bglsCoreHandler, interpret_bind, interpret_query, StateT.run_bind]; rfl

private theorem runBankForge_inr {Val : Type} (α : ZMod (P.G₀.order d))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val) (x : List Bool)
    (cont : P.G₀.Carrier d → OracleComp (FSpec P d) (BGLSOut P d))
    (signed : List (List Bool)) (table : BankTable Val) (count : ℕ) :
    runBankForge P d α proj fallback vals (PFunctor.FreeM.liftBind (.inr x) cont)
        signed table count =
      let r := bankStep proj fallback vals x (table, count)
      runBankForge P d α proj fallback vals (cont r.1) signed r.2.1 r.2.2 := by
  change runBankForge P d α proj fallback vals (OracleComp.query (.inr x) >>= cont) _ _ _ = _
  simp only [runBankForge, bglsCoreHandler, interpret_bind, interpret_query, StateT.run_bind]; rfl

private theorem interpret_bank_bglsRunCore {Val : Type} (N : ℕ) (α : ZMod (P.G₀.order d))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    (prog : OracleComp (FSpec P d) (BGLSOut P d)) :
    (OracleComp.interpret (bankHandler proj fallback vals)
        (bglsRunCore P d N α prog)).run ([], 0) =
      let f := runBankForge P d α proj fallback vals prog [] [] 0
      if f.1.1.2.1.length ≤ N then
        let h := (OracleComp.interpret (bankHandler proj fallback vals)
          (bglsHashAll P d f.1.1.2.1)).run f.2
        ((f.1.1, f.1.2, h.1), h.2)
      else ((f.1.1, f.1.2, []), f.2) := by
  simp only [bglsRunCore, StateT.run_bind, interpret_bind]
  dsimp only [StateT.run]
  let f := runBankForge P d α proj fallback vals prog [] [] 0
  change (interpret (bankHandler proj fallback vals)
    (if f.1.1.2.1.length ≤ N then
      bglsHashAll P d f.1.1.2.1 >>= fun hs => pure (f.1.1, f.1.2, hs)
    else pure (f.1.1, f.1.2, []))).run f.2 = _
  split_ifs
  · simp only [interpret_bind, interpret_pure, StateT.run_bind, StateT.run_pure]; rfl
  · rfl

private theorem runBankForge_bounds {Val : Type} (α : ZMod (P.G₀.order d))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    {prog : OracleComp (FSpec P d) (BGLSOut P d)} {Qs Qro : ℕ}
    (hs : prog.IsCostBounded ROMSignature.signingCost Qs)
    (hh : prog.IsCostBounded ROMSignature.hashCost Qro)
    (signed : List (List Bool)) (table : BankTable Val) (count : ℕ)
    (hinv : TblInv table count)
    (hsigned : ∀ m ∈ signed, ∃ v i, table.lookup m = some (v, i) ∧ i < count) :
    let res := runBankForge P d α proj fallback vals prog signed table count
    res.1.2.length ≤ signed.length + Qs ∧ res.2.2 ≤ count + Qs + Qro ∧ TblInv res.2.1 res.2.2 ∧
      (∀ q v i, table.lookup q = some (v, i) → res.2.1.lookup q = some (v, i)) ∧
      (∀ m ∈ res.1.2, ∃ v i, res.2.1.lookup m = some (v, i) ∧ i < res.2.2) ∧
      (∀ q ∈ signed, q ∈ res.1.2) := by
  induction prog generalizing Qs Qro signed table count with
  | pure _ =>
    exact ⟨Nat.le_add_right _ _, by change count ≤ count + Qs + Qro; omega,
      hinv, fun _ _ _ h => h, hsigned, fun _ h => h⟩
  | liftBind q cont ih =>
    obtain ⟨hQs, hcontS⟩ := IsCostBounded.liftBind_iff.mp hs
    obtain ⟨hQro, hcontH⟩ := IsCostBounded.liftBind_iff.mp hh
    rcases q with m | x
    · dsimp only; rw [runBankForge_inl]
      change 1 ≤ Qs at hQs
      simp only [ROMSignature.signingCost] at hcontS
      simp only [ROMSignature.hashCost, Nat.sub_zero] at hcontH
      set r := bankStep proj fallback vals m (table, count)
      obtain ⟨hinv', hpres0, ⟨im, hmLook, _, hmLt⟩, hcnt⟩ :=
        bankStep_bounds proj fallback vals m table count hinv
      have hs' : ∀ q ∈ m :: signed, ∃ v i, r.2.1.lookup q = some (v, i) ∧ i < r.2.2 := by
        intro q hq; rw [hcnt]; rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨_, im, hmLook, hmLt⟩
        · obtain ⟨v, i, hv, hi⟩ := hsigned q hq
          exact ⟨v, i, hpres0 q v i hv, Nat.lt_succ_of_lt hi⟩
      obtain ⟨hl, ht, hi1, hp1, hs1, hm1⟩ := ih (α • r.1) (hcontS _) (hcontH _) (m :: signed)
        r.2.1 r.2.2 (hcnt ▸ hinv') hs'
      exact ⟨le_trans hl (by simp only [List.length_cons]; omega),
        le_trans ht (by rw [hcnt]; omega), hi1, fun q v i h => hp1 q v i (hpres0 q v i h), hs1,
        fun q hq => hm1 q (List.mem_cons_of_mem _ hq)⟩
    · dsimp only; rw [runBankForge_inr]
      change 1 ≤ Qro at hQro
      simp only [ROMSignature.signingCost, Nat.sub_zero] at hcontS
      simp only [ROMSignature.hashCost] at hcontH
      set r := bankStep proj fallback vals x (table, count)
      obtain ⟨hinv', hpres0, _, hcnt⟩ := bankStep_bounds proj fallback vals x table count hinv
      have hs' : ∀ q ∈ signed, ∃ v i, r.2.1.lookup q = some (v, i) ∧ i < r.2.2 := fun q hq => by
        rw [hcnt]; obtain ⟨v, i, hv, hi⟩ := hsigned q hq
        exact ⟨v, i, hpres0 q v i hv, Nat.lt_succ_of_lt hi⟩
      obtain ⟨hl, ht, hi1, hp1, hs1, hm1⟩ := ih r.1 (hcontS _) (hcontH _) signed
        r.2.1 r.2.2 (hcnt ▸ hinv') hs'
      exact ⟨hl, le_trans ht (by rw [hcnt]; omega), hi1, fun q v i h => hp1 q v i (hpres0 q v i h),
        hs1, hm1⟩

private theorem reductionStep_eq_runBankForge (α β : ZMod (P.G₀.order d))
    (samples : List (Bool × ZMod (P.G₀.order d))) (prog : OracleComp (FSpec P d) (BGLSOut P d))
    {Qs Qro : ℕ} (hs : prog.IsCostBounded ROMSignature.signingCost Qs)
    (hh : prog.IsCostBounded ROMSignature.hashCost Qro)
    (signed0 : List (List Bool)) (table0 : BankTable (Bool × ZMod (P.G₀.order d))) (count0 : ℕ)
    (hinv0 : TblInv table0 count0)
    (hsigned0 : ∀ m ∈ signed0, ∃ v i, table0.lookup m = some (v, i) ∧ i < count0)
    (havoid : ∀ m ∈ (runBankForge P d α (P.coronSampleElem d (β • P.G₀.generator d))
        (false, 0) samples prog signed0 table0 count0).1.2,
      ∀ c ρ i, (runBankForge P d α (P.coronSampleElem d (β • P.G₀.generator d))
        (false, 0) samples prog signed0 table0 count0).2.1.lookup m = some ((c, ρ), i) →
        c = false) :
    (OracleComp.interpret
        (P.blsBankedReductionStep d (α • P.G₀.generator d) (β • P.G₀.generator d) samples)
        prog).run (table0, false, count0) =
      let r := runBankForge P d α (P.coronSampleElem d (β • P.G₀.generator d))
        (false, 0) samples prog signed0 table0 count0
      (r.1.1, (r.2.1, false, r.2.2)) := by
  let proj := P.coronSampleElem d (β • P.G₀.generator d)
  induction prog generalizing Qs Qro signed0 table0 count0 with
  | pure _ => rfl
  | liftBind q cont ih =>
    obtain ⟨_, hcontS⟩ := IsCostBounded.liftBind_iff.mp hs
    obtain ⟨_, hcontH⟩ := IsCostBounded.liftBind_iff.mp hh
    change (OracleComp.interpret (P.blsBankedReductionStep d (α • P.G₀.generator d)
      (β • P.G₀.generator d) samples) (OracleComp.query q >>= cont)).run _ = _
    simp only [StateT.run_bind, interpret_bind, interpret_query]; dsimp only [StateT.run]
    cases q with
    | inl m =>
      rw [runBankForge_inl] at havoid ⊢
      let r := bankStep proj (false, 0) samples m (table0, count0)
      obtain ⟨hinv', hpres0, ⟨im, hmLook, _, hmLt⟩, hcnt⟩ :=
        bankStep_bounds proj (false, 0) samples m table0 count0 hinv0
      have hs' : ∀ q ∈ m :: signed0, ∃ v i, r.2.1.lookup q = some (v, i) ∧ i < r.2.2 := by
        intro q hq; rw [hcnt]; rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨_, im, hmLook, hmLt⟩
        · obtain ⟨v, i, hv, hi⟩ := hsigned0 q hq
          exact ⟨v, i, hpres0 q v i hv, Nat.lt_succ_of_lt hi⟩
      obtain ⟨_, _, _, hpres1, _, hmono1⟩ := runBankForge_bounds P d α proj (false, 0) samples
        (hcontS (α • r.1)) (hcontH _) (m :: signed0) r.2.1 r.2.2 (hcnt ▸ hinv') hs'
      have hm_final := hpres1 m _ im hmLook
      have hm_signed := hmono1 m List.mem_cons_self
      have hstep : P.blsBankedReductionStep d (α • P.G₀.generator d) (β • P.G₀.generator d) samples
          (.inl m) (table0, false, count0) = (α • r.1, (r.2.1, false, r.2.2)) := by
        dsimp only [PairingGroupFamily.blsBankedReductionStep, r, bankStep]
        cases hlook : table0.lookup m with
        | some e =>
          rcases e with ⟨⟨cm, ρm⟩, i'⟩; simp only [hlook] at hm_final
          have hcf : cm = false := havoid m hm_signed cm ρm im hm_final
          simp [hcf, proj, PairingGroupFamily.coronSampleElem, smul_smul, mul_comm]
        | none =>
          simp only [hlook] at hm_final; rcases hv : samples.getD count0 (false, 0) with ⟨cm, ρm⟩
          rw [hv] at hm_final; have hcf : cm = false := havoid m hm_signed cm ρm im hm_final
          simp [hcf, proj, PairingGroupFamily.coronSampleElem, smul_smul, mul_comm]
      rw [hstep]
      exact ih (α • r.1) (hcontS _) (hcontH _) (m :: signed0) r.2.1 r.2.2 (hcnt ▸ hinv') hs' havoid
    | inr x =>
      rw [runBankForge_inr] at havoid ⊢
      let r := bankStep proj (false, 0) samples x (table0, count0)
      obtain ⟨hinv', hpres0, _, hcnt⟩ :=
        bankStep_bounds proj (false, 0) samples x table0 count0 hinv0
      have hs' : ∀ q ∈ signed0, ∃ v i, r.2.1.lookup q = some (v, i) ∧ i < r.2.2 := fun q hq => by
        rw [hcnt]; obtain ⟨v, i, hv, hi⟩ := hsigned0 q hq
        exact ⟨v, i, hpres0 q v i hv, Nat.lt_succ_of_lt hi⟩
      have hstep : P.blsBankedReductionStep d (α • P.G₀.generator d) (β • P.G₀.generator d) samples
          (.inr x) (table0, false, count0) = (r.1, (r.2.1, false, r.2.2)) := by
        dsimp only [PairingGroupFamily.blsBankedReductionStep, r, bankStep]
        cases table0.lookup x <;> rfl
      rw [hstep]; exact ih r.1 (hcontS _) (hcontH _) signed0 r.2.1 r.2.2 (hcnt ▸ hinv') hs' havoid

private theorem map_coronSampleElem_unif [Fintype (P.G₀.Carrier d)]
    (v₀ : P.G₀.Carrier d) (c : Bool) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (fun ρ => P.coronSampleElem d v₀ (c, ρ)) =
      PMF.uniformOfFintype (P.G₀.Carrier d) := by
  have hbi : Function.Bijective fun ρ => P.coronSampleElem d v₀ (c, ρ) := by
    cases c
    · simpa [PairingGroupFamily.coronSampleElem] using P.G₀.smul_generator_bijective d
    · simpa [PairingGroupFamily.coronSampleElem] using
        (Equiv.addLeft v₀).bijective.comp (P.G₀.smul_generator_bijective d)
  let e := Equiv.ofBijective _ hbi
  ext h; rw [PMF.map_apply, tsum_eq_single (e.symm h)]
  · simp only [show P.coronSampleElem d v₀ (c, e.symm h) = h from e.apply_symm_apply h,
      ↓reduceIte, PMF.uniformOfFintype_apply, ZMod.card]
    exact congrArg (fun k : ℕ => (k : ℝ≥0∞)⁻¹)
      ((P.G₀.card_carrier d).symm.trans Nat.card_eq_fintype_card)
  · intro ρ hρ
    have hne : h ≠ P.coronSampleElem d v₀ (c, ρ) := fun eq => hρ (e.symm_apply_eq.mpr eq).symm
    simp [hne]

private theorem bankStep_mem_val {Val H γ : Type} (proj : Val → H) (fallback : Val)
    (vals : List Val) (p : OracleComp (fun _ : List Bool => H) γ) (table : BankTable Val)
    (count : ℕ) (ht : ∀ q v i, (q, (v, i)) ∈ table → v = vals.getD i fallback) :
    ∀ q v i, (q, (v, i)) ∈ ((OracleComp.interpret (bankHandler proj fallback vals) p).run
        (table, count)).2.1 → v = vals.getD i fallback := by
  induction p using OracleComp.induction generalizing table count with
  | pure _ => exact ht
  | query_bind x cont ih =>
    intro q v i h
    change (q, (v, i)) ∈ ((OracleComp.interpret (bankHandler proj fallback vals)
      (OracleComp.query x >>= cont)).run (table, count)).2.1 at h
    simp only [StateT.run_bind, interpret_bind, interpret_query] at h
    dsimp only [bankHandler, StateT.run, bankStep] at h
    cases hlook : table.lookup x with
    | some e => rw [hlook] at h; exact ih (proj e.1) table (count + 1) ht q v i h
    | none =>
      rw [hlook] at h
      refine ih _ ((x, (vals.getD count fallback, count)) :: table) (count + 1) ?_ q v i h
      rintro q' v' i' hm
      rcases List.mem_cons.mp hm with ⟨_, rfl, rfl⟩ | htl
      · rfl
      · exact ht q' v' i' htl

private theorem bankStep_rel_map {Val H γ : Type} (proj : Val → H) (fallback : Val) (h0 : H)
    (hdef : proj fallback = h0) (samples : List Val) (p : OracleComp (fun _ : List Bool => H) γ)
    (t : BankTable Val) (cnt : ℕ) :
    let rr := (OracleComp.interpret (bankHandler id h0 (samples.map proj)) p).run
      (t.map (fun (k, (v, i)) => (k, (proj v, i))), cnt)
    let rs := (OracleComp.interpret (bankHandler proj fallback samples) p).run (t, cnt)
    rr.1 = rs.1 ∧ rr.2.1 = rs.2.1.map (fun (k, (v, i)) => (k, (proj v, i))) ∧ rr.2.2 = rs.2.2 := by
  induction p using OracleComp.induction generalizing t cnt with
  | pure _ => exact ⟨rfl, rfl, rfl⟩
  | query_bind q cont ih =>
    have hget : (samples.map proj).getD cnt h0 = proj (samples.getD cnt fallback) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases samples[cnt]? <;> simp [hdef]
    change let rr := (OracleComp.interpret (bankHandler id h0 (samples.map proj))
        (OracleComp.query q >>= cont)).run _
      let rs := (OracleComp.interpret (bankHandler proj fallback samples)
        (OracleComp.query q >>= cont)).run _
      rr.1 = rs.1 ∧ rr.2.1 = rs.2.1.map (fun (k, (v, i)) => (k, (proj v, i))) ∧ rr.2.2 = rs.2.2
    simp only [StateT.run_bind, interpret_bind, interpret_query]
    dsimp only [StateT.run, bankHandler, bankStep, id_eq]
    rw [List.lookup_map_snd t (fun e => (proj e.1, e.2)) q]
    cases t.lookup q with
    | some e => exact ih (proj e.1) t (cnt + 1)
    | none =>
      simp only [Option.map_none, hget]
      exact ih (proj (samples.getD cnt fallback)) ((q, (samples.getD cnt fallback, cnt)) :: t)
        (cnt + 1)

private theorem findIdx_fresh_spec (pk : P.G₁.Carrier d) (pks : List (P.G₁.Carrier d))
    (ms signed : List (List Bool)) (hf : AggregateSignature.asigFresh pk pks ms signed = true) :
    let j := (pks.zip ms).findIdx fun p => decide (p.1 = pk ∧ p.2 ∉ signed)
    j < pks.length ∧ j < ms.length ∧ (∀ hj : j < pks.length, pks[j] = pk) ∧
      (∀ hj' : j < ms.length, ms[j] ∉ signed) := by
  rw [AggregateSignature.asigFresh_eq_true_iff] at hf
  obtain ⟨hlen, j₀, hj₀, hj₀', hpk₀, hm₀⟩ := hf
  have hex : ∃ p ∈ pks.zip ms, decide (p.1 = pk ∧ p.2 ∉ signed) = true :=
    ⟨(pks[j₀], ms[j₀]), List.mem_iff_getElem.mpr ⟨j₀, by simp [hlen, hj₀'], by simp⟩,
      by simp [hpk₀, hm₀]⟩
  set j := (pks.zip ms).findIdx fun p => decide (p.1 = pk ∧ p.2 ∉ signed)
  have hjz : j < (pks.zip ms).length := List.findIdx_lt_length.mpr hex
  have hjpk : j < pks.length := by simp only [List.length_zip, hlen, min_self] at hjz; omega
  have hp : decide ((pks.zip ms)[j].1 = pk ∧ (pks.zip ms)[j].2 ∉ signed) = true :=
    List.findIdx_getElem (w := hjz)
  simp only [List.getElem_zip, decide_eq_true_eq] at hp
  exact ⟨hjpk, by omega, fun _ => hp.1, fun _ => hp.2⟩

private theorem mem_eraseIdx_of_ne {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hne : i ≠ j) : l[i] ∈ l.eraseIdx j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons _ _ ih =>
    cases j with
    | zero => cases i with | zero => exact absurd rfl hne | succ _ => exact List.getElem_mem _
    | succ _ =>
      cases i with
      | zero => exact List.mem_cons_self
      | succ _ => exact List.mem_cons_of_mem _ (ih (by simpa using hi) (by omega))

private theorem notMem_eraseIdx_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup)
    {j : ℕ} (hj : j < l.length) : l[j] ∉ l.eraseIdx j := by
  induction l generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    rw [List.nodup_cons] at hnd
    cases j with
    | zero => exact hnd.1
    | succ _ =>
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ, List.mem_cons, not_or]
      exact ⟨fun h => hnd.1 (h ▸ List.getElem_mem _), ih hnd.2 (by simpa using hj)⟩

/-- **Quantitative Coron bound for distinct-message BGLS (arbitrary coin)**: for any `1 ≤ N`,
any call-bounded aggregate forger `A` (`Qs` signing calls, `Qro` hash calls), any pairing
homomorphism `ψ : G₁ →ₗ[ZMod q] G₀` with `ψ g₁ = g₀`, and any coin with `(coin true).toReal = a⁻¹`
and `Qs + N ≤ a`, the distinct-message forging probability is at most `2.72 * a` times the co-CDH
success probability of `bglsBankedReduction P d ψ N A (Qs + Qro + N) coin`. -/
theorem succProbability_bglsDistinctGame_le_of_banked [Fintype (P.G₀.Carrier d)]
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) {N : ℕ} (hN : 1 ≤ N) (A : BGLSForger P d)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) (coin : PMF Bool) {a : ℝ}
    (hcoin : (coin true).toReal = a⁻¹) (ha : (Qs + N : ℝ) ≤ a) :
    (Game.succProbability (bglsDistinctGame P d N A) : ℝ) ≤
      2.72 * a * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← bglsBankedReduction P d ψ N A (Qs + Qro + N) coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) := by
  let K := Qs + Qro + N
  have hKpos : 0 < K := by omega
  have ha_pos : 0 < a := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Nat.cast_nonneg (α := ℝ) Qs]
  let U := PMF.uniformOfFintype (P.G₀.Carrier d)
  let UZ := PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let resFn (α : ZMod (P.G₀.order d)) (s : A.Coins) (hs : Fin K → P.G₀.Carrier d) :=
    (OracleComp.interpret (bankHandler id 0 (List.ofFn hs))
      (bglsRunCore P d N α (A.forge (α • P.G₁.generator d) s))).run ([], 0)
  let wonFn α s hs := bglsDistinctWonPred P d N α (resFn α s hs).1
  let jStarFn α s hs : ℕ := ((resFn α s hs).1.1.1.zip (resFn α s hs).1.1.2.1).findIdx
    fun p => decide (p.1 = α • P.G₁.generator d ∧ p.2 ∉ (resFn α s hs).1.2.1)
  let RFn α s hs : Finset (Fin K) :=
    (((resFn α s hs).1.2.1 ++ (resFn α s hs).1.1.2.1.eraseIdx (jStarFn α s hs)).filterMap fun m =>
      ((resFn α s hs).2.1.lookup m).bind fun e => if h : e.2 < K then some ⟨e.2, h⟩ else none
    ).toFinset
  let idxFn α s hs : Fin K :=
    match (resFn α s hs).2.1.lookup ((resFn α s hs).1.1.2.1.getD (jStarFn α s hs) []) with
    | some e => if h : e.2 < K then ⟨e.2, h⟩ else ⟨0, hKpos⟩
    | none => ⟨0, hKpos⟩
  let E_R : Game := do
    let α ← UZ; let β ← UZ
    let z ← bglsBankedReduction P d ψ N A K coin
      (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
    return decide (z = (α * β) • P.G₀.generator d)
  have hinvNil : ∀ {V : Type}, TblInv ([] : BankTable V) 0 :=
    ⟨(fun _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩
  -- Step 1: Express `bglsDistinctGame` via presampled `bglsRunCore`.
  have hgame_eq : bglsDistinctGame P d N A =
      UZ.bind fun α => A.coins.bind fun s => (PMF.iid U K).map (wonFn α s) := by
    unfold bglsDistinctGame; simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine PMF.bind_congr_on_support _ _ _ fun α _ => PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    have hcore := run_interpret_bglsRunCore P d N α (A.forge (α • P.G₁.generator d) s) []
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hcore
    change ((interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        (A.forge (α • P.G₁.generator d) s)).run ([], [])).bind (fun forged =>
      ((interpret (ROMSignature.oracle (P.G₀.Carrier d)) (bglsHashAll P d forged.1.2.1)).run
        forged.2.1).bind fun hs =>
          PMF.pure (bglsDistinctWonPred P d N α (forged.1, forged.2.2, hs.1))) = _
    rw [← hcore]
    let step : P.G₀.Carrier d → List Bool → BankTable (P.G₀.Carrier d) × ℕ →
        PMF (P.G₀.Carrier d × (BankTable (P.G₀.Carrier d) × ℕ)) := fun val q st =>
      match st.1.lookup q with
      | some e => PMF.pure (e.1, (st.1, st.2 + 1))
      | none => PMF.pure (val, ((q, (val, st.2)) :: st.1, st.2 + 1))
    have hpre := (isQueryBounded_bglsRunCore P d N α
      (hA (α • P.G₁.generator d) s).1 (hA (α • P.G₁.generator d) s).2).run_interpret_presample
        U (0 : P.G₀.Carrier d) step ([], 0)
    have honline := interpret_bankOnline_eq_oracle P d
      (bglsRunCore P d N α (A.forge (α • P.G₁.generator d) s)) [] 0
    have hmap :
        ((interpret (ROMSignature.oracle (P.G₀.Carrier d))
          (bglsRunCore P d N α (A.forge (α • P.G₁.generator d) s))).run []).map
            (bglsDistinctWonPred P d N α ∘ Prod.fst) =
        ((PMF.iid U K).map List.ofFn).bind fun values =>
          ((interpret (withSampleList (spec := fun _ : List Bool => P.G₀.Carrier d) (m := PMF)
              (0 : P.G₀.Carrier d) step)
            (bglsRunCore P d N α (A.forge (α • P.G₁.generator d) s))).run (([], 0), values)).map
              (bglsDistinctWonPred P d N α ∘ Prod.fst) := by
      have h1 := congrArg (PMF.map (bglsDistinctWonPred P d N α ∘ Prod.fst)) honline
      rw [PMF.map_comp] at h1; dsimp only [List.map] at h1; rw [← h1]
      have hbo : bankOnline P d = fun q st => U.bind fun val => step val q st := rfl
      rw [hbo, ← hpre, PMF.map_bind]
      congr 1 with values : 1
      rw [PMF.map_comp]; rfl
    rw [hmap, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun hs _ => ?_
    have hdet := bankStep_eq_withSampleList (id : P.G₀.Carrier d → _) 0 (List.ofFn hs)
      (bglsRunCore P d N α (A.forge (α • P.G₁.generator d) s)) [] 0
    simp only [List.drop_zero, id_eq] at hdet
    have h2 := congrArg (PMF.map (bglsDistinctWonPred P d N α ∘ Prod.fst)) hdet
    rw [PMF.pure_map, PMF.map_comp] at h2
    dsimp only [Function.comp_def, wonFn] at h2 ⊢
    convert h2.symm
    rename_i _ q st; dsimp only [step]; cases List.lookup q st.1 <;> rfl
  -- Step 2: Pointwise co-CDH extraction on the marked event.
  have hpointwise (α β : ZMod (P.G₀.order d)) (s : A.Coins)
      (cs : Fin K → Bool) (rhos : Fin K → ZMod (P.G₀.order d)) :
      let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
      let hs : Fin K → P.G₀.Carrier d :=
        fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i)
      (wonFn α s hs = true ∧ cs (idxFn α s hs) = true ∧ ∀ i ∈ RFn α s hs, cs i = false) →
        let res := (OracleComp.interpret (P.blsBankedReductionStep d (α • P.G₀.generator d)
          (β • P.G₀.generator d) samples) (A.forge (α • P.G₁.generator d) s)).run ([], false, 0)
        bglsBankedReductionFinish P d ψ N (α • P.G₀.generator d) samples res.1 res.2 =
          (α * β) • P.G₀.generator d := by
    intro samples hs ⟨hwon, hcsStar, hcsR⟩
    let proj := P.coronSampleElem d (β • P.G₀.generator d)
    have hdef : proj (false, 0) = 0 := by simp [proj, PairingGroupFamily.coronSampleElem]
    have hhs : List.ofFn hs = samples.map proj := by
      simp [samples, hs, List.map_ofFn, proj, Function.comp_def]
    let f1 := runBankForge P d α proj (false, 0) samples
      (A.forge (α • P.G₁.generator d) s) [] [] 0
    have hcore_eq := interpret_bank_bglsRunCore P d N α proj (false, 0) samples
      (A.forge (α • P.G₁.generator d) s)
    dsimp only at hcore_eq
    have hbounds := runBankForge_bounds P d α proj (false, 0) samples
      (hA (α • P.G₁.generator d) s).1 (hA (α • P.G₁.generator d) s).2 [] [] 0
      hinvNil (fun _ h => by cases h)
    have hr := bankStep_rel_map proj (false, 0) 0 hdef samples
      (bglsRunCore P d N α (A.forge (α • P.G₁.generator d) s)) [] 0
    simp only [List.map_nil] at hr; rw [← hhs, hcore_eq] at hr
    have hwon_c : bglsDistinctWonPred P d N α (resFn α s hs).1 = true := hwon
    simp only [bglsDistinctWonPred, Bool.and_eq_true, decide_eq_true_eq] at hwon_c
    obtain ⟨⟨⟨hpkN, _⟩, hfresh⟩, hver⟩ := hwon_c
    have hms_eq_pk : f1.1.1.1.length = f1.1.1.2.1.length ∧ f1.1.1.2.1.length ≤ N := by
      have hres1 := hr.1; have hfr := (AggregateSignature.asigFresh_eq_true_iff _ _ _ _).mp hfresh
      split_ifs at hres1 with hle
      · dsimp only [resFn] at hfr; rw [hres1] at hfr; exact ⟨hfr.1, hle⟩
      · dsimp only [resFn] at hpkN hfr; rw [hres1] at hpkN hfr; dsimp only at hpkN hfr
        exact absurd (hfr.1 ▸ hpkN) hle
    have hmsN : (runBankForge P d α proj (false, 0) samples
        (A.forge (α • P.G₁.generator d) s) [] [] 0).1.1.2.1.length ≤ N := hms_eq_pk.2
    simp only [hmsN, ↓reduceIte] at hr hcore_eq; obtain ⟨hr1, hr2, _⟩ := hr
    let hres := (OracleComp.interpret (bankHandler proj (false, 0) samples)
      (bglsHashAll P d f1.1.1.2.1)).run f1.2
    let entries := bglsBankedLookupList P d samples f1.1.1.2.1 f1.2
    obtain ⟨hent_len, hmap_h, hhcnt, hhinv, hhpres, hent_get⟩ :=
      bankStep_hashAll_spec P d proj (false, 0) samples f1.1.1.2.1 f1.2.1 f1.2.2 hbounds.2.2.1
    have hent_eq : bankLookupList (false, 0) samples f1.1.1.2.1 (f1.2.1, f1.2.2) = entries := by
      suffices h : ∀ ms st, bankLookupList (false, 0) samples ms st =
          bglsBankedLookupList P d samples ms st from h f1.1.1.2.1 f1.2
      intro ms; induction ms with
      | nil => intro _; rfl
      | cons m ms ih =>
        rintro ⟨tb, ct⟩
        simp only [bglsBankedLookupList, bankLookupList]
        cases tb.lookup m <;> exact congrArg _ (ih _)
    rw [hent_eq] at hent_len hmap_h hent_get; change hres.1 = entries.map proj at hmap_h
    have htot_le : hres.2.2 ≤ K := by
      have h1 : f1.2.2 ≤ 0 + Qs + Qro := hbounds.2.1
      change hres.2.2 = f1.2.2 + f1.1.1.2.1.length at hhcnt; omega
    have hmem_val : ∀ q v i, (q, (v, i)) ∈ hres.2.1 → v = samples.getD i (false, 0) :=
      fun q v i hm => bankStep_mem_val proj (false, 0) samples
        (bglsRunCore P d N α (A.forge (α • P.G₁.generator d) s)) [] 0
        (fun _ _ _ h => by cases h) q v i (hcore_eq.symm ▸ hm)
    have hget_s : ∀ {i : ℕ} (hi : i < K),
        samples.getD i (false, 0) = (cs ⟨i, hi⟩, rhos ⟨i, hi⟩) := fun hi => by
      dsimp only [samples]; rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [hi]
    have hlook_res : ∀ m v i, hres.2.1.lookup m = some (v, i) →
        (resFn α s hs).2.1.lookup m = some (proj v, i) := fun m v i hlk => by
      dsimp only [resFn]; rw [hr2]
      exact (List.lookup_map_snd _ (fun e : (Bool × ZMod (P.G₀.order d)) × ℕ => (proj e.1, e.2))
        m).trans (by rw [hlk]; rfl)
    have havoid : ∀ m ∈ f1.1.2, ∀ c ρ i, f1.2.1.lookup m = some ((c, ρ), i) → c = false := by
      intro m hm c ρ i hmLook
      obtain ⟨_, i', hlook', _⟩ := hbounds.2.2.2.2.1 m hm
      rw [hmLook, Option.some.injEq] at hlook'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlook'
      have hpm := hhpres m (c, ρ) i hmLook
      have hiK : i < K := by
        have := hhinv.1 m (c, ρ) i (List.mem_of_lookup_eq_some hpm); omega
      have him : ⟨i, hiK⟩ ∈ RFn α s hs := List.mem_toFinset.mpr (List.mem_filterMap.mpr
        ⟨m, List.mem_append_left _ (by dsimp only [resFn]; rw [hr1]; exact hm),
          by simp [hlook_res m (c, ρ) i hpm, hiK]⟩)
      exact (Prod.mk.inj ((hmem_val m (c, ρ) i (List.mem_of_lookup_eq_some hpm)).trans
        (hget_s hiK))).1.trans (hcsR ⟨i, hiK⟩ him)
    dsimp only
    rw [reductionStep_eq_runBankForge P d α β samples (A.forge _ s) (hA _ s).1 (hA _ s).2
      [] [] 0 hinvNil (fun _ h => by cases h) havoid]
    simp only [bglsBankedReductionFinish, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h_ok
    swap; · exact absurd hms_eq_pk h_ok
    have hfresh1 : AggregateSignature.asigFresh (α • P.G₁.generator d)
        f1.1.1.1 f1.1.1.2.1 f1.1.2 = true := by
      dsimp only [resFn] at hfresh; rw [hr1] at hfresh; exact hfresh
    have hj_eq : jStarFn α s hs = (f1.1.1.1.zip f1.1.1.2.1).findIdx
        fun p => decide (p.1 = α • P.G₁.generator d ∧ p.2 ∉ f1.1.2) := by
      dsimp only [jStarFn, resFn]; rw [hr1]
    set j := (f1.1.1.1.zip f1.1.1.2.1).findIdx
      fun p => decide (p.1 = α • P.G₁.generator d ∧ p.2 ∉ f1.1.2)
    have hjs := findIdx_fresh_spec P d (α • P.G₁.generator d) f1.1.1.1 f1.1.1.2.1 f1.1.2 hfresh1
    have hent_true : (entries[j]'(by omega)).1 = true := by
      obtain ⟨slot, hslook, hslt⟩ := hent_get j hjs.2.1 (by omega)
      change slot < hres.2.2 at hslt; have hsK : slot < K := by omega
      have hgetD : (resFn α s hs).1.1.2.1.getD (jStarFn α s hs) [] = f1.1.1.2.1[j] := by
        rw [hj_eq]; have h1 : (resFn α s hs).1.1.2.1 = f1.1.1.2.1 := by dsimp only [resFn]; rw [hr1]
        rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjs.2.1, Option.getD_some]
      have hidx_eq : idxFn α s hs = ⟨slot, hsK⟩ := by
        dsimp only [idxFn]; rw [hgetD, hlook_res _ _ _ hslook]; simp [hsK]
      have hv := (hmem_val _ _ _ (List.mem_of_lookup_eq_some hslook)).trans (hget_s hsK)
      rw [← hidx_eq, hcsStar] at hv; exact (Prod.mk.inj hv).1
    have hent_false : ∀ (i : ℕ) (hi : i < entries.length), i ≠ j → entries[i].1 = false := by
      intro i hi hne; have hims : i < f1.1.1.2.1.length := by omega
      obtain ⟨slot, hslook, hslt⟩ := hent_get i hims hi
      change slot < hres.2.2 at hslt; have hsK : slot < K := by omega
      have him : ⟨slot, hsK⟩ ∈ RFn α s hs := List.mem_toFinset.mpr (List.mem_filterMap.mpr
        ⟨f1.1.1.2.1[i], List.mem_append_right _ (by
          rw [hj_eq]; dsimp only [resFn]; rw [hr1]; exact mem_eraseIdx_of_ne _ hims hne),
          by simp [hlook_res _ _ _ hslook, hsK]⟩)
      exact (Prod.mk.inj ((hmem_val _ _ _ (List.mem_of_lookup_eq_some hslook)).trans
        (hget_s hsK))).1.trans (hcsR ⟨slot, hsK⟩ him)
    rw [bglsVerifyBool_eq_true_iff] at hver
    have hps : P.pair d f1.1.1.2.2 (P.G₁.generator d) =
        (List.zipWith (fun e pk => P.pair d (proj e) pk) entries f1.1.1.1).sum := by
      have h2 := hver.2; dsimp only [resFn] at h2; rw [hr1] at h2; dsimp only at h2
      change P.pair d f1.1.1.2.2 (P.G₁.generator d) =
        (List.zipWith (fun h pk => P.pair d h pk) hres.1 f1.1.1.1).sum at h2
      rw [h2, hmap_h, List.zipWith_map_left]
    apply P.pair_right_generator_injective d
    change P.pair d (f1.1.1.2.2 - (List.zipWith
      (fun e pk => if e.1 then e.2 • (α • P.G₀.generator d) else e.2 • ψ pk)
      entries f1.1.1.1).sum) (P.G₁.generator d) = _
    rw [map_sub, LinearMap.sub_apply, hps]
    exact pair_sub_banked_eq P d ψ hψ α β entries f1.1.1.1 j (by omega) hjs.1
      (hjs.2.2.1 hjs.1) hent_true hent_false
  -- Step 3: Marked coin event lower bound via `one_div_le_toOuterMeasure_iid_marked`.
  have hmarked (α : ZMod (P.G₀.order d)) (s : A.Coins) (hs : Fin K → P.G₀.Carrier d)
      (hwon : wonFn α s hs = true) :
      idxFn α s hs ∉ RFn α s hs ∧ ((RFn α s hs).card : ℝ) + 1 ≤ a := by
    let f0 := runBankForge P d α id 0 (List.ofFn hs) (A.forge (α • P.G₁.generator d) s) [] [] 0
    have hcore0 := interpret_bank_bglsRunCore P d N α id 0 (List.ofFn hs)
      (A.forge (α • P.G₁.generator d) s)
    dsimp only at hcore0
    have hbounds0 := runBankForge_bounds P d α id 0 (List.ofFn hs)
      (hA (α • P.G₁.generator d) s).1 (hA (α • P.G₁.generator d) s).2 [] [] 0
      hinvNil (fun _ h => by cases h)
    have hwon_c : bglsDistinctWonPred P d N α (resFn α s hs).1 = true := hwon
    simp only [bglsDistinctWonPred, Bool.and_eq_true, decide_eq_true_eq] at hwon_c
    obtain ⟨⟨⟨hpkN, hmsNd⟩, hfresh⟩, _⟩ := hwon_c
    have hmsN : (runBankForge P d α id 0 (List.ofFn hs)
        (A.forge (α • P.G₁.generator d) s) [] [] 0).1.1.2.1.length ≤ N := by
      have hfr := (AggregateSignature.asigFresh_eq_true_iff _ _ _ _).mp hfresh
      dsimp only [resFn] at hpkN hfr; rw [hcore0] at hpkN hfr
      split_ifs at hpkN hfr with hle
      · exact hle
      · dsimp only at hpkN hfr; exact absurd (hfr.1 ▸ hpkN) hle
    simp only [hmsN, ↓reduceIte] at hcore0
    let hres0 := (OracleComp.interpret (bankHandler id 0 (List.ofFn hs))
      (bglsHashAll P d f0.1.1.2.1)).run f0.2
    obtain ⟨hel0, _, hhcnt0, hhinv0, _, hhget0⟩ :=
      bankStep_hashAll_spec P d id 0 (List.ofFn hs) f0.1.1.2.1 f0.2.1 f0.2.2 hbounds0.2.2.1
    have htot0 : hres0.2.2 ≤ K := by
      have h1 : f0.2.2 ≤ 0 + Qs + Qro := hbounds0.2.1; have h2 : f0.1.1.2.1.length ≤ N := hmsN
      change hres0.2.2 = f0.2.2 + f0.1.1.2.1.length at hhcnt0; omega
    have hres1 : (resFn α s hs).1 = (f0.1.1, f0.1.2, hres0.1) := by dsimp only [resFn]; rw [hcore0]
    have hfresh0 : AggregateSignature.asigFresh (α • P.G₁.generator d)
        f0.1.1.1 f0.1.1.2.1 f0.1.2 = true := by rw [hres1] at hfresh; exact hfresh
    have hj_eq0 : jStarFn α s hs = (f0.1.1.1.zip f0.1.1.2.1).findIdx
        fun p => decide (p.1 = α • P.G₁.generator d ∧ p.2 ∉ f0.1.2) := by
      dsimp only [jStarFn]; rw [hres1]
    set j := (f0.1.1.1.zip f0.1.1.2.1).findIdx
      fun p => decide (p.1 = α • P.G₁.generator d ∧ p.2 ∉ f0.1.2)
    have hjs := findIdx_fresh_spec P d (α • P.G₁.generator d) f0.1.1.1 f0.1.1.2.1 f0.1.2 hfresh0
    have hnd0 : f0.1.1.2.1.Nodup := by rw [hres1] at hmsNd; exact hmsNd
    obtain ⟨iStar, hlookStar, hiStar_lt⟩ := hhget0 j hjs.2.1 (hel0.symm ▸ hjs.2.1)
    change iStar < hres0.2.2 at hiStar_lt; have hiK : iStar < K := by omega
    have hidx0 : idxFn α s hs = ⟨iStar, hiK⟩ := by
      dsimp only [idxFn]; rw [hj_eq0]; dsimp only [resFn]; rw [hcore0]; dsimp only
      rw [show f0.1.1.2.1.getD j [] = f0.1.1.2.1[j] by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjs.2.1, Option.getD_some],
        hlookStar]
      simp only [hiK, ↓reduceDIte]
    refine ⟨?_, ?_⟩
    · intro hmem
      dsimp only [RFn] at hmem; rw [hj_eq0] at hmem; dsimp only [resFn] at hmem
      rw [hcore0] at hmem; dsimp only at hmem
      obtain ⟨m, hm_list, hm_eq⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hmem)
      cases hml : hres0.2.1.lookup m with
      | none =>
        change Option.bind (hres0.2.1.lookup m) _ = _ at hm_eq; rw [hml] at hm_eq; cases hm_eq
      | some em =>
        change Option.bind (hres0.2.1.lookup m) _ = _ at hm_eq
        simp only [hml, Option.bind_some] at hm_eq; split_ifs at hm_eq with hmK
        have hi : em.2 = iStar := by
          simpa only [hidx0] using congrArg Fin.val (Option.some.inj hm_eq)
        have hmeq : m = f0.1.1.2.1[j] := hhinv0.2 m em.1 _ _ iStar (hi ▸ hml) hlookStar
        rw [hmeq] at hm_list
        rcases List.mem_append.mp hm_list with hs_m | he_m
        · exact hjs.2.2.2 hjs.2.1 hs_m
        · exact notMem_eraseIdx_of_nodup hnd0 hjs.2.1 he_m
    · have hcard : (RFn α s hs).card ≤ Qs + (N - 1) := by
        dsimp only [RFn]; rw [hj_eq0]; dsimp only [resFn]; rw [hcore0]
        refine (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans ?_)
        dsimp only; rw [List.length_append, List.length_eraseIdx_of_lt hjs.2.1]
        have hs_le : (runBankForge P d α id 0 (List.ofFn hs)
            (A.forge (α • P.G₁.generator d) s) [] [] 0).1.2.length ≤ Qs := by
          have := hbounds0.1; simp only [List.length_nil, Nat.zero_add] at this; exact this
        have h2 : f0.1.1.2.1.length ≤ N := hmsN; omega
      exact le_trans (by exact_mod_cast (show (RFn α s hs).card + 1 ≤ Qs + N by omega)) ha
  have hterm (α : ZMod (P.G₀.order d)) (s : A.Coins) (hs : Fin K → P.G₀.Carrier d) :
      ENNReal.ofReal (1 / (2.72 * a)) * (if wonFn α s hs = true then 1 else 0) ≤
        ((PMF.iid coin K).map fun cs => wonFn α s hs &&
          decide (cs (idxFn α s hs) = true ∧ ∀ i ∈ RFn α s hs, cs i = false)) true := by
    by_cases hwon : wonFn α s hs = true
    · obtain ⟨hnot, hcard⟩ := hmarked α s hs hwon
      have hcl := Cslib.Probability.PMF.one_div_le_toOuterMeasure_iid_marked coin hcoin
        (RFn α s hs) hcard hnot
      have heq : ((PMF.iid coin K).map fun cs => wonFn α s hs &&
            decide (cs (idxFn α s hs) = true ∧ ∀ i ∈ RFn α s hs, cs i = false)) true =
          (PMF.iid coin K).toOuterMeasure
            {cs | cs (idxFn α s hs) = true ∧ ∀ i ∈ RFn α s hs, cs i = false} := by
        rw [PMF.map_apply, PMF.toOuterMeasure_apply]; refine tsum_congr fun cs => ?_
        by_cases hcs : cs (idxFn α s hs) = true ∧ ∀ i ∈ RFn α s hs, cs i = false
        · rw [Set.indicator_of_mem hcs]
          simp only [hwon, Bool.true_and, decide_eq_true hcs, ↓reduceIte]
        · rw [Set.indicator_of_notMem hcs]
          simp only [hwon, Bool.true_and, decide_eq_false hcs, Bool.true_eq_false, ↓reduceIte]
      rw [heq]; simp only [hwon, ↓reduceIte, mul_one]; exact ENNReal.ofReal_le_of_le_toReal hcl
    · simp [hwon]
  have hmap_bind : ∀ {α β : Type} (p : PMF α) (f : α → β),
      p.map f = p.bind fun x => PMF.pure (f x) := fun _ _ => rfl
  have hinner (α β : ZMod (P.G₀.order d)) (s : A.Coins) :
      ENNReal.ofReal (1 / (2.72 * a)) * ((PMF.iid U K).map (wonFn α s)) true ≤
        ((PMF.iid coin K).bind fun cs => (PMF.iid UZ K).map fun rhos =>
          let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
          let res := (OracleComp.interpret (P.blsBankedReductionStep d (α • P.G₀.generator d)
            (β • P.G₀.generator d) samples) (A.forge (α • P.G₁.generator d) s)).run ([], false, 0)
          decide (bglsBankedReductionFinish P d ψ N (α • P.G₀.generator d) samples
            res.1 res.2 = (α * β) • P.G₀.generator d)) true := by
    have hml : ENNReal.ofReal (1 / (2.72 * a)) * ((PMF.iid U K).map (wonFn α s)) true ≤
        ((PMF.iid U K).bind fun hs => (PMF.iid coin K).map fun cs => wonFn α s hs &&
          decide (cs (idxFn α s hs) = true ∧ ∀ i ∈ RFn α s hs, cs i = false)) true := by
      rw [PMF.map_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun hs => ?_
      cases hwon : wonFn α s hs
      · simp
      · have h := mul_le_mul_of_nonneg_left (hterm α s hs) (zero_le : 0 ≤ (PMF.iid U K) hs)
        simp only [hwon, ↓reduceIte, mul_one] at h
        simpa only [hwon, ↓reduceIte, mul_comm (ENNReal.ofReal _)] using h
    refine hml.trans ?_
    have hcomm : ((PMF.iid U K).bind fun hs => (PMF.iid coin K).map fun cs => wonFn α s hs &&
          decide (cs (idxFn α s hs) = true ∧ ∀ i ∈ RFn α s hs, cs i = false)) =
        ((PMF.iid coin K).bind fun cs => (PMF.iid U K).map fun hs => wonFn α s hs &&
          decide (cs (idxFn α s hs) = true ∧ ∀ i ∈ RFn α s hs, cs i = false)) := by
      simp_rw [hmap_bind]; exact PMF.bind_comm _ _ _
    rw [hcomm, PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun cs => mul_le_mul_of_nonneg_left ?_ zero_le
    have hiid : (PMF.iid UZ K).map (fun rhos i => P.coronSampleElem d (β • P.G₀.generator d)
        (cs i, rhos i)) = PMF.iid U K := by
      rw [← PMF.piFin_const, ← PMF.piFin_map (fun _ : Fin K => UZ)
        (fun j ρ => P.coronSampleElem d (β • P.G₀.generator d) (cs j, ρ))]
      simp only [UZ, U, map_coronSampleElem_unif, PMF.piFin_const]
    rw [← hiid, PMF.map_comp, PMF.map_apply, PMF.map_apply]
    refine tsum_le_tsum fun rhos => ?_
    by_cases hp : (wonFn α s
        (fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i)) &&
        decide (cs (idxFn α s
          (fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i))) = true ∧
          ∀ i ∈ RFn α s (fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i)),
            cs i = false)) = true
    · simp only [Function.comp_apply, hp, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      simp only [decide_eq_true_eq.mpr (hpointwise α β s cs rhos ⟨hp.1, hp.2.1, hp.2.2⟩),
        ↓reduceIte, le_refl]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      simp [hp]
  have henn : ENNReal.ofReal (1 / (2.72 * a)) * (bglsDistinctGame P d N A) true ≤ E_R true := by
    rw [hgame_eq]
    have hconst : (UZ.bind fun α => A.coins.bind fun s => (PMF.iid U K).map (wonFn α s)) =
        UZ.bind fun α => UZ.bind fun _ => A.coins.bind fun s => (PMF.iid U K).map (wonFn α s) :=
      PMF.bind_congr_on_support _ _ _ fun _ _ => (PMF.bind_const _ _).symm
    have hER : E_R = UZ.bind fun α => UZ.bind fun β => A.coins.bind fun s =>
        (PMF.iid coin K).bind fun cs => (PMF.iid UZ K).map fun rhos =>
          let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
          let res := (OracleComp.interpret (P.blsBankedReductionStep d (α • P.G₀.generator d)
            (β • P.G₀.generator d) samples) (A.forge (α • P.G₁.generator d) s)).run ([], false, 0)
          decide (bglsBankedReductionFinish P d ψ N (α • P.G₀.generator d) samples
            res.1 res.2 = (α * β) • P.G₀.generator d) := by
      dsimp only [E_R, bglsBankedReduction, UZ]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hmap_bind, PMF.bind_bind,
        PMF.pure_bind]
    rw [hconst, hER]
    exact mul_bind_apply_le _ _ _ _ true fun α => mul_bind_apply_le _ _ _ _ true fun β =>
      mul_bind_apply_le _ _ _ _ true fun s => hinner α β s
  have hreal := ENNReal.toReal_mono (E_R.apply_ne_top true) henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  rw [Game.coe_succProbability, Game.coe_succProbability]
  have hpos : 0 < 2.72 * a := by positivity
  calc ((bglsDistinctGame P d N A) true).toReal
      = (2.72 * a) * ((1 / (2.72 * a)) * ((bglsDistinctGame P d N A) true).toReal) := by field_simp
    _ ≤ (2.72 * a) * (E_R true).toReal := mul_le_mul_of_nonneg_left hreal hpos.le

/-- **BGLS '03 Theorem 3.2 (Distinct-Message Aggregate Security from co-CDH, no KOSK)**: for any
nonzero `N`, pairing homomorphism `ψ : G₁ →ₗ[ZMod q] G₀` with `ψ g₁ = g₀`, and call-bounded
aggregate forger `A` making at most `Qs` signing queries and `Qro` hash queries,
`succProbability (bglsDistinctGame P d N A) ≤ 2.72 * (Qs + N) * coCdhSuccProb` for
`bglsBankedReduction` with coin probability `1 / (Qs + N)`. -/
theorem succProbability_bglsDistinctGame_le_coCdh [Fintype (P.G₀.Carrier d)]
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) {N : ℕ} [NeZero N] (A : BGLSForger P d)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (bglsDistinctGame P d N A) : ℝ) ≤
      2.72 * (Qs + N : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← bglsBankedReduction P d ψ N A (Qs + Qro + N)
          ((PMF.uniformOfFintype (Fin (Qs + N))).map fun i => decide (i.val = 0))
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) := by
  have hN : 1 ≤ N := NeZero.one_le
  refine succProbability_bglsDistinctGame_le_of_banked P d ψ hψ hN A hA
    ((PMF.uniformOfFintype (Fin (Qs + N))).map fun i => decide (i.val = 0))
    (a := (Qs + N : ℝ)) ?_ le_rfl
  rw [PMF.map_apply, tsum_eq_single (⟨0, by omega⟩ : Fin (Qs + N))]
  · rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
    simp only [decide_true, ↓reduceIte, ENNReal.toReal_inv]
    rw [ENNReal.toReal_natCast, Nat.cast_add]
  · intro i hi; have hne : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [hne]

end DistinctMessage

/-! ### Part 2: Unconditional Non-Vacuity Witness (`ZMod 11`) -/

section NonVacuity

open Turing.MultiTapeTM

/-- Concrete instantiation on the symmetric self-pairing `e(u, v) = u * v` over `ZMod 11` with
`ψ = LinearMap.id`, jointly witnessing:
1. `succProbability_bglsDistinctGame_le_coCdh` (BGLS '03 Theorem 3.2, `N = 3`, `Qs = 2`, `Qro = 5`),
2. strictness of `bglsGenKoskAdmissible` over `bglsKoskAdmissible` (a 3-entry forgery repeating the
   challenge key `pk = 7` on an already-signed message `[false]` plus a fresh message `[true]`),
3. `succProbability_bglsGenKoskGame_le_coCdh` for every call-bounded `BGLSKOSKForger`. -/
example :
    ∃ (P : PairingGroupFamily) (d : P.G₀.Desc)
      (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
      (pk : P.G₁.Carrier d) (pks : List (P.G₁.Carrier d))
      (ms : List (List Bool)) (sks : List (Option (ZMod (P.G₀.order d))))
      (signed : List (List Bool)),
      P.G₀.order d = 11 ∧ ψ (P.G₁.generator d) = P.G₀.generator d ∧
      bglsGenKoskAdmissible P d pk pks ms sks signed = true ∧
      bglsKoskAdmissible P d pk pks sks = false ∧
      (∀ [Fintype (P.G₀.Carrier d)] (A : BGLSForger P d), A.CallBounded 2 5 →
        (Game.succProbability (bglsDistinctGame P d 3 A) : ℝ) ≤
          2.72 * (2 + 3 : ℝ) * (Game.succProbability (do
            let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
            let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
            let z ← bglsBankedReduction P d ψ 3 A (2 + 5 + 3)
              ((PMF.uniformOfFintype (Fin (2 + 3))).map fun i => decide (i.val = 0))
              (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
            return decide (z = (α * β) • P.G₀.generator d)) : ℝ)) ∧
      (∀ [Fintype (P.G₀.Carrier d)] (A : BGLSKOSKForger P d), A.CallBounded 2 5 →
        (Game.succProbability (bglsGenKoskGame P d 3 A) : ℝ) ≤
          2.72 * (2 + 1 : ℝ) * (Game.succProbability (do
            let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
            let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
            let z ← P.blsBankedReduction d (bglsGenKoskToSingleForger P d 3 A) (2 + (5 + 3) + 1)
              ((PMF.uniformOfFintype (Fin (2 + 1))).map fun i => decide (i.val = 0))
              (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
            return decide (z = (α * β) • P.G₀.generator d)) : ℝ)) := by
  let encP : {p : ℕ // p.Prime} ↪ List Bool := (Function.Embedding.subtype _).trans encNat
  have hval : ComputableInPolyTime (Subtype.val : {p : ℕ // p.Prime} → ℕ) encP encNat :=
    ComputableInPolyTime.of_eq fun _ => rfl
  let zmodFields : PrimeOrderGroupFamily :=
    { Desc := {p : ℕ // p.Prime}, encDesc := encP, order := fun p => p.1
      prime_order := fun p => p.2, Carrier := fun p => ZMod p.1, generator := fun _ => 1
      card_carrier := fun p => Nat.card_zmod p.1
      generator_ne_zero := fun p => by have := Fact.mk p.2; exact one_ne_zero
      encode := fun _ x => x.val.bits
      encode_injective := fun p _ _ h => by
        have : NeZero p.1 := ⟨p.2.ne_zero⟩; exact ZMod.val_injective _ (encNat.injective h)
      add := fun (p, x, y) => ((ofBits x + ofBits y) % p.1).bits
      add_encode := fun p _ _ => by
        have : NeZero p.1 := ⟨p.2.ne_zero⟩; simp only [ofBits_bits, ZMod.val_add]
      smul := fun (p, a, x) => (a * ofBits x % p.1).bits
      smul_encode := fun p _ _ => by
        have : NeZero p.1 := ⟨p.2.ne_zero⟩
        simp only [ofBits_bits, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
      computableInPolyTime_order := hval
      computableInPolyTime_generator := by
        simp only [ZMod.val_one_eq_one_mod]
        exact (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1) hval).encoding_comp
      computableInPolyTime_add := by
        have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encP)
        exact (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
          (hval.comp hp.fst')).encoding_comp
      computableInPolyTime_smul := by
        have hp := ComputableInPolyTime.id' (encIn := encPair encP (encPair encNat encBits))
        exact (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hp.snd'.fst'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
          (hval.comp hp.fst')).encoding_comp }
  let zmodSelfPairing : PairingGroupFamily :=
    PairingGroupFamily.ofSmulGenerator zmodFields zmodFields.self zmodFields.self
      (fun _ u v => u * v) (fun _ _ _ => by simp [zmodFields, PrimeOrderGroupFamily.self])
      (fun (p, x, y) => ((ofBits x * ofBits y) % p.1).bits)
      (fun p _ _ => by
        have : NeZero p.1 := ⟨p.2.ne_zero⟩
        simp only [zmodFields, PrimeOrderGroupFamily.self, ofBits_bits, ZMod.val_mul])
      (by
        have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encP)
        exact (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
          (hval.comp hp.fst')).encoding_comp)
  let d : zmodSelfPairing.G₀.Desc := ⟨11, by decide⟩
  let pk : zmodSelfPairing.G₁.Carrier d := (7 : ZMod 11)
  let pks : List (zmodSelfPairing.G₁.Carrier d) := [(7 : ZMod 11), (7 : ZMod 11), (4 : ZMod 11)]
  let ms : List (List Bool) := [[false], [true], [false, true]]
  let sks : List (Option (ZMod (zmodSelfPairing.G₀.order d))) := [none, none, some (4 : ZMod 11)]
  refine ⟨zmodSelfPairing, d, LinearMap.id, pk, pks, ms, sks, [[false]], rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [bglsGenKoskAdmissible, d, pk, pks, ms, sks,
      zmodSelfPairing, zmodFields, PrimeOrderGroupFamily.self]
    have h47 : (4 : ZMod 11) ≠ 7 := by decide
    simp [bglsKoskCertified, h47]
  · simp only [bglsKoskAdmissible, d, pk, pks, sks,
      zmodSelfPairing, zmodFields, PrimeOrderGroupFamily.self]
    have h47 : (4 : ZMod 11) ≠ 7 := by decide
    simp [bglsKoskCertified, h47]
  · intro _ A hA; exact succProbability_bglsDistinctGame_le_coCdh zmodSelfPairing d LinearMap.id
      rfl A hA
  · intro _ A hA; exact succProbability_bglsGenKoskGame_le_coCdh zmodSelfPairing d 3 A hA

end NonVacuity

end PaperLib.InformationTheory.Cryptography.AggregateSignature
