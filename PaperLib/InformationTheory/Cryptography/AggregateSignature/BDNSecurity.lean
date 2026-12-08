/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.AggregateSignature.BDN
public import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Security of BDN multi-signatures: reductions

This module contains the reductions behind the security of BDN multi-signatures ([BDN2018]).

* **Known secret keys / proofs of possession.** `BDN.bdnPopGame` is the unweighted multi-signature
  game in which the forger reveals the secret keys of its co-signers. `BDN.popToBls` extracts a
  plain BLS forgery (`bdnPop_extract`), giving the zero-loss bound
  `succProbability_bdnPopGame_le_single` and, via Coron's reduction for BLS,
  `succProbability_bdnPopGame_le_coCdh`.
* **The forking reduction of [BDN2018], Theorem 1.** The simulator answers `H₀` with Coron's
  programmed values `r • v₀` / `r • g₀`, signs with `r • u₀` on unmarked points, and answers each
  new `H₁(L)` with presampled weights for the keys other than `pk*` and a forking-oracle answer for
  `pk*` (`coreStep`, `forkProgram`). Fork queries carry the other weights, so the two runs of a
  successful fork agree on the aggregate of the other keys. `bdnForkCoCDHReduction` forks this
  program and extracts `(α * β) • g₀`.

## Main results

* `BDN.succProbability_bdnPopGame_le_single`, `BDN.succProbability_bdnPopGame_le_coCdh`.
* `BDN.isQueryBounded_forkProgram`: at most `Q₁ + 1` fork queries.
* `BDN.run_agree`: the reduction agrees with the ideal (honestly signing) simulation until it
  aborts.
* `BDN.logInv_runAns`, `BDN.named_data`: the named fork query and the forgery's weights.
* `BDN.forkExtract_eq_of_mem_support_fork`: a successful fork yields the co-CDH solution.
* `BDN.fork_le_bdnCoCdhGame`: the forking success probability is at most the co-CDH success
  probability of `bdnForkCoCDHReduction`.
* `BDN.ideal_eq_game`: the ideal simulation on uniform tapes has the law of the EUF-CMA game.

## References

* [D. Boneh, M. Drijvers, G. Neven, *Compact Multi-Signatures for Smaller Blockchains*,
  ASIACRYPT 2018][BDN2018], Section 3 and Theorem 1.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.AggregateSignature

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open OracleComp
open scoped ENNReal

namespace BDN

variable {P : PairingGroupFamily} {d : P.G₀.Desc}

/-! ### Unweighted multi-signatures with known co-signer keys -/

variable (P d) in
/-- The output of a known-secret-key forger: the multiplicity `c` of the challenge key, the
secret keys `sks` of the co-signers, a message `m*` and a candidate multi-signature `σ`. -/
abbrev PopOutput : Type := ℕ × List (Scalar P d) × List Bool × P.G₀.Carrier d

variable (P d) in
/-- A forger against unweighted BLS multi-signatures in the known-secret-key (proof of
possession) model: it calls the BLS signer for `pk*` and the hash `H₀`, and outputs the key list
`c` copies of `pk*` followed by keys `sk • g₁` whose secret keys `sks` it reveals. -/
structure BDNPopForger where
  /-- The forger's coins. -/
  Coins : Type
  /-- Draw the forger's coins. -/
  coins : PMF Coins
  /-- Forge, calling `Sign` and `H₀`. -/
  forge : P.G₁.Carrier d → Coins →
    OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (PopOutput P d)

/-- The key list `c` copies of `pk`, followed by the keys of `sks`. -/
@[expose] def popKeys (pk : P.G₁.Carrier d) (c : ℕ) (sks : List (Scalar P d)) :
    List (P.G₁.Carrier d) :=
  List.replicate c pk ++ sks.map (· • P.G₁.generator d)

/-- The known-secret-key forger wins when `c` is invertible, `m*` was never signed, and `σ` is a
valid unweighted multi-signature for `popKeys pk c sks` on `h = H₀(m*)`. -/
@[expose] def PopWins (pk : P.G₁.Carrier d) (out : PopOutput P d) (h : P.G₀.Carrier d)
    (signed : List (List Bool)) : Prop :=
  (out.1 : Scalar P d) ≠ 0 ∧ out.2.2.1 ∉ signed ∧
    bdnMultiVerify (P.pair d) (P.G₁.generator d) (fun _ _ => 1) (popKeys pk out.1 out.2.1) h
      out.2.2.2

instance (pk : P.G₁.Carrier d) (out : PopOutput P d) (h : P.G₀.Carrier d)
    (signed : List (List Bool)) : Decidable (PopWins pk out h signed) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

variable [Fintype (P.G₀.Carrier d)]

variable (P d) in
/-- **The known-secret-key unweighted multi-signature game**: BLS keys, a BLS signing oracle and
a random oracle `H₀`; the forger wins with `PopWins`. -/
@[expose] noncomputable def bdnPopGame (A : BDNPopForger P d) : PMF Bool := do
  let keys ← (P.blsTypedROMScheme d).keyGen
  let s ← A.coins
  let res ← (interpret (handler (P.blsTypedROMScheme d) keys.2) (A.forge keys.1 s)).run ([], [])
  let h ← (oracle (P.G₀.Carrier d) res.1.2.2.1).run res.2.1
  return decide (PopWins keys.1 res.1 h.1 res.2.2)

/-- The BLS signature extracted from a known-secret-key multi-signature. -/
@[expose] def popExtract (c : ℕ) (sks : List (Scalar P d)) (h σ : P.G₀.Carrier d) :
    P.G₀.Carrier d :=
  (c : Scalar P d)⁻¹ • (σ - (sks.map (· • h)).sum)

/-- The zero-loss reduction: run the known-secret-key forger, hash `m*` and output the extracted
BLS signature on `m*`. -/
@[expose] def popToBls (A : BDNPopForger P d) :
    ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d) where
  Coins := A.Coins
  coins := A.coins
  forge pk s := do
    let out ← A.forge pk s
    let h ← OracleComp.query
      (spec := ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (.inr out.2.2.1)
    return (out.2.2.1, popExtract out.1 out.2.1 h out.2.2.2)

/-- **Zero-loss reduction of known-secret-key multi-signatures to BLS**: the success probability
of a known-secret-key forger is at most that of the extracted BLS forger `popToBls A`. -/
theorem bdnPopGame_le_eufCmaGame (A : BDNPopForger P d) :
    bdnPopGame P d A true ≤ eufCmaGame (P.blsTypedROMScheme d) (popToBls A) true := by
  unfold bdnPopGame eufCmaGame
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun keys hkeys => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun s _ => ?_
  simp only [popToBls, interp_norm, Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun res _ => ?_
  simp only [handler, StateT.run, Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun hh hhs => ?_
  have hlook := lookup_of_mem_support_oracle hhs
  obtain ⟨α, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hkeys
  change _ ≤ (PMF.map _ ((oracle (P.G₀.Carrier d) res.1.2.2.1).run hh.2)).bind _ true
  rw [run_oracle_of_lookup_eq_some hlook]
  simp only [PMF.pure_map, PMF.pure_bind]
  by_cases hw : PopWins (α • P.G₁.generator d) res.1 hh.1 res.2.2
  · obtain ⟨hc, hm, hv⟩ := hw
    have hx := bdnPop_extract (P.pair d) (P.G₁.generator d) (List.Perm.refl _) hc hv
    have hx' : (P.pair d) hh.1 (α • P.G₁.generator d) =
        (P.pair d) (popExtract res.1.1 res.1.2.1 hh.1 res.1.2.2.2) (P.G₁.generator d) :=
      hx.symm
    simp only [hx', hm, decide_true, List.contains_eq_mem, decide_false, Bool.not_false,
      Bool.and_self, PMF.pure_apply]
    split_ifs <;> simp
  · simp [hw]

/-- The known-secret-key forger makes at most `Qs` signing and `Qro` hash calls. -/
@[expose] def BDNPopForger.CallBounded (A : BDNPopForger P d) (Qs Qro : ℕ) : Prop :=
  ∀ pk coins, IsCostBounded signingCost (A.forge pk coins) Qs ∧
    IsCostBounded hashCost (A.forge pk coins) Qro

omit [Fintype (P.G₀.Carrier d)] in
/-- The extracted BLS forger makes one more hash call than the known-secret-key forger. -/
theorem BDNPopForger.CallBounded.popToBls {A : BDNPopForger P d} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) : (popToBls A).CallBounded Qs (Qro + 1) := by
  intro pk s
  refine ⟨((hA pk s).1.bind fun out => (IsCostBounded.query
      (spec := ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (Sum.inr out.2.2.1)).bind fun _ =>
    IsCostBounded.pure _ 0).mono (by simp), ((hA pk s).2.bind fun out =>
    (IsCostBounded.query (spec := ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d)
      (P.G₀.Carrier d)) (Sum.inr out.2.2.1)).bind fun _ => IsCostBounded.pure _ 0).mono
      (by simp)⟩

/-- **Zero-loss reduction** (known-secret-key unweighted multi-signatures, [BDN2018],
Section 3.3): the success probability of a known-secret-key forger is at most the BLS EUF-CMA
success probability of the extracted forger `popToBls A`. -/
theorem succProbability_bdnPopGame_le_single (A : BDNPopForger P d) :
    (Game.succProbability (bdnPopGame P d A) : ℝ) ≤
      Game.succProbability (eufCmaGame (P.blsTypedROMScheme d) (popToBls A)) := by
  simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (bdnPopGame_le_eufCmaGame A)

/-- **Known-secret-key multi-signatures from co-CDH**: for a forger making at most `Qs` signing
and `Qro` hash calls, the success probability is at most `2.72 * (Qs + 1)` times the success
probability of the banked Coron co-CDH reduction run on `popToBls A`. -/
theorem succProbability_bdnPopGame_le_coCdh (A : BDNPopForger P d) {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (bdnPopGame P d A) : ℝ) ≤
      2.72 * (Qs + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d (popToBls A) (Qs + (Qro + 1) + 1)
          ((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0))
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) :=
  (succProbability_bdnPopGame_le_single A).trans
    (P.succProbability_eufCmaGame_blsTypedROMScheme_le d (popToBls A) hA.popToBls)

/-! ### The forking reduction for BDN ([BDN2018], Theorem 1) -/

variable (P d) in
/-- The `H₁` sample space: weight functions `G₁ → ZMod q`. -/
abbrev Wt : Type := P.G₁.Carrier d → Scalar P d

variable (P d) in
/-- A tape entry, consumed by one call: the `H₀` value `h`, the signing answer, the abort flag,
the sampled weights `w`, and the exponent `r` of `h`. -/
abbrev Entry : Type := P.G₀.Carrier d × P.G₀.Carrier d × Bool × Wt P d × Scalar P d

variable (P d) in
/-- A query to the forking oracle: a key list `L` containing `pk*`, with the sampled weights of
the other keys. It is answered by the weight of `pk*`. -/
abbrev ForkQuery : Type := List (P.G₁.Carrier d) × Wt P d

variable (P d) in
/-- The forking oracle answers with scalars. -/
abbrev ForkSpec : OracleSpec (ForkQuery P d) := fun _ => Scalar P d

variable (P d) in
/-- The state of the simulated oracles: the `H₀` table (message ↦ entry and its tape position),
the `H₁` table, the fork log (key list ↦ fork-query position), the signed messages, the abort
flag, the number of calls and the number of fork queries. -/
structure CoreState where
  /-- `H₀` table. -/
  tab₀ : List (List Bool × (Entry P d × ℕ))
  /-- `H₁` table. -/
  tab₁ : List (List (P.G₁.Carrier d) × Wt P d)
  /-- Fork log. -/
  log : List (List (P.G₁.Carrier d) × ℕ)
  /-- Signed messages. -/
  signed : List (List Bool)
  /-- Abort flag. -/
  aborted : Bool
  /-- Number of calls. -/
  count : ℕ
  /-- Number of fork queries. -/
  nq : ℕ

/-- The initial simulator state. -/
@[expose] def CoreState.init : CoreState P d := ⟨[], [], [], [], false, 0, 0⟩

/-- The `H₀` entry of `m`, drawing the current sample `v` if `m` is new. -/
@[expose] def entryOf (st : CoreState P d) (m : List Bool) (v : Entry P d) : Entry P d × ℕ :=
  (st.tab₀.lookup m).getD (v, st.count)

/-- The `H₀` table after a call on `m` with current sample `v`. -/
@[expose] def insert₀ (st : CoreState P d) (m : List Bool) (v : Entry P d) :
    List (List Bool × (Entry P d × ℕ)) :=
  match st.tab₀.lookup m with
  | some _ => st.tab₀
  | none => (m, (v, st.count)) :: st.tab₀

/-- One simulated call with current tape entry `v`. `H₀(m)` is the `h` of the entry of `m`;
`Sign(m)` answers its signing value and raises the abort flag if its flag is set; a new `H₁(L)`
with `pk ∈ L` asks the forking oracle for the weight of `pk`, the other weights coming from `v`. -/
@[expose] def coreStep (pk : P.G₁.Carrier d) (v : Entry P d) :
    (q : BDNQuery P d) → StateT (CoreState P d) (OracleComp (ForkSpec P d)) (BDNSpec P d q)
  | .inl m => fun st =>
    pure ((entryOf st m v).1.2.1, ⟨insert₀ st m v, st.tab₁, st.log, m :: st.signed,
      st.aborted || (entryOf st m v).1.2.2.1, st.count + 1, st.nq⟩)
  | .inr (.inl m) => fun st =>
    pure ((entryOf st m v).1.1,
      ⟨insert₀ st m v, st.tab₁, st.log, st.signed, st.aborted, st.count + 1, st.nq⟩)
  | .inr (.inr L) => fun st =>
    match st.tab₁.lookup L with
    | some w => pure (w, ⟨st.tab₀, st.tab₁, st.log, st.signed, st.aborted, st.count + 1, st.nq⟩)
    | none =>
      if pk ∈ L then
        (fun a => (Function.update v.2.2.2.1 pk a,
          ⟨st.tab₀, (L, Function.update v.2.2.2.1 pk a) :: st.tab₁, (L, st.nq) :: st.log,
            st.signed, st.aborted, st.count + 1, st.nq + 1⟩)) <$>
          OracleComp.query (spec := ForkSpec P d) (L, v.2.2.2.1)
      else pure (v.2.2.2.1, ⟨st.tab₀, (L, v.2.2.2.1) :: st.tab₁, st.log, st.signed, st.aborted,
        st.count + 1, st.nq⟩)

/-- The default tape entry. -/
@[expose] def defaultEntry : Entry P d := (0, 0, false, 0, 0)

/-- Run a program against the simulated oracles on a tape. -/
@[expose] def coreRun {α : Type} (pk : P.G₁.Carrier d) (tape : List (Entry P d))
    (prog : OracleComp (BDNSpec P d) α) :
    OracleComp (ForkSpec P d) (α × CoreState P d × List (Entry P d)) :=
  (interpret (withSampleList defaultEntry (coreStep pk)) prog).run (CoreState.init, tape)

/-- Coron's programmed hash: `r • v₀` on a marked point, `r • g₀` otherwise. -/
@[expose] def coronH (v₀ : P.G₀.Carrier d) (c : Bool) (r : Scalar P d) : P.G₀.Carrier d :=
  if c then r • v₀ else r • P.G₀.generator d

variable (P d) in
/-- A raw sample of the reduction: Coron coin, exponent, weights. -/
abbrev Raw : Type := Bool × Scalar P d × Wt P d

/-- The reduction's tape entry: it signs `r • u₀ = α • (r • g₀)` on unmarked points and aborts on
marked ones. -/
@[expose] def progEntry (u₀ v₀ : P.G₀.Carrier d) (x : Raw P d) : Entry P d :=
  (coronH v₀ x.1 x.2.1, if x.1 then 0 else x.2.1 • u₀, x.1, x.2.2, x.2.1)

/-- The ideal tape entry: it signs honestly with `α` and never aborts. -/
@[expose] def idealEntry (α : Scalar P d) (h : P.G₀.Carrier d) (w : Wt P d) : Entry P d :=
  (h, α • h, false, w, 0)

/-- The output of the forking program: the weight of `pk*` in `H₁(L*)`, the exponent `r*` of
`H₀(m*)`, and the forgery `σ`. -/
abbrev ForkOut (P : PairingGroupFamily) (d : P.G₀.Desc) : Type :=
  Scalar P d × Scalar P d × P.G₀.Carrier d

/-- Name the fork-query position of `L*` when the forgery wins, `H₀(m*) = r* • v₀` with `r* ≠ 0`,
and the simulation did not abort. -/
@[expose] def finish (pk : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (res : RunOutput P d × CoreState P d) : Option ℕ × ForkOut P d :=
  match res.2.tab₀.lookup res.1.1.2.1, res.2.log.lookup res.1.1.1 with
  | some (e, _), some j =>
    if Wins pk res.1 res.2.signed ∧ res.2.aborted = false ∧ e.1 = e.2.2.2.2 • v₀ ∧
        e.2.2.2.2 ≠ 0 then
      (some j, (res.1.2.2 pk, e.2.2.2.2, res.1.1.2.2))
    else (none, (0, 0, 0))
  | _, _ => (none, (0, 0, 0))

/-- The forking program of the reduction on challenge `(u₀, u₁, v₀)`, forger coins and a raw
tape. -/
@[expose] def forkProgram (A : BDNForger P d) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d)
    (v₀ : P.G₀.Carrier d) {K : ℕ} (s : A.Coins × (Fin K → Raw P d)) :
    OracleComp (ForkSpec P d) (Option ℕ × ForkOut P d) :=
  (fun res => finish u₁ v₀ (res.1, res.2.1)) <$>
    coreRun u₁ (List.ofFn fun t => progEntry u₀ v₀ (s.2 t)) (bdnRun A u₁ s.1)

/-- Extract the co-CDH solution from the outputs of two forked runs. -/
@[expose] def forkExtract (o o' : ForkOut P d) : P.G₀.Carrier d :=
  (o.1 - o'.1)⁻¹ • (o.2.1⁻¹ • o.2.2 - o'.2.1⁻¹ • o'.2.2)

variable [Fintype (P.G₁.Carrier d)]

variable (P d) in
/-- The distribution of a raw sample: a coin, a uniform exponent, uniform weights. -/
@[expose] noncomputable def rawSrc (coin : PMF Bool) : PMF (Raw P d) :=
  coin.bind fun c => (PMF.uniformOfFintype (Scalar P d)).bind fun r =>
    (PMF.uniformOfFintype (Wt P d)).map fun w => (c, r, w)

/-- **The forking co-CDH reduction** `bdnForkCoCDHReduction` ([BDN2018], proof of Theorem 1): on
`(u₀, u₁, v₀) = (α • g₀, α • g₁, β • g₀)`, output `0` if `v₀ = 0`; otherwise fork the forger,
simulated with Coron's programmed `H₀` and a forking `H₁`, and extract `(α * β) • g₀`. -/
@[expose] noncomputable def bdnForkCoCDHReduction (A : BDNForger P d) (K Q : ℕ) (coin : PMF Bool)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) : PMF (P.G₀.Carrier d) :=
  if v₀ = 0 then PMF.pure 0 else
    (Forking.fork (H := Scalar P d)
      (A.coins.bind fun s => (PMF.iid (rawSrc P d coin) K).map fun x => (s, x))
      (forkingAlgorithm (H := Scalar P d) 0 Q (forkProgram A u₀ u₁ v₀))).map fun r =>
        match r with
        | some (_, out, out') => forkExtract out.1.2 out'.1.2
        | none => 0

variable (P d) in
/-- The co-CDH experiment of the forking reduction. -/
@[expose] noncomputable def bdnCoCdhGame (A : BDNForger P d) (K Q : ℕ) (coin : PMF Bool) :
    PMF Bool := do
  let α ← PMF.uniformOfFintype (Scalar P d)
  let β ← PMF.uniformOfFintype (Scalar P d)
  let z ← bdnForkCoCDHReduction A K Q coin (α • P.G₀.generator d) (α • P.G₁.generator d)
    (β • P.G₀.generator d)
  return decide (z = (α * β) • P.G₀.generator d)

/-! #### Query bound -/

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
/-- A simulated call asks the forking oracle at most once, and only on `H₁` calls. -/
theorem isCostBounded_coreStep (pk : P.G₁.Carrier d) (q : BDNQuery P d)
    (s : CoreState P d × List (Entry P d)) :
    IsCostBounded (fun _ => 1) ((withSampleList defaultEntry (coreStep pk) q).run s)
      (hash₁Cost q) := by
  rcases q with m | m | L
  · exact .pure _ _
  · exact .pure _ _
  · simp only [withSampleList, StateT.run, coreStep, hash₁Cost]
    rcases s.1.tab₁.lookup L with _ | w
    · dsimp only
      split_ifs
      · simp only [Functor.map_map, isCostBounded_map_iff]
        exact (IsCostBounded.query _).mono le_rfl
      · exact .pure _ _
    · exact .pure _ _

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
/-- The forking program asks at most `Q₁ + 1` fork queries: one per new key list among the
forger's `Q₁` `H₁` calls and the verifier's. -/
theorem isQueryBounded_forkProgram {A : BDNForger P d} {Qs Q₀ Q₁ : ℕ}
    (hA : A.CallBounded Qs Q₀ Q₁) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d)
    (v₀ : P.G₀.Carrier d) {K : ℕ} (s : A.Coins × (Fin K → Raw P d)) :
    (forkProgram A u₀ u₁ v₀ s).IsQueryBounded (Q₁ + 1) := by
  have hfin : ∀ out : List (P.G₁.Carrier d) × List Bool × P.G₀.Carrier d,
      IsCostBounded hash₁Cost (do
        let h ← OracleComp.query (spec := BDNSpec P d) (.inr (.inl out.2.1))
        let w ← OracleComp.query (spec := BDNSpec P d) (.inr (.inr out.1))
        return (out, h, w)) 1 := fun out =>
    ((IsCostBounded.query (cost := hash₁Cost) (spec := BDNSpec P d) (.inr (.inl out.2.1))).bind
      fun _ => (IsCostBounded.query (cost := hash₁Cost) (spec := BDNSpec P d)
        (.inr (.inr out.1))).bind fun _ => IsCostBounded.pure _ 0).mono (by simp [hash₁Cost])
  have hrun : IsCostBounded hash₁Cost (bdnRun A u₁ s.1) (Q₁ + 1) :=
    (hA u₁ s.1).2.2.bind hfin
  simp only [forkProgram, coreRun, IsQueryBounded, isCostBounded_map_iff]
  exact IsCostBounded.run_interpret (fun q s => isCostBounded_coreStep u₁ q s) hrun _

/-! #### Runs on fixed fork answers -/

/-- The simulated oracle handler on the joint state (simulator state, remaining tape). -/
abbrev hdl (pk : P.G₁.Carrier d) :
    (q : BDNQuery P d) → StateT (CoreState P d × List (Entry P d)) (OracleComp (ForkSpec P d))
      (BDNSpec P d q) :=
  withSampleList defaultEntry (coreStep pk)

/-- Run `prog` through the simulated oracles from joint state `s` on fork answers `ans`. -/
abbrev runAns {β : Type} (pk : P.G₁.Carrier d) (prog : OracleComp (BDNSpec P d) β)
    (s : CoreState P d × List (Entry P d)) (ans : List (Scalar P d)) :
    (β × CoreState P d × List (Entry P d)) × List (ForkQuery P d) :=
  runWithAnswers (0 : Scalar P d) ((interpret (hdl pk) prog).run s) ans

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem hdl_run (pk : P.G₁.Carrier d) (q : BDNQuery P d) (s : CoreState P d × List (Entry P d)) :
    (hdl pk q).run s = (fun r => (r.1, r.2, s.2.tail)) <$>
      (coreStep pk (s.2.headD defaultEntry) q).run s.1 := rfl

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem runWithAnswers_hdl (pk : P.G₁.Carrier d) (q : BDNQuery P d)
    (s : CoreState P d × List (Entry P d)) (ans : List (Scalar P d)) :
    runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans =
      (((runWithAnswers (0 : Scalar P d)
          ((coreStep pk (s.2.headD defaultEntry) q).run s.1) ans).1.1,
        (runWithAnswers (0 : Scalar P d)
          ((coreStep pk (s.2.headD defaultEntry) q).run s.1) ans).1.2,
        s.2.tail),
        (runWithAnswers (0 : Scalar P d)
          ((coreStep pk (s.2.headD defaultEntry) q).run s.1) ans).2) :=
  by rw [hdl_run, runWithAnswers_map]

/-- Tables and signed messages only grow. -/
@[expose] def Grows (st st' : CoreState P d) : Prop :=
  (∀ x ∈ st.tab₀, x ∈ st'.tab₀) ∧ (∀ m ∈ st.signed, m ∈ st'.signed)

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem mem_insert₀ {st : CoreState P d} {m : List Bool} {v : Entry P d}
    {x : List Bool × (Entry P d × ℕ)} (hx : x ∈ st.tab₀) : x ∈ insert₀ st m v := by
  unfold insert₀; split <;> simp [hx]

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem grows_coreStep (pk : P.G₁.Carrier d) (v : Entry P d) (q : BDNQuery P d)
    (st : CoreState P d) (ans : List (Scalar P d)) :
    Grows st (runWithAnswers (0 : Scalar P d) ((coreStep pk v q).run st) ans).1.2 := by
  rcases q with m | m | L
  · exact ⟨fun x hx => mem_insert₀ hx, fun m' hm => List.mem_cons_of_mem _ hm⟩
  · exact ⟨fun x hx => mem_insert₀ hx, fun m' hm => hm⟩
  · simp only [coreStep, StateT.run]
    rcases st.tab₁.lookup L with _ | w
    · dsimp only
      split_ifs
      · rw [runWithAnswers_map_query]; exact ⟨fun x hx => hx, fun m' hm => hm⟩
      · exact ⟨fun x hx => hx, fun m' hm => hm⟩
    · exact ⟨fun x hx => hx, fun m' hm => hm⟩

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem grows_runAns {β : Type} (pk : P.G₁.Carrier d) (prog : OracleComp (BDNSpec P d) β)
    (s : CoreState P d × List (Entry P d)) (ans : List (Scalar P d)) :
    Grows s.1 (runAns pk prog s ans).1.2.1 := by
  have h := runWithAnswers_run_interpret_invariant (0 : Scalar P d) (hdl pk) ans
    (fun s' _ => Grows s.1 s'.1) (fun q s' queries hs' => by
      rw [runWithAnswers_hdl]
      exact ⟨fun x hx => (grows_coreStep pk _ q s'.1 _).1 x (hs'.1 x hx),
        fun m hm => (grows_coreStep pk _ q s'.1 _).2 m (hs'.2 m hm)⟩)
    prog s [] ⟨fun x hx => hx, fun m hm => hm⟩
  simpa using h

/-! #### The reduction agrees with the ideal simulation until it aborts -/

/-- A reduction entry and an ideal entry agree on `h` and `w`, and on the signing answer at
unmarked points; ideal entries never abort. -/
@[expose] def ERel (e e' : Entry P d) : Prop :=
  e.1 = e'.1 ∧ e.2.2.2.1 = e'.2.2.2.1 ∧ (e.2.2.1 = false → e.2.1 = e'.2.1) ∧ e'.2.2.1 = false

/-- Related `H₀` table rows: same message and position, related entries, and the reduction's
entry is its tape entry at that position. -/
@[expose] def RowRel (tP : List (Entry P d)) (a b : List Bool × (Entry P d × ℕ)) : Prop :=
  a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ ERel a.2.1 b.2.1 ∧ a.2.1 = tP.getD a.2.2 defaultEntry

/-- The reduction's joint state `sP` (on tape `tP`) agrees with the ideal joint state `sI`. -/
@[expose] def Agree (tP : List (Entry P d)) (sP sI : CoreState P d × List (Entry P d)) : Prop :=
  sP.2 = tP.drop sP.1.count ∧ List.Forall₂ ERel sP.2 sI.2 ∧
  sP.1.tab₁ = sI.1.tab₁ ∧ sP.1.log = sI.1.log ∧ sP.1.signed = sI.1.signed ∧
  sP.1.count = sI.1.count ∧ sP.1.nq = sI.1.nq ∧ sP.1.aborted = false ∧
  List.Forall₂ (RowRel tP) sP.1.tab₀ sI.1.tab₀

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {b : β}
    (h : l.lookup k = some b) : (k, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem headD_drop {α : Type} (l : List α) (n : ℕ) (x : α) :
    (l.drop n).headD x = l.getD n x := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => cases n <;> simp

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem tail_drop {α : Type} (l : List α) (n : ℕ) : (l.drop n).tail = l.drop (n + 1) := by
  rw [List.tail_drop]

theorem forall₂_tail {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R l₁.tail l₂.tail
  | _, _, .nil => .nil
  | _, _, .cons _ h => h

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem lookup_rowRel {tP : List (Entry P d)} {l₁ l₂ : List (List Bool × (Entry P d × ℕ))}
    (h : List.Forall₂ (RowRel tP) l₁ l₂) (m : List Bool) :
    Option.Rel (fun a b => a.2 = b.2 ∧ ERel a.1 b.1 ∧ a.1 = tP.getD a.2 defaultEntry)
      (l₁.lookup m) (l₂.lookup m) := by
  induction h with
  | nil => exact Option.Rel.none
  | @cons a b l₁ l₂ hab _ ih =>
    rcases a with ⟨ka, va⟩
    rcases b with ⟨kb, vb⟩
    obtain ⟨h1, h2, h3, h4⟩ := hab
    dsimp only at h1 h2 h3 h4
    subst h1
    simp only [List.lookup_cons]
    split
    · exact Option.Rel.some ⟨h2, h3, h4⟩
    · exact ih

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem headD_rel {l₁ l₂ : List (Entry P d)} (h : List.Forall₂ ERel l₁ l₂) :
    ERel (l₁.headD defaultEntry) (l₂.headD defaultEntry) := by
  cases h with
  | nil => exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
  | cons hab _ => exact hab

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
/-- The `H₀` entries of `m` in agreeing states are related, and so are the updated tables. -/
theorem entryOf_agree {tP : List (Entry P d)} {sP sI : CoreState P d × List (Entry P d)}
    (h : Agree tP sP sI) (m : List Bool) :
    (entryOf sP.1 m (sP.2.headD defaultEntry)).2 = (entryOf sI.1 m (sI.2.headD defaultEntry)).2 ∧
    ERel (entryOf sP.1 m (sP.2.headD defaultEntry)).1
      (entryOf sI.1 m (sI.2.headD defaultEntry)).1 ∧
    (entryOf sP.1 m (sP.2.headD defaultEntry)).1 =
      tP.getD (entryOf sP.1 m (sP.2.headD defaultEntry)).2 defaultEntry ∧
    List.Forall₂ (RowRel tP) (insert₀ sP.1 m (sP.2.headD defaultEntry))
      (insert₀ sI.1 m (sI.2.headD defaultEntry)) ∧
    (m, entryOf sI.1 m (sI.2.headD defaultEntry)) ∈ insert₀ sI.1 m (sI.2.headD defaultEntry) := by
  obtain ⟨hrem, hF, -, -, -, hc, -, -, hT⟩ := h
  have hhd := headD_rel hF
  have htape : sP.2.headD defaultEntry = tP.getD sP.1.count defaultEntry := by
    rw [hrem, headD_drop]
  have hr := lookup_rowRel hT m
  unfold entryOf insert₀
  revert hr
  cases h₁ : sP.1.tab₀.lookup m <;> cases h₂ : sI.1.tab₀.lookup m <;> intro hr
  · simp only [Option.getD_none]
    exact ⟨hc, hhd, htape, List.Forall₂.cons ⟨rfl, hc, hhd, htape⟩ hT, List.mem_cons_self⟩
  · cases hr
  · cases hr
  · rename_i a b
    have hab : a.2 = b.2 ∧ ERel a.1 b.1 ∧ a.1 = tP.getD a.2 defaultEntry := by
      cases hr; assumption
    simp only [Option.getD_some]
    exact ⟨hab.1, hab.2.1, hab.2.2, hT, mem_of_lookup h₂⟩

/-- The reduction aborted on a message the ideal run signed: its entry at position `i` is
marked. -/
@[expose] def AbortWitness (tP : List (Entry P d)) (st : CoreState P d) : Prop :=
  ∃ m e i, (m, (e, i)) ∈ st.tab₀ ∧ m ∈ st.signed ∧ (tP.getD i defaultEntry).2.2.1 = true

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem abortWitness_grows {tP : List (Entry P d)} {st st' : CoreState P d} (hg : Grows st st')
    (h : AbortWitness tP st) : AbortWitness tP st' := by
  obtain ⟨m, e, i, h1, h2, h3⟩ := h
  exact ⟨m, e, i, hg.1 _ h1, hg.2 _ h2, h3⟩

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
/-- One call: the reduction and the ideal simulation give the same answer, ask the same fork
queries and stay in agreement, unless the reduction aborts. -/
theorem step_agree (pk : P.G₁.Carrier d) {tP : List (Entry P d)} (q : BDNQuery P d)
    {sP sI : CoreState P d × List (Entry P d)} (h : Agree tP sP sI) (ans : List (Scalar P d)) :
    ((runWithAnswers (0 : Scalar P d) ((hdl pk q).run sP) ans).1.1 =
        (runWithAnswers (0 : Scalar P d) ((hdl pk q).run sI) ans).1.1 ∧
      (runWithAnswers (0 : Scalar P d) ((hdl pk q).run sP) ans).2 =
        (runWithAnswers (0 : Scalar P d) ((hdl pk q).run sI) ans).2 ∧
      Agree tP (runWithAnswers (0 : Scalar P d) ((hdl pk q).run sP) ans).1.2
        (runWithAnswers (0 : Scalar P d) ((hdl pk q).run sI) ans).1.2) ∨
    AbortWitness tP (runWithAnswers (0 : Scalar P d) ((hdl pk q).run sI) ans).1.2.1 := by
  have hA := h
  obtain ⟨hrem, hF, h1, h2, h3, h4, h5, h6, hT⟩ := h
  have hhd := headD_rel hF
  have htail : sP.2.tail = tP.drop (sP.1.count + 1) := by rw [hrem, tail_drop]
  have hFt : List.Forall₂ ERel sP.2.tail sI.2.tail := forall₂_tail hF
  simp only [runWithAnswers_hdl]
  rcases q with m | m | L
  · obtain ⟨hi, hE, hEt, hins, hmem⟩ := entryOf_agree hA m
    have hflagI : (entryOf sI.1 m (sI.2.headD defaultEntry)).1.2.2.1 = false := hE.2.2.2
    cases hflag : (entryOf sP.1 m (sP.2.headD defaultEntry)).1.2.2.1
    · left
      have hsig := hE.2.2.1 hflag
      simp only [coreStep, StateT.run, runWithAnswers_pure]
      refine ⟨hsig, by simp, htail, hFt, h1, h2, by rw [h3], by simp [h4], h5, ?_, hins⟩
      simp only [h6, Bool.false_or]
      exact hflag
    · right
      have key : (tP.getD (entryOf sI.1 m (sI.2.headD defaultEntry)).2 defaultEntry).2.2.1 =
          true := by rw [← hi, ← hEt, hflag]
      simp only [coreStep, StateT.run, runWithAnswers_pure]
      exact ⟨m, _, _, hmem, List.mem_cons_self, key⟩
  · obtain ⟨hi, hE, hEt, hins, hmem⟩ := entryOf_agree hA m
    simp only [coreStep, StateT.run, runWithAnswers_pure]
    exact Or.inl ⟨hE.1, by simp, htail, hFt, h1, h2, h3, by simp [h4], h5, h6, hins⟩
  · simp only [coreStep, StateT.run, h1]
    rcases sI.1.tab₁.lookup L with _ | w
    · dsimp only
      split_ifs with hpk
      · simp only [runWithAnswers_map_query, hhd.2.1]
        exact Or.inl ⟨by simp, by simp, htail, hFt, rfl, by simp [h2, h5], h3,
          by simp [h4], by simp [h5], h6, hT⟩
      · simp only [runWithAnswers_pure, hhd.2.1]
        exact Or.inl ⟨by simp, by simp, htail, hFt, rfl, h2, h3, by simp [h4], h5, h6, hT⟩
    · simp only [runWithAnswers_pure]
      exact Or.inl ⟨by simp, by simp, htail, hFt, rfl, h2, h3, by simp [h4], h5, h6, hT⟩

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem runAns_query_bind {β : Type} (pk : P.G₁.Carrier d) (q : BDNQuery P d)
    (cont : BDNSpec P d q → OracleComp (BDNSpec P d) β) (s : CoreState P d × List (Entry P d))
    (ans : List (Scalar P d)) :
    runAns pk (OracleComp.query q >>= cont) s ans =
      ((runAns pk (cont (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.1)
          (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.2
          (ans.drop (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).2.length)).1,
        (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).2 ++
          (runAns pk (cont (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.1)
            (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.2
            (ans.drop (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).2.length)).2) := by
  simp only [runAns, interpret_bind, interpret_query, StateT.run_bind, runWithAnswers_bind]

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
/-- **Agreement until abort**: on any fork answers, the reduction and the ideal simulation give
the same result and fork queries and end in agreement, unless the ideal run signed a message
whose reduction entry is marked. -/
theorem run_agree (pk : P.G₁.Carrier d) {tP : List (Entry P d)} {β : Type}
    (prog : OracleComp (BDNSpec P d) β) :
    ∀ (sP sI : CoreState P d × List (Entry P d)) (ans : List (Scalar P d)), Agree tP sP sI →
      ((runAns pk prog sP ans).1.1 = (runAns pk prog sI ans).1.1 ∧
        (runAns pk prog sP ans).2 = (runAns pk prog sI ans).2 ∧
        Agree tP (runAns pk prog sP ans).1.2 (runAns pk prog sI ans).1.2) ∨
      AbortWitness tP (runAns pk prog sI ans).1.2.1 := by
  induction prog using OracleComp.induction with
  | pure a => intro sP sI ans h; exact Or.inl ⟨rfl, rfl, h⟩
  | query_bind q cont ih =>
    intro sP sI ans h
    rw [PFunctor.FreeM.bind_eq_bind, runAns_query_bind, runAns_query_bind]
    rcases step_agree pk q h ans with ⟨ha, hq, hA⟩ | hw
    · rw [ha, hq]
      rcases ih _ _ _ (ans.drop (runWithAnswers (0 : Scalar P d) ((hdl pk q).run sI) ans).2.length)
          hA with ⟨h1, h2, h3⟩ | hw
      · exact Or.inl ⟨h1, by rw [h2], h3⟩
      · exact Or.inr hw
    · exact Or.inr (abortWitness_grows (grows_runAns pk _ _ _) hw)

/-! #### The final hash calls and the fork log -/

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem runAns_bind {β γ : Type} (pk : P.G₁.Carrier d) (prog : OracleComp (BDNSpec P d) β)
    (cont : β → OracleComp (BDNSpec P d) γ) (s : CoreState P d × List (Entry P d))
    (ans : List (Scalar P d)) :
    runAns pk (prog >>= cont) s ans =
      ((runAns pk (cont (runAns pk prog s ans).1.1) (runAns pk prog s ans).1.2
          (ans.drop (runAns pk prog s ans).2.length)).1,
        (runAns pk prog s ans).2 ++ (runAns pk (cont (runAns pk prog s ans).1.1)
          (runAns pk prog s ans).1.2 (ans.drop (runAns pk prog s ans).2.length)).2) := by
  simp only [runAns, interpret_bind, StateT.run_bind, runWithAnswers_bind]

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem lookup_insert₀ (st : CoreState P d) (m : List Bool) (v : Entry P d) :
    (insert₀ st m v).lookup m = some (entryOf st m v) := by
  unfold insert₀ entryOf
  cases h : st.tab₀.lookup m <;> simp [h]

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem step_H₀ (pk : P.G₁.Carrier d) (m : List Bool) (s : CoreState P d × List (Entry P d))
    (a : List (Scalar P d)) :
    (runWithAnswers (0 : Scalar P d) ((hdl pk (.inr (.inl m))).run s) a).1.2.1.tab₀.lookup m =
      some (entryOf s.1 m (s.2.headD defaultEntry)) ∧
    (runWithAnswers (0 : Scalar P d) ((hdl pk (.inr (.inl m))).run s) a).1.1 =
      (entryOf s.1 m (s.2.headD defaultEntry)).1.1 := by
  rw [runWithAnswers_hdl]
  simp only [coreStep, StateT.run, runWithAnswers_pure]
  exact ⟨lookup_insert₀ _ _ _, by simp⟩

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem step_H₁ (pk : P.G₁.Carrier d) (L : List (P.G₁.Carrier d))
    (s : CoreState P d × List (Entry P d)) (a : List (Scalar P d)) :
    (runWithAnswers (0 : Scalar P d) ((hdl pk (.inr (.inr L))).run s) a).1.2.1.tab₀ = s.1.tab₀ ∧
    (runWithAnswers (0 : Scalar P d) ((hdl pk (.inr (.inr L))).run s) a).1.2.1.tab₁.lookup L =
      some (runWithAnswers (0 : Scalar P d) ((hdl pk (.inr (.inr L))).run s) a).1.1 := by
  rw [runWithAnswers_hdl]
  simp only [coreStep, StateT.run]
  split
  · rename_i w hw
    simpa using hw
  · split_ifs <;> simp [runWithAnswers_map_query]

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
/-- After the verifier's calls, `H₀(m*)` is the `h` of the entry of `m*` and `H₁(L)` is
tabulated. -/
theorem runAns_bdnRun_final (A : BDNForger P d) (pk : P.G₁.Carrier d) (c : A.Coins)
    (s : CoreState P d × List (Entry P d)) (ans : List (Scalar P d)) :
    (∃ e i, (runAns pk (bdnRun A pk c) s ans).1.2.1.tab₀.lookup
        (runAns pk (bdnRun A pk c) s ans).1.1.1.2.1 = some (e, i) ∧
      e.1 = (runAns pk (bdnRun A pk c) s ans).1.1.2.1) ∧
    (runAns pk (bdnRun A pk c) s ans).1.2.1.tab₁.lookup (runAns pk (bdnRun A pk c) s ans).1.1.1.1 =
      some (runAns pk (bdnRun A pk c) s ans).1.1.2.2 := by
  simp only [bdnRun]
  rw [runAns_bind, runAns_query_bind, runAns_query_bind]
  generalize runAns pk (A.forge pk c) s ans = r₀
  generalize List.drop r₀.2.length ans = a₁
  have h₀ := step_H₀ pk r₀.1.1.2.1 r₀.1.2 a₁
  generalize runWithAnswers (0 : Scalar P d) ((hdl pk (.inr (.inl r₀.1.1.2.1))).run r₀.1.2) a₁ = x₁
    at h₀ ⊢
  generalize List.drop x₁.2.length a₁ = a₂
  have h₁ := step_H₁ pk r₀.1.1.1 x₁.1.2 a₂
  generalize runWithAnswers (0 : Scalar P d) ((hdl pk (.inr (.inr r₀.1.1.1))).run x₁.1.2) a₂ = x₂
    at h₁ ⊢
  change (∃ e i, x₂.1.2.1.tab₀.lookup r₀.1.1.2.1 = some (e, i) ∧ e.1 = x₁.1.1) ∧
    x₂.1.2.1.tab₁.lookup r₀.1.1.1 = some x₂.1.1
  exact ⟨⟨_, _, by rw [h₁.1, h₀.1], h₀.2.symm⟩, h₁.2⟩
/-- The fork log on fork answers `ans` after fork queries `queries`: every logged key list was
asked at its position together with the other weights, and its `H₁` value is those weights
updated with the answer there; every tabulated key list containing `pk` is logged. -/
@[expose] def LogInv (pk : P.G₁.Carrier d) (ans : List (Scalar P d))
    (s : CoreState P d × List (Entry P d)) (queries : List (ForkQuery P d)) : Prop :=
  s.1.nq = queries.length ∧
  (∀ L j, s.1.log.lookup L = some j → ∃ w, queries[j]? = some (L, w) ∧
    s.1.tab₁.lookup L = some (Function.update w pk (ans.getD j 0))) ∧
  (∀ L, pk ∈ L → (s.1.tab₁.lookup L).isSome → (s.1.log.lookup L).isSome)

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem lookup_cons_list {β : Type} (L L' : List (P.G₁.Carrier d)) (x : β)
    (t : List (List (P.G₁.Carrier d) × β)) :
    ((L, x) :: t).lookup L' = if L' = L then some x else t.lookup L' := by
  simp only [List.lookup_cons]
  split <;> simp_all

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem logInv_step (pk : P.G₁.Carrier d) (ans : List (Scalar P d)) (q : BDNQuery P d)
    (s : CoreState P d × List (Entry P d)) (queries : List (ForkQuery P d))
    (h : LogInv pk ans s queries) :
    LogInv pk ans (runWithAnswersState (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s)
        (ans.drop queries.length)))
      (queries ++ (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s)
        (ans.drop queries.length)).2) := by
  obtain ⟨hnq, hlog, htab⟩ := h
  simp only [runWithAnswersState, runWithAnswersOutput]
  rw [runWithAnswers_hdl]
  rcases q with m | m | L
  · simp only [coreStep, StateT.run, runWithAnswers_pure, List.append_nil]
    exact ⟨hnq, hlog, htab⟩
  · simp only [coreStep, StateT.run, runWithAnswers_pure, List.append_nil]
    exact ⟨hnq, hlog, htab⟩
  · simp only [coreStep, StateT.run]
    cases hL : s.1.tab₁.lookup L with
    | some w =>
      simp only [runWithAnswers_pure, List.append_nil]
      exact ⟨hnq, hlog, htab⟩
    | none =>
      have hnot : s.1.log.lookup L = none := by
        cases hj : s.1.log.lookup L with
        | none => rfl
        | some j =>
          obtain ⟨w, -, hw⟩ := hlog L j hj
          rw [hL] at hw
          cases hw
      dsimp only
      split_ifs with hpk
      · simp only [runWithAnswers_map_query]
        refine ⟨by simp [hnq], ?_, ?_⟩
        · intro L' j hj
          simp only [lookup_cons_list] at hj ⊢
          by_cases hLL : L' = L
          · subst hLL
            simp only [↓reduceIte, Option.some.injEq] at hj ⊢
            subst hj
            refine ⟨(s.2.headD defaultEntry).2.2.2.1, by simp [hnq], ?_⟩
            rw [headD_drop, hnq]
          · simp only [hLL, ↓reduceIte] at hj ⊢
            obtain ⟨w, hq, hw⟩ := hlog L' j hj
            have hjl : j < queries.length := by
              by_contra hc
              rw [List.getElem?_eq_none (by omega)] at hq
              cases hq
            exact ⟨w, by rw [List.getElem?_append_left hjl, hq], hw⟩
        · intro L' hpk' hs'
          simp only [lookup_cons_list] at hs' ⊢
          by_cases hLL : L' = L
          · simp [hLL]
          · simp only [hLL, ↓reduceIte] at hs' ⊢
            exact htab L' hpk' hs'
      · simp only [runWithAnswers_pure, List.append_nil]
        refine ⟨hnq, ?_, ?_⟩
        · intro L' j hj
          obtain ⟨w, hq, hw⟩ := hlog L' j hj
          have hLL : L' ≠ L := by
            rintro rfl
            rw [hnot] at hj
            cases hj
          refine ⟨w, hq, ?_⟩
          simp only [lookup_cons_list, hLL, ↓reduceIte]
          exact hw
        · intro L' hpk' hs'
          by_cases hLL : L' = L
          · subst hLL; exact absurd hpk' hpk
          · simp only [lookup_cons_list, hLL, ↓reduceIte] at hs'
            exact htab L' hpk' hs'

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem logInv_runAns {β : Type} (pk : P.G₁.Carrier d) (prog : OracleComp (BDNSpec P d) β)
    (tape : List (Entry P d)) (ans : List (Scalar P d)) :
    LogInv pk ans (runAns pk prog (CoreState.init, tape) ans).1.2
      (runAns pk prog (CoreState.init, tape) ans).2 := by
  have h := runWithAnswers_run_interpret_invariant (0 : Scalar P d) (hdl pk) ans (LogInv pk ans)
    (logInv_step pk ans) prog (CoreState.init, tape) []
    ⟨rfl, fun L j hj => by simp [CoreState.init] at hj, fun L _ hs => by
      simp [CoreState.init] at hs⟩
  simpa using h

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem finish_eq_some {pk : P.G₁.Carrier d} {v₀ : P.G₀.Carrier d}
    {res : RunOutput P d × CoreState P d} {j : ℕ} {o : ForkOut P d}
    (h : finish pk v₀ res = (some j, o)) :
    ∃ e i, res.2.tab₀.lookup res.1.1.2.1 = some (e, i) ∧ res.2.log.lookup res.1.1.1 = some j ∧
      Wins pk res.1 res.2.signed ∧ res.2.aborted = false ∧ e.1 = e.2.2.2.2 • v₀ ∧
      e.2.2.2.2 ≠ 0 ∧ o = (res.1.2.2 pk, e.2.2.2.2, res.1.1.2.2) := by
  unfold finish at h
  split at h
  · rename_i e i j' h₀ h₁
    split_ifs at h with hc
    · obtain ⟨hj, rfl⟩ := Prod.mk.inj h
      exact ⟨e, i, h₀, by rw [h₁, Option.some.inj hj], hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, rfl⟩
    · cases (Prod.mk.inj h).1
  · cases h

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem runWithAnswers_forkProgram (A : BDNForger P d) (u₀ : P.G₀.Carrier d)
    (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) {K : ℕ} (s : A.Coins × (Fin K → Raw P d))
    (ans : List (Scalar P d)) :
    runWithAnswers (0 : Scalar P d) (forkProgram A u₀ u₁ v₀ s) ans =
      (finish u₁ v₀ ((runAns u₁ (bdnRun A u₁ s.1)
          (CoreState.init, List.ofFn fun t => progEntry u₀ v₀ (s.2 t)) ans).1.1,
        (runAns u₁ (bdnRun A u₁ s.1)
          (CoreState.init, List.ofFn fun t => progEntry u₀ v₀ (s.2 t)) ans).1.2.1),
        (runAns u₁ (bdnRun A u₁ s.1)
          (CoreState.init, List.ofFn fun t => progEntry u₀ v₀ (s.2 t)) ans).2) := by
  simp only [forkProgram, coreRun, runWithAnswers_map]

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
/-- Data of a run that names `j`: the queried key list and weights at `j`, the forgery with
`H₁(L*)` those weights updated with the answer at `j`, and `H₀(m*) = r* • v₀`. -/
theorem named_data (A : BDNForger P d) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d)
    (v₀ : P.G₀.Carrier d) {K : ℕ} (s : A.Coins × (Fin K → Raw P d)) (ans : List (Scalar P d))
    {j : ℕ} (hj : (runWithAnswers (0 : Scalar P d) (forkProgram A u₀ u₁ v₀ s) ans).1.1 = some j) :
    ∃ L w r, ∃ out : RunOutput P d,
      (runWithAnswers (0 : Scalar P d) (forkProgram A u₀ u₁ v₀ s) ans).2[j]? =
        some (L, w) ∧ out.1.1 = L ∧ out.2.2 = Function.update w u₁ (ans.getD j 0) ∧
      L.Nodup ∧ u₁ ∈ L ∧ r ≠ 0 ∧
      bdnMultiVerify (P.pair d) (P.G₁.generator d) (fun pk' _ => out.2.2 pk') L (r • v₀)
        out.1.2.2 ∧
      (runWithAnswers (0 : Scalar P d) (forkProgram A u₀ u₁ v₀ s) ans).1.2 =
        (ans.getD j 0, r, out.1.2.2) := by
  rw [runWithAnswers_forkProgram] at hj ⊢
  set R := runAns u₁ (bdnRun A u₁ s.1)
    (CoreState.init, List.ofFn fun t => progEntry u₀ v₀ (s.2 t)) ans
  have hfin : finish u₁ v₀ (R.1.1, R.1.2.1) = (some j, (finish u₁ v₀ (R.1.1, R.1.2.1)).2) :=
    Prod.ext hj rfl
  obtain ⟨e, i, he, hlog, hwin, -, hev, hr, ho⟩ := finish_eq_some hfin
  obtain ⟨⟨e', i', he', hh⟩, htab⟩ := runAns_bdnRun_final A u₁ s.1
    (CoreState.init, List.ofFn fun t => progEntry u₀ v₀ (s.2 t)) ans
  obtain ⟨-, hlogI, -⟩ := logInv_runAns u₁ (bdnRun A u₁ s.1)
    (List.ofFn fun t => progEntry u₀ v₀ (s.2 t)) ans
  obtain ⟨w, hq, hw⟩ := hlogI _ _ hlog
  rw [he] at he'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he')
  rw [htab] at hw
  obtain ⟨hn, hm, -, hv⟩ := hwin
  refine ⟨_, w, e.2.2.2.2, R.1.1, hq, rfl, Option.some.inj hw, hn, hm, hr, ?_, ?_⟩
  · rw [← hev, hh]; exact hv
  · rw [ho, Option.some.inj hw]; simp

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
/-- **Extraction from a successful fork** ([BDN2018], proof of Theorem 1): both runs name the
same fork query `(L*, w)` and answer it differently, so `forkExtract` returns the co-CDH solution
by `PairingGroupFamily.bdn_fork_extract_coCdh`. -/
theorem forkExtract_eq_of_mem_support_fork (A : BDNForger P d) (α β : Scalar P d) {K Q : ℕ}
    {first : PMF (A.Coins × (Fin K → Raw P d))} {j : Fin Q}
    {out out' : (Option ℕ × ForkOut P d) × List (ForkQuery P d)}
    (hfork : some (j, out, out') ∈ (Forking.fork first (forkingAlgorithm (H := Scalar P d) 0 Q
      (forkProgram A (α • P.G₀.generator d) (α • P.G₁.generator d)
        (β • P.G₀.generator d)))).support) :
    forkExtract out.1.2 out'.1.2 = (α * β) • P.G₀.generator d := by
  obtain ⟨s, -, h, h', -, hne, rfl, rfl, hpos, hpos', -, query, hq, hq'⟩ := mem_support_fork hfork
  obtain ⟨L, w, r, o, hqL, ho1, ho2, hn, hm, hr, hv, hout⟩ := named_data A _ _ _ s _ hpos
  obtain ⟨L', w', r', o', hqL', ho1', ho2', -, -, hr', hv', hout'⟩ := named_data A _ _ _ s _ hpos'
  rw [hq] at hqL
  rw [hq'] at hqL'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((Option.some.inj hqL).symm.trans (Option.some.inj hqL'))
  rw [hout, hout']
  simp only [List.getD_ofFn] at ho2 ho2'
  have key := PairingGroupFamily.bdn_fork_extract_coCdh P d
    (a₁ := fun x _ => o.2.2 x) (a₂ := fun x _ => o'.2.2 x) (L := L) (α := α) (β := β)
    (r₁ := r) (r₂ := r') (σ₁ := o.1.2.2) (σ₂ := o'.1.2.2) hn hm
    (fun x _ hx => by simp only [ho2, ho2', Function.update_of_ne hx])
    (by simpa [ho2, ho2'] using hne) hr hr' (by simpa [smul_smul] using hv)
    (by simpa [smul_smul] using hv')
  simpa [forkExtract, ho2, ho2'] using key

/-! #### Forking bound against the co-CDH experiment -/

/-- The forking program on the joint coins `(α, β, forger coins, raw tape)`: with `β = 0` it asks
one dummy query and names it; otherwise it is the reduction's program on `(α • g₀, α • g₁,
β • g₀)`. -/
@[expose] def progS (A : BDNForger P d) {K : ℕ}
    (s : Scalar P d × Scalar P d × A.Coins × (Fin K → Raw P d)) :
    OracleComp (ForkSpec P d) (Option ℕ × ForkOut P d) :=
  if s.2.1 = 0 then
    (fun _ => (some 0, (0, 0, 0))) <$> OracleComp.query (spec := ForkSpec P d) ([], 0)
  else forkProgram A (s.1 • P.G₀.generator d) (s.1 • P.G₁.generator d)
    (s.2.1 • P.G₀.generator d) (s.2.2.1, s.2.2.2)

variable (P d) in
/-- The forger's coins and the raw tape. -/
@[expose] noncomputable def firstIn (A : BDNForger P d) (K : ℕ) (coin : PMF Bool) :
    PMF (A.Coins × (Fin K → Raw P d)) :=
  A.coins.bind fun c => (PMF.iid (rawSrc P d coin) K).map fun x => (c, x)

variable (P d) in
/-- The joint coins of the forking lemma application. -/
@[expose] noncomputable def firstS (A : BDNForger P d) (K : ℕ) (coin : PMF Bool) :
    PMF (Scalar P d × Scalar P d × A.Coins × (Fin K → Raw P d)) :=
  (PMF.uniformOfFintype (Scalar P d)).bind fun α => (PMF.uniformOfFintype (Scalar P d)).bind
    fun β => (firstIn P d A K coin).map fun cx => (α, β, cx.1, cx.2)

omit [Fintype (P.G₀.Carrier d)] in
theorem fork_firstS (A : BDNForger P d) (K Q : ℕ) (coin : PMF Bool) :
    Forking.fork (firstS P d A K coin) (forkingAlgorithm (H := Scalar P d) 0 Q (progS A)) =
      (PMF.uniformOfFintype (Scalar P d)).bind fun α =>
        (PMF.uniformOfFintype (Scalar P d)).bind fun β =>
          Forking.fork (firstIn P d A K coin) (forkingAlgorithm (H := Scalar P d) 0 Q
            (fun cx => progS A (α, β, cx.1, cx.2))) := by
  simp only [Forking.fork, firstS, Probability.PMF.monad_bind_eq_bind, PMF.bind_bind,
    PMF.bind_map, Function.comp_def]
  rfl

omit [Fintype (P.G₀.Carrier d)] in
/-- The success probability of forking `progS` is at most that of the co-CDH reduction. -/
theorem fork_le_bdnCoCdhGame (A : BDNForger P d) (K Q : ℕ) (coin : PMF Bool) :
    (Forking.fork (firstS P d A K coin) (forkingAlgorithm (H := Scalar P d) 0 Q
      (progS A))).map Option.isSome true ≤ bdnCoCdhGame P d A K Q coin true := by
  rw [fork_firstS]
  simp only [bdnCoCdhGame, Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure, PMF.map_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun α _ => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun β _ => ?_
  by_cases hβ : β = 0
  · subst hβ
    refine le_trans (PMF.coe_le_one _ true) (le_of_eq ?_)
    simp [bdnForkCoCDHReduction]
  · have hv : β • P.G₀.generator d ≠ 0 := fun h0 =>
      hβ (P.G₀.smul_generator_injective d (h0.trans (zero_smul _ _).symm))
    have hprog : (fun cx : A.Coins × (Fin K → Raw P d) => progS A (α, β, cx.1, cx.2)) =
        forkProgram A (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) := by
      funext cx
      simp [progS, hβ]
    rw [hprog]
    simp only [bdnForkCoCDHReduction, hv, ↓reduceIte, PMF.bind_map, Function.comp_def]
    rw [← PMF.bind_pure_comp]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun r hr => ?_
    rcases r with _ | ⟨j, out, out'⟩
    · simp
    · have := forkExtract_eq_of_mem_support_fork A α β (first := firstIn P d A K coin) hr
      simp [this]

/-! #### The ideal simulation is the EUF-CMA game -/

variable (P d) in
/-- A uniform `H₀` value and uniform weights. -/
@[expose] noncomputable def unifPair : PMF (P.G₀.Carrier d × Wt P d) :=
  (PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun h =>
    (PMF.uniformOfFintype (Wt P d)).map fun w => (h, w)

/-- The ideal tape of `H₀` values and weights. -/
@[expose] def idealTape (α : Scalar P d) {K : ℕ} (hw : Fin K → P.G₀.Carrier d × Wt P d) :
    List (Entry P d) :=
  List.ofFn fun t => idealEntry α (hw t).1 (hw t).2

/-- Uniform fork answers as queries come, counted. -/
noncomputable abbrev cu : (q : ForkQuery P d) → StateT ℕ PMF (ForkSpec P d q) :=
  countingUniform (Query := ForkQuery P d) (H := Scalar P d)

/-- One simulated call with a lazily drawn sample `v` and lazily drawn uniform fork answers. -/
@[expose] noncomputable def countStep (pk : P.G₁.Carrier d) (v : Entry P d) (q : BDNQuery P d) :
    StateT (CoreState P d × ℕ) PMF (BDNSpec P d q) := fun s =>
  (fun r : (BDNSpec P d q × CoreState P d) × ℕ => (r.1.1, (r.1.2, r.2))) <$>
    (interpret cu ((coreStep pk v q).run s.1)).run s.2

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem countingUniform_run_hdl {β : Type} (pk : P.G₁.Carrier d)
    (prog : OracleComp (BDNSpec P d) β) (st : CoreState P d) (tape : List (Entry P d)) :
    (interpret cu ((interpret (hdl pk) prog).run (st, tape))).run 0 =
      ((interpret (withSampleList defaultEntry (countStep pk)) prog).run ((st, 0), tape)).map
        fun r => ((r.1, (r.2.1.1, r.2.2)), r.2.1.2) := by
  rw [run_interpret_run_interpret]
  have h := run_interpret_map_state
    (fun q (state : (CoreState P d × List (Entry P d)) × ℕ) =>
      (fun x : (BDNSpec P d q × CoreState P d × List (Entry P d)) × ℕ =>
        (x.1.1, x.1.2, x.2)) <$> (interpret cu ((hdl pk q).run state.1)).run state.2)
    (withSampleList defaultEntry (countStep pk))
    (fun s => ((s.1.1, s.2), s.1.2)) (fun q s => by
      rcases s with ⟨⟨st, t⟩, n⟩
      simp only [hdl_run, withSampleList, countStep, interpret_map, StateT.run_map,
        PMF.monad_map_eq_map, PMF.map_comp]
      rfl) prog ((st, tape), 0)
  rw [show ((st, 0), tape) = (fun s : (CoreState P d × List (Entry P d)) × ℕ =>
    ((s.1.1, s.2), s.1.2)) ((st, tape), 0) from rfl, ← h, PMF.map_comp, PMF.monad_map_eq_map]
  rfl

/-- The game state represented by a simulator state. -/
@[expose] def represent (s : CoreState P d × ℕ) : GameState P d :=
  (s.1.tab₀.map fun x => (x.1, x.2.1.1), s.1.tab₁, s.1.signed)

/-- Ideal `H₀` rows sign honestly with `α`. -/
@[expose] def IdealRows (α : Scalar P d) (s : CoreState P d × ℕ) : Prop :=
  ∀ x ∈ s.1.tab₀, x.2.1.2.1 = α • x.2.1.1

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem lookup_instBEq {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (k : α)
    (l : List (α × β)) : @List.lookup α β instBEqOfDecidableEq k l = l.lookup k := by
  rw [lawful_beq_subsingleton (instBEqOfDecidableEq) ‹BEq α›]

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem stateT_pure_apply {σ α : Type} (x : α) (s : σ) :
    (pure x : StateT σ PMF α) s = PMF.pure (x, s) := rfl

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem oracle_apply_some {Q D : Type} [DecidableEq Q] [Fintype D] [Nonempty D] {q : Q}
    {cache : List (Q × D)} {c : D} (h : @List.lookup _ _ instBEqOfDecidableEq q cache = some c) :
    ROMSignature.oracle D q cache = PMF.pure (c, cache) :=
  ROMSignature.run_oracle_of_lookup_eq_some h

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem oracle_apply_none {Q D : Type} [DecidableEq Q] [Fintype D] [Nonempty D] {q : Q}
    {cache : List (Q × D)} (h : @List.lookup _ _ instBEqOfDecidableEq q cache = none) :
    ROMSignature.oracle D q cache =
      (PMF.uniformOfFintype D).bind fun c => PMF.pure (c, (q, c) :: cache) :=
  ROMSignature.run_oracle_of_lookup_eq_none h

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem stateT_map_apply {σ α β : Type} (f : α → β) (x : StateT σ PMF α) (s : σ) :
    (f <$> x) s = (x s).map fun r => (f r.1, r.2) := by
  change (StateT.run (f <$> x) s) = _
  rw [StateT.run_map, PMF.monad_map_eq_map]
  rfl

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem lookup_represent (s : CoreState P d × ℕ) (m : List Bool) :
    @List.lookup _ _ instBEqOfDecidableEq m (represent s).1 =
      (s.1.tab₀.lookup m).map fun p => p.1.1 := by
  rw [lookup_instBEq]
  exact List.lookup_map_snd s.1.tab₀ (fun p : Entry P d × ℕ => p.1.1) m

omit [Fintype (P.G₀.Carrier d)] in
/-- Uniform weights with a uniformly resampled coordinate are uniform. -/
theorem uniform_update_bind {γ : Type} (pk : P.G₁.Carrier d) (f : Wt P d → PMF γ) :
    ((PMF.uniformOfFintype (Wt P d)).bind fun w => (PMF.uniformOfFintype (Scalar P d)).bind
      fun a => f (Function.update w pk a)) = (PMF.uniformOfFintype (Wt P d)).bind f := by
  let e : Wt P d × Scalar P d ≃ Wt P d × Scalar P d :=
    { toFun := fun x => (Function.update x.1 pk x.2, x.1 pk)
      invFun := fun x => (Function.update x.1 pk x.2, x.1 pk)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  exact Cslib.Probability.PMF.uniformOfFintype_bind_bind_fst_equiv e f

/-- The ideal lazy simulator's calls. -/
@[expose] noncomputable def lazyStep (pk : P.G₁.Carrier d) (α : Scalar P d) (q : BDNQuery P d) :
    StateT (CoreState P d × ℕ) PMF (BDNSpec P d q) := fun s =>
  ((unifPair P d).map fun hw => idealEntry α hw.1 hw.2).bind fun v => countStep pk v q s

theorem lazyStep_represent (α : Scalar P d) (q : BDNQuery P d) (s : CoreState P d × ℕ)
    (hs : IdealRows α s) :
    (lazyStep (α • P.G₁.generator d) α q s).map (fun r => (r.1, represent r.2)) =
      gameHandler α q (represent s) := by
  have hconst : ∀ {γ : Type} (x : γ), ((unifPair P d).map fun hw => idealEntry α hw.1 hw.2).bind
      (fun _ => PMF.pure x) = PMF.pure x := fun x => PMF.bind_const _ _
  rcases q with m | m | L
  · simp only [lazyStep, countStep, coreStep, StateT.run, interpret_pure, stateT_pure_apply,
      PMF.monad_pure_eq_pure, PMF.monad_map_eq_map, PMF.pure_map, gameHandler,
      PMF.monad_bind_eq_bind, PMF.map_bind]
    cases hl : s.1.tab₀.lookup m with
    | some e =>
      have hr : @List.lookup _ _ instBEqOfDecidableEq m (represent s).1 = some e.1.1 := by
        rw [lookup_represent, hl]; rfl
      rw [oracle_apply_some hr, PMF.pure_bind]
      simp only [entryOf, insert₀, hl, Option.getD_some]
      rw [hconst]
      have he : e.1.2.1 = α • e.1.1 := hs _ (mem_of_lookup hl)
      simp [represent, he]
    | none =>
      have hr : @List.lookup _ _ instBEqOfDecidableEq m (represent s).1 = none := by
        rw [lookup_represent, hl]; rfl
      rw [oracle_apply_none hr]
      simp only [entryOf, insert₀, hl, Option.getD_none, unifPair, PMF.bind_map,
        PMF.map_bind, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
      refine congrArg _ (funext fun h => ?_)
      simp [represent, idealEntry, PMF.bind_const]
  · simp only [lazyStep, countStep, coreStep, StateT.run, interpret_pure, stateT_pure_apply,
      PMF.monad_pure_eq_pure, PMF.monad_map_eq_map, PMF.pure_map, gameHandler,
      PMF.monad_bind_eq_bind, PMF.map_bind]
    cases hl : s.1.tab₀.lookup m with
    | some e =>
      have hr : @List.lookup _ _ instBEqOfDecidableEq m (represent s).1 = some e.1.1 := by
        rw [lookup_represent, hl]; rfl
      rw [oracle_apply_some hr, PMF.pure_bind]
      simp only [entryOf, insert₀, hl, Option.getD_some]
      rw [hconst]
      simp [represent]
    | none =>
      have hr : @List.lookup _ _ instBEqOfDecidableEq m (represent s).1 = none := by
        rw [lookup_represent, hl]; rfl
      rw [oracle_apply_none hr]
      simp only [entryOf, insert₀, hl, Option.getD_none, unifPair, PMF.bind_map,
        PMF.map_bind, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
      refine congrArg _ (funext fun h => ?_)
      simp [represent, idealEntry, PMF.bind_const]
  · simp only [lazyStep, countStep, coreStep, StateT.run, gameHandler,
      PMF.monad_bind_eq_bind, PMF.monad_map_eq_map, PMF.monad_pure_eq_pure]
    cases hl : s.1.tab₁.lookup L with
    | some w =>
      have hr : @List.lookup _ _ instBEqOfDecidableEq L (represent s).2.1 = some w := by
        rw [lookup_instBEq]; exact hl
      rw [oracle_apply_some hr, PMF.pure_bind]
      simp only [interpret_pure, stateT_pure_apply, PMF.pure_map]
      rw [hconst]
      simp [represent]
    | none =>
      have hr : @List.lookup _ _ instBEqOfDecidableEq L (represent s).2.1 = none := by
        rw [lookup_instBEq]; exact hl
      rw [oracle_apply_none hr]
      by_cases hpk : α • P.G₁.generator d ∈ L
      · simp only [hpk, ↓reduceIte, interpret_map, interpret_query, unifPair, PMF.bind_map,
          PMF.map_bind, PMF.bind_bind, Function.comp_def, PMF.pure_bind, idealEntry]
        rw [PMF.bind_const]
        conv_rhs => rw [← uniform_update_bind (α • P.G₁.generator d)]
        refine congrArg _ (funext fun w => ?_)
        simp [stateT_map_apply, cu, countingUniform, Function.comp_def, represent, PMF.map]
      · simp only [hpk, ↓reduceIte, interpret_pure, stateT_pure_apply,
          PMF.pure_map, unifPair, PMF.bind_map, PMF.map_bind, PMF.bind_bind, Function.comp_def,
          PMF.pure_bind, idealEntry]
        rw [PMF.bind_const]
        simp [represent]

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem mem_insert₀_iff {st : CoreState P d} {m : List Bool} {v : Entry P d}
    {x : List Bool × (Entry P d × ℕ)} (hx : x ∈ insert₀ st m v) :
    x ∈ st.tab₀ ∨ x = (m, (v, st.count)) := by
  unfold insert₀ at hx
  split at hx
  · exact Or.inl hx
  · rcases List.mem_cons.mp hx with h | h
    · exact Or.inr h
    · exact Or.inl h

theorem idealRows_preserve (pk : P.G₁.Carrier d) (α : Scalar P d) (q : BDNQuery P d)
    (s : CoreState P d × ℕ) (hs : IdealRows α s) (a : BDNSpec P d q) (s' : CoreState P d × ℕ)
    (h : (a, s') ∈ (lazyStep pk α q s).support) : IdealRows α s' := by
  simp only [lazyStep, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at h
  obtain ⟨v, ⟨hw, -, rfl⟩, hv⟩ := h
  have hrow : ∀ m, ∀ x ∈ insert₀ s.1 m (idealEntry α hw.1 hw.2), x.2.1.2.1 = α • x.2.1.1 := by
    intro m x hx
    rcases mem_insert₀_iff hx with hx | rfl
    · exact hs x hx
    · rfl
  rcases q with m | m | L
  · simp only [countStep, coreStep, StateT.run, interpret_pure, stateT_pure_apply,
      PMF.monad_map_eq_map, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨-, rfl⟩ := Prod.mk.inj hv
    exact hrow m
  · simp only [countStep, coreStep, StateT.run, interpret_pure, stateT_pure_apply,
      PMF.monad_map_eq_map, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨-, rfl⟩ := Prod.mk.inj hv
    exact hrow m
  · simp only [countStep, coreStep, StateT.run] at hv
    split at hv
    · simp only [interpret_pure, stateT_pure_apply, PMF.monad_map_eq_map, PMF.pure_map,
        PMF.support_pure, Set.mem_singleton_iff] at hv
      obtain ⟨-, rfl⟩ := Prod.mk.inj hv
      exact hs
    · split_ifs at hv
      · simp only [interpret_map, interpret_query, stateT_map_apply, cu, countingUniform,
          PMF.monad_map_eq_map, PMF.map_comp, PMF.support_map, Set.mem_image,
          Function.comp_def] at hv
        obtain ⟨_, -, hx⟩ := hv
        obtain ⟨-, rfl⟩ := Prod.mk.inj hx
        exact hs
      · simp only [interpret_pure, stateT_pure_apply, PMF.monad_map_eq_map, PMF.pure_map,
          PMF.support_pure, Set.mem_singleton_iff] at hv
        obtain ⟨-, rfl⟩ := Prod.mk.inj hv
        exact hs

/-- **The ideal simulation has the law of the EUF-CMA game**: with a uniform ideal tape of `H₀`
values and weights, and uniform fork answers, the ideal run wins exactly as the game does. -/
theorem ideal_eq_game (α : Scalar P d) (A : BDNForger P d) (c : A.Coins) {K : ℕ}
    (hK : (bdnRun A (α • P.G₁.generator d) c).IsQueryBounded K) :
    (PMF.iid (unifPair P d) K).bind (fun hw => ((interpret cu ((interpret
        (hdl (α • P.G₁.generator d)) (bdnRun A (α • P.G₁.generator d) c)).run
          (CoreState.init, idealTape α hw))).run 0).map
        fun r => decide (Wins (α • P.G₁.generator d) r.1.1 r.1.2.1.signed)) =
      ((interpret (gameHandler α) (bdnRun A (α • P.G₁.generator d) c)).run ([], [], [])).map
        fun res => decide (Wins (α • P.G₁.generator d) res.1 res.2.2.2) := by
  set pk := α • P.G₁.generator d
  have hpre := hK.run_interpret_presample ((unifPair P d).map fun hw => idealEntry α hw.1 hw.2)
    defaultEntry (countStep pk) (CoreState.init, 0)
  have hsim := run_interpret_map_state_of_invariant (lazyStep pk α) (gameHandler α) represent
    (IdealRows α) (fun q s hs a s' h => idealRows_preserve pk α q s hs a s' h)
    (fun q s hs => lazyStep_represent α q s hs) (bdnRun A pk c) (CoreState.init, 0)
    (fun x hx => by simp [CoreState.init] at hx)
  simp only [countingUniform_run_hdl, PMF.map_comp, idealTape]
  rw [PMF.iid_map, PMF.bind_map, PMF.bind_map] at hpre
  have hcomp : ∀ X : PMF (RunOutput P d × (CoreState P d × ℕ) × List (Entry P d)),
      PMF.map ((fun r : (RunOutput P d × CoreState P d × List (Entry P d)) × ℕ =>
        decide (Wins pk r.1.1 r.1.2.1.signed)) ∘ fun r => ((r.1, r.2.1.1, r.2.2), r.2.1.2)) X =
      PMF.map (fun r : RunOutput P d × (CoreState P d × ℕ) => decide (Wins pk r.1 r.2.1.signed))
        (PMF.map (fun x => (x.1, x.2.1)) X) := fun X => by rw [PMF.map_comp]; rfl
  simp only [hcomp]
  rw [← PMF.map_bind]
  change PMF.map _ ((PMF.iid (unifPair P d) K).bind (((fun values => PMF.map
    (fun x => match x with | (result, next, _) => (result, next))
    ((interpret (withSampleList defaultEntry (countStep pk)) (bdnRun A pk c)).run
      ((CoreState.init, 0), values))) ∘ List.ofFn) ∘ fun v i => idealEntry α (v i).1 (v i).2)) = _
  rw [hpre]
  change _ = PMF.map _
    ((interpret (gameHandler α) (bdnRun A pk c)).run (represent (CoreState.init, 0)))
  rw [← hsim, PMF.map_comp]
  rfl
end BDN

end PaperLib.InformationTheory.Cryptography.AggregateSignature
