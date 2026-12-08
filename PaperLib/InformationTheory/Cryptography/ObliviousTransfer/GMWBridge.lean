/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridGame
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridProg
public import CslibFrontier.Crypto.Protocols.MPC.DDHOT.Simulators
public import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.DDHProb
public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.BCR

import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Data.ZMod.Basic

/-!
# End-to-End GMW Bridge from 1-out-of-2 OT and DDH-OT

This module bridges the Brassard–Crépeau–Robert (1986) reduction
(`PaperLib.InformationTheory.Cryptography.ObliviousTransfer.BCR`) to the Goldreich–Micali–Wigderson
(1987) multi-party Boolean circuit evaluation protocol and plain-model Decisional Diffie–Hellman
(DDH) oblivious transfer (Naor–Pinkas 2001):

1. **Domain-embedding OT reduction** (`mappedOT`, `bitToGroup`, `groupToBit`, `bitOTOfGroupOT`):
   reduces `otSpec M` to one call to `otSpec G` along any split injection `enc : M → G`,
   specializing to `Bool ↪ G` (`false ↦ 0, true ↦ g` for `g ≠ 0`).
2. **Proper-coalition composition & static round coalition tracking**
   (`PerfectSemiHonestPrivateProper.compose`, `oracleRounds_compose_const`,
   `nthOracleSubCoalition`, `mem_support_roundEnv_coalition_eq`): composes proper-coalition outer
   protocols with all-coalition subprotocols and statically determines each OT round's 2-party
   sub-coalition `J ⊆ Fin 2`.
3. **$\mathrm{OT}_1^2$-hybrid and group-OT-hybrid GMW** (`gmwOT12Protocol`,
   `gmwOT12RandomizedProtocol`, `gmwGroupOTProtocol`, `gmwGroupOTRandomizedProtocol`): exact
   perfect semi-honest privacy for deterministic (all `I`) and randomized (`I ≠ Finset.univ`)
   Boolean circuits.
4. **All-4-coalitions DDH-OT simulator dispatchers** (`ddhOTSimAll`, `ddhOTProbSimAll`).
5. **Plain-model fixed-group DDH-GMW** (`gmwDDHOTProtocol`, `gmwDDHOTRandomizedProtocol`,
   `gmwDDHOTHybridDistinguisher`): per-round bounds and exact single uniform-hop hybrid reduction
   (`semiHonestAdvantage = R * ddhAdv`).
6. **Plain-model fair-coin `PrimeOrderGroupFamily` DDH-GMW** (`gmwDDHOTProbProtocol`,
   `gmwDDHOTProbRandomizedProtocol`): concrete setup-averaged DDH + statistical bounds
   (`2 / 2 ^ nSec` per sender round, `14 / 2 ^ nSec` per receiver round), asymptotic `F.DDH` and
   `Negligible` corollaries, and unconditional zero-receiver-round corollaries.

## Scope and modeling boundaries

The concrete black-box reductions (`semiHonestAdvantage_gmwDDHOT_eq_mul_ddhAdvantage`,
`semiHonestAdvantage_gmwDDHOTRandomized_eq_mul_ddhAdvantage`, `advantage_gmwDDHOTProb_le`, and
`advantage_gmwDDHOTProbRandomized_le`) hold unconditionally for arbitrary distinguishers `D`. The
asymptotic `PrimeOrderGroupFamily.DDH` corollaries (`negligible_advantage_gmwDDHOTProb_of_ddh`,
`negligible_advantage_gmwDDHOTProbRandomized_of_ddh`) take
`PrimeOrderGroupFamily.DDHDistinguisher.IsPPT` on each receiver-corrupted round's reduced DDH
distinguisher without bundling PPT simulator certificates, mirroring upstream
`CslibFrontier.Crypto.Protocols.MPC.MaskedOT.DDHProb`.

## References

* G. Brassard, C. Crépeau, and J.-M. Robert, *Information Theoretic Reductions Among Disclosure
  Problems*, FOCS 1986, IEEE, pp. 168–173.
* O. Goldreich, S. Micali, and A. Wigderson, *How to Play Any Mental Game*, STOC '87, ACM, 1987,
  pp. 218–229.
* M. Naor and B. Pinkas, *Efficient Oblivious Transfer Protocols*, SODA '01, SIAM, 2001,
  pp. 448–457.
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, 2023,
  Section 23.5.7 (Figure 23.17, Theorem 23.7), for the semi-honest DDH oblivious transfer.
* O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University
  Press, 2004, Chapters 7.3 and 7.5.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousTransfer

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.Circuits
open Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

private theorem pmf_bind_congr_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b; simp only [PMF.bind_apply]; refine tsum_congr fun a => ?_
  by_cases ha : p a = 0 <;> [simp [ha]; rw [h a ((PMF.mem_support_iff p a).mpr ha)]]

private theorem pmf_map_const {α β : Type} (p : PMF α) (b : β) :
    p.map (fun _ => b) = PMF.pure b := by
  rw [PMF.map, show PMF.pure ∘ (fun _ : α => b) = fun _ => PMF.pure b from rfl, PMF.bind_const]

/-- Distinguisher type for a protocol `P` and static coalition `I`. -/
abbrev ProtocolDistinguisher {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (_ : Protocol m spec sc In Coins Out) (I : Finset (Fin m)) :
    Type :=
  ((i : I) → PartyView In Coins sc i) × ((i : Fin m) → Out i) → ProbComp Bool

/-- Randomized `m`-party Boolean circuit functionality computed by `C` on uniform `coins`-bit
randomness. -/
noncomputable abbrev randomizedCircuitFunctionality (m coins n k : ℕ)
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    Functionality m (fun _ => BitString n) (fun _ => BitString k) :=
  randomizedFunctionality coins fun r x i =>
    Cslib.BitString.block (C.eval Boolean.interpretation
      (Fin.append ((Cslib.BitString.blocksEquiv (α := Bool) (m := m) (k := n)).symm x) r)) i

/-- Setup-averaged distinguishing advantage between ideal and real executions of a family of
protocols `P d` over `setup : PMF Desc`. -/
noncomputable abbrev setupSemiHonestAdvantage {Desc : Type} {m : ℕ} {spec : MultiOracleSpec}
    {sc : Desc → Schedule m spec} {In Coins Out : Desc → Fin m → Type} (setup : PMF Desc)
    (P : (d : Desc) → Protocol m spec (sc d) (In d) (Coins d) (Out d))
    (W : (d : Desc) → MultiOracleWorld spec) (f : (d : Desc) → Functionality m (In d) (Out d))
    (I : Finset (Fin m)) (S : (d : Desc) → CoalitionSimulator (sc d) (In d) (Coins d) (Out d) I)
    (x : (d : Desc) → (i : Fin m) → In d i)
    (D : (d : Desc) → ProtocolDistinguisher (P d) I) : ℝ≥0 :=
  Game.advantage
    (setup.bind fun d =>
      (ProbComp.eval (idealJoint (f d) I (S d) (x d))).bind fun r => ProbComp.eval (D d r))
    (setup.bind fun d => ((P d).realJoint (W d) I (x d)).bind fun r => ProbComp.eval (D d r))

/-- DDH distinguishing advantage of `A` against `F` under setup law `setup` at security parameter
`nSec`. -/
noncomputable abbrev ddhFamilyAdvantage (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (A : F.DDHDistinguisher) (nSec : ℕ) : ℝ≥0 :=
  Game.advantage (F.ddhRealGame setup A nSec) (F.ddhRandomGame setup A nSec)

/-! ### Section 1: Domain-Embedding Oblivious Transfer Reduction -/

/-- Query map for `mappedOT enc dec`: sender applies `enc` to both messages, receiver forwards its
choice bit unchanged. -/
@[expose] def mappedOTQuery {M G : Type} (enc : M → G) (_ : Fin 1) (s : Fin 2) :
    OTIn M s × Unit → OTIn G s :=
  Fin.cases (motive := fun s => OTIn M s × Unit → OTIn G s)
    (fun st => (enc st.1.1, enc st.1.2)) (fun _ st => st.1) s

/-- Output map for `mappedOT enc dec`: sender outputs `()`, receiver applies `dec` to its single
`otSpec G` answer. -/
@[expose] def mappedOTOutput {M G : Type} (dec : G → M) (s : Fin 2) :
    OTIn M s × Unit → (Fin 1 → OTOut G s) → OTOut M s :=
  Fin.cases (motive := fun s => OTIn M s × Unit → (Fin 1 → OTOut G s) → OTOut M s)
    (fun _ _ => ()) (fun _ _ ans => dec (ans 0)) s

/-- Domain-embedding reduction realizing `otFunctionality M` from one call to `otSpec G`, with zero
coins and zero extra messages. -/
@[expose] def mappedOT {M G : Type} (enc : M → G) (dec : G → M) :
    Protocol 2 (otSpec G) (seqBatchOTSchedule 1 G) (OTIn M) (fun _ => Unit) (OTOut M) where
  sampleCoins _ := pure ()
  steps := seqOTSteps 1 (mappedOTQuery enc) (mappedOTOutput dec)

/-- Map party `i`'s ideal `OTOut M i` value into its `OTOut G i` oracle answer. -/
@[expose] def mappedOTOutEnc {M G : Type} (enc : M → G) :
    (i : Fin 2) → OTOut M i → OTOut G i :=
  Fin.cases (motive := fun i => OTOut M i → OTOut G i) (fun _ => ()) (fun _ y => enc y)

/-- Uniform all-coalition simulator for `mappedOT enc dec`. -/
@[expose] def mappedOTSim {M G : Type} (enc : M → G) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule 1 G) (OTIn M) (fun _ => Unit) (OTOut M) I :=
  fun xI yI => pure fun i =>
    ⟨xI i, (), seqOTReceived 1 i.1 fun _ => mappedOTOutEnc enc i.1 (yI i)⟩

private theorem otOutputs_mappedOTQuery {M G : Type} (enc : M → G)
    (x : (i : Fin 2) → OTIn M i) (i : Fin 2) :
    otOutputs (fun s => mappedOTQuery enc 0 s (x s, ())) i =
      mappedOTOutEnc enc i (otOutputs x i) := by
  fin_cases i
  · rfl
  · let b : Bool := x 1
    change (if b then enc (x 0).2 else enc (x 0).1) = enc (if b then (x 0).2 else (x 0).1)
    cases b <;> rfl

/-- Exact execution law of `mappedOT enc dec` in `otWorld G` when `dec` is a left inverse of
`enc`. -/
theorem evalWith_mappedOT {M G : Type} (enc : M → G) (dec : G → M)
    (hinv : Function.LeftInverse dec enc) (x : (i : Fin 2) → OTIn M i) :
    (mappedOT enc dec).evalWith (otWorld G) x =
      PMF.pure
        (fun i => ⟨x i, (), seqOTReceived 1 i fun _ => mappedOTOutEnc enc i (otOutputs x i)⟩,
          otOutputs x) := by
  rw [Protocol.evalWith_eq]
  have hpi : ProbComp.eval (OracleComp.pi (mappedOT enc dec).sampleCoins) =
      PMF.pure (fun _ : Fin 2 => ()) := by
    simp only [mappedOT, ProbComp.eval_pi]; ext c
    obtain rfl : c = fun _ : Fin 2 => () := funext fun i => by cases c i; rfl
    simp [PMF.pi_apply]
  rw [hpi, PMF.pure_bind]; dsimp only [mappedOT]
  rw [evalWith_seqOTSteps, PMF.pure_map]; congr 1; refine Prod.ext ?_ ?_
  · funext i; simp only [PartyView.mk.injEq, true_and]
    congr 1; funext j; fin_cases j; exact otOutputs_mappedOTQuery enc x i
  · funext i; dsimp only [Protocol.outputOfView]; rw [outputAt_seqOTSteps]
    fin_cases i
    · rfl
    · change dec (otOutputs (fun s => mappedOTQuery enc 0 s (x s, ())) 1) = otOutputs x 1
      rw [otOutputs_mappedOTQuery enc x 1]; exact hinv (otOutputs x 1)

/-- **Perfect semi-honest privacy of `mappedOT enc dec`** for any split injection `enc : M → G`
with left inverse `dec : G → M`. -/
theorem perfectSemiHonestPrivate_mappedOT {M G : Type} (enc : M → G) (dec : G → M)
    (hinv : Function.LeftInverse dec enc) :
    PerfectSemiHonestPrivate (mappedOT enc dec) (otWorld G) (otFunctionality M)
      (mappedOTSim enc) := by
  intro I x; rw [eval_idealJoint, Protocol.realJoint, evalWith_mappedOT enc dec hinv x]
  simp [otFunctionality, Functionality.ofDeterministic, mappedOTSim, PMF.pure_map]; rfl

/-- Embed a Boolean bit into a type with `0` by `false ↦ 0` and `true ↦ g`. -/
@[expose] def bitToGroup {G : Type} [Zero G] (g : G) (b : Bool) : G := if b then g else 0

/-- Decode a group element back to a Boolean bit by testing equality with `g`. -/
@[expose] def groupToBit {G : Type} [DecidableEq G] (g : G) (y : G) : Bool := decide (y = g)

/-- Whenever `g ≠ 0`, `groupToBit g` is a left inverse of `bitToGroup g`. -/
theorem groupToBit_leftInverse {G : Type} [Zero G] [DecidableEq G] {g : G} (hg : g ≠ 0) :
    Function.LeftInverse (groupToBit g) (bitToGroup g) := by
  intro b; cases b <;> simp [bitToGroup, groupToBit, hg.symm]

/-- 1-out-of-2 bit OT realized from a single call to `otSpec G` via `bitToGroup g` / `groupToBit
g`. -/
@[expose] def bitOTOfGroupOT {G : Type} [Zero G] [DecidableEq G] (g : G) :
    Protocol 2 (otSpec G) (seqBatchOTSchedule 1 G) (OTIn Bool) (fun _ => Unit) (OTOut Bool) :=
  mappedOT (bitToGroup g) (groupToBit g)

/-- All-coalition simulator for `bitOTOfGroupOT g`. -/
@[expose] def bitOTOfGroupOTSim {G : Type} [Zero G] (g : G) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule 1 G) (OTIn Bool) (fun _ => Unit) (OTOut Bool) I :=
  mappedOTSim (bitToGroup g) I

/-- Whenever `g ≠ 0`, `bitOTOfGroupOT g` perfectly computes `otWorld Bool ()` in `otWorld G`. -/
theorem perfectSemiHonestPrivate_bitOTOfGroupOT {G : Type} [Zero G] [DecidableEq G] {g : G}
    (hg : g ≠ 0) :
    PerfectSemiHonestPrivate (bitOTOfGroupOT g) (otWorld G) (otWorld Bool ())
      (bitOTOfGroupOTSim g) :=
  perfectSemiHonestPrivate_mappedOT (bitToGroup g) (groupToBit g) (groupToBit_leftInverse hg)

/-! ### Section 2: Proper-Coalition Composition and Static Round Coalition Tracking -/

/-- Composing a proper-coalition perfectly private outer protocol `P` with all-coalition perfectly
private subprotocols `Sub` yields a proper-coalition perfectly private composed protocol. -/
theorem PerfectSemiHonestPrivateProper.compose {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {In Coins₁ Out : Fin m → Type} {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    {P : Protocol m spec₁ sc₁ In Coins₁ Out} {W₁ : MultiOracleWorld spec₁}
    {W₂ : MultiOracleWorld spec₂} {f : Functionality m In Out}
    {S₁ : (I : Finset (Fin m)) → CoalitionSimulator sc₁ In Coins₁ Out I}
    {Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op)}
    {S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J}
    (hP : PerfectSemiHonestPrivateProper P W₁ f S₁)
    (hSub : ∀ op, PerfectSemiHonestPrivate (Sub op) W₂ (W₁ op) (S₂ op)) :
    PerfectSemiHonestPrivateProper (P.compose Sub) W₂ f (fun I => composeSim P (S₁ I) S₂) := by
  intro I hI x; rw [Protocol.realJoint_compose hSub I x, ← hP I hI x]
  simp [idealJoint, composeSim, PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- Proper-coalition perfect semi-honest privacy gives zero distinguishing advantage for every
proper coalition `I ≠ Finset.univ`. -/
theorem PerfectSemiHonestPrivateProper.semiHonestAdvantage_eq_zero {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type} {proto : Protocol m spec sc In Coins Out}
    {W : MultiOracleWorld spec} {f : Functionality m In Out}
    {S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I}
    (h : PerfectSemiHonestPrivateProper proto W f S) {I : Finset (Fin m)} (hI : I ≠ Finset.univ)
    (x : (i : Fin m) → In i) (D : ProtocolDistinguisher proto I) :
    semiHonestAdvantage proto W f I (S I) x D = 0 :=
  (semiHonestAdvantage_eq_zero_iff proto W f I (S I) x).mpr (h I hI x) D

/-- `Schedule.oracleRounds` distributes over schedule concatenation. -/
theorem oracleRounds_append {m : ℕ} {spec : MultiOracleSpec} (sc₁ sc₂ : Schedule m spec) :
    Schedule.oracleRounds (sc₁ ++ sc₂) = sc₁.oracleRounds + sc₂.oracleRounds := by
  induction sc₁ with
  | nil => simp [Schedule.oracleRounds]
  | cons r _ ih => cases r <;> simp [Schedule.oracleRounds, ih, Nat.add_right_comm]

/-- Lifting a schedule via `Round.embed parties` preserves `Schedule.oracleRounds`. -/
theorem oracleRounds_map_embed {k m : ℕ} {spec : MultiOracleSpec}
    (parties : Fin k ↪ Fin m) (sc : Schedule k spec) :
    Schedule.oracleRounds (sc.map (Round.embed parties)) = sc.oracleRounds := by
  induction sc with
  | nil => rfl
  | cons r _ ih => cases r <;> simp [Round.embed, Schedule.oracleRounds, ih]

/-- Composing a schedule `sc₁` with subschedules `sc₂` each having `c` oracle rounds multiplies
the oracle round count by `c`. -/
theorem oracleRounds_compose_const {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    (sc₁ : Schedule m spec₁) (sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂)
    (c : ℕ) (hc : ∀ op, (sc₂ op).oracleRounds = c) :
    (Schedule.compose sc₂ sc₁).oracleRounds = c * sc₁.oracleRounds := by
  induction sc₁ with
  | nil => simp [Schedule.oracleRounds]
  | cons r _ ih =>
    cases r with
    | message _ _ _ => simpa [Schedule.compose, Schedule.oracleRounds] using ih
    | oracle op _ =>
      rw [Schedule.compose, oracleRounds_append, oracleRounds_map_embed, hc op, ih]
      simp only [Schedule.oracleRounds]; ring

/-- Statically compute the 2-party sub-coalition `subCoalition parties I ⊆ Fin 2` of the `j`-th
oracle round of a schedule `sc : Schedule m (otSpec G)`, or `none` if `sc.oracleRounds ≤ j`. -/
@[expose] def nthOracleSubCoalition {m : ℕ} {G : Type} (I : Finset (Fin m)) :
    Schedule m (otSpec G) → ℕ → Option (Finset (Fin 2))
  | [], _ => none
  | .message _ _ _ :: rest, j => nthOracleSubCoalition I rest j
  | .oracle _ parties :: _, 0 => some (subCoalition parties I)
  | .oracle _ _ :: rest, j + 1 => nthOracleSubCoalition I rest j

/-- `nthOracleSubCoalition I sc j` is `some _` if and only if `j < sc.oracleRounds`. -/
theorem nthOracleSubCoalition_isSome_iff {m : ℕ} {G : Type} (I : Finset (Fin m))
    (sc : Schedule m (otSpec G)) (j : ℕ) :
    (nthOracleSubCoalition I sc j).isSome ↔ j < sc.oracleRounds := by
  induction sc generalizing j with
  | nil => simp [nthOracleSubCoalition, Schedule.oracleRounds]
  | cons r _ ih =>
    cases r with
    | message _ _ _ => simpa [nthOracleSubCoalition, Schedule.oracleRounds] using ih j
    | oracle _ _ =>
      cases j with
      | zero => simp [nthOracleSubCoalition, Schedule.oracleRounds]
      | succ j' => simpa [nthOracleSubCoalition, Schedule.oracleRounds] using ih j'

/-- Composing a schedule `sc : Schedule m (otSpec M)` with single-call `seqBatchOTSchedule 1 G`
leaves `nthOracleSubCoalition` unchanged (and independent of `G`). -/
theorem nthOracleSubCoalition_compose_one {m : ℕ} {M G : Type} (I : Finset (Fin m))
    (sc : Schedule m (otSpec M)) (j : ℕ) :
    nthOracleSubCoalition I (Schedule.compose (fun _ => seqBatchOTSchedule 1 G) sc) j =
      nthOracleSubCoalition I sc j := by
  induction sc generalizing j with
  | nil => rfl
  | cons r _ ih =>
    cases r with
    | message _ _ _ => simpa [Schedule.compose, nthOracleSubCoalition] using ih j
    | oracle _ _ =>
      cases j with
      | zero => simp [Schedule.compose, seqBatchOTSchedule, Round.embed, nthOracleSubCoalition,
          subCoalition]
      | succ j' => simpa [Schedule.compose, seqBatchOTSchedule, Round.embed,
          nthOracleSubCoalition] using ih j'

/-- Composing a schedule `sc : Schedule m (otSpec M)` with single-call `seqBatchOTSchedule 1 G`
preserves `Schedule.oracleRounds`. -/
theorem oracleRounds_compose_one {m : ℕ} {M G : Type} (sc : Schedule m (otSpec M)) :
    (Schedule.compose (fun _ => seqBatchOTSchedule 1 G) sc).oracleRounds = sc.oracleRounds := by
  simpa using oracleRounds_compose_const sc (fun _ => seqBatchOTSchedule 1 G) 1
    (fun _ => oracleRounds_seqBatchOTSchedule 1 G)

/-- Every challenge `Sum.inr c` in the support of `Composition.roundEnv` at hop `j` has
`nthOracleSubCoalition I sc₁ j = some c.coalition`. -/
theorem mem_support_roundEnv_coalition_eq {m : ℕ} {G : Type} {spec₂ : MultiOracleSpec}
    {sc₂ : Unit → Schedule 2 spec₂} {Coins₂ : Unit → Fin 2 → Type}
    (W₁ : MultiOracleWorld (otSpec G))
    (S₂ : (op : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ op) (OTIn G) (Coins₂ op) (OTOut G) J)
    (ν : (op : Unit) → (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn G s) →
      PMF (((s : J) → PartyView (OTIn G) (Coins₂ op) (sc₂ op) s) × ((s : Fin 2) → OTOut G s)))
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m (otSpec G)}
    (steps : Steps State Out sc₁) (j : ℕ) (st : (i : Fin m) → State i)
    (D : ((i : I) → Schedule.SubCoins Coins₂ sc₁ i.1 ×
      Schedule.Received (Schedule.compose sc₂ sc₁) i.1) × ((i : Fin m) → Out i) → ProbComp Bool)
    {c : RoundChallenge (spec₁ := otSpec G) sc₂ Coins₂}
    (hc : Sum.inr c ∈ (roundEnv W₁ S₂ ν I steps j st D).support) :
    nthOracleSubCoalition I sc₁ j = some c.coalition := by
  induction steps generalizing j with
  | done _ => simp only [roundEnv, PMF.mem_support_map_iff] at hc; rcases hc with ⟨_, _, h⟩; cases h
  | message _ _ ih => exact ih j _ _ hc
  | oracle _ _ ih =>
    cases j with
    | zero => simp only [roundEnv, PMF.support_pure, Set.mem_singleton_iff, Sum.inr.injEq] at hc
              subst hc; rfl
    | succ j' => simp only [roundEnv, PMF.mem_support_bind_iff] at hc
                 rcases hc with ⟨_, _, hr⟩; exact ih j' _ _ hr

/-- Every challenge `Sum.inr c` in the support of `composeRoundEnv` at hop `j` has
`nthOracleSubCoalition I sc₁ j = some c.coalition`. -/
theorem mem_support_composeRoundEnv_coalition_eq {m : ℕ} {G : Type} {spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m (otSpec G)} {sc₂ : Unit → Schedule 2 spec₂}
    {In Coins₁ Out : Fin m → Type} {Coins₂ : Unit → Fin 2 → Type}
    (P : Protocol m (otSpec G) sc₁ In Coins₁ Out)
    (W₁ : MultiOracleWorld (otSpec G)) (W₂ : MultiOracleWorld spec₂)
    (Sub : (op : Unit) → Protocol 2 spec₂ (sc₂ op) (OTIn G) (Coins₂ op) (OTOut G))
    (S₂ : (op : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ op) (OTIn G) (Coins₂ op) (OTOut G) J)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (D : ProtocolDistinguisher (P.compose Sub) I) (j : ℕ)
    {c : RoundChallenge (spec₁ := otSpec G) sc₂ Coins₂}
    (hc : Sum.inr c ∈ (composeRoundEnv P W₁ W₂ Sub S₂ I x D j).support) :
    nthOracleSubCoalition I sc₁ j = some c.coalition := by
  simp only [composeRoundEnv, PMF.mem_support_bind_iff] at hc; rcases hc with ⟨_, _, hc₁⟩
  exact mem_support_roundEnv_coalition_eq W₁ S₂ _ I P.steps j _ _ hc₁

/-- Oracle round indices `j < sc.oracleRounds` whose sub-coalition is `{1}` (corrupted receiver). -/
@[expose] def receiverOracleRounds {m : ℕ} {G : Type} (I : Finset (Fin m))
    (sc : Schedule m (otSpec G)) : Finset ℕ :=
  (Finset.range sc.oracleRounds).filter fun j => nthOracleSubCoalition I sc j = some {1}

/-- Oracle round indices `j < sc.oracleRounds` whose sub-coalition is `{0}` (corrupted sender). -/
@[expose] def senderOracleRounds {m : ℕ} {G : Type} (I : Finset (Fin m))
    (sc : Schedule m (otSpec G)) : Finset ℕ :=
  (Finset.range sc.oracleRounds).filter fun j => nthOracleSubCoalition I sc j = some {0}

/-- When `I = ∅`, no oracle round has singleton sub-coalition `{s}`. -/
theorem nthOracleSubCoalition_empty_ne_singleton {m : ℕ} {G : Type}
    (sc : Schedule m (otSpec G)) (j : ℕ) (s : Fin 2) :
    nthOracleSubCoalition (∅ : Finset (Fin m)) sc j ≠ some {s} := by
  induction sc generalizing j with
  | nil => simp [nthOracleSubCoalition]
  | cons r _ ih =>
    cases r with
    | message _ _ _ => exact ih j
    | oracle _ parties =>
      cases j with
      | zero =>
        intro h; have hmem : s ∈ subCoalition parties (∅ : Finset (Fin m)) :=
          Option.some.inj h ▸ Finset.mem_singleton_self s
        simp [mem_subCoalition] at hmem
      | succ j' => exact ih j'

/-- For `I = ∅`, `receiverOracleRounds ∅ sc = ∅`. -/
theorem receiverOracleRounds_empty {m : ℕ} {G : Type} (sc : Schedule m (otSpec G)) :
    receiverOracleRounds (∅ : Finset (Fin m)) sc = ∅ := by
  ext j; simp [receiverOracleRounds, nthOracleSubCoalition_empty_ne_singleton]

/-- For `I = ∅`, `senderOracleRounds ∅ sc = ∅`. -/
theorem senderOracleRounds_empty {m : ℕ} {G : Type} (sc : Schedule m (otSpec G)) :
    senderOracleRounds (∅ : Finset (Fin m)) sc = ∅ := by
  ext j; simp [senderOracleRounds, nthOracleSubCoalition_empty_ne_singleton]

/-! ### Section 3: Milestones A & B — $\mathrm{OT}_1^2$-Hybrid and Group-OT-Hybrid GMW -/

/-- Schedule of `gmwOT12Protocol m n k C` in the `otSpec Bool`-hybrid model. -/
abbrev gmwOT12Schedule (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) : Schedule m (otSpec Bool) :=
  Schedule.compose (fun _ => seqBatchOTSchedule 3 Bool)
    (Schedule.compose (fun _ => twoPartyMulSchedule)
      (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C)))

/-- Schedule of `gmwOT12RandomizedProtocol m coins n k C` in the `otSpec Bool`-hybrid model. -/
abbrev gmwOT12RandomizedSchedule (m coins n k : ℕ)
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) : Schedule m (otSpec Bool) :=
  gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))

/-- Schedule of `gmwGroupOTProtocol g m n k C` in the `otSpec G`-hybrid model. -/
abbrev gmwGroupOTSchedule (G : Type) (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) : Schedule m (otSpec G) :=
  Schedule.compose (fun _ => seqBatchOTSchedule 1 G) (gmwOT12Schedule m n k C)

/-- Deterministic `m`-party $\mathrm{OT}_1^2$-hybrid GMW protocol. -/
@[expose] noncomputable def gmwOT12Protocol (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) :=
  (gmwOT14Protocol m n k C).compose (fun _ => bcrOT14Protocol)

/-- Composed coalition simulator for `gmwOT12Protocol m n k C`. -/
@[expose] noncomputable def gmwOT12Sim (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwOT14Protocol m n k C) (gmwOT14Sim m n k C I) (fun _ => bcrOT14Sim)

/-- **Milestone A (deterministic)**: perfect semi-honest privacy of `gmwOT12Protocol` in
`otWorld Bool` against every static coalition `I`. -/
theorem perfectSemiHonestPrivate_gmwOT12 (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    PerfectSemiHonestPrivate (gmwOT12Protocol m n k C) (otWorld Bool)
      (Functionality.ofDeterministic (circuitFunctionality m n k C)) (gmwOT12Sim m n k C) :=
  (perfectSemiHonestPrivate_gmwOT14 m n k C).compose (fun _ => perfectSemiHonestPrivate_bcrOT14)

/-- Randomized `m`-party $\mathrm{OT}_1^2$-hybrid GMW protocol. -/
@[expose] noncomputable def gmwOT12RandomizedProtocol (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :=
  (gmwOT14RandomizedProtocol m coins n k C).compose (fun _ => bcrOT14Protocol)

/-- Composed coalition simulator for `gmwOT12RandomizedProtocol m coins n k C`. -/
@[expose] noncomputable def gmwOT12RandomizedSim (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwOT14RandomizedProtocol m coins n k C)
    (gmwOT14RandomizedSim m coins n k C I) (fun _ => bcrOT14Sim)

/-- **Milestone A (randomized)**: perfect semi-honest privacy of `gmwOT12RandomizedProtocol` in
`otWorld Bool` against every proper static coalition `I ≠ Finset.univ`. -/
theorem perfectSemiHonestPrivateProper_gmwOT12Randomized (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    PerfectSemiHonestPrivateProper (gmwOT12RandomizedProtocol m coins n k C) (otWorld Bool)
      (randomizedCircuitFunctionality m coins n k C) (gmwOT12RandomizedSim m coins n k C) :=
  PerfectSemiHonestPrivateProper.compose
    (perfectSemiHonestPrivateProper_gmwOT14Randomized m coins n k C)
    (fun _ => perfectSemiHonestPrivate_bcrOT14)

/-- Deterministic `m`-party group-OT-hybrid GMW protocol over `G` with distinguished element `g`. -/
@[expose] noncomputable def gmwGroupOTProtocol {G : Type} [Zero G] [DecidableEq G] (g : G)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) :=
  (gmwOT12Protocol m n k C).compose (fun _ => bitOTOfGroupOT g)

/-- Composed coalition simulator for `gmwGroupOTProtocol g m n k C`. -/
@[expose] noncomputable def gmwGroupOTSim {G : Type} [Zero G] (g : G) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwOT12Protocol m n k C) (gmwOT12Sim m n k C I)
    (fun _ => bitOTOfGroupOTSim (G := G) g)

/-- **Milestone B (deterministic)**: whenever `g ≠ 0`, `gmwGroupOTProtocol` is perfectly private
in `otWorld G` against every static coalition `I`. -/
theorem perfectSemiHonestPrivate_gmwGroupOT {G : Type} [Zero G] [DecidableEq G] {g : G}
    (hg : g ≠ 0) (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) :
    PerfectSemiHonestPrivate (gmwGroupOTProtocol g m n k C) (otWorld G)
      (Functionality.ofDeterministic (circuitFunctionality m n k C)) (gmwGroupOTSim g m n k C) :=
  (perfectSemiHonestPrivate_gmwOT12 m n k C).compose
    (fun _ => perfectSemiHonestPrivate_bitOTOfGroupOT hg)

/-- Randomized `m`-party group-OT-hybrid GMW protocol over `G` with distinguished element `g`. -/
@[expose] noncomputable def gmwGroupOTRandomizedProtocol {G : Type} [Zero G] [DecidableEq G]
    (g : G) (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :=
  (gmwOT12RandomizedProtocol m coins n k C).compose (fun _ => bitOTOfGroupOT g)

/-- Composed coalition simulator for `gmwGroupOTRandomizedProtocol g m coins n k C`. -/
@[expose] noncomputable def gmwGroupOTRandomizedSim {G : Type} [Zero G] (g : G) (m coins n k : ℕ)
    [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwOT12RandomizedProtocol m coins n k C)
    (gmwOT12RandomizedSim m coins n k C I) (fun _ => bitOTOfGroupOTSim (G := G) g)

/-- **Milestone B (randomized)**: whenever `g ≠ 0`, `gmwGroupOTRandomizedProtocol` is perfectly
private in `otWorld G` against every proper static coalition `I ≠ Finset.univ`. -/
theorem perfectSemiHonestPrivateProper_gmwGroupOTRandomized {G : Type} [Zero G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    PerfectSemiHonestPrivateProper (gmwGroupOTRandomizedProtocol g m coins n k C) (otWorld G)
      (randomizedCircuitFunctionality m coins n k C) (gmwGroupOTRandomizedSim g m coins n k C) :=
  PerfectSemiHonestPrivateProper.compose
    (perfectSemiHonestPrivateProper_gmwOT12Randomized m coins n k C)
    (fun _ => perfectSemiHonestPrivate_bitOTOfGroupOT hg)

/-! ### Section 4: All-4-Coalitions DDH-OT Simulator Dispatchers -/

/-- Every subset of `Fin 2` is one of `∅`, `{0}`, `{1}`, or `Finset.univ`. -/
theorem fin2_subset_cases (J : Finset (Fin 2)) : J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · left; ext i; fin_cases i <;> simp [h0, h1]

/-- A subset of `Fin 2` different from `{1}`, `{0}`, and `Finset.univ` is `∅`. -/
theorem fin2_eq_empty_of_ne {J : Finset (Fin 2)}
    (h1 : J ≠ {1}) (h0 : J ≠ {0}) (hu : J ≠ Finset.univ) : J = ∅ := by
  rcases fin2_subset_cases J with rfl | rfl | rfl | rfl <;> first | rfl | contradiction

/-- Full-coalition (`Finset.univ`) honest-replay simulator for `ddhOTProtocolWith`. -/
@[expose] noncomputable def ddhOTFullSimWith {G : Type} [AddCommGroup G] {q : ℕ}
    [Module (ZMod q) G] {C₀ C₁ : Type} (g : G) (sample₀ : ProbComp C₀) (sample₁ : ProbComp C₁)
    (proj₀ : C₀ → DDHOTSenderCoins q) (proj₁ : C₁ → ZMod q) :
    CoalitionSimulator (ddhOTSchedule G) (OTIn G) (DDHOTCoinsWith C₀ C₁) (OTOut G) Finset.univ :=
  fun xI _ => do
    let raw₀ ← sample₀; let raw₁ ← sample₁
    return Finset.univ.restrict
      (ddhOTViewsWith g proj₀ proj₁ (fun i => xI ⟨i, Finset.mem_univ i⟩) raw₀ raw₁)

/-- Empty-coalition (`∅`) trivial simulator for `ddhOTProtocolWith`. -/
@[expose] def ddhOTEmptySimWith {G C₀ C₁ : Type} :
    CoalitionSimulator (ddhOTSchedule G) (OTIn G) (DDHOTCoinsWith C₀ C₁) (OTOut G) ∅ :=
  fun _ _ => pure fun i => False.elim (Finset.notMem_empty i.1 i.2)

private theorem idealJoint_ddhOTWith_empty {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ}
    [Module (ZMod q) G] {C₀ C₁ : Type} (g : G) (sample₀ : ProbComp C₀) (sample₁ : ProbComp C₁)
    (proj₀ : C₀ → DDHOTSenderCoins q) (proj₁ : C₁ → ZMod q) (x : (i : Fin 2) → OTIn G i) :
    ProbComp.eval (idealJoint (otFunctionality G) ∅ (ddhOTEmptySimWith (C₀ := C₀) (C₁ := C₁)) x) =
      (ddhOTProtocolWith g q sample₀ sample₁ proj₀ proj₁).realJoint noOracleWorld ∅ x := by
  rw [eval_idealJoint, Protocol.realJoint, evalWith_ddhOTProtocolWith]
  have hconst : ∀ a b, Prod.map (∅ : Finset (Fin 2)).restrict id
        (ddhOTViewsWith g proj₀ proj₁ x a b, otOutputs x) =
      (fun i : (∅ : Finset (Fin 2)) => False.elim (Finset.notMem_empty i.1 i.2), otOutputs x) :=
    fun _ _ => Prod.ext (funext fun i => False.elim (Finset.notMem_empty i.1 i.2)) rfl
  simp only [otFunctionality, Functionality.ofDeterministic, ddhOTEmptySimWith, ProbComp.eval_pure,
    PMF.pure_bind, PMF.pure_map]
  simp only [Bind.bind, Pure.pure, PMF.map_bind, PMF.pure_map, hconst, PMF.bind_const]

private theorem idealJoint_ddhOTWith_univ {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ}
    [Module (ZMod q) G] {C₀ C₁ : Type} (g : G) (sample₀ : ProbComp C₀) (sample₁ : ProbComp C₁)
    (proj₀ : C₀ → DDHOTSenderCoins q) (proj₁ : C₁ → ZMod q) (x : (i : Fin 2) → OTIn G i) :
    ProbComp.eval (idealJoint (otFunctionality G) Finset.univ
        (ddhOTFullSimWith g sample₀ sample₁ proj₀ proj₁) x) =
      (ddhOTProtocolWith g q sample₀ sample₁ proj₀ proj₁).realJoint noOracleWorld
        Finset.univ x := by
  rw [eval_idealJoint, Protocol.realJoint, evalWith_ddhOTProtocolWith]
  simp only [otFunctionality, Functionality.ofDeterministic, ddhOTFullSimWith, ProbComp.eval_pure,
    ProbComp.eval_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  simp only [Bind.bind, Pure.pure, PMF.map_bind, PMF.pure_map]; rfl

/-- All-4-coalitions simulator dispatcher for fixed-group `ddhOTProtocol g q`. -/
@[expose] noncomputable def ddhOTSimAll {G : Type} [AddCommGroup G] (g : G) (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (J : Finset (Fin 2)) :
    CoalitionSimulator (ddhOTSchedule G) (OTIn G) (DDHOTCoins q) (OTOut G) J :=
  if h1 : J = {1} then h1 ▸ ddhOTReceiverSim g q
  else if h0 : J = {0} then h0 ▸ ddhOTSenderSim g q
  else if hu : J = Finset.univ then
    hu ▸ ddhOTFullSimWith g (sampleDDHOTSenderCoins q) (ProbComp.uniform (ZMod q)) id id
  else (fin2_eq_empty_of_ne h1 h0 hu) ▸ ddhOTEmptySimWith

@[simp] theorem ddhOTSimAll_receiver {G : Type} [AddCommGroup G] (g : G) (q : ℕ) [NeZero q]
    [Module (ZMod q) G] : ddhOTSimAll g q {1} = ddhOTReceiverSim g q := by simp [ddhOTSimAll]

@[simp] theorem ddhOTSimAll_sender {G : Type} [AddCommGroup G] (g : G) (q : ℕ) [NeZero q]
    [Module (ZMod q) G] : ddhOTSimAll g q {0} = ddhOTSenderSim g q := by
  simp [ddhOTSimAll, show ({0} : Finset (Fin 2)) ≠ {1} by decide]

/-- For every non-receiver coalition `J ≠ {1}`, `ddhOTSimAll g q J` reproduces the real joint
distribution of `ddhOTProtocol g q` identically. -/
theorem idealJoint_ddhOTSimAll_eq_realJoint_of_ne_receiver {G : Type} [AddCommGroup G]
    [DecidableEq G] (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G] {J : Finset (Fin 2)}
    (hJ : J ≠ {1}) (x : (i : Fin 2) → OTIn G i) :
    ProbComp.eval (idealJoint (otFunctionality G) J (ddhOTSimAll g q J) x) =
      (ddhOTProtocol g q).realJoint noOracleWorld J x := by
  rcases fin2_subset_cases J with rfl | rfl | rfl | rfl
  · simpa [ddhOTSimAll, show (∅ : Finset (Fin 2)) ≠ {1} by decide,
      show (∅ : Finset (Fin 2)) ≠ {0} by decide, show (∅ : Finset (Fin 2)) ≠ Finset.univ by decide]
      using idealJoint_ddhOTWith_empty g (sampleDDHOTSenderCoins q) (ProbComp.uniform (ZMod q))
        id id x
  · rw [ddhOTSimAll_sender]; exact idealJoint_ddhOT_sender g q x
  · exact absurd rfl hJ
  · simpa [ddhOTSimAll, show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide,
      show (Finset.univ : Finset (Fin 2)) ≠ {0} by decide] using
      idealJoint_ddhOTWith_univ g (sampleDDHOTSenderCoins q) (ProbComp.uniform (ZMod q)) id id x

/-- All-4-coalitions simulator dispatcher for `PrimeOrderGroupFamily.ddhOTProbProtocol`. -/
@[expose] noncomputable def ddhOTProbSimAll (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (J : Finset (Fin 2)) :
    CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J :=
  if h1 : J = {1} then h1 ▸ F.ddhOTReceiverSimProb n d
  else if h0 : J = {0} then h0 ▸ F.ddhOTSenderSimProb n d
  else if hu : J = Finset.univ then
    hu ▸ ddhOTFullSimWith (F.generator d) (F.sampleDDHOTSenderBitCoins n d) (F.sampleExpBits n d)
      (DDHOTSenderBitCoins.toSenderCoins (F.order d))
      (fun bs => (BitString.binaryValue bs : ZMod (F.order d)))
  else (fin2_eq_empty_of_ne h1 h0 hu) ▸ ddhOTEmptySimWith

@[simp] theorem ddhOTProbSimAll_receiver (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ddhOTProbSimAll F n d {1} = F.ddhOTReceiverSimProb n d := by simp [ddhOTProbSimAll]

@[simp] theorem ddhOTProbSimAll_sender (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ddhOTProbSimAll F n d {0} = F.ddhOTSenderSimProb n d := by
  simp [ddhOTProbSimAll, show ({0} : Finset (Fin 2)) ≠ {1} by decide]

/-- For `J = ∅`, `ddhOTProbSimAll F n d ∅` reproduces `(F.ddhOTProbProtocol n d).realJoint`. -/
theorem idealJoint_ddhOTProbSimAll_empty (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (x : (i : Fin 2) → OTIn (F.Carrier d) i) :
    ProbComp.eval (idealJoint (otFunctionality (F.Carrier d)) ∅ (ddhOTProbSimAll F n d ∅) x) =
      (F.ddhOTProbProtocol n d).realJoint noOracleWorld ∅ x := by
  simpa [ddhOTProbSimAll, show (∅ : Finset (Fin 2)) ≠ {1} by decide,
    show (∅ : Finset (Fin 2)) ≠ {0} by decide, show (∅ : Finset (Fin 2)) ≠ Finset.univ by decide,
    PrimeOrderGroupFamily.ddhOTProbProtocol] using
    idealJoint_ddhOTWith_empty (F.generator d) (F.sampleDDHOTSenderBitCoins n d)
      (F.sampleExpBits n d) (DDHOTSenderBitCoins.toSenderCoins (F.order d))
      (fun bs => (BitString.binaryValue bs : ZMod (F.order d))) x

/-- For `J = Finset.univ`, `ddhOTProbSimAll F n d Finset.univ` reproduces
`(F.ddhOTProbProtocol n d).realJoint`. -/
theorem idealJoint_ddhOTProbSimAll_univ (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (x : (i : Fin 2) → OTIn (F.Carrier d) i) :
    ProbComp.eval (idealJoint (otFunctionality (F.Carrier d)) Finset.univ
        (ddhOTProbSimAll F n d Finset.univ) x) =
      (F.ddhOTProbProtocol n d).realJoint noOracleWorld Finset.univ x := by
  simpa [ddhOTProbSimAll, show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide,
    show (Finset.univ : Finset (Fin 2)) ≠ {0} by decide, PrimeOrderGroupFamily.ddhOTProbProtocol]
    using idealJoint_ddhOTWith_univ (F.generator d) (F.sampleDDHOTSenderBitCoins n d)
      (F.sampleExpBits n d) (DDHOTSenderBitCoins.toSenderCoins (F.order d))
      (fun bs => (BitString.binaryValue bs : ZMod (F.order d))) x

/-- For any coalition `J` with `J ≠ {1}` and `J ≠ {0}`, `ddhOTProbSimAll F n d J` reproduces
`(F.ddhOTProbProtocol n d).realJoint` identically. -/
theorem idealJoint_ddhOTProbSimAll_eq_realJoint_of_ne (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) {J : Finset (Fin 2)} (h1 : J ≠ {1}) (h0 : J ≠ {0})
    (x : (i : Fin 2) → OTIn (F.Carrier d) i) :
    ProbComp.eval (idealJoint (otFunctionality (F.Carrier d)) J (ddhOTProbSimAll F n d J) x) =
      (F.ddhOTProbProtocol n d).realJoint noOracleWorld J x := by
  rcases fin2_subset_cases J with rfl | rfl | rfl | rfl <;>
    first | contradiction | exact idealJoint_ddhOTProbSimAll_empty F n d x
          | exact idealJoint_ddhOTProbSimAll_univ F n d x

/-- Pointwise statistical sender privacy of `F.ddhOTProbProtocol n d` (`≤ 2 / 2 ^ n`). -/
theorem semiHonestAdvantage_ddhOTProb_sender_le (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (x : (i : Fin 2) → OTIn (F.Carrier d) i)
    (D : ProtocolDistinguisher (F.ddhOTProbProtocol n d) {0}) :
    semiHonestAdvantage (F.ddhOTProbProtocol n d) noOracleWorld (otFunctionality (F.Carrier d))
      {0} (F.ddhOTSenderSimProb n d) x D ≤ 2 / 2 ^ n := by
  let g := F.generator d; let q := F.order d; let proj₀ := DDHOTSenderBitCoins.toSenderCoins q
  let s₀ := ProbComp.eval (F.sampleDDHOTSenderBitCoins n d)
  let s₁ := ProbComp.eval (F.sampleExpBits n d); let uq := PMF.uniformOfFintype (ZMod q)
  let bv : List Bool → ZMod q := fun bs => (BitString.binaryValue bs : ZMod q)
  let kIdeal : DDHOTSenderBitCoins → ZMod q → Game := fun raw₀ b =>
    ProbComp.eval (D (ddhOTSenderSimWithCoinsOf (C₁ := List Bool) g proj₀ raw₀ b
      (Finset.restrict {0} x), otOutputs x))
  let kReal : DDHOTSenderBitCoins → ZMod q → Game := fun raw₀ b =>
    ProbComp.eval (D (singletonView (ddhOTSenderViewWith (C₁ := List Bool) (x 0) raw₀
      (ddhOTReceiverMsg g (x 1) b ((proj₀ raw₀).exponent • g))), otOutputs x))
  have hIdeal : ProbComp.eval (idealJoint (otFunctionality (F.Carrier d)) {0}
      (F.ddhOTSenderSimProb n d) x >>= D) =
      s₀.bind fun raw₀ => s₁.bind fun bs => kIdeal raw₀ (bv bs) := by
    simp only [idealJoint, otFunctionality, Functionality.ofDeterministic,
      PrimeOrderGroupFamily.ddhOTSenderSimProb, ProbComp.eval_bind,
      pure_bind, bind_assoc, s₀, s₁, kIdeal, g, q, proj₀, bv]
  have hReal : ((F.ddhOTProbProtocol n d).realJoint noOracleWorld {0} x).bind
      (fun r => ProbComp.eval (D r)) =
      s₀.bind fun raw₀ => s₁.bind fun bs => kReal raw₀ (bv bs) := by
    rw [Protocol.realJoint, PrimeOrderGroupFamily.ddhOTProbProtocol, evalWith_ddhOTProtocolWith]
    simp only [Bind.bind, Pure.pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind,
      Prod.map, id_eq, restrict_singleton]; rfl
  have hMid : (s₀.bind fun raw₀ => uq.bind fun b => kIdeal raw₀ b) =
      (s₀.bind fun raw₀ => uq.bind fun b => kReal raw₀ b) := by
    simpa [PMF.bind_bind, pure_bind, s₀, uq, kIdeal, kReal] using
      congrArg (fun μ => μ.bind fun r => ProbComp.eval (D r))
        (idealJoint_ddhOT_sender_with (C₁ := List Bool) g q
          (F.sampleDDHOTSenderBitCoins n d) proj₀ x)
  rw [semiHonestAdvantage, hIdeal, hReal]
  have h1 := Game.advantage_bind_le_nnreal s₀ (fun r => s₁.bind fun bs => kIdeal r (bv bs))
    (fun r => uq.bind fun b => kIdeal r b) fun r => F.advantage_bind_sampleExpBits_le n d (kIdeal r)
  have h2 := Game.advantage_bind_le_nnreal s₀ (fun r => s₁.bind fun bs => kReal r (bv bs))
    (fun r => uq.bind fun b => kReal r b) fun r => F.advantage_bind_sampleExpBits_le n d (kReal r)
  rw [Game.advantage_comm] at h2
  calc Game.advantage _ _
      ≤ Game.advantage _ (s₀.bind fun raw₀ => uq.bind fun b => kIdeal raw₀ b) +
        Game.advantage (s₀.bind fun raw₀ => uq.bind fun b => kReal raw₀ b) _ := by
          rw [← hMid]; exact Game.advantage_triangle _ _ _
    _ ≤ 1 / 2 ^ n + 1 / 2 ^ n := add_le_add h1 h2
    _ = 2 / 2 ^ n := by ring

private theorem advantage_ddhOTProb_sender_round (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {J : Finset (Fin 2)} (hJ : J = {0}) (query : (s : Fin 2) → OTIn (F.Carrier d) s)
    (guess : ((s : J) → PartyView (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s) ×
      ((s : Fin 2) → OTOut (F.Carrier d) s) → ProbComp Bool) :
    Game.advantage
      ((ProbComp.eval (idealJoint (otFunctionality (F.Carrier d)) J
        (ddhOTProbSimAll F n d J) query)).bind fun r => ProbComp.eval (guess r))
      (((F.ddhOTProbProtocol n d).realJoint noOracleWorld J query).bind fun r =>
        ProbComp.eval (guess r)) ≤ 2 / 2 ^ n := by
  subst hJ
  simpa [semiHonestAdvantage, ProbComp.eval_bind, ddhOTProbSimAll_sender] using
    semiHonestAdvantage_ddhOTProb_sender_le F n d query guess

/-! ### Section 5: Milestone C1 — Plain-Model Fixed-Group DDH-GMW -/

private theorem coe_succProbability_uniform_fin_bind {R : ℕ} [NeZero R] (g : Fin R → Game) :
    (Game.succProbability ((PMF.uniformOfFintype (Fin R)).bind g) : ℝ) =
      (∑ j : Fin R, (Game.succProbability (g j) : ℝ)) / (R : ℝ) := by
  have h1 : (((PMF.uniformOfFintype (Fin R)).bind g) true : ENNReal) =
      (∑ j : Fin R, g j true) / (R : ENNReal) := by
    rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
  change (((PMF.uniformOfFintype (Fin R)).bind g) true).toReal = _
  rw [h1, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun j _ => PMF.apply_ne_top (g j) true]; rfl

section FixedDDH

variable {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]

/-- Turn a round environment `E` for `ddhOTProtocol g q` into a fixed-group DDH distinguisher. -/
@[expose] noncomputable def roundEnvToFixedDDHDistinguisher
    (E : ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec G)
      (fun _ => ddhOTSchedule G) (fun _ => DDHOTCoins q))) : G → G → G → ProbComp Bool :=
  fun u v w => do
    match ← E with
    | .inl b => pure b
    | .inr c =>
      if h : c.coalition = {1} then
        ddhOTReduction g q c.query (fun r => c.guess (fun s => r.1 ⟨s.1, h ▸ s.2⟩, r.2)) u v w
      else pure false

private theorem eval_ddhRealExperiment_roundEnvToFixed
    (E : ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec G)
      (fun _ => ddhOTSchedule G) (fun _ => DDHOTCoins q))) :
    ProbComp.eval (ddhRealExperiment q g (roundEnvToFixedDDHDistinguisher g q E)) =
      (ProbComp.eval E).bind fun r => match r with
        | .inl b => PMF.pure b
        | .inr c => if c.coalition = {1} then
            ((ddhOTProtocol g q).realJoint noOracleWorld c.coalition c.query).bind
              fun res => ProbComp.eval (c.guess res)
          else PMF.pure false := by
  have hswap : ProbComp.eval (ddhRealExperiment q g (roundEnvToFixedDDHDistinguisher g q E)) =
      (ProbComp.eval E).bind fun r => ProbComp.eval (ddhRealExperiment q g fun u v w =>
        match r with
        | .inl b => pure b
        | .inr c => if h : c.coalition = {1} then ddhOTReduction g q c.query
            (fun res => c.guess (fun s => res.1 ⟨s.1, h ▸ s.2⟩, res.2)) u v w
          else pure false) := by
    simp only [ddhRealExperiment, roundEnvToFixedDDHDistinguisher, ProbComp.eval_bind]; pmf_swap
  rw [hswap]; refine congrArg (ProbComp.eval E).bind (funext fun r => ?_)
  cases r with
  | inl b => simp [ddhRealExperiment, ProbComp.eval_bind, PMF.bind_const, pmf_map_const]
  | inr c =>
    rcases c with ⟨op, coalition, query, guess⟩; dsimp only
    by_cases h : coalition = {1}
    · simp only [h, ↓reduceDIte, ↓reduceIte]; subst h
      simpa using (real_receiver_eq_ddhRealExperiment g q query guess).symm
    · simp [h, ddhRealExperiment, ProbComp.eval_bind, PMF.bind_const, pmf_map_const]

omit [DecidableEq G] in
private theorem eval_ddhRandomExperiment_roundEnvToFixed
    (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    (E : ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec G)
      (fun _ => ddhOTSchedule G) (fun _ => DDHOTCoins q))) :
    ProbComp.eval (ddhRandomExperiment q g (roundEnvToFixedDDHDistinguisher g q E)) =
      (ProbComp.eval E).bind fun r => match r with
        | .inl b => PMF.pure b
        | .inr c => if c.coalition = {1} then
            (ProbComp.eval (idealJoint (otFunctionality G) c.coalition
              (ddhOTSimAll g q c.coalition) c.query)).bind fun res => ProbComp.eval (c.guess res)
          else PMF.pure false := by
  have hswap : ProbComp.eval (ddhRandomExperiment q g (roundEnvToFixedDDHDistinguisher g q E)) =
      (ProbComp.eval E).bind fun r => ProbComp.eval (ddhRandomExperiment q g fun u v w =>
        match r with
        | .inl b => pure b
        | .inr c => if h : c.coalition = {1} then ddhOTReduction g q c.query
            (fun res => c.guess (fun s => res.1 ⟨s.1, h ▸ s.2⟩, res.2)) u v w
          else pure false) := by
    simp only [ddhRandomExperiment, roundEnvToFixedDDHDistinguisher, ProbComp.eval_bind]; pmf_swap
  rw [hswap]; refine congrArg (ProbComp.eval E).bind (funext fun r => ?_)
  cases r with
  | inl b => simp [ddhRandomExperiment, ProbComp.eval_bind, PMF.bind_const, pmf_map_const]
  | inr c =>
    rcases c with ⟨op, coalition, query, guess⟩; dsimp only
    by_cases h : coalition = {1}
    · simp only [h, ↓reduceDIte, ↓reduceIte]; subst h; rw [ddhOTSimAll_receiver]
      simpa [ProbComp.eval_bind] using
        (ideal_receiver_eq_ddhRandomExperiment g q hgen query guess).symm
    · simp [h, ddhRandomExperiment, ProbComp.eval_bind, PMF.bind_const, pmf_map_const]

/-- For a round environment `E` whose challenged rounds all have coalition `{1}`, the distinguishing
advantage between its ideal and real `ddhOTProtocol g q` round games equals `ddhAdvantage q g
(roundEnvToFixedDDHDistinguisher g q E)`. -/
theorem advantage_roundGame_ddhOT_receiver_eq (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    (E : ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec G)
      (fun _ => ddhOTSchedule G) (fun _ => DDHOTCoins q)))
    (hE : ∀ c, Sum.inr c ∈ (ProbComp.eval E).support → c.coalition = {1}) :
    Game.advantage
        ((ProbComp.eval E).bind (roundGame fun op J q' =>
          ProbComp.eval (idealJoint (otWorld G op) J (ddhOTSimAll g q J) q')))
        ((ProbComp.eval E).bind (roundGame fun _ J q' =>
          (ddhOTProtocol g q).realJoint noOracleWorld J q')) =
      ddhAdvantage q g (roundEnvToFixedDDHDistinguisher g q E) := by
  have hIdeal : (ProbComp.eval E).bind (roundGame fun op J q' =>
        ProbComp.eval (idealJoint (otWorld G op) J (ddhOTSimAll g q J) q')) =
      ProbComp.eval (ddhRandomExperiment q g (roundEnvToFixedDDHDistinguisher g q E)) := by
    rw [eval_ddhRandomExperiment_roundEnvToFixed g q hgen E]
    exact pmf_bind_congr_support _ fun r hr => by
      cases r with | inl b => rfl | inr c => simp [roundGame, otWorld, hE c hr]
  have hReal : (ProbComp.eval E).bind (roundGame fun _ J q' =>
        (ddhOTProtocol g q).realJoint noOracleWorld J q') =
      ProbComp.eval (ddhRealExperiment q g (roundEnvToFixedDDHDistinguisher g q E)) := by
    rw [eval_ddhRealExperiment_roundEnvToFixed g q E]
    exact pmf_bind_congr_support _ fun r hr => by
      cases r with | inl b => rfl | inr c => simp [roundGame, hE c hr]
  rw [hIdeal, hReal, Game.advantage_comm]; rfl

/-- Programmatic `j`-th round environment for composing an `otSpec G`-hybrid protocol `P` with
`ddhOTProtocol g q`. -/
@[expose] noncomputable def fixedDDHOTRoundEnvProg {m : ℕ} {sc₁ : Schedule m (otSpec G)}
    {In Coins₁ Out : Fin m → Type} (P : Protocol m (otSpec G) sc₁ In Coins₁ Out)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (D : ProtocolDistinguisher (P.compose fun _ => ddhOTProtocol g q) I) (j : ℕ) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec G)
      (fun _ => ddhOTSchedule G) (fun _ => DDHOTCoins q)) :=
  composeRoundEnvProg P (otWorld G)
    (fun _ J q' => (ddhOTProtocol g q).realJointProg noOracleWorld J q')
    (fun _ => ddhOTSimAll g q) I x D j

/-- Single uniform-hop hybrid DDH distinguisher for composing `P` with `ddhOTProtocol g q`. -/
@[expose] noncomputable def fixedDDHOTHybridDistinguisher {m : ℕ} {sc₁ : Schedule m (otSpec G)}
    {In Coins₁ Out : Fin m → Type} (P : Protocol m (otSpec G) sc₁ In Coins₁ Out)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (D : ProtocolDistinguisher (P.compose fun _ => ddhOTProtocol g q) I) :
    G → G → G → ProbComp Bool :=
  fun u v w =>
    if hR : 0 < sc₁.oracleRounds then
      haveI : NeZero sc₁.oracleRounds := ⟨Nat.ne_of_gt hR⟩
      do let j ← ProbComp.uniform (Fin sc₁.oracleRounds)
         roundEnvToFixedDDHDistinguisher g q (fixedDDHOTRoundEnvProg g q P I x D j.1) u v w
    else pure false

/-- General per-round DDH bound for composing any `otSpec G`-hybrid protocol `P` (with exact
outer privacy at `(I, x)`) with `ddhOTProtocol g q`. -/
theorem semiHonestAdvantage_compose_ddhOT_le_sum {m : ℕ}
    (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y) {sc₁ : Schedule m (otSpec G)}
    {In Coins₁ Out : Fin m → Type} (P : Protocol m (otSpec G) sc₁ In Coins₁ Out)
    (f : Functionality m In Out)
    (S₁ : (I : Finset (Fin m)) → CoalitionSimulator sc₁ In Coins₁ Out I)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (hP : ProbComp.eval (idealJoint f I (S₁ I) x) = P.realJoint (otWorld G) I x)
    (D : ProtocolDistinguisher (P.compose fun _ => ddhOTProtocol g q) I) :
    semiHonestAdvantage (P.compose fun _ => ddhOTProtocol g q) noOracleWorld f I
        (composeSim P (S₁ I) (fun _ => ddhOTSimAll g q)) x D ≤
      ∑ j ∈ receiverOracleRounds I sc₁,
        ddhAdvantage q g
          (roundEnvToFixedDDHDistinguisher g q (fixedDDHOTRoundEnvProg g q P I x D j)) := by
  let env (j : ℕ) := composeRoundEnv P (otWorld G) noOracleWorld (fun _ => ddhOTProtocol g q)
    (fun _ => ddhOTSimAll g q) I x D j
  have hcomp := semiHonestAdvantage_compose_le_sum_roundGame P (otWorld G) noOracleWorld
    (fun _ => ddhOTProtocol g q) (fun _ => ddhOTSimAll g q) I x D f S₁
  have houter := (semiHonestAdvantage_eq_zero_iff P (otWorld G) f I (S₁ I) x).mpr hP
    (composeDistinguisher P (fun _ => ddhOTSimAll g q) I x D)
  rw [houter, zero_add] at hcomp; refine hcomp.trans ?_
  rw [receiverOracleRounds, Finset.sum_filter]; refine Finset.sum_le_sum fun j _ => ?_
  have heval : ProbComp.eval (fixedDDHOTRoundEnvProg g q P I x D j) = env j :=
    eval_composeRoundEnvProg P (otWorld G) noOracleWorld (fun _ => ddhOTProtocol g q)
      (fun _ J q' => (ddhOTProtocol g q).eval_realJointProg noOracleWorld J q')
      (fun _ => ddhOTSimAll g q) I x D j
  by_cases hrecv : nthOracleSubCoalition I sc₁ j = some {1}
  · simp only [hrecv, ↓reduceIte]
    change Game.advantage ((env j).bind _) ((env j).bind _) ≤ _; rw [← heval]
    exact le_of_eq (advantage_roundGame_ddhOT_receiver_eq g q hgen _ fun c hc =>
      Option.some.inj ((mem_support_composeRoundEnv_coalition_eq P (otWorld G) noOracleWorld
        (fun _ => ddhOTProtocol g q) (fun _ => ddhOTSimAll g q) I x D j
        (by rw [heval] at hc; exact hc)).symm.trans hrecv))
  · simp only [hrecv, ↓reduceIte]
    have heq : (env j).bind (roundGame fun op J q' =>
          ProbComp.eval (idealJoint (otWorld G op) J (ddhOTSimAll g q J) q')) =
        (env j).bind
          (roundGame fun _ J q' => (ddhOTProtocol g q).realJoint noOracleWorld J q') := by
      refine pmf_bind_congr_support _ fun r hr => ?_
      cases r with
      | inl b => rfl
      | inr c =>
        have hcoal := mem_support_composeRoundEnv_coalition_eq P (otWorld G) noOracleWorld
          (fun _ => ddhOTProtocol g q) (fun _ => ddhOTSimAll g q) I x D j hr
        simp only [roundGame, Sum.elim_inr, otWorld]
        rw [idealJoint_ddhOTSimAll_eq_realJoint_of_ne_receiver g q
          (fun h1 => hrecv (hcoal.trans (congrArg some h1))) c.query]
    change Game.advantage ((env j).bind _) ((env j).bind _) ≤ 0; rw [heq, Game.advantage_self]

/-- **Exact single-distinguisher hybrid equality** for composing `P` with `ddhOTProtocol g q`:
`semiHonestAdvantage = sc₁.oracleRounds * ddhAdvantage q g (fixedDDHOTHybridDistinguisher ...)`. -/
theorem semiHonestAdvantage_compose_ddhOT_eq_mul_ddhAdvantage {m : ℕ}
    (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y) {sc₁ : Schedule m (otSpec G)}
    {In Coins₁ Out : Fin m → Type} (P : Protocol m (otSpec G) sc₁ In Coins₁ Out)
    (f : Functionality m In Out)
    (S₁ : (I : Finset (Fin m)) → CoalitionSimulator sc₁ In Coins₁ Out I)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (hP : ProbComp.eval (idealJoint f I (S₁ I) x) = P.realJoint (otWorld G) I x)
    (D : ProtocolDistinguisher (P.compose fun _ => ddhOTProtocol g q) I) :
    semiHonestAdvantage (P.compose fun _ => ddhOTProtocol g q) noOracleWorld f I
        (composeSim P (S₁ I) (fun _ => ddhOTSimAll g q)) x D =
      (sc₁.oracleRounds : ℝ≥0) *
        ddhAdvantage q g (fixedDDHOTHybridDistinguisher g q P I x D) := by
  let env (j : ℕ) := composeRoundEnv P (otWorld G) noOracleWorld (fun _ => ddhOTProtocol g q)
    (fun _ => ddhOTSimAll g q) I x D j
  let dist (j : ℕ) := roundEnvToFixedDDHDistinguisher g q (fixedDDHOTRoundEnvProg g q P I x D j)
  let H : ℕ → Game := fun j => (env j).bind
    (roundGame fun op J q' => ProbComp.eval (idealJoint (otWorld G op) J (ddhOTSimAll g q J) q'))
  have hH0 : H 0 = ProbComp.eval (idealJoint f I
      (composeSim P (S₁ I) (fun _ => ddhOTSimAll g q)) x >>= D) := by
    dsimp only [H, env]; rw [composeRoundEnv_zero_bind_roundGame, ← hP]
    simp [idealJoint, composeSim, composeDistinguisher, PMF.bind_bind, PMF.bind_map,
      Function.comp_def]
  have hHR : H sc₁.oracleRounds =
      ((P.compose fun _ => ddhOTProtocol g q).realJoint noOracleWorld I x).bind
        fun r => ProbComp.eval (D r) :=
    composeRoundEnv_bind_roundGame_of_oracleRounds_le P (otWorld G) noOracleWorld
      (fun _ => ddhOTProtocol g q) (fun _ => ddhOTSimAll g q) I x D _ le_rfl
  by_cases hR : 0 < sc₁.oracleRounds
  · have : NeZero sc₁.oracleRounds := ⟨Nat.ne_of_gt hR⟩
    have hRealHyb : ProbComp.eval
        (ddhRealExperiment q g (fixedDDHOTHybridDistinguisher g q P I x D)) =
        (PMF.uniformOfFintype (Fin sc₁.oracleRounds)).bind
          fun j => ProbComp.eval (ddhRealExperiment q g (dist j.1)) := by
      simp only [ddhRealExperiment, fixedDDHOTHybridDistinguisher, hR, ↓reduceDIte,
        ProbComp.eval_bind, ProbComp.eval_uniform, dist]; pmf_swap
    have hRandHyb : ProbComp.eval
        (ddhRandomExperiment q g (fixedDDHOTHybridDistinguisher g q P I x D)) =
        (PMF.uniformOfFintype (Fin sc₁.oracleRounds)).bind
          fun j => ProbComp.eval (ddhRandomExperiment q g (dist j.1)) := by
      simp only [ddhRandomExperiment, fixedDDHOTHybridDistinguisher, hR, ↓reduceDIte,
        ProbComp.eval_bind, ProbComp.eval_uniform, dist]; pmf_swap
    have hstep : ∀ j : Fin sc₁.oracleRounds,
        (Game.succProbability (ProbComp.eval (ddhRealExperiment q g (dist j.1))) : ℝ) -
          (Game.succProbability (ProbComp.eval (ddhRandomExperiment q g (dist j.1))) : ℝ) =
        (Game.succProbability (H (j.1 + 1)) : ℝ) - (Game.succProbability (H j.1) : ℝ) := fun j => by
      have heval : ProbComp.eval (fixedDDHOTRoundEnvProg g q P I x D j.1) = env j.1 :=
        eval_composeRoundEnvProg P (otWorld G) noOracleWorld (fun _ => ddhOTProtocol g q)
          (fun _ J q' => (ddhOTProtocol g q).eval_realJointProg noOracleWorld J q')
          (fun _ => ddhOTSimAll g q) I x D j.1
      by_cases hrecv : nthOracleSubCoalition I sc₁ j.1 = some {1}
      · have hE : ∀ c, Sum.inr c ∈ (env j.1).support → c.coalition = {1} := fun c hc =>
          Option.some.inj ((mem_support_composeRoundEnv_coalition_eq P (otWorld G) noOracleWorld
            (fun _ => ddhOTProtocol g q) (fun _ => ddhOTSimAll g q) I x D j.1 hc).symm.trans hrecv)
        have hRealEq : ProbComp.eval (ddhRealExperiment q g (dist j.1)) = H (j.1 + 1) := by
          rw [eval_ddhRealExperiment_roundEnvToFixed, heval]; dsimp only [H, env]
          rw [composeRoundEnv_succ_bind_roundGame]
          exact pmf_bind_congr_support _ fun r hr => by
            cases r with | inl b => rfl | inr c => simp [roundGame, hE c hr]
        have hRandEq : ProbComp.eval (ddhRandomExperiment q g (dist j.1)) = H j.1 := by
          rw [eval_ddhRandomExperiment_roundEnvToFixed g q hgen, heval]; dsimp only [H]
          exact pmf_bind_congr_support _ fun r hr => by
            cases r with | inl b => rfl | inr c => simp [roundGame, otWorld, hE c hr]
        rw [hRealEq, hRandEq]
      · have hne : ∀ c, Sum.inr c ∈ (env j.1).support → c.coalition ≠ {1} := fun c hc h1 =>
          hrecv ((mem_support_composeRoundEnv_coalition_eq P (otWorld G) noOracleWorld
            (fun _ => ddhOTProtocol g q) (fun _ => ddhOTSimAll g q) I x D j.1 hc).trans
            (congrArg some h1))
        have hD_eq : ProbComp.eval (ddhRealExperiment q g (dist j.1)) =
            ProbComp.eval (ddhRandomExperiment q g (dist j.1)) := by
          rw [eval_ddhRealExperiment_roundEnvToFixed,
            eval_ddhRandomExperiment_roundEnvToFixed g q hgen, heval]
          exact pmf_bind_congr_support _ fun r hr => by
            cases r with | inl b => rfl | inr c => simp [hne c hr]
        have hH_eq : H (j.1 + 1) = H j.1 := by
          dsimp only [H, env]; rw [composeRoundEnv_succ_bind_roundGame]
          exact pmf_bind_congr_support _ fun r hr => by
            cases r with
            | inl b => rfl
            | inr c => simp only [roundGame, Sum.elim_inr, otWorld]
                       rw [idealJoint_ddhOTSimAll_eq_realJoint_of_ne_receiver g q (hne c hr) _]
        rw [hD_eq, hH_eq, sub_self, sub_self]
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_natCast, semiHonestAdvantage, ← hH0, ← hHR]
    change (Game.advantage (H 0) (H sc₁.oracleRounds) : ℝ) = (sc₁.oracleRounds : ℝ) *
      (Game.advantage
        (ProbComp.eval (ddhRealExperiment q g (fixedDDHOTHybridDistinguisher g q P I x D)))
        (ProbComp.eval (ddhRandomExperiment q g (fixedDDHOTHybridDistinguisher g q P I x D))) : ℝ)
    rw [Game.coe_advantage, Game.coe_advantage, hRealHyb, hRandHyb,
      coe_succProbability_uniform_fin_bind, coe_succProbability_uniform_fin_bind, ← sub_div,
      ← Finset.sum_sub_distrib]
    simp_rw [hstep]
    have htele : (∑ j : Fin sc₁.oracleRounds,
        ((Game.succProbability (H (j.1 + 1)) : ℝ) - (Game.succProbability (H j.1) : ℝ))) =
        (Game.succProbability (H sc₁.oracleRounds) : ℝ) - (Game.succProbability (H 0) : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        (Game.succProbability (H (k + 1)) : ℝ) - (Game.succProbability (H k) : ℝ))]
      exact Finset.sum_range_sub (fun k => (Game.succProbability (H k) : ℝ)) sc₁.oracleRounds
    have hRpos : (0 : ℝ) < (sc₁.oracleRounds : ℝ) := Nat.cast_pos.mpr hR
    rw [htele, abs_div, abs_of_pos hRpos, mul_div_cancel₀ _ (ne_of_gt hRpos), abs_sub_comm]
  · rw [semiHonestAdvantage, ← hH0, ← hHR, Nat.eq_zero_of_not_pos hR, Game.advantage_self]; simp

/-- Deterministic plain-model fixed-group DDH-GMW protocol. -/
@[expose] noncomputable def gmwDDHOTProtocol (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) :=
  (gmwGroupOTProtocol g m n k C).compose (fun _ => ddhOTProtocol g q)

/-- Composed coalition simulator for `gmwDDHOTProtocol`. -/
@[expose] noncomputable def gmwDDHOTSim (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwGroupOTProtocol g m n k C) (gmwGroupOTSim g m n k C I) (fun _ => ddhOTSimAll g q)

/-- Single uniform-hop hybrid DDH distinguisher for `gmwDDHOTProtocol`. -/
@[expose] noncomputable def gmwDDHOTHybridDistinguisher (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k))
    (I : Finset (Fin m)) (x : (i : Fin m) → BitString n)
    (D : ProtocolDistinguisher (gmwDDHOTProtocol g q m n k C) I) : G → G → G → ProbComp Bool :=
  fixedDDHOTHybridDistinguisher g q (gmwGroupOTProtocol g m n k C) I x D

/-- **Milestone C1 (deterministic, per-round DDH bound)**. -/
theorem semiHonestAdvantage_gmwDDHOT_le_sum (hg : g ≠ 0) (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k))
    (I : Finset (Fin m)) (x : (i : Fin m) → BitString n)
    (D : ProtocolDistinguisher (gmwDDHOTProtocol g q m n k C) I) :
    semiHonestAdvantage (gmwDDHOTProtocol g q m n k C) noOracleWorld
        (Functionality.ofDeterministic (circuitFunctionality m n k C)) I
        (gmwDDHOTSim g q m n k C I) x D ≤
      ∑ j ∈ receiverOracleRounds I (gmwGroupOTSchedule G m n k C),
        ddhAdvantage q g (roundEnvToFixedDDHDistinguisher g q
          (fixedDDHOTRoundEnvProg g q (gmwGroupOTProtocol g m n k C) I x D j)) :=
  semiHonestAdvantage_compose_ddhOT_le_sum g q hgen (gmwGroupOTProtocol g m n k C)
    (Functionality.ofDeterministic (circuitFunctionality m n k C))
    (gmwGroupOTSim g m n k C) I x (perfectSemiHonestPrivate_gmwGroupOT hg m n k C I x) D

/-- **Milestone C1 (deterministic, exact single-distinguisher equality)**. -/
theorem semiHonestAdvantage_gmwDDHOT_eq_mul_ddhAdvantage
    (hg : g ≠ 0) (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k))
    (I : Finset (Fin m)) (x : (i : Fin m) → BitString n)
    (D : ProtocolDistinguisher (gmwDDHOTProtocol g q m n k C) I) :
    semiHonestAdvantage (gmwDDHOTProtocol g q m n k C) noOracleWorld
        (Functionality.ofDeterministic (circuitFunctionality m n k C)) I
        (gmwDDHOTSim g q m n k C I) x D =
      ((gmwOT12Schedule m n k C).oracleRounds : ℝ≥0) *
        ddhAdvantage q g (gmwDDHOTHybridDistinguisher g q m n k C I x D) := by
  have h := semiHonestAdvantage_compose_ddhOT_eq_mul_ddhAdvantage g q hgen
    (gmwGroupOTProtocol g m n k C) (Functionality.ofDeterministic (circuitFunctionality m n k C))
    (gmwGroupOTSim g m n k C) I x (perfectSemiHonestPrivate_gmwGroupOT hg m n k C I x) D
  rwa [oracleRounds_compose_one] at h

/-- **Milestone C1 (deterministic, `≤` form)**. -/
theorem semiHonestAdvantage_gmwDDHOT_le_mul_ddhAdvantage
    (hg : g ≠ 0) (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k))
    (I : Finset (Fin m)) (x : (i : Fin m) → BitString n)
    (D : ProtocolDistinguisher (gmwDDHOTProtocol g q m n k C) I) :
    semiHonestAdvantage (gmwDDHOTProtocol g q m n k C) noOracleWorld
        (Functionality.ofDeterministic (circuitFunctionality m n k C)) I
        (gmwDDHOTSim g q m n k C I) x D ≤
      ((gmwOT12Schedule m n k C).oracleRounds : ℝ≥0) *
        ddhAdvantage q g (gmwDDHOTHybridDistinguisher g q m n k C I x D) :=
  le_of_eq (semiHonestAdvantage_gmwDDHOT_eq_mul_ddhAdvantage g q hg hgen m n k C I x D)

/-- Randomized plain-model fixed-group DDH-GMW protocol. -/
@[expose] noncomputable def gmwDDHOTRandomizedProtocol (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :=
  (gmwGroupOTRandomizedProtocol g m coins n k C).compose (fun _ => ddhOTProtocol g q)

/-- Composed coalition simulator for `gmwDDHOTRandomizedProtocol`. -/
@[expose] noncomputable def gmwDDHOTRandomizedSim (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwGroupOTRandomizedProtocol g m coins n k C)
    (gmwGroupOTRandomizedSim g m coins n k C I) (fun _ => ddhOTSimAll g q)

/-- Single uniform-hop hybrid DDH distinguisher for `gmwDDHOTRandomizedProtocol`. -/
@[expose] noncomputable def gmwDDHOTRandomizedHybridDistinguisher (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k))
    (I : Finset (Fin m)) (x : (i : Fin m) → BitString n)
    (D : ProtocolDistinguisher (gmwDDHOTRandomizedProtocol g q m coins n k C) I) :
    G → G → G → ProbComp Bool :=
  fixedDDHOTHybridDistinguisher g q (gmwGroupOTRandomizedProtocol g m coins n k C) I x D

/-- **Milestone C1 (randomized, exact single-distinguisher equality)** for `I ≠ Finset.univ`. -/
theorem semiHonestAdvantage_gmwDDHOTRandomized_eq_mul_ddhAdvantage
    (hg : g ≠ 0) (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ) (x : (i : Fin m) → BitString n)
    (D : ProtocolDistinguisher (gmwDDHOTRandomizedProtocol g q m coins n k C) I) :
    semiHonestAdvantage (gmwDDHOTRandomizedProtocol g q m coins n k C) noOracleWorld
        (randomizedCircuitFunctionality m coins n k C) I
        (gmwDDHOTRandomizedSim g q m coins n k C I) x D =
      ((gmwOT12RandomizedSchedule m coins n k C).oracleRounds : ℝ≥0) *
        ddhAdvantage q g (gmwDDHOTRandomizedHybridDistinguisher g q m coins n k C I x D) := by
  have h := semiHonestAdvantage_compose_ddhOT_eq_mul_ddhAdvantage g q hgen
    (gmwGroupOTRandomizedProtocol g m coins n k C) _ (gmwGroupOTRandomizedSim g m coins n k C) I x
    (perfectSemiHonestPrivateProper_gmwGroupOTRandomized hg m coins n k C I hI x) D
  rwa [oracleRounds_compose_one] at h

/-- **Milestone C1 (randomized, `≤` form)** for every proper coalition `I ≠ Finset.univ`. -/
theorem semiHonestAdvantage_gmwDDHOTRandomized_le_mul_ddhAdvantage
    (hg : g ≠ 0) (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ) (x : (i : Fin m) → BitString n)
    (D : ProtocolDistinguisher (gmwDDHOTRandomizedProtocol g q m coins n k C) I) :
    semiHonestAdvantage (gmwDDHOTRandomizedProtocol g q m coins n k C) noOracleWorld
        (randomizedCircuitFunctionality m coins n k C) I
        (gmwDDHOTRandomizedSim g q m coins n k C I) x D ≤
      ((gmwOT12RandomizedSchedule m coins n k C).oracleRounds : ℝ≥0) *
        ddhAdvantage q g (gmwDDHOTRandomizedHybridDistinguisher g q m coins n k C I x D) :=
  le_of_eq (semiHonestAdvantage_gmwDDHOTRandomized_eq_mul_ddhAdvantage g q hg hgen m coins n k C
    hI x D)

end FixedDDH

/-! ### Section 6: Milestone C2 — Plain-Model Fair-Coin `PrimeOrderGroupFamily` DDH-GMW -/

private theorem negligible_of_le_sum_add_dyadic {ε : ℕ → ℝ≥0} {s : Finset ℕ}
    {g : ℕ → ℕ → ℝ≥0} {c₁ c₂ : ℕ} (hg : ∀ j ∈ s, Negligible (g j))
    (hle : ∀ n, ε n ≤ (∑ j ∈ s, g j n) + (c₁ : ℝ≥0) * (2 / 2 ^ n) + (c₂ : ℝ≥0) * (14 / 2 ^ n)) :
    Negligible ε := by
  have hsum : Negligible fun n => ∑ j ∈ s, g j n := by
    rw [show (fun n => ∑ j ∈ s, g j n) = ∑ j ∈ s, g j by funext n; simp [Finset.sum_apply]]
    exact Negligible.sum s hg
  exact negligible_of_le ((hsum.add (negligible_of_le (negligible_const_div_two_pow (c₁ * 2))
    fun n => by simp [mul_div_assoc])).add (negligible_of_le
    (negligible_const_div_two_pow (c₂ * 14)) fun n => by simp [mul_div_assoc])) hle

/-- General setup-averaged concrete bound for composing any family of `otSpec (F.Carrier d)`-hybrid
protocols `P d` with `F.ddhOTProbProtocol nSec d`. -/
theorem advantage_bind_compose_ddhOTProb_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec : ℕ)
    {m : ℕ} {sc₀ : Schedule m (otSpec Bool)}
    {In : Fin m → Type} {Coins₁ : F.Desc → Fin m → Type} {Out : Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d))
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀) In (Coins₁ d) Out)
    (f : Functionality m In Out)
    (S₁ : (d : F.Desc) → (I : Finset (Fin m)) → CoalitionSimulator
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀) In (Coins₁ d) Out I)
    (I : Finset (Fin m)) (x : (n : ℕ) → F.Desc → (i : Fin m) → In i)
    (hP : ∀ d, ProbComp.eval (idealJoint f I (S₁ d I) (x nSec d)) =
      (P d).realJoint (otWorld (F.Carrier d)) I (x nSec d))
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher ((P d).compose fun _ => F.ddhOTProbProtocol n d) I) :
    let E : ℕ → (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge
        (spec₁ := otSpec (F.Carrier d)) (fun _ => ddhOTSchedule (F.Carrier d))
        (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))) :=
      fun j n d => composeRoundEnvProg (P d) (otWorld (F.Carrier d))
        (fun _ J q => (F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q)
        (fun _ => ddhOTProbSimAll F n d) I (x n d) (D n d) j
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d)
        (fun _ => noOracleWorld) (fun _ => f) I
        (fun d => composeSim (P d) (S₁ d I) (fun _ => ddhOTProbSimAll F nSec d))
        (x nSec) (D nSec) ≤
      (∑ j ∈ receiverOracleRounds I sc₀,
        ddhFamilyAdvantage F setup (F.roundEnvToDDHDistinguisher (E j)) nSec) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) := by
  intro E
  let env (j : ℕ) (d : F.Desc) := composeRoundEnv (P d) (otWorld (F.Carrier d)) noOracleWorld
    (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => ddhOTProbSimAll F nSec d)
    I (x nSec d) (D nSec d) j
  let ddh (j : ℕ) := ddhFamilyAdvantage F setup (F.roundEnvToDDHDistinguisher (E j)) nSec
  have hcomp := advantage_bind_compose_le_add_sum_roundGame
    (p := (setup nSec).map Sum.inr) (P := P) (W₁ := fun d => otWorld (F.Carrier d))
    (W₂ := fun _ => noOracleWorld) (f := fun _ => f) (S₁ := S₁)
    (Sub := fun d _ => F.ddhOTProbProtocol nSec d) (S₂ := fun d _ => ddhOTProbSimAll F nSec d)
    (I := fun _ => I) (x := fun d => x nSec d) (D := fun d => D nSec d)
    (N := sc₀.oracleRounds) (hN := fun _ => le_of_eq (oracleRounds_compose_one sc₀))
  simp only [PMF.bind_map, Function.comp_def, Sum.elim_inr, hP, Game.advantage_self,
    zero_add] at hcomp
  refine hcomp.trans ?_
  have hsplit : (∑ j ∈ receiverOracleRounds I sc₀, ddh j) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) =
      ∑ j ∈ Finset.range sc₀.oracleRounds,
        (if nthOracleSubCoalition I sc₀ j = some {1} then ddh j + 14 / 2 ^ nSec
        else if nthOracleSubCoalition I sc₀ j = some {0} then 2 / 2 ^ nSec else 0) := by
    have hdisj : ∀ j ∈ Finset.range sc₀.oracleRounds,
        (if nthOracleSubCoalition I sc₀ j = some {1} then ddh j + 14 / 2 ^ nSec
        else if nthOracleSubCoalition I sc₀ j = some {0} then 2 / 2 ^ nSec else 0) =
        (if nthOracleSubCoalition I sc₀ j = some {1} then ddh j else 0) +
        (if nthOracleSubCoalition I sc₀ j = some {0} then 2 / 2 ^ nSec else 0) +
        (if nthOracleSubCoalition I sc₀ j = some {1} then 14 / 2 ^ nSec else 0) := fun j _ => by
      by_cases h1 : nthOracleSubCoalition I sc₀ j = some {1} <;>
        by_cases h0 : nthOracleSubCoalition I sc₀ j = some {0} <;> simp [h1, h0]
    rw [Finset.sum_congr rfl hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [receiverOracleRounds, senderOracleRounds, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
  rw [hsplit]; refine Finset.sum_le_sum fun j _ => ?_
  have heval : ∀ d, ProbComp.eval (E j nSec d) = env j d := fun d =>
    eval_composeRoundEnvProg (P d) (otWorld (F.Carrier d)) noOracleWorld
      (fun _ => F.ddhOTProbProtocol nSec d)
      (fun _ J q => (F.ddhOTProbProtocol nSec d).eval_realJointProg noOracleWorld J q)
      (fun _ => ddhOTProbSimAll F nSec d) I (x nSec d) (D nSec d) j
  have hcoal : ∀ d c, Sum.inr c ∈ (ProbComp.eval (E j nSec d)).support →
      nthOracleSubCoalition I sc₀ j = some c.coalition := fun d c hc => by
    have h1 := mem_support_composeRoundEnv_coalition_eq (P d) (otWorld (F.Carrier d)) noOracleWorld
      (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => ddhOTProbSimAll F nSec d)
      I (x nSec d) (D nSec d) j (heval d ▸ hc)
    rwa [nthOracleSubCoalition_compose_one] at h1
  by_cases hrecv : nthOracleSubCoalition I sc₀ j = some {1}
  · simp only [hrecv, ↓reduceIte]
    have hE1 : ∀ d c, Sum.inr c ∈ (ProbComp.eval (E j nSec d)).support → c.coalition = {1} :=
      fun d c hc => Option.some.inj ((hcoal d c hc).symm.trans hrecv)
    simpa only [heval] using F.advantage_bind_roundGame_ddhOTProb_le setup nSec
      (fun d => ddhOTProbSimAll F nSec d) (fun d => ddhOTProbSimAll_receiver F nSec d) (E j) hE1
  · by_cases hsend : nthOracleSubCoalition I sc₀ j = some {0}
    · simp only [hsend, ↓reduceIte]
      refine Game.advantage_bind_le_nnreal (setup nSec) _ _ fun d => ?_
      change Game.advantage ((env j d).bind _) ((env j d).bind _) ≤ 2 / 2 ^ nSec; rw [← heval d]
      refine Game.advantage_bind_le_of_support (ProbComp.eval (E j nSec d)) _ _ fun r hr => ?_
      cases r with
      | inl b => simp [roundGame]
      | inr c =>
        simp only [roundGame, Sum.elim_inr, otWorld]
        exact advantage_ddhOTProb_sender_round F nSec d
          (Option.some.inj ((hcoal d c hr).symm.trans hsend)) c.query c.guess
    · simp only [hrecv, hsend, ↓reduceIte]
      have heq : ((setup nSec).bind fun d => (env j d).bind (roundGame fun op J q =>
            ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (ddhOTProbSimAll F nSec d J) q)))
          = ((setup nSec).bind fun d => (env j d).bind (roundGame fun _ J q =>
              (F.ddhOTProbProtocol nSec d).realJoint noOracleWorld J q)) := by
        refine congrArg (setup nSec).bind (funext fun d => pmf_bind_congr_support _ fun r hr => ?_)
        cases r with
        | inl b => rfl
        | inr c =>
          have hcc := hcoal d c (heval d ▸ hr); simp only [roundGame, Sum.elim_inr, otWorld]
          rw [idealJoint_ddhOTProbSimAll_eq_realJoint_of_ne F nSec d
            (fun h1 => hrecv (hcc.trans (congrArg some h1)))
            (fun h0 => hsend (hcc.trans (congrArg some h0))) c.query]
      change Game.advantage ((setup nSec).bind fun d => (env j d).bind _)
        ((setup nSec).bind fun d => (env j d).bind _) ≤ 0; rw [heq, Game.advantage_self]

section ProbDDH

variable (F : PrimeOrderGroupFamily)

/-- Deterministic plain-model fair-coin DDH-GMW protocol over a `PrimeOrderGroupFamily`. -/
@[expose] noncomputable def gmwDDHOTProbProtocol (nSec : ℕ) (d : F.Desc) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) :=
  (gmwGroupOTProtocol (F.generator d) m n k C).compose (fun _ => F.ddhOTProbProtocol nSec d)

/-- Composed coalition simulator for `gmwDDHOTProbProtocol`. -/
@[expose] noncomputable def gmwDDHOTProbSim (nSec : ℕ) (d : F.Desc) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwGroupOTProtocol (F.generator d) m n k C)
    (gmwGroupOTSim (F.generator d) m n k C I) (fun _ => ddhOTProbSimAll F nSec d)

/-- Programmatic `j`-th round environment for `gmwDDHOTProbProtocol`. -/
@[expose] noncomputable def gmwDDHOTProbRoundEnv (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (gmwDDHOTProbProtocol F nSec d m n k C) I)
    (j nSec : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))) :=
  composeRoundEnvProg (gmwGroupOTProtocol (F.generator d) m n k C) (otWorld (F.Carrier d))
    (fun _ J q => (F.ddhOTProbProtocol nSec d).realJointProg noOracleWorld J q)
    (fun _ => ddhOTProbSimAll F nSec d) I (x nSec d) (D nSec d) j

/-- **Milestone C2 (deterministic, concrete setup-averaged bound)**. -/
theorem advantage_gmwDDHOTProb_le (setup : ℕ → PMF F.Desc) (nSec m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (gmwDDHOTProbProtocol F nSec d m n k C) I) :
    let sc₀ := gmwOT12Schedule m n k C
    setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) ≤
      (∑ j ∈ receiverOracleRounds I sc₀, ddhFamilyAdvantage F setup
        (F.roundEnvToDDHDistinguisher (gmwDDHOTProbRoundEnv F m n k C I x D j)) nSec) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) :=
  advantage_bind_compose_ddhOTProb_le F setup nSec
    (fun d => gmwGroupOTProtocol (F.generator d) m n k C) _
    (fun d => gmwGroupOTSim (F.generator d) m n k C) I x
    (fun d => perfectSemiHonestPrivate_gmwGroupOT (F.generator_ne_zero d) m n k C I (x nSec d)) D

/-- **Milestone C2 (deterministic, asymptotic `Negligible` corollary)**. -/
theorem negligible_advantage_gmwDDHOTProb (setup : ℕ → PMF F.Desc) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (gmwDDHOTProbProtocol F nSec d m n k C) I)
    (hDDH : ∀ j ∈ receiverOracleRounds I (gmwOT12Schedule m n k C), Negligible
      (ddhFamilyAdvantage F setup
        (F.roundEnvToDDHDistinguisher (gmwDDHOTProbRoundEnv F m n k C I x D j)))) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) :=
  negligible_of_le_sum_add_dyadic hDDH
    (fun nSec => advantage_gmwDDHOTProb_le F setup nSec m n k C I x D)

/-- **Milestone C2 (deterministic, asymptotic `F.DDH` corollary)**: under `F.DDH setup`, if each
receiver-corrupted round's reduced DDH distinguisher is PPT, the distinguishing advantage is
negligible. -/
theorem negligible_advantage_gmwDDHOTProb_of_ddh (setup : ℕ → PMF F.Desc) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (gmwDDHOTProbProtocol F nSec d m n k C) I)
    (hDDH : F.DDH setup)
    (hPPT : ∀ j ∈ receiverOracleRounds I (gmwOT12Schedule m n k C),
      PrimeOrderGroupFamily.DDHDistinguisher.IsPPT
        (F.roundEnvToDDHDistinguisher (gmwDDHOTProbRoundEnv F m n k C I x D j))) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) :=
  negligible_advantage_gmwDDHOTProb F setup m n k C I x D fun j hj => hDDH _ (hPPT j hj)

/-- **Milestone C2 (deterministic, unconditional zero-receiver-round corollary)**: with no DDH
assumption, whenever `receiverOracleRounds I (gmwOT12Schedule m n k C) = ∅`, the distinguishing
advantage is at most `senderRounds.card * (2 / 2 ^ nSec)`. -/
theorem advantage_gmwDDHOTProb_of_receiverRounds_empty (setup : ℕ → PMF F.Desc) (nSec m n k : ℕ)
    [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (hno : receiverOracleRounds I (gmwOT12Schedule m n k C) = ∅)
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (gmwDDHOTProbProtocol F nSec d m n k C) I) :
    setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) ≤
      ((senderOracleRounds I (gmwOT12Schedule m n k C)).card : ℝ≥0) * (2 / 2 ^ nSec) := by
  simpa [hno] using advantage_gmwDDHOTProb_le F setup nSec m n k C I x D

/-- **Milestone C2 (deterministic, empty coalition)**: exact zero advantage for `I = ∅`. -/
theorem advantage_gmwDDHOTProb_empty (setup : ℕ → PMF F.Desc) (nSec m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k))
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (gmwDDHOTProbProtocol F nSec d m n k C) ∅) :
    setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) ∅
        (fun d => gmwDDHOTProbSim F nSec d m n k C ∅) (x nSec) (D nSec) = 0 := by
  have h := advantage_gmwDDHOTProb_of_receiverRounds_empty F setup nSec m n k C ∅
    (receiverOracleRounds_empty _) x D
  rw [senderOracleRounds_empty] at h; exact nonpos_iff_eq_zero.mp (by simpa using h)

/-- Randomized plain-model fair-coin DDH-GMW protocol over a `PrimeOrderGroupFamily`. -/
@[expose] noncomputable def gmwDDHOTProbRandomizedProtocol (nSec : ℕ) (d : F.Desc)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k)) :=
  (gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C).compose
    (fun _ => F.ddhOTProbProtocol nSec d)

/-- Composed coalition simulator for `gmwDDHOTProbRandomizedProtocol`. -/
@[expose] noncomputable def gmwDDHOTProbRandomizedSim (nSec : ℕ) (d : F.Desc)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    (I : Finset (Fin m)) :=
  composeSim (gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C)
    (gmwGroupOTRandomizedSim (F.generator d) m coins n k C I) (fun _ => ddhOTProbSimAll F nSec d)

/-- Programmatic `j`-th round environment for `gmwDDHOTProbRandomizedProtocol`. -/
@[expose] noncomputable def gmwDDHOTProbRandomizedRoundEnv (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) (I : Finset (Fin m))
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C) I)
    (j nSec : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))) :=
  composeRoundEnvProg (gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C)
    (otWorld (F.Carrier d))
    (fun _ J q => (F.ddhOTProbProtocol nSec d).realJointProg noOracleWorld J q)
    (fun _ => ddhOTProbSimAll F nSec d) I (x nSec d) (D nSec d) j

/-- **Milestone C2 (randomized, concrete setup-averaged bound)** for every proper coalition
`I ≠ Finset.univ`. -/
theorem advantage_gmwDDHOTProbRandomized_le (setup : ℕ → PMF F.Desc) (nSec m coins n k : ℕ)
    [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ)
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C) I) :
    let sc₀ := gmwOT12RandomizedSchedule m coins n k C
    setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C)
        (fun _ => noOracleWorld) (fun _ => randomizedCircuitFunctionality m coins n k C) I
        (fun d => gmwDDHOTProbRandomizedSim F nSec d m coins n k C I) (x nSec) (D nSec) ≤
      (∑ j ∈ receiverOracleRounds I sc₀, ddhFamilyAdvantage F setup
        (F.roundEnvToDDHDistinguisher (gmwDDHOTProbRandomizedRoundEnv F m coins n k C I x D j))
        nSec) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) :=
  advantage_bind_compose_ddhOTProb_le F setup nSec
    (fun d => gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C) _
    (fun d => gmwGroupOTRandomizedSim (F.generator d) m coins n k C) I x
    (fun d => perfectSemiHonestPrivateProper_gmwGroupOTRandomized (F.generator_ne_zero d)
      m coins n k C I hI (x nSec d)) D

/-- **Milestone C2 (randomized, asymptotic `Negligible` corollary)** for every proper coalition
`I ≠ Finset.univ`. -/
theorem negligible_advantage_gmwDDHOTProbRandomized (setup : ℕ → PMF F.Desc)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ)
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C) I)
    (hDDH : ∀ j ∈ receiverOracleRounds I (gmwOT12RandomizedSchedule m coins n k C), Negligible
      (ddhFamilyAdvantage F setup
        (F.roundEnvToDDHDistinguisher (gmwDDHOTProbRandomizedRoundEnv F m coins n k C I x D j)))) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C)
        (fun _ => noOracleWorld) (fun _ => randomizedCircuitFunctionality m coins n k C) I
        (fun d => gmwDDHOTProbRandomizedSim F nSec d m coins n k C I) (x nSec) (D nSec) :=
  negligible_of_le_sum_add_dyadic hDDH
    (fun nSec => advantage_gmwDDHOTProbRandomized_le F setup nSec m coins n k C hI x D)

/-- **Milestone C2 (randomized, asymptotic `F.DDH` corollary)** for every proper coalition
`I ≠ Finset.univ`: under `F.DDH setup`, if each receiver-corrupted round's reduced DDH
distinguisher is PPT, the distinguishing advantage is negligible. -/
theorem negligible_advantage_gmwDDHOTProbRandomized_of_ddh (setup : ℕ → PMF F.Desc)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ)
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C) I)
    (hDDH : F.DDH setup)
    (hPPT : ∀ j ∈ receiverOracleRounds I (gmwOT12RandomizedSchedule m coins n k C),
      PrimeOrderGroupFamily.DDHDistinguisher.IsPPT
        (F.roundEnvToDDHDistinguisher (gmwDDHOTProbRandomizedRoundEnv F m coins n k C I x D j))) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C)
        (fun _ => noOracleWorld) (fun _ => randomizedCircuitFunctionality m coins n k C) I
        (fun d => gmwDDHOTProbRandomizedSim F nSec d m coins n k C I) (x nSec) (D nSec) :=
  negligible_advantage_gmwDDHOTProbRandomized F setup m coins n k C hI x D
    fun j hj => hDDH _ (hPPT j hj)

end ProbDDH

/-! ### Section 7: Unconditional End-to-End Non-Vacuity Witnesses -/

/-- Concrete 2-party Boolean AND circuit (`m = 2, n = 1, k = 1`): both parties receive the
conjunction `x 0 0 && x 1 0`. -/
private def twoPartyAndCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := Program.empty.gate ⟨Boolean.Op.and, fun j => Wire.input j⟩
  outputs := fun _ => Wire.gate 0

/-- Unconditional non-vacuity witness over `G = ZMod 5`, `q = 5`, `g = (1 : ZMod 5)` and the
2-party Boolean AND circuit (`m = 2, n = 1, k = 1`), instantiating `gmwOT12Protocol`,
`gmwGroupOTProtocol`, and `gmwDDHOTProtocol` end-to-end. -/
example :
    (PerfectSemiHonestPrivate (gmwOT12Protocol 2 1 1 twoPartyAndCircuit) (otWorld Bool)
        (.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit))
        (gmwOT12Sim 2 1 1 twoPartyAndCircuit)) ∧
    (PerfectSemiHonestPrivate (gmwGroupOTProtocol (1 : ZMod 5) 2 1 1 twoPartyAndCircuit)
        (otWorld (ZMod 5)) (.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit))
        (gmwGroupOTSim (1 : ZMod 5) 2 1 1 twoPartyAndCircuit)) ∧
    (∀ (I : Finset (Fin 2)) (x : (i : Fin 2) → BitString 1)
        (D : ProtocolDistinguisher (gmwDDHOTProtocol (1 : ZMod 5) 5 2 1 1 twoPartyAndCircuit) I),
      semiHonestAdvantage (gmwDDHOTProtocol (1 : ZMod 5) 5 2 1 1 twoPartyAndCircuit) noOracleWorld
          (.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) I
          (gmwDDHOTSim (1 : ZMod 5) 5 2 1 1 twoPartyAndCircuit I) x D ≤
        ((gmwOT12Schedule 2 1 1 twoPartyAndCircuit).oracleRounds : ℝ≥0) *
          ddhAdvantage 5 (1 : ZMod 5)
            (gmwDDHOTHybridDistinguisher (1 : ZMod 5) 5 2 1 1 twoPartyAndCircuit I x D)) := by
  have hg : (1 : ZMod 5) ≠ 0 := by decide
  have hgen : ∀ y : ZMod 5, ∃ k : ZMod 5, k • (1 : ZMod 5) = y := fun y => ⟨y, by simp⟩
  exact ⟨perfectSemiHonestPrivate_gmwOT12 2 1 1 twoPartyAndCircuit,
    perfectSemiHonestPrivate_gmwGroupOT hg 2 1 1 twoPartyAndCircuit, fun I x D =>
      semiHonestAdvantage_gmwDDHOT_le_mul_ddhAdvantage (1 : ZMod 5) 5 hg hgen 2 1 1 _ I x D⟩

end PaperLib.InformationTheory.Cryptography.ObliviousTransfer
