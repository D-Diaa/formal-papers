/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ObliviousPRF.FIPRAsymptotic
public import PaperLib.InformationTheory.Cryptography.ObliviousPRF.PSI
public import PaperLib.InformationTheory.Cryptography.ObliviousPRF.PSIAsymptotic

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.Negligible

/-!
# Fair-coin plain-model DDH-OT PSI: asymptotic security from DDH

The plain-model OPRF-based PSI of `PaperLib.InformationTheory.Cryptography.ObliviousPRF.PSI`
(`oprfPSIDDHOTProbProtocol`) draws an exactly uniform unit-exponent Naor–Reingold key and exactly
uniform FIPR blinding units, which a fair-coin machine cannot sample. This module replaces every
such coin by a fair-coin sample (`width = B + nSec` bits, reduced modulo `q` or `q - 1`), keeping
the protocol steps unchanged, and proves asymptotic semi-honest security for all four coalitions
from `F.DDH setup`.

The outer statistical step compares the fair and exact coin laws, uses the perfect privacy of the
exact sequential-OPRF and FIPR layers, and replaces the FIPR simulators inside the lifted
distinguisher by fair-coin ones (`fiprOPRFGroupOTProbSim`). The lifted distinguisher
`psiProbToBatchDistinguisher` therefore runs only fair-coin samplers, so its PPT hypothesis is
satisfiable; the batched-OPRF-hybrid step is `negligible_oprfPSI_hybrid_of_DDH_of_oracle`, and the
DDH-OT layer is `negligible_advantage_compose_ddhOTProb_of_isPPT`.

## Main definitions

* `sampleNRUnitKeyProb q L width`: a fair-coin `NRUnitKey q L`.
* `fiprOPRFBatchProbSim`, `fiprOPRFGroupOTProbSim`: fair-coin FIPR simulators.
* `oprfPSIProbProtocol`, `psiProbGroupOTProtocol`, `psiProbGroupOTSim`: the fair-coin PSI stack in
  the `otSpec G`-hybrid model.
* `psiProbDDHOTProtocol F nSec d L B mY`, `psiProbDDHOTSim`: the plain-model protocol over
  `F.ddhOTProbProtocol` and its composed simulator (not claimed PPT).
* `psiProbToBatchDistinguisher`, `psiProbHopEnv`: the fair-coin lifted distinguisher and the
  DDH-OT hop environments.

## Main results

* Generic: `closeTo_expandSimSteps`, `closeTo_composeDistinguisher_sim`,
  `closeTo_composeDistinguisher_of_closeTo`, `closeTo_composeSim_left`, `closeTo_sampleSubCoins`,
  `closeTo_compose_sampleCoins`, `steps_compose_congr`, `compose_steps_congr`.
* `closeTo_eval_sampleNRUnitKeyProb`, `closeTo_fiprOPRFGroupOTSim_prob`,
  `closeTo_coins_psiProbGroupOT`: statistical closeness of the fair and exact samplers.
* `advantage_psiProbGroupOT_le`: the outer `otWorld` setup advantage is at most the
  batched-OPRF-hybrid setup advantage plus `(1 + L + 3 * mY * L) / 2 ^ nSec`.
* `advantage_psiProbDDHOT_ne_receiver_le`, `advantage_psiProbDDHOT_receiver_le`: concrete
  setup-averaged bounds.
* `negligible_psiProbDDHOT_of_DDH`: asymptotic security from `F.DDH setup`, given at `I = {1}` a
  PPT certificate for the averaged DDH-OT hop distinguisher and a strict oracle-PPT word adversary
  computing the fair-coin lifted PSI test.

## References

* M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious Pseudorandom
  Functions*, TCC 2005, LNCS 3378, Springer, 2005, pp. 303–324.
* M. Naor and B. Pinkas, *Efficient Oblivious Transfer Protocols*, SODA '01, SIAM, 2001,
  pp. 448–457.
* O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University
  Press, 2004, Chapter 7.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousPRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Composition
open Cslib.Probability Turing.MultiTapeTM
open PaperLib.InformationTheory.Cryptography.ObliviousTransfer
open scoped ENNReal NNReal

/-! ### Generic closeness of composed coins, simulators and reductions -/

section Generic

variable {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
  {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
  {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}

/-- Expanding a simulated execution with two families of inner simulators whose output laws are
pointwise `ε`-close gives `(oracle rounds) * ε`-close expansions. -/
theorem closeTo_expandSimSteps
    (S₂ S₂' : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    {ε : ℝ≥0∞} (hS : ∀ op J qJ aJ, CloseTo (ProbComp.eval (S₂ op J qJ aJ))
      (ProbComp.eval (S₂' op J qJ aJ)) ε) (I : Finset (Fin m)) :
    ∀ {State Out : Fin m → Type} {sc₁ : Schedule m spec₁} (steps : Steps State Out sc₁)
      (stI : (i : I) → State i.1) (recvI : (i : I) → sc₁.Received i.1),
      CloseTo (ProbComp.eval (expandSimSteps S₂ I steps stI recvI))
        (ProbComp.eval (expandSimSteps S₂' I steps stI recvI)) (sc₁.oracleRounds * ε)
  | _, _, _, .done _, _, _ => by simp [expandSimSteps, Schedule.oracleRounds]
  | _, _, _, .message _ next, _, _ => by
    simp only [expandSimSteps, ProbComp.eval_bind]
    exact (closeTo_expandSimSteps S₂ S₂' hS I next _ _).bind_left _
  | _, _, _, .oracle _ next, _, _ => by
    simp only [expandSimSteps, ProbComp.eval_bind]
    refine ((hS _ _ _ _).bind fun _ _ =>
      (closeTo_expandSimSteps S₂ S₂' hS I next _ _).bind_left _).mono (le_of_eq ?_)
    simp only [Schedule.oracleRounds, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Replacing the inner simulators of `composeDistinguisher` by pointwise `ε`-close ones changes
its output law by at most `(oracle rounds) * ε`. -/
theorem closeTo_composeDistinguisher_sim {sc₁ : Schedule m spec₁} {In Coins₁ Out : Fin m → Type}
    (P : Protocol m spec₁ sc₁ In Coins₁ Out)
    (S₂ S₂' : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    {ε : ℝ≥0∞} (hS : ∀ op J qJ aJ, CloseTo (ProbComp.eval (S₂ op J qJ aJ))
      (ProbComp.eval (S₂' op J qJ aJ)) ε)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In (Schedule.ComposedCoins Coins₂ Coins₁ sc₁)
      (Schedule.compose sc₂ sc₁) i) × ((i : Fin m) → Out i) → ProbComp Bool)
    (r : ((i : I) → PartyView In Coins₁ sc₁ i) × ((i : Fin m) → Out i)) :
    CloseTo (ProbComp.eval (composeDistinguisher P S₂ I x D r))
      (ProbComp.eval (composeDistinguisher P S₂' I x D r)) (sc₁.oracleRounds * ε) := by
  simp only [composeDistinguisher, ProbComp.eval_bind]
  exact (closeTo_expandSimSteps S₂ S₂' hS I P.steps _ _).bind_left _

/-- Replacing the distinguisher of `composeDistinguisher` by a pointwise `ε`-close one changes its
output law by at most `ε`. -/
theorem closeTo_composeDistinguisher_of_closeTo {sc₁ : Schedule m spec₁}
    {In Coins₁ Out : Fin m → Type} (P : Protocol m spec₁ sc₁ In Coins₁ Out)
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (D D' : ((i : I) → PartyView In (Schedule.ComposedCoins Coins₂ Coins₁ sc₁)
      (Schedule.compose sc₂ sc₁) i) × ((i : Fin m) → Out i) → ProbComp Bool) {ε : ℝ≥0∞}
    (hD : ∀ v, CloseTo (ProbComp.eval (D v)) (ProbComp.eval (D' v)) ε)
    (r : ((i : I) → PartyView In Coins₁ sc₁ i) × ((i : Fin m) → Out i)) :
    CloseTo (ProbComp.eval (composeDistinguisher P S₂ I x D r))
      (ProbComp.eval (composeDistinguisher P S₂ I x D' r)) ε := by
  simp only [composeDistinguisher, ProbComp.eval_bind]
  exact CloseTo.bind_right _ fun _ _ => hD _

/-- Replacing the outer simulator of `composeSim` by a pointwise `ε`-close one changes its output
law by at most `ε`. -/
theorem closeTo_composeSim_left {sc₁ : Schedule m spec₁} {In Coins₁ Out : Fin m → Type}
    (P : Protocol m spec₁ sc₁ In Coins₁ Out) {I : Finset (Fin m)}
    (S₁ S₁' : CoalitionSimulator sc₁ In Coins₁ Out I)
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    {ε : ℝ≥0∞} (hS : ∀ xI yI, CloseTo (ProbComp.eval (S₁ xI yI)) (ProbComp.eval (S₁' xI yI)) ε)
    (xI : (i : I) → In i) (yI : (i : I) → Out i) :
    CloseTo (ProbComp.eval (composeSim P S₁ S₂ xI yI)) (ProbComp.eval (composeSim P S₁' S₂ xI yI))
      ε := by
  simp only [composeSim, ProbComp.eval_bind]
  exact (hS xI yI).bind_left _

/-- Subprotocol coins along an outer schedule: per-slot errors `ε op s` with `∑ s, ε op s ≤ δ` give
`(oracle rounds) * δ`-close subcoins. -/
theorem closeTo_sampleSubCoins
    (Sub Sub' : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    (ε : (op : spec₁.Op) → Fin (spec₁.arity op) → ℝ≥0∞) {δ : ℝ≥0∞}
    (hS : ∀ op s, CloseTo (ProbComp.eval ((Sub op).sampleCoins s))
      (ProbComp.eval ((Sub' op).sampleCoins s)) (ε op s))
    (hδ : ∀ op, ∑ s, ε op s ≤ δ) :
    ∀ (sc₁ : Schedule m spec₁) (i : Fin m),
      CloseTo (ProbComp.eval (sampleSubCoins Sub sc₁ i))
        (ProbComp.eval (sampleSubCoins Sub' sc₁ i)) (sc₁.oracleRounds * δ)
  | [], _ => by simp [sampleSubCoins, Schedule.oracleRounds]
  | .message _ _ _ :: rest, i => by
    simpa only [sampleSubCoins, Schedule.oracleRounds] using
      closeTo_sampleSubCoins Sub Sub' ε hS hδ rest i
  | .oracle op parties :: rest, i => by
    simp only [sampleSubCoins, ProbComp.eval_bind]
    have hslot : CloseTo (ProbComp.eval (sampleSlotCoins parties (Sub op).sampleCoins i))
        (ProbComp.eval (sampleSlotCoins parties (Sub' op).sampleCoins i)) δ := by
      refine (closeTo_eval_pi _ _ (ε op) fun s => ?_).mono (hδ op)
      split_ifs
      · simp only [ProbComp.eval_map]
        exact (hS op s).map _
      · exact (CloseTo.refl _).mono zero_le
    refine (hslot.bind fun _ _ =>
      (closeTo_sampleSubCoins Sub Sub' ε hS hδ rest i).bind_left _).mono (le_of_eq ?_)
    simp only [Schedule.oracleRounds, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Coins of composed protocols: `ε`-close outer coins and subcoins as in
`closeTo_sampleSubCoins` give `ε + (oracle rounds) * δ`-close composed coins. -/
theorem closeTo_compose_sampleCoins {sc₁ : Schedule m spec₁} {In Coins₁ Out : Fin m → Type}
    {P P' : Protocol m spec₁ sc₁ In Coins₁ Out}
    (Sub Sub' : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    {i : Fin m} {ε : ℝ≥0∞}
    (h : CloseTo (ProbComp.eval (P.sampleCoins i)) (ProbComp.eval (P'.sampleCoins i)) ε)
    (εs : (op : spec₁.Op) → Fin (spec₁.arity op) → ℝ≥0∞) {δ : ℝ≥0∞}
    (hS : ∀ op s, CloseTo (ProbComp.eval ((Sub op).sampleCoins s))
      (ProbComp.eval ((Sub' op).sampleCoins s)) (εs op s))
    (hδ : ∀ op, ∑ s, εs op s ≤ δ) :
    CloseTo (ProbComp.eval ((P.compose Sub).sampleCoins i))
      (ProbComp.eval ((P'.compose Sub').sampleCoins i)) (ε + sc₁.oracleRounds * δ) := by
  simp only [Protocol.compose, ProbComp.eval_bind]
  exact h.bind fun _ _ => (closeTo_sampleSubCoins Sub Sub' εs hS hδ sc₁ i).bind_left _

/-- `closeTo_compose_sampleCoins` with identical subprotocols. -/
theorem closeTo_compose_sampleCoins_same {sc₁ : Schedule m spec₁} {In Coins₁ Out : Fin m → Type}
    {P P' : Protocol m spec₁ sc₁ In Coins₁ Out}
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    {i : Fin m} {ε : ℝ≥0∞}
    (h : CloseTo (ProbComp.eval (P.sampleCoins i)) (ProbComp.eval (P'.sampleCoins i)) ε) :
    CloseTo (ProbComp.eval ((P.compose Sub).sampleCoins i))
      (ProbComp.eval ((P'.compose Sub).sampleCoins i)) ε := by
  simpa using closeTo_compose_sampleCoins (δ := 0) Sub Sub h (fun _ _ => 0)
    (fun _ _ => CloseTo.refl _) (fun _ => by simp)

/-- `Steps.compose` depends on the subprotocols only through their steps. -/
theorem steps_compose_congr
    {Sub Sub' : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op)}
    (h : ∀ op, (Sub op).steps = (Sub' op).steps) :
    ∀ {State Out : Fin m → Type} {sc₁ : Schedule m spec₁} (steps : Steps State Out sc₁),
      Steps.compose Sub steps = Steps.compose Sub' steps
  | _, _, _, .done _ => rfl
  | _, _, _, .message _ next => by simp only [Steps.compose, steps_compose_congr h next]
  | _, _, _, .oracle _ next => by simp only [Steps.compose, h, steps_compose_congr h next]

/-- Composed protocols with equal outer steps and equal subprotocol steps have equal steps. -/
theorem compose_steps_congr {sc₁ : Schedule m spec₁} {In Coins₁ Out : Fin m → Type}
    {P P' : Protocol m spec₁ sc₁ In Coins₁ Out} (hP : P.steps = P'.steps)
    {Sub Sub' : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op)}
    (h : ∀ op, (Sub op).steps = (Sub' op).steps) :
    (P.compose Sub).steps = (P'.compose Sub').steps := by
  simp only [Protocol.compose, hP, steps_compose_congr h]

end Generic

/-! ### Fair-coin FIPR simulators and coins -/

section FairFIPR

variable {G : Type} [AddCommGroup G] (g : G) (q L : ℕ) [NeZero q] [Module (ZMod q) G]

/-- `fiprOPRFBatchSim` with its exact uniform blinding units replaced by the fair-coin sampler
`sampleZModUnitsProb q L width`. -/
@[expose] noncomputable def fiprOPRFBatchProbSim (width : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (fiprBatchOTSchedule G q L)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Query ()) (FIPRCoins q L)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Answer ()) I :=
  if h1 : I = {1} then
    h1 ▸ fun xI yI => sampleZModUnitsProb q L width >>= fun z =>
      let y : G := yI ⟨1, by simp⟩
      pure fun i => ⟨xI i, fiprCoinsOf z i.1, fiprReceived z (unitsProdInvScalar z • y) i.1⟩
  else if h0 : I = {0} then
    h0 ▸ fun xI _ => sampleZModUnitsProb q L width >>= fun r =>
      pure fun i => ⟨xI i, fiprCoinsOf r i.1, fiprReceived (fun _ => 1) 0 i.1⟩
  else if hu : I = Finset.univ then
    hu ▸ fun xI _ => sampleZModUnitsProb q L width >>= fun r =>
      let k := xI ⟨0, Finset.mem_univ _⟩; let xv := xI ⟨1, Finset.mem_univ _⟩
      pure fun i => ⟨xI i, fiprCoinsOf r i.1,
        fiprReceived (fiprMaskedUnits k r xv) (fiprSenderMsg g k r) i.1⟩
  else
    (fin2_eq_empty_of_ne h1 h0 hu) ▸ fun _ _ => pure fun i => nomatch i.2

/-- Fair-coin counterpart of `fiprOPRFGroupOTSim`, built from `fiprOPRFBatchProbSim`. -/
@[expose] noncomputable def fiprOPRFGroupOTProbSim (B width : ℕ)
    (I : Finset (Fin 2)) :=
  composeSim (fiprOPRFSeqOTProtocol g q L)
    (composeSim (fiprOPRFBatchProtocol g q L) (fiprOPRFBatchProbSim g q L width I)
      fun _ => seqBatchOTSim L (ZMod q)ˣ)
    fun _ => zmodUnitsOTOfGroupOTSim g q B

end FairFIPR

section FairFIPRCloseness

variable {G : Type} [AddCommGroup G] (g : G) (q L : ℕ) [Fact q.Prime] [Module (ZMod q) G]

private instance : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩

/-- The exact and fair-coin FIPR batch simulators are pointwise
`L * ((q - 1) / 2 ^ width)`-close. -/
theorem closeTo_fiprOPRFBatchSim_prob (width : ℕ) (I : Finset (Fin 2)) (xI yI) :
    CloseTo (ProbComp.eval (fiprOPRFBatchSim g q L I xI yI))
      (ProbComp.eval (fiprOPRFBatchProbSim g q L width I xI yI))
      ((L : ℝ≥0) * (((q - 1 : ℕ) : ℝ≥0) / 2 ^ width) : ℝ≥0) := by
  have hu := (closeTo_eval_uniform_sampleZModUnitsProb q L width)
  unfold fiprOPRFBatchSim fiprOPRFBatchProbSim
  split_ifs with h1 h0 hU
  · subst h1
    simp only [ProbComp.eval_bind]
    exact hu.bind_left _
  · subst h0
    simp only [ProbComp.eval_bind]
    exact hu.bind_left _
  · subst hU
    simp only [ProbComp.eval_bind]
    exact hu.bind_left _
  · exact (CloseTo.refl _).mono zero_le

/-- The exact and fair-coin FIPR group-OT simulators are pointwise
`L * ((q - 1) / 2 ^ width)`-close. -/
theorem closeTo_fiprOPRFGroupOTSim_prob (B width : ℕ) (I : Finset (Fin 2))
    (xI yI) :
    CloseTo (ProbComp.eval (fiprOPRFGroupOTSim g q L B I xI yI))
      (ProbComp.eval (fiprOPRFGroupOTProbSim g q L B width I xI yI))
      ((L : ℝ≥0) * (((q - 1 : ℕ) : ℝ≥0) / 2 ^ width) : ℝ≥0) :=
  closeTo_composeSim_left _ _ _ _
    (closeTo_composeSim_left _ _ _ _ (closeTo_fiprOPRFBatchSim_prob g q L width I)) xI yI

/-- Per-party coins of the fair and exact FIPR group-OT protocols: the sender's are
`L * ((q - 1) / 2 ^ width)`-close and the receiver's agree. -/
theorem closeTo_sampleCoins_fiprOPRFGroupOTProb [DecidableEq G] (B width : ℕ) (i : Fin 2) :
    CloseTo (ProbComp.eval ((fiprOPRFGroupOTProbProtocol g q L B width).sampleCoins i))
      (ProbComp.eval ((fiprOPRFGroupOTProtocol g q L B).sampleCoins i))
      (![(((L : ℝ≥0) * (((q - 1 : ℕ) : ℝ≥0) / 2 ^ width) : ℝ≥0) : ℝ≥0∞), 0] i) := by
  refine closeTo_compose_sampleCoins_same _ (closeTo_compose_sampleCoins_same _ ?_)
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, CloseTo.refl _⟩
  change CloseTo (ProbComp.eval (sampleZModUnitsProb q L width))
    (ProbComp.eval (ProbComp.uniform (Fin L → (ZMod q)ˣ))) _
  exact closeTo_eval_uniform_sampleZModUnitsProb q L width |>.symm

end FairFIPRCloseness

/-! ### Fair-coin unit-exponent Naor–Reingold keys -/

/-- A fair-coin `NRUnitKey q L`: `α₀` from `width` fair bits reduced modulo `q`, and the unit
exponents from `sampleZModUnitsProb q L width`. -/
noncomputable def sampleNRUnitKeyProb (q L width : ℕ) : ProbComp (NRUnitKey q L) := do
  let a ← ProbComp.sampleModNat width q
  let u ← sampleZModUnitsProb q L width
  return ((a : ZMod q), u)

/-- The fair-coin key is within `q / 2 ^ width + L * ((q - 1) / 2 ^ width)` of the uniform
`NRUnitKey q L`. -/
theorem closeTo_eval_sampleNRUnitKeyProb (q L width : ℕ) [Fact q.Prime] :
    CloseTo (ProbComp.eval (sampleNRUnitKeyProb q L width))
      (PMF.uniformOfFintype (NRUnitKey q L))
      ((q : ℝ≥0) / 2 ^ width + (L : ℝ≥0) * (((q - 1 : ℕ) : ℝ≥0) / 2 ^ width) : ℝ≥0) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have h1 : CloseTo ((ProbComp.eval (ProbComp.sampleModNat width q)).map (Nat.cast : ℕ → ZMod q))
      (PMF.uniformOfFintype (ZMod q)) ((q : ℝ≥0) / 2 ^ width : ℝ≥0) := by
    refine closeTo_of_dist_le ?_
    have h := ProbComp.dist_map_natCast_eval_sampleModNat_le width q
    simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat] using h
  have heval : ProbComp.eval (sampleNRUnitKeyProb q L width) =
      ((ProbComp.eval (ProbComp.sampleModNat width q)).map (Nat.cast : ℕ → ZMod q)).bind fun a =>
        (ProbComp.eval (sampleZModUnitsProb q L width)).map fun u => (a, u) := by
    simp only [sampleNRUnitKeyProb, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map,
      Function.comp_def]
    rfl
  rw [heval, ← PMF.uniformOfFintype_prod, ENNReal.coe_add]
  exact h1.bind fun _ _ => (closeTo_eval_sampleZModUnitsProb q L width).map _

/-! ### Fair-coin PSI protocols -/

section FairPSI

variable {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q L B mY : ℕ) [NeZero q]
  [Module (ZMod q) G]

/-- OPRF-PSI over the unit-exponent Naor–Reingold PRF with the fair-coin key
`sampleNRUnitKeyProb q L width`. -/
@[expose] noncomputable def oprfPSIProbProtocol (width : ℕ) :=
  oprfPSIProtocolOf mY (sampleNRUnitKeyProb q L width) (nrUnitEval g)

/-- Fair-coin OPRF-PSI in the `otSpec G`-hybrid model: the composition layers of
`oprfPSIGroupOTProtocol`, with fair key and the fair-coin FIPR protocol. -/
@[expose] noncomputable def psiProbGroupOTProtocol (width : ℕ) :=
  ((oprfPSIProbProtocol g q L mY width).compose
    fun _ => seqBatchOPRF mY (NRUnitKey q L) (BitString L) G).compose
    fun _ => fiprOPRFGroupOTProbProtocol g q L B width

/-- Outer simulator for `psiProbGroupOTProtocol`: `oprfPSISeqOPRFSim` expanded by the fair-coin
FIPR simulator `fiprOPRFGroupOTProbSim` (not claimed PPT: `oprfPSISim` samples exactly). -/
@[expose] noncomputable def psiProbGroupOTSim (width : ℕ) (I : Finset (Fin 2)) :=
  composeSim (oprfPSISeqOPRFProtocol g q L mY) (oprfPSISeqOPRFSim g q L mY I)
    fun _ => fiprOPRFGroupOTProbSim g q L B width

/-- The fair-coin and exact PSI group-OT protocols have the same steps. -/
theorem steps_psiProbGroupOT (width : ℕ) :
    (psiProbGroupOTProtocol g q L B mY width).steps = (oprfPSIGroupOTProtocol g q L B mY).steps :=
  compose_steps_congr (compose_steps_congr rfl fun _ => rfl) fun _ =>
    compose_steps_congr (compose_steps_congr rfl fun _ => rfl) fun _ => rfl

end FairPSI

/-- The outer schedule of the FIPR layer of the PSI stack has `mY` oracle rounds. -/
theorem oracleRounds_psiSeqOPRFSchedule (q L mY : ℕ) (G : Type) :
    (Schedule.compose (fun _ => seqOPRFSchedule mY (NRUnitKey q L) (BitString L) G)
      (oprfPSISchedule mY (NRUnitKey q L) (BitString L) G)).oracleRounds = mY := by
  rw [oracleRounds_compose_const (c := mY) _ _ (fun _ => oracleRounds_seqOPRFSchedule ..),
    oracleRounds_oprfPSISchedule, mul_one]

section FairPSICloseness

variable {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q L B mY : ℕ) [Fact q.Prime]
  [Module (ZMod q) G]

private instance : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩

/-- The fair and exact joint coin laws of the PSI group-OT protocol are close: the key error plus
`2 * mY` FIPR blinding errors. -/
theorem closeTo_coins_psiProbGroupOT (width : ℕ) :
    CloseTo (ProbComp.eval (OracleComp.pi (psiProbGroupOTProtocol g q L B mY width).sampleCoins))
      (ProbComp.eval (OracleComp.pi (oprfPSIGroupOTProtocol g q L B mY).sampleCoins))
      (((q : ℝ≥0) / 2 ^ width + (1 + 2 * mY) * ((L : ℝ≥0) * (((q - 1 : ℕ) : ℝ≥0) / 2 ^ width)) :
        ℝ≥0) : ℝ≥0∞) := by
  set e : ℝ≥0 := (L : ℝ≥0) * (((q - 1 : ℕ) : ℝ≥0) / 2 ^ width)
  set κ : ℝ≥0 := (q : ℝ≥0) / 2 ^ width + e
  have hkey : ∀ i : Fin 2,
      CloseTo (ProbComp.eval ((oprfPSIProbProtocol g q L mY width).sampleCoins i))
        (ProbComp.eval ((oprfPSIProtocol g q L mY).sampleCoins i)) (![(κ : ℝ≥0∞), 0] i) := by
    refine Fin.forall_fin_two.2 ⟨?_, CloseTo.refl _⟩
    change CloseTo (ProbComp.eval (sampleNRUnitKeyProb q L width))
      (ProbComp.eval (ProbComp.uniform (NRUnitKey q L))) κ
    rw [ProbComp.eval_uniform]
    exact closeTo_eval_sampleNRUnitKeyProb q L width
  have hparty : ∀ i : Fin 2,
      CloseTo (ProbComp.eval ((psiProbGroupOTProtocol g q L B mY width).sampleCoins i))
        (ProbComp.eval ((oprfPSIGroupOTProtocol g q L B mY).sampleCoins i))
        (![(κ : ℝ≥0∞), 0] i + (mY : ℝ≥0∞) * e) := fun i => by
    have h := closeTo_compose_sampleCoins (δ := (e : ℝ≥0∞))
      (fun _ => fiprOPRFGroupOTProbProtocol g q L B width)
      (fun _ => fiprOPRFGroupOTProtocol g q L B)
      (closeTo_compose_sampleCoins_same
        (fun _ => seqBatchOPRF mY (NRUnitKey q L) (BitString L) G) (hkey i))
      (fun _ s => ![(e : ℝ≥0∞), 0] s)
      (fun _ s => closeTo_sampleCoins_fiprOPRFGroupOTProb g q L B width s)
      (fun _ => le_of_eq (by simp [Fin.sum_univ_two]))
    rwa [oracleRounds_psiSeqOPRFSchedule] at h
  refine (closeTo_eval_pi _ _ _ hparty).mono (le_of_eq ?_)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, κ]
  push_cast
  ring

end FairPSICloseness

/-! ### Plain-model fair-coin DDH-OT PSI -/

section ProbDDHPSI

variable (F : PrimeOrderGroupFamily)

/-- Plain-model fair-coin OPRF-PSI over `F.ddhOTProbProtocol`, with `B + nSec` fair bits per
sampled exponent. -/
@[expose] noncomputable def psiProbDDHOTProtocol (nSec : ℕ) (d : F.Desc) (L B mY : ℕ) :=
  (psiProbGroupOTProtocol (F.generator d) (F.order d) L B mY (B + nSec)).compose
    fun _ => F.ddhOTProbProtocol nSec d

/-- Composed simulator for `psiProbDDHOTProtocol` (not claimed PPT). -/
@[expose] noncomputable def psiProbDDHOTSim (nSec : ℕ) (d : F.Desc) (L B mY : ℕ)
    (I : Finset (Fin 2)) :=
  composeSim (psiProbGroupOTProtocol (F.generator d) (F.order d) L B mY (B + nSec))
    (psiProbGroupOTSim (F.generator d) (F.order d) L B mY (B + nSec) I)
    fun _ => ddhOTProbSimAll F nSec d

/-- Lift a distinguisher against `psiProbDDHOTProtocol` to the batched-OPRF-hybrid
`oprfPSIProtocol`, expanding every oracle call by a **fair-coin** simulator (`ddhOTProbSimAll`,
`fiprOPRFGroupOTProbSim`, and the deterministic `seqBatchOPRFSim`). -/
@[expose] noncomputable def psiProbToBatchDistinguisher (nSec : ℕ) (d : F.Desc) (L B mY : ℕ)
    (I : Finset (Fin 2)) (x : (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : ProtocolDistinguisher (psiProbDDHOTProtocol F nSec d L B mY) I) :
    ProtocolDistinguisher (oprfPSIProtocol (F.generator d) (F.order d) L mY) I :=
  composeDistinguisher (oprfPSIProtocol (F.generator d) (F.order d) L mY)
    (fun _ => seqBatchOPRFSim mY (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)) I x
    (composeDistinguisher (oprfPSISeqOPRFProtocol (F.generator d) (F.order d) L mY)
      (fun _ => fiprOPRFGroupOTProbSim (F.generator d) (F.order d) L B (B + nSec)) I x
      (composeDistinguisher (psiProbGroupOTProtocol (F.generator d) (F.order d) L B mY (B + nSec))
        (fun _ => ddhOTProbSimAll F nSec d) I x D))

/-- Hybrid hop environments of `psiProbDDHOTProtocol`; they run only fair-coin programs. -/
@[expose] noncomputable def psiProbHopEnv (L B mY : ℕ → ℕ) (I : Finset (Fin 2))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L n)) (mY n) i)
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (psiProbDDHOTProtocol F n d (L n) (B n) (mY n)) I)
    (j n : ℕ) (d : F.Desc) : ProbComp (Bool ⊕ DDHOTChallenge F d) :=
  composeDDHOTProbHopEnv F
    (fun n d => psiProbGroupOTProtocol (F.generator d) (F.order d) (L n) (B n) (mY n) (B n + n))
    I x D j n d

end ProbDDHPSI

/-! ### Outer statistical reduction to the batched-OPRF hybrid -/

private theorem advantage_le_add_of_closeTo_right' {g₁ g₂ g₃ : PMF Bool} {ε : ℝ≥0}
    (h : CloseTo g₂ g₃ ε) : Game.advantage g₁ g₂ ≤ Game.advantage g₁ g₃ + ε :=
  (Game.advantage_triangle g₁ g₃ g₂).trans
    (add_le_add le_rfl (Game.closeTo_iff_advantage_le.1 h.symm))

private theorem div_two_pow_add_le {a B n : ℕ} (h : a ≤ 2 ^ B) :
    (a : ℝ≥0) / 2 ^ (B + n) ≤ 1 / 2 ^ n := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem psi_outer_numeric {q L mY B n : ℕ} (hq : q ≤ 2 ^ B) :
    (q : ℝ≥0) / 2 ^ (B + n) +
        (1 + 2 * mY) * ((L : ℝ≥0) * (((q - 1 : ℕ) : ℝ≥0) / 2 ^ (B + n))) +
        mY * ((L : ℝ≥0) * (((q - 1 : ℕ) : ℝ≥0) / 2 ^ (B + n))) ≤
      ((1 + L + 3 * mY * L : ℕ) : ℝ≥0) / 2 ^ n := by
  have h1 := div_two_pow_add_le (n := n) hq
  have h2 := div_two_pow_add_le (n := n) (show q - 1 ≤ 2 ^ B by omega)
  calc _ ≤ 1 / 2 ^ n + (1 + 2 * mY) * ((L : ℝ≥0) * (1 / 2 ^ n)) +
        mY * ((L : ℝ≥0) * (1 / 2 ^ n)) := by gcongr
    _ = _ := by push_cast; ring

section Outer

variable (F : PrimeOrderGroupFamily)

/-- **Outer statistical reduction.** The setup-averaged outer advantage of the fair-coin PSI
group-OT protocol in `otWorld` (against the composed reduction of `D`) is at most the
batched-OPRF-hybrid setup advantage of `oprfPSIProtocol` against the fair-coin lifted
distinguisher `psiProbToBatchDistinguisher`, plus `(1 + L + 3 * mY * L) / 2 ^ nSec`. -/
theorem advantage_psiProbGroupOT_le (setup : PMF F.Desc) (L B mY nSec : ℕ)
    (hB : ∀ d ∈ setup.support, F.order d ≤ 2 ^ B) (I : Finset (Fin 2))
    (x : (d : F.Desc) → (i : Fin 2) → PSIIn (BitString L) mY i)
    (D : (d : F.Desc) → ProtocolDistinguisher (psiProbDDHOTProtocol F nSec d L B mY) I) :
    setupSemiHonestAdvantageDep setup
        (fun d => psiProbGroupOTProtocol (F.generator d) (F.order d) L B mY (B + nSec))
        (fun d => otWorld (F.Carrier d)) (fun _ => psiFunctionality) I
        (fun d => psiProbGroupOTSim (F.generator d) (F.order d) L B mY (B + nSec) I) x
        (fun d => composeDistinguisher
          (psiProbGroupOTProtocol (F.generator d) (F.order d) L B mY (B + nSec))
          (fun _ => ddhOTProbSimAll F nSec d) I (x d) (D d)) ≤
      setupSemiHonestAdvantageDep setup (fun d => oprfPSIProtocol (F.generator d) (F.order d) L mY)
          (fun d => batchOPRFWorld (nrUnitEval (F.generator d))) (fun _ => psiFunctionality) I
          (fun d => oprfPSISim (F.generator d) (F.order d) L mY I) x
          (fun d => psiProbToBatchDistinguisher F nSec d L B mY I (x d) (D d)) +
        ((1 + L + 3 * mY * L : ℕ) : ℝ≥0) / 2 ^ nSec := by
  let Dg (d : F.Desc) := composeDistinguisher
    (psiProbGroupOTProtocol (F.generator d) (F.order d) L B mY (B + nSec))
    (fun _ => ddhOTProbSimAll F nSec d) I (x d) (D d)
  let Dseq (d : F.Desc) := composeDistinguisher
    (oprfPSISeqOPRFProtocol (F.generator d) (F.order d) L mY)
    (fun _ => fiprOPRFGroupOTProbSim (F.generator d) (F.order d) L B (B + nSec)) I (x d) (Dg d)
  let Dseq' (d : F.Desc) := composeDistinguisher
    (oprfPSISeqOPRFProtocol (F.generator d) (F.order d) L mY)
    (fun _ => fiprOPRFGroupOTSim (F.generator d) (F.order d) L B) I (x d) (Dg d)
  let Dbatch' (d : F.Desc) := composeDistinguisher
    (oprfPSIProtocol (F.generator d) (F.order d) L mY)
    (fun _ => seqBatchOPRFSim mY (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)) I (x d)
    (Dseq' d)
  unfold setupSemiHonestAdvantageDep
  have hideal : (setup.bind fun d => (ProbComp.eval (idealJoint psiFunctionality I
        (psiProbGroupOTSim (F.generator d) (F.order d) L B mY (B + nSec) I) (x d))).bind
        fun r => ProbComp.eval (Dg d r)) =
      setup.bind fun d => (ProbComp.eval (idealJoint psiFunctionality I
        (oprfPSISim (F.generator d) (F.order d) L mY I) (x d))).bind
        fun r => ProbComp.eval (psiProbToBatchDistinguisher F nSec d L B mY I (x d) (D d) r) := by
    refine congrArg setup.bind (funext fun d => ?_)
    have h1 := eval_idealJoint_composeSim_bind
      (oprfPSISeqOPRFProtocol (F.generator d) (F.order d) L mY) psiFunctionality I
      (oprfPSISeqOPRFSim (F.generator d) (F.order d) L mY I)
      (fun _ => fiprOPRFGroupOTProbSim (F.generator d) (F.order d) L B (B + nSec)) (x d) (Dg d)
    have h2 := eval_idealJoint_composeSim_bind (oprfPSIProtocol (F.generator d) (F.order d) L mY)
      psiFunctionality I (oprfPSISim (F.generator d) (F.order d) L mY I)
      (fun _ => seqBatchOPRFSim mY (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d))
      (x d) (Dseq d)
    simp only [ProbComp.eval_bind] at h1 h2
    exact h1.trans h2
  rw [hideal]
  refine advantage_le_add_of_closeTo_right' (CloseTo.bind_right _ fun d hd => ?_)
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hcoins := (closeTo_realJoint_of_closeTo_coins _ _
    (steps_psiProbGroupOT (F.generator d) (F.order d) L B mY (B + nSec))
    (closeTo_coins_psiProbGroupOT (F.generator d) (F.order d) L B mY (B + nSec))
    (otWorld (F.Carrier d)) I (x d)).bind_left fun r => ProbComp.eval (Dg d r)
  have heq : ((oprfPSIGroupOTProtocol (F.generator d) (F.order d) L B mY).realJoint
        (otWorld (F.Carrier d)) I (x d)).bind (fun r => ProbComp.eval (Dg d r)) =
      ((oprfPSIProtocol (F.generator d) (F.order d) L mY).realJoint
        (batchOPRFWorld (nrUnitEval (F.generator d))) I (x d)).bind
        fun r => ProbComp.eval (Dbatch' d r) :=
    (Protocol.bind_realJoint_compose (P := oprfPSISeqOPRFProtocol (F.generator d) (F.order d) L mY)
      (W₁ := oprfWorld (nrUnitEval (F.generator d))) (W₂ := otWorld (F.Carrier d))
      (fun _ => perfectSemiHonestPrivate_fiprOPRFGroupOT (F.generator_ne_zero d) (hB d hd))
      I (x d) (Dg d)).trans (Protocol.bind_realJoint_compose
        (P := oprfPSIProtocol (F.generator d) (F.order d) L mY)
        (W₁ := batchOPRFWorld (nrUnitEval (F.generator d)))
        (W₂ := oprfWorld (nrUnitEval (F.generator d)))
        (fun _ => perfectSemiHonestPrivate_seqBatchOPRF mY (nrUnitEval (F.generator d)))
        I (x d) _)
  rw [heq] at hcoins
  have hD : ∀ v, CloseTo (ProbComp.eval (Dseq' d v)) (ProbComp.eval (Dseq d v))
      ((mY : ℝ≥0∞) * ((L : ℝ≥0) * (((F.order d - 1 : ℕ) : ℝ≥0) / 2 ^ (B + nSec)) : ℝ≥0)) :=
    fun v => by
      have h := closeTo_composeDistinguisher_sim
        (oprfPSISeqOPRFProtocol (F.generator d) (F.order d) L mY)
        (fun _ => fiprOPRFGroupOTSim (F.generator d) (F.order d) L B)
        (fun _ => fiprOPRFGroupOTProbSim (F.generator d) (F.order d) L B (B + nSec))
        (fun _ J qJ aJ => closeTo_fiprOPRFGroupOTSim_prob (F.generator d) (F.order d) L B
          (B + nSec) J qJ aJ) I (x d) (Dg d) v
      rwa [oracleRounds_psiSeqOPRFSchedule] at h
  have hsim : CloseTo (((oprfPSIProtocol (F.generator d) (F.order d) L mY).realJoint
        (batchOPRFWorld (nrUnitEval (F.generator d))) I (x d)).bind
        fun r => ProbComp.eval (Dbatch' d r))
      (((oprfPSIProtocol (F.generator d) (F.order d) L mY).realJoint
        (batchOPRFWorld (nrUnitEval (F.generator d))) I (x d)).bind
        fun r => ProbComp.eval (psiProbToBatchDistinguisher F nSec d L B mY I (x d) (D d) r))
      ((mY : ℝ≥0∞) * ((L : ℝ≥0) * (((F.order d - 1 : ℕ) : ℝ≥0) / 2 ^ (B + nSec)) : ℝ≥0)) :=
    CloseTo.bind_right _ fun r _ =>
      closeTo_composeDistinguisher_of_closeTo _ _ I (x d) (Dseq' d) (Dseq d) hD r
  beta_reduce
  refine (hcoins.trans hsim).mono ?_
  have hn := psi_outer_numeric (L := L) (mY := mY) (n := nSec) (hB d hd)
  exact_mod_cast hn

end Outer

/-! ### Concrete and asymptotic plain-model bounds -/

section PlainModel

variable (F : PrimeOrderGroupFamily)

/-- **Concrete non-receiver bound** for `psiProbDDHOTProtocol` (`I ≠ {1}`): the outer statistical
term, `4 * mY * maxX * E[1 / q]`, and at the sender the DDH-OT term `(mY * (L * B)) * 2 / 2 ^ nSec`.
No computational assumption is used. -/
theorem advantage_psiProbDDHOT_ne_receiver_le (setup : ℕ → PMF F.Desc) (L B mY maxX nSec : ℕ)
    (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B) {I : Finset (Fin 2)} (h1 : I ≠ {1})
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString L) mY i)
    (hx : ∀ d, (x nSec d 0).card ≤ maxX)
    (D : (n : ℕ) → (d : F.Desc) → ProtocolDistinguisher (psiProbDDHOTProtocol F n d L B mY) I) :
    setupSemiHonestAdvantage (setup nSec) (fun d => psiProbDDHOTProtocol F nSec d L B mY)
        (fun _ => noOracleWorld) (fun _ => psiFunctionality) I
        (fun d => psiProbDDHOTSim F nSec d L B mY I) (x nSec) (D nSec) ≤
      ((1 + L + 3 * mY * L : ℕ) : ℝ≥0) / 2 ^ nSec +
        ((4 * (mY * maxX) : ℕ) : ℝ≥0) * (∑' d, setup nSec d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        if I = {0} then ((mY * (L * B) : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  have hle := advantage_bind_compose_ddhOTProb_refl_le F setup nSec (mY * (L * B))
    (fun d => psiProbGroupOTProtocol (F.generator d) (F.order d) L B mY (B + nSec))
    (fun _ => psiFunctionality)
    (fun d I => psiProbGroupOTSim (F.generator d) (F.order d) L B mY (B + nSec) I)
    (fun d => le_of_eq (oracleRounds_oprfPSIGroupOTSchedule (F.Carrier d) (F.order d) L B mY))
    (fun d => allReflOracleRounds_oprfPSIGroupOTSchedule (F.Carrier d) (F.order d) L B mY) I x D
  dsimp only at hle
  rw [ite_eq_right h1] at hle
  unfold psiProbDDHOTProtocol psiProbDDHOTSim
  refine hle.trans (add_le_add ?_ le_rfl)
  exact (advantage_psiProbGroupOT_le F (setup nSec) L B mY nSec hB I (x nSec) (D nSec)).trans
    ((add_le_add (advantage_oprfPSI_setup_ne_receiver_le F (setup nSec) L mY maxX h1 (x nSec) hx
      _) le_rfl).trans_eq (add_comm _ _))

/-- **Concrete corrupted-receiver bound** for `psiProbDDHOTProtocol` (`I = {1}`): the outer
statistical term, `mY * maxX * E[1 / q]`, the word-level PRF advantage of any oracle adversary
`A` matching the fair-coin lifted test, and `dyadicSize (mY * (L * B))` times the DDH advantage
of the one averaged hop distinguisher plus `14 / 2 ^ nSec`. -/
theorem advantage_psiProbDDHOT_receiver_le (setup : ℕ → PMF F.Desc) (L B mY : ℕ → ℕ)
    (maxX nSec : ℕ) (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B nSec)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L n)) (mY n) i)
    (hx : ∀ d, (x nSec d 0).card ≤ maxX)
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (psiProbDDHOTProtocol F n d (L n) (B n) (mY n)) {1})
    (A : OracleDistinguisher) (hA : OraclePSITestMatch F L mY x
      (fun n d => psiProbToBatchDistinguisher F n d (L n) (B n) (mY n) {1} (x n d) (D n d)) A) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => psiProbDDHOTProtocol F nSec d (L nSec) (B nSec) (mY nSec))
        (fun _ => noOracleWorld) (fun _ => psiFunctionality) {1}
        (fun d => psiProbDDHOTSim F nSec d (L nSec) (B nSec) (mY nSec) {1}) (x nSec) (D nSec) ≤
      ((1 + L nSec + 3 * mY nSec * L nSec : ℕ) : ℝ≥0) / 2 ^ nSec +
        (((mY nSec * maxX : ℕ) : ℝ≥0) *
            (∑' d, setup nSec d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          Game.advantage (nrUnitWordRealGame F setup L A nSec)
            (F.naorReingoldWordIdealGame setup L A nSec)) +
        (dyadicSize (mY nSec * (L nSec * B nSec)) : ℝ≥0) *
          (ddhFamilyAdvantage F setup (F.roundEnvToDDHDistinguisher
            (averagedHopEnv F (fun n => mY n * (L n * B n)) (psiProbHopEnv F L B mY {1} x D)))
            nSec + 14 / 2 ^ nSec) := by
  unfold psiProbDDHOTProtocol psiProbDDHOTSim
  refine (advantage_bind_compose_ddhOTProb_receiver_le_averagedHop F setup nSec
    (fun n => mY n * (L n * B n))
    (fun d => psiProbGroupOTProtocol (F.generator d) (F.order d) (L nSec) (B nSec) (mY nSec)
      (B nSec + nSec))
    (fun _ => psiFunctionality)
    (fun d => psiProbGroupOTSim (F.generator d) (F.order d) (L nSec) (B nSec) (mY nSec)
      (B nSec + nSec) {1})
    (fun d => le_of_eq (oracleRounds_oprfPSIGroupOTSchedule (F.Carrier d) (F.order d) (L nSec)
      (B nSec) (mY nSec)))
    (fun d => allReflOracleRounds_oprfPSIGroupOTSchedule (F.Carrier d) (F.order d) (L nSec)
      (B nSec) (mY nSec))
    (x nSec) (D nSec) (psiProbHopEnv F L B mY {1} x D) fun _ _ => rfl).trans
    (add_le_add ?_ le_rfl)
  exact (advantage_psiProbGroupOT_le F (setup nSec) (L nSec) (B nSec) (mY nSec) nSec hB {1}
    (x nSec) (D nSec)).trans ((add_le_add (advantage_oprfPSI_setup_receiver_le F setup L mY maxX
      nSec x hx _ A hA) le_rfl).trans_eq (add_comm _ _))

/-- **Asymptotic plain-model security of the fair-coin DDH-OT PSI from DDH.** For a
polynomial-time input length `L`, polynomially bounded `B mY maxX` with `F.order d ≤ 2 ^ B n` on
`(setup n).support` and `|x n d 0| ≤ maxX n`, every coalition `I`, inputs `x` and distinguishers
`D`, the setup-averaged advantage is negligible under `F.DDH setup`, provided that at the receiver
`I = {1}`: the one averaged DDH-OT hop distinguisher is strict PPT (`hppt`; its environments run
only fair-coin programs), and some strict oracle-PPT word adversary computes the fair-coin lifted
PSI test (`hA`; the lifted distinguisher runs only fair-coin simulators). -/
theorem negligible_psiProbDDHOT_of_DDH (setup : ℕ → PMF F.Desc) (hDDH : F.DDH setup)
    (L B mY maxX : ℕ → ℕ) (hL : ComputableInPolyTime L encUnary encUnary)
    (hBpoly : PolynomiallyBounded B) (hmY : PolynomiallyBounded mY)
    (hmaxX : PolynomiallyBounded maxX)
    (hB : ∀ n, ∀ d ∈ (setup n).support, F.order d ≤ 2 ^ B n) (I : Finset (Fin 2))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L n)) (mY n) i)
    (hx : ∀ n d, (x n d 0).card ≤ maxX n)
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (psiProbDDHOTProtocol F n d (L n) (B n) (mY n)) I)
    (hppt : I = {1} → (F.roundEnvToDDHDistinguisher
      (averagedHopEnv F (fun n => mY n * (L n * B n)) (psiProbHopEnv F L B mY I x D))).IsPPT)
    (hA : I = {1} → ∃ A : OracleDistinguisher, IsOraclePPT encBool A ∧
      OraclePSITestMatch F L mY x
        (fun n d => psiProbToBatchDistinguisher F n d (L n) (B n) (mY n) I (x n d) (D n d)) A) :
    Negligible fun n =>
      setupSemiHonestAdvantage (setup n) (fun d => psiProbDDHOTProtocol F n d (L n) (B n) (mY n))
        (fun _ => noOracleWorld) (fun _ => psiFunctionality) I
        (fun d => psiProbDDHOTSim F n d (L n) (B n) (mY n) I) (x n) (D n) := by
  have hLpoly : PolynomiallyBounded L := ComputableInPolyTime.polynomiallyBounded hL
  have hc : Negligible fun n => ((1 + L n + 3 * mY n * L n : ℕ) : ℝ≥0) / 2 ^ n :=
    (((PolynomiallyBounded.const 1).add hLpoly).add
      (((PolynomiallyBounded.const 3).mul hmY).mul hLpoly)).negligible_div_two_pow
  have hhyb := negligible_oprfPSI_hybrid_of_DDH_of_oracle F hDDH hL hmY hmaxX I x hx
    (fun n d => psiProbToBatchDistinguisher F n d (L n) (B n) (mY n) I (x n d) (D n d)) hA
  unfold psiProbDDHOTProtocol psiProbDDHOTSim
  exact negligible_advantage_compose_ddhOTProb_of_isPPT F setup hDDH
    (fun n => mY n * (L n * B n)) (hmY.mul (hLpoly.mul hBpoly))
    (fun n d => psiProbGroupOTProtocol (F.generator d) (F.order d) (L n) (B n) (mY n) (B n + n))
    (fun _ _ => psiFunctionality)
    (fun n d I => psiProbGroupOTSim (F.generator d) (F.order d) (L n) (B n) (mY n) (B n + n) I)
    (fun n d => le_of_eq (oracleRounds_oprfPSIGroupOTSchedule (F.Carrier d) (F.order d) (L n)
      (B n) (mY n)))
    (fun n d => allReflOracleRounds_oprfPSIGroupOTSchedule (F.Carrier d) (F.order d) (L n) (B n)
      (mY n))
    I x D
    (negligible_of_le (hhyb.add hc) fun n =>
      advantage_psiProbGroupOT_le F (setup n) (L n) (B n) (mY n) n (hB n) I (x n) (D n))
    hppt

end PlainModel

/-! ### Non-vacuity witnesses -/

/-- Unconditional `schnorrGroups` witness at `(23, 11, 2)` with `L = 1`, `B = 4`, `mY = 1`,
`|X| ≤ 1`, `nSec = 6`: the sender-coalition advantage of the fair-coin DDH-OT PSI is at most
`13 / 64 + 4 / 11 < 1`. -/
example :
    ∃ d₀ : schnorrGroups.Desc, schnorrGroups.order d₀ = 11 ∧
      (∀ (x : (n : ℕ) → (d : schnorrGroups.Desc) → (i : Fin 2) → PSIIn (BitString 1) 1 i),
        (∀ d, (x 6 d 0).card ≤ 1) →
        ∀ D : (n : ℕ) → (d : schnorrGroups.Desc) →
          ProtocolDistinguisher (psiProbDDHOTProtocol schnorrGroups n d 1 4 1) {0},
        setupSemiHonestAdvantage (PMF.pure d₀)
            (fun d => psiProbDDHOTProtocol schnorrGroups 6 d 1 4 1) (fun _ => noOracleWorld)
            (fun _ => psiFunctionality) {0} (fun d => psiProbDDHOTSim schnorrGroups 6 d 1 4 1 {0})
            (x 6) (D 6) ≤ 13 / 64 + 4 / 11) ∧
      (13 / 64 + 4 / 11 : ℝ≥0) < 1 := by
  let d₀ : schnorrGroups.Desc :=
    ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  have hq : schnorrGroups.order d₀ = 11 := rfl
  refine ⟨d₀, hq, fun x hx D => ?_, by norm_num⟩
  have h := advantage_psiProbDDHOT_ne_receiver_le schnorrGroups (fun _ => PMF.pure d₀) 1 4 1 1 6
    (fun d hd => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hd
      exact hd ▸ (by decide : schnorrGroups.order d₀ ≤ 2 ^ 4)) (by decide) x hx D
  rw [ite_eq_left rfl] at h
  refine h.trans (le_of_eq ?_)
  rw [tsum_eq_single d₀ fun d hd => by simp [PMF.pure_apply, hd], PMF.pure_apply_self, one_mul,
    hq]
  norm_num [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]

/-- With `L = 0` the receiver-side DDH-OT PPT hypothesis of `negligible_psiProbDDHOT_of_DDH` holds
unconditionally: the averaged hop distinguisher decides `false` after one fair coin. -/
example (F : PrimeOrderGroupFamily) (B mY : ℕ → ℕ)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString 0) (mY n) i)
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (psiProbDDHOTProtocol F n d 0 (B n) (mY n)) {1}) :
    (F.roundEnvToDDHDistinguisher (averagedHopEnv F (fun n => mY n * (0 * B n))
      (psiProbHopEnv F (fun _ => 0) B mY {1} x D))).IsPPT :=
  (ComputableInPolyTime.const false).isPPTOn.congr fun a => by
    simp [PrimeOrderGroupFamily.roundEnvToDDHDistinguisher, eval_averagedHopEnv]

end PaperLib.InformationTheory.Cryptography.ObliviousPRF
