/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ObliviousPRF.AveragedHopDDHOT
public import PaperLib.InformationTheory.Cryptography.ObliviousPRF.FIPR
public import PaperLib.InformationTheory.Cryptography.ObliviousPRF.SamplingPPT

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.Negligible

/-!
# Fair-coin Freedman–Ishai–Pinkas–Reingold OPRF: asymptotic plain-model security

The FIPR (TCC 2005, §4.1) OPRF in `PaperLib.InformationTheory.Cryptography.ObliviousPRF.FIPR` lets
the sender draw exactly uniform blinding units `r : Fin L → (ZMod q)ˣ`, which a fair-coin machine
cannot do when `q - 1` is not a power of two. This module replaces those coins by the fair-coin
sampler `sampleZModUnitsProb q L width` (each unit from `width` fair bits reduced modulo `q - 1`),
keeping the protocol steps unchanged, so that every coin the protocol draws is a fair-coin (dyadic)
sample.

## Main definitions

* `fiprOPRFBatchProbProtocol g q L width`: `fiprOPRFBatchProtocol` with fair-coin sender coins.
* `fiprOPRFGroupOTProbProtocol g q L B width`: the same two composition layers as
  `fiprOPRFGroupOTProtocol` (sequential batch OT, then bit-decomposition into `otSpec G`).
* `fiprProbDDHOTProtocol F nSec d L B`, `fiprProbDDHOTSim F nSec d L B I`: the plain-model protocol
  over `F.ddhOTProbProtocol`, with `width = B + nSec`, and its composed simulator, which reuses the
  exact outer simulator `fiprOPRFGroupOTSim`.
* `fiprProbHopEnv F L B I x D`: the hybrid hop environments of the fair-coin protocol.

## Main results

* `closeTo_coins_fiprOPRFGroupOTProb`: the fair and exact joint coin laws are
  `L * ((q - 1) / 2 ^ width)`-close.
* `advantage_fiprOPRFGroupOTProb_le`: the setup-averaged outer advantage of the fair protocol
  against the exact simulator in `otWorld` is at most `L / 2 ^ nSec` when `F.order d ≤ 2 ^ B`.
* `advantage_fiprProbDDHOT_le`: concrete setup-averaged bound over all four coalitions, with one
  averaged hop DDH distinguisher at the receiver.
* `negligible_fiprProbDDHOT_of_DDH`: negligible advantage from `F.DDH setup` for polynomially
  bounded `L B`, given a strict PPT certificate for the averaged hop distinguisher at `I = {1}`.

## Scope and modeling boundaries

Only the protocol coins are fair. The composed simulator reuses the exact outer simulator
`fiprOPRFGroupOTSim`, which samples exact uniform units; it is never run inside the DDH hop
reductions, and it is not claimed to be PPT here. The receiver-side hypothesis of
`negligible_fiprProbDDHOT_of_DDH` is a PPT certificate for the one averaged hop distinguisher,
whose environments run only fair-coin programs; it is discharged unconditionally for `L = 0` in
the non-vacuity witnesses, and the other three coalitions need no PPT hypothesis.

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

/-! ### Fair-coin protocols -/

section FairProtocols

variable {G : Type} [AddCommGroup G] (g : G) (q L : ℕ) [NeZero q] [Module (ZMod q) G]

/-- `fiprOPRFBatchProtocol` with the sender's exact uniform blinding units replaced by
`sampleZModUnitsProb q L width` (fair coins); the steps are unchanged. -/
@[expose] noncomputable def fiprOPRFBatchProbProtocol (width : ℕ) :
    Protocol 2 (batchOTSpec L (ZMod q)ˣ) (fiprBatchOTSchedule G q L)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Query ()) (FIPRCoins q L)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Answer ()) where
  sampleCoins := fun i => match i with
    | ⟨0, _⟩ => sampleZModUnitsProb q L width
    | ⟨1, _⟩ => pure ()
  steps := (fiprOPRFBatchProtocol g q L).steps

/-- Fair-coin FIPR protocol in the `otSpec G`-hybrid model: the composition layers of
`fiprOPRFGroupOTProtocol` over `fiprOPRFBatchProbProtocol`. -/
@[expose] noncomputable def fiprOPRFGroupOTProbProtocol [DecidableEq G] (B width : ℕ) :=
  ((fiprOPRFBatchProbProtocol g q L width).compose fun _ => seqBatchOT L (ZMod q)ˣ).compose
    fun _ => zmodUnitsOTOfGroupOT g q B

end FairProtocols

section ProbDDH

variable (F : PrimeOrderGroupFamily)

/-- Plain-model fair-coin FIPR OPRF over `F.ddhOTProbProtocol`, with `B + nSec` fair bits per
blinding unit. -/
@[expose] noncomputable def fiprProbDDHOTProtocol (nSec : ℕ) (d : F.Desc) (L B : ℕ) :=
  (fiprOPRFGroupOTProbProtocol (F.generator d) (F.order d) L B (B + nSec)).compose
    fun _ => F.ddhOTProbProtocol nSec d

/-- Composed simulator for `fiprProbDDHOTProtocol`: the exact outer simulator
`fiprOPRFGroupOTSim` (not claimed PPT) expanded by `ddhOTProbSimAll`. -/
@[expose] noncomputable def fiprProbDDHOTSim (nSec : ℕ) (d : F.Desc) (L B : ℕ)
    (I : Finset (Fin 2)) :=
  composeSim (fiprOPRFGroupOTProbProtocol (F.generator d) (F.order d) L B (B + nSec))
    (fiprOPRFGroupOTSim (F.generator d) (F.order d) L B I) fun _ => ddhOTProbSimAll F nSec d

end ProbDDH

/-! ### Coin closeness and the outer statistical bound -/

private theorem compose_steps_eq {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {In Coins₁ Out : Fin m → Type} {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    {P P' : Protocol m spec₁ sc₁ In Coins₁ Out} (h : P.steps = P'.steps)
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op)) :
    (P.compose Sub).steps = (P'.compose Sub).steps := by
  simp only [Protocol.compose, h]

private theorem closeTo_compose_sampleCoins {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {In Coins₁ Out : Fin m → Type} {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    {P P' : Protocol m spec₁ sc₁ In Coins₁ Out} {i : Fin m} {ε : ℝ≥0∞}
    (h : CloseTo (ProbComp.eval (P.sampleCoins i)) (ProbComp.eval (P'.sampleCoins i)) ε)
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op)) :
    CloseTo (ProbComp.eval ((P.compose Sub).sampleCoins i))
      (ProbComp.eval ((P'.compose Sub).sampleCoins i)) ε := by
  simp only [Protocol.compose, ProbComp.eval_bind]
  exact h.bind_left _

section Closeness

variable {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q L B : ℕ) [Fact q.Prime]
  [Module (ZMod q) G]

private instance : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩

/-- The fair-coin and exact FIPR protocols have the same steps. -/
theorem steps_fiprOPRFGroupOTProb (width : ℕ) :
    (fiprOPRFGroupOTProbProtocol g q L B width).steps = (fiprOPRFGroupOTProtocol g q L B).steps :=
  compose_steps_eq (compose_steps_eq rfl _) _

/-- The fair and exact joint coin laws of the FIPR group-OT protocol are
`L * ((q - 1) / 2 ^ width)`-close. -/
theorem closeTo_coins_fiprOPRFGroupOTProb (width : ℕ) :
    CloseTo (ProbComp.eval (OracleComp.pi (fiprOPRFGroupOTProbProtocol g q L B width).sampleCoins))
      (ProbComp.eval (OracleComp.pi (fiprOPRFGroupOTProtocol g q L B).sampleCoins))
      ((L : ℝ≥0) * (((q - 1 : ℕ) : ℝ≥0) / 2 ^ width) : ℝ≥0) := by
  set e : ℝ≥0 := (L : ℝ≥0) * (((q - 1 : ℕ) : ℝ≥0) / 2 ^ width)
  have hparty : ∀ i : Fin 2,
      CloseTo (ProbComp.eval ((fiprOPRFBatchProbProtocol g q L width).sampleCoins i))
        (ProbComp.eval ((fiprOPRFBatchProtocol g q L).sampleCoins i)) (![(e : ℝ≥0∞), 0] i) := by
    refine Fin.forall_fin_two.2 ⟨?_, CloseTo.refl _⟩
    change CloseTo (ProbComp.eval (sampleZModUnitsProb q L width))
      (ProbComp.eval (ProbComp.uniform (Fin L → (ZMod q)ˣ))) e
    rw [ProbComp.eval_uniform]
    exact closeTo_eval_sampleZModUnitsProb q L width
  have h : CloseTo
      (ProbComp.eval (OracleComp.pi (fiprOPRFGroupOTProbProtocol g q L B width).sampleCoins))
      (ProbComp.eval (OracleComp.pi (fiprOPRFGroupOTProtocol g q L B).sampleCoins))
      (∑ i, ![(e : ℝ≥0∞), 0] i) :=
    closeTo_eval_pi _ _ _ fun i => closeTo_compose_sampleCoins
      (closeTo_compose_sampleCoins (hparty i) fun _ => seqBatchOT L (ZMod q)ˣ)
      fun _ => zmodUnitsOTOfGroupOT g q B
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    add_zero] using h

end Closeness

private theorem pmf_bind_congr_support' {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff p a).2 ha]

section Outer

variable (F : PrimeOrderGroupFamily)

/-- With `F.order d ≤ 2 ^ B`, the fair coins with `B + nSec` bits per unit are `L / 2 ^ nSec`-close
to the exact coins. -/
theorem closeTo_coins_fiprOPRFGroupOTProb_le (d : F.Desc) (L B nSec : ℕ)
    (hB : F.order d ≤ 2 ^ B) :
    CloseTo (ProbComp.eval (OracleComp.pi
        (fiprOPRFGroupOTProbProtocol (F.generator d) (F.order d) L B (B + nSec)).sampleCoins))
      (ProbComp.eval (OracleComp.pi
        (fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B).sampleCoins))
      ((L : ℝ≥0) / 2 ^ nSec : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine (closeTo_coins_fiprOPRFGroupOTProb (F.generator d) (F.order d) L B (B + nSec)).mono ?_
  refine ENNReal.coe_le_coe.2 ?_
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), pow_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : F.order d - 1 ≤ 2 ^ B := by omega
  exact_mod_cast this

/-- **Outer statistical bound.** The setup-averaged advantage of the fair-coin FIPR group-OT
protocol in `otWorld` against the exact simulator `fiprOPRFGroupOTSim` is at most `L / 2 ^ nSec`
whenever `F.order d ≤ 2 ^ B` on the support of `setup`. -/
theorem advantage_fiprOPRFGroupOTProb_le (setup : PMF F.Desc) (L B nSec : ℕ)
    (hB : ∀ d ∈ setup.support, F.order d ≤ 2 ^ B) (I : Finset (Fin 2))
    (x : (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)).Query () i)
    (D : (d : F.Desc) → ProtocolDistinguisher
      (fiprOPRFGroupOTProbProtocol (F.generator d) (F.order d) L B (B + nSec)) I) :
    setupSemiHonestAdvantageDep setup
        (fun d => fiprOPRFGroupOTProbProtocol (F.generator d) (F.order d) L B (B + nSec))
        (fun d => otWorld (F.Carrier d)) (fun d => oprfFunctionality (nrUnitEval (F.generator d)))
        I (fun d => fiprOPRFGroupOTSim (F.generator d) (F.order d) L B I) x D ≤
      (L : ℝ≥0) / 2 ^ nSec := by
  unfold setupSemiHonestAdvantageDep
  rw [pmf_bind_congr_support' setup fun d hd => by
    rw [perfectSemiHonestPrivate_fiprOPRFGroupOT (F.generator_ne_zero d) (hB d hd) I (x d)]]
  rw [Game.advantage_comm]
  refine Game.closeTo_iff_advantage_le.1 (CloseTo.bind_right _ fun d hd => ?_)
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  exact (closeTo_realJoint_of_closeTo_coins _ _
    (steps_fiprOPRFGroupOTProb (F.generator d) (F.order d) L B (B + nSec))
    (closeTo_coins_fiprOPRFGroupOTProb_le F d L B nSec (hB d hd)) _ I (x d)).bind_left _

end Outer

/-! ### Plain-model bounds -/

section PlainModel

variable (F : PrimeOrderGroupFamily)

/-- Hybrid hop environments of the fair-coin protocol `fiprProbDDHOTProtocol`; they run only the
fair outer protocol, never the outer simulator. -/
@[expose] noncomputable def fiprProbHopEnv (L B : ℕ → ℕ) (I : Finset (Fin 2))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) (L n)) (BitString (L n)) (F.Carrier d)).Query () i)
    (D : (n : ℕ) → (d : F.Desc) → ProtocolDistinguisher (fiprProbDDHOTProtocol F n d (L n) (B n)) I)
    (j n : ℕ) (d : F.Desc) : ProbComp (Bool ⊕ DDHOTChallenge F d) :=
  composeDDHOTProbHopEnv F
    (fun n d => fiprOPRFGroupOTProbProtocol (F.generator d) (F.order d) (L n) (B n) (B n + n))
    I x D j n d

/-- **Concrete setup-averaged bound for `fiprProbDDHOTProtocol`** over all four coalitions: the
outer statistical term `L / 2 ^ nSec` plus, at the receiver, `dyadicSize (L * B)` times the DDH
advantage of the one averaged hop distinguisher (plus `14 / 2 ^ nSec`), and at the sender the
statistical DDH-OT term `(L * B) * (2 / 2 ^ nSec)`. -/
theorem advantage_fiprProbDDHOT_le (setup : ℕ → PMF F.Desc) (L B : ℕ → ℕ) (nSec : ℕ)
    (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B nSec) (I : Finset (Fin 2))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) (L n)) (BitString (L n)) (F.Carrier d)).Query () i)
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (fiprProbDDHOTProtocol F n d (L n) (B n)) I) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => fiprProbDDHOTProtocol F nSec d (L nSec) (B nSec)) (fun _ => noOracleWorld)
        (fun d => oprfFunctionality (nrUnitEval (F.generator d))) I
        (fun d => fiprProbDDHOTSim F nSec d (L nSec) (B nSec) I) (x nSec) (D nSec) ≤
      (L nSec : ℝ≥0) / 2 ^ nSec +
        if I = {1} then
          (dyadicSize (L nSec * B nSec) : ℝ≥0) *
            (ddhFamilyAdvantage F setup (F.roundEnvToDDHDistinguisher
              (averagedHopEnv F (fun n => L n * B n) (fiprProbHopEnv F L B I x D))) nSec +
              14 / 2 ^ nSec)
        else if I = {0} then ((L nSec * B nSec : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  have hR : ∀ d, (fiprOPRFGroupOTSchedule (F.Carrier d) (F.order d) (L nSec) (B nSec)).oracleRounds
      ≤ L nSec * B nSec := fun d =>
    le_of_eq (oracleRounds_fiprOPRFGroupOTSchedule (F.Carrier d) (F.order d) (L nSec) (B nSec))
  have hrefl := fun d =>
    allReflOracleRounds_fiprOPRFGroupOTSchedule (F.Carrier d) (F.order d) (L nSec) (B nSec)
  have houter := fun D' => advantage_fiprOPRFGroupOTProb_le F (setup nSec) (L nSec) (B nSec) nSec
    hB I (x nSec) D'
  unfold fiprProbDDHOTProtocol fiprProbDDHOTSim
  by_cases h1 : I = {1}
  · subst h1
    rw [ite_eq_left rfl]
    refine (advantage_bind_compose_ddhOTProb_receiver_le_averagedHop F setup nSec
      (fun n => L n * B n)
      (fun d => fiprOPRFGroupOTProbProtocol (F.generator d) (F.order d) (L nSec) (B nSec)
        (B nSec + nSec))
      (fun d => oprfFunctionality (nrUnitEval (F.generator d)))
      (fun d => fiprOPRFGroupOTSim (F.generator d) (F.order d) (L nSec) (B nSec) {1}) hR hrefl
      (x nSec) (D nSec) (fiprProbHopEnv F L B {1} x D) fun _ _ => rfl).trans ?_
    exact add_le_add (houter _) le_rfl
  · have hle := advantage_bind_compose_ddhOTProb_refl_le F setup nSec (L nSec * B nSec)
      (fun d => fiprOPRFGroupOTProbProtocol (F.generator d) (F.order d) (L nSec) (B nSec)
        (B nSec + nSec))
      (fun d => oprfFunctionality (nrUnitEval (F.generator d)))
      (fun d => fiprOPRFGroupOTSim (F.generator d) (F.order d) (L nSec) (B nSec)) hR hrefl I
      (fun _ => x nSec) (fun _ => D nSec)
    dsimp only at hle
    rw [ite_eq_right h1] at hle ⊢
    exact hle.trans (add_le_add (houter _) le_rfl)

/-- **Asymptotic plain-model security of the fair-coin FIPR OPRF from DDH.** For polynomially
bounded `L B : ℕ → ℕ` with `F.order d ≤ 2 ^ B n` on `(setup n).support`, every coalition `I`,
inputs `x` and distinguishers `D`, the setup-averaged advantage is negligible under `F.DDH setup`,
provided that at the receiver `I = {1}` the one averaged hop distinguisher is strict PPT. -/
theorem negligible_fiprProbDDHOT_of_DDH (setup : ℕ → PMF F.Desc) (hDDH : F.DDH setup)
    (L B : ℕ → ℕ) (hL : PolynomiallyBounded L) (hBpoly : PolynomiallyBounded B)
    (hB : ∀ n, ∀ d ∈ (setup n).support, F.order d ≤ 2 ^ B n) (I : Finset (Fin 2))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) (L n)) (BitString (L n)) (F.Carrier d)).Query () i)
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (fiprProbDDHOTProtocol F n d (L n) (B n)) I)
    (hppt : I = {1} → (F.roundEnvToDDHDistinguisher
      (averagedHopEnv F (fun n => L n * B n) (fiprProbHopEnv F L B I x D))).IsPPT) :
    Negligible fun n =>
      setupSemiHonestAdvantage (setup n) (fun d => fiprProbDDHOTProtocol F n d (L n) (B n))
        (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) I
        (fun d => fiprProbDDHOTSim F n d (L n) (B n) I) (x n) (D n) := by
  unfold fiprProbDDHOTProtocol fiprProbDDHOTSim
  exact negligible_advantage_compose_ddhOTProb_of_isPPT F setup hDDH (fun n => L n * B n)
    (hL.mul hBpoly)
    (fun n d => fiprOPRFGroupOTProbProtocol (F.generator d) (F.order d) (L n) (B n) (B n + n))
    (fun _ d => oprfFunctionality (nrUnitEval (F.generator d)))
    (fun n d => fiprOPRFGroupOTSim (F.generator d) (F.order d) (L n) (B n))
    (fun n d => le_of_eq (oracleRounds_fiprOPRFGroupOTSchedule (F.Carrier d) (F.order d) (L n)
      (B n)))
    (fun n d => allReflOracleRounds_fiprOPRFGroupOTSchedule (F.Carrier d) (F.order d) (L n) (B n))
    I x D
    (negligible_of_le hL.negligible_div_two_pow fun n =>
      advantage_fiprOPRFGroupOTProb_le F (setup n) (L n) (B n) n (hB n) I (x n) _)
    hppt

end PlainModel

/-! ### Non-vacuity witnesses -/

/-- Unconditional `schnorrGroups` witness at `(23, 11, 2)` with `L = 2`, `B = 4`, `nSec = 5`: the
sender-coalition advantage of the fair-coin protocol is at most `18 / 32 < 1`. -/
example :
    ∃ (F : PrimeOrderGroupFamily) (d₀ : F.Desc), F = schnorrGroups ∧ F.order d₀ = 11 ∧
      ∀ (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) →
          (oprfSpec (NRUnitKey (F.order d) 2) (BitString 2) (F.Carrier d)).Query () i)
        (D : (n : ℕ) → (d : F.Desc) → ProtocolDistinguisher (fiprProbDDHOTProtocol F n d 2 4) {0}),
        setupSemiHonestAdvantage (PMF.pure d₀) (fun d => fiprProbDDHOTProtocol F 5 d 2 4)
            (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) {0}
            (fun d => fiprProbDDHOTSim F 5 d 2 4 {0}) (x 5) (D 5) ≤ 18 / 32 ∧
          (18 / 32 : ℝ≥0) < 1 := by
  let d₀ : schnorrGroups.Desc :=
    ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  refine ⟨schnorrGroups, d₀, rfl, rfl, fun x D => ⟨?_, by norm_num⟩⟩
  have h := advantage_fiprProbDDHOT_le schnorrGroups (fun _ => PMF.pure d₀) (fun _ => 2)
    (fun _ => 4) 5 (fun d hd => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hd
      exact hd ▸ (by decide : schnorrGroups.order d₀ ≤ 2 ^ 4)) {0} x D
  rw [ite_eq_right (by decide), ite_eq_left rfl] at h
  refine h.trans (le_of_eq ?_)
  norm_num

/-- With `L = 0` the receiver-side PPT hypothesis is discharged unconditionally (the averaged hop
distinguisher decides `false` after one fair coin), so DDH alone yields negligible receiver
advantage. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (hDDH : F.DDH setup)
    (B : ℕ → ℕ) (hBpoly : PolynomiallyBounded B)
    (hB : ∀ n, ∀ d ∈ (setup n).support, F.order d ≤ 2 ^ B n)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) 0) (BitString 0) (F.Carrier d)).Query () i)
    (D : (n : ℕ) → (d : F.Desc) → ProtocolDistinguisher (fiprProbDDHOTProtocol F n d 0 (B n)) {1}) :
    Negligible fun n =>
      setupSemiHonestAdvantage (setup n) (fun d => fiprProbDDHOTProtocol F n d 0 (B n))
        (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) {1}
        (fun d => fiprProbDDHOTSim F n d 0 (B n) {1}) (x n) (D n) :=
  negligible_fiprProbDDHOT_of_DDH F setup hDDH (fun _ => 0) B (.const 0) hBpoly hB {1} x D
    fun _ => (ComputableInPolyTime.const false).isPPTOn.congr fun a => by
      simp [PrimeOrderGroupFamily.roundEnvToDDHDistinguisher, eval_averagedHopEnv]

/-- An explicit strict oracle-PPT adversary (the constant `false` distinguisher) instantiating the
asymptotic DDH security of the unit-exponent Naor–Reingold PRF. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (hDDH : F.DDH setup) (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    Negligible fun n =>
      Game.advantage
        (nrUnitWordRealGame F setup inLen (fun _ _ => ProbOracleComp.sample (pure false)) n)
        (F.naorReingoldWordIdealGame setup inLen
          (fun _ _ => ProbOracleComp.sample (pure false)) n) :=
  DDH.negligible_nrUnitWordGame hDDH hinLen
    ((ComputableInPolyTime.const false).isPPTOn.isOraclePPTOn).isOraclePPT

end PaperLib.InformationTheory.Cryptography.ObliviousPRF
