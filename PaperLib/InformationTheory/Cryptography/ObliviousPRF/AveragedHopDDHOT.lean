/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Languages.Probabilistic.UniformNat
public import PaperLib.InformationTheory.Cryptography.ObliviousPRF.FIPR
public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.PlainDDHOTComposition

import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Negligible.Dyadic

/-!
# One Averaged-Hop DDH Reduction for Polynomially Many Fair-Coin DDH-OT Rounds

For an `otSpec`-hybrid protocol family `P d` whose oracle rounds are all reflexive
(`AllReflOracleRounds`), the composition with the fair-coin Naor–Pinkas transfer
`F.ddhOTProbProtocol n d` at the corrupted receiver `{1}` loses, per oracle round, the advantage
of a DDH distinguisher built from the round's hybrid environment. Summing the advantages of
`R n` different distinguishers is not negligible from the DDH assumption when `R n` grows,
since no single distinguisher is fixed. The standard remedy (Goldreich, *Foundations of
Cryptography* Vol. 1, §3.2.3 hybrid technique) is to draw the hop index at random inside **one**
distinguisher.

## Main definitions

* `averagedHopEnv R E`: draw a dyadic-uniform index `j < dyadicSize (R n)` from fair coins and run
  the hop environment `E j n d` when `j < R n`, else decide `false`.
* `composeDDHOTProbHopEnv P I x D`: the `j`-th programmatic hybrid environment of
  `(P n d).compose fun _ => F.ddhOTProbProtocol n d`.

## Main results

* `advantage_bind_compose_ddhOTProb_receiver_le_averagedHop`: at a fixed security parameter and
  coalition `{1}`, the setup-averaged advantage is at most the outer advantage plus
  `dyadicSize (R n) * (ddhAdv (roundEnvToDDHDistinguisher (averagedHopEnv R E)) + 14 / 2 ^ n)`.
* `negligible_advantage_compose_ddhOTProb_of_isPPT`: for every coalition, under `F.DDH setup`,
  polynomially bounded `R`, a negligible outer term and a PPT certificate for the one averaged
  distinguisher, the composed setup-averaged advantage is negligible.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousPRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Composition
open Cslib.Probability Cslib.ProbComp Turing.MultiTapeTM
open PaperLib.InformationTheory.Cryptography.ObliviousTransfer
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-- **Averaged hybrid hop environment.** Draw a uniform index `j < dyadicSize (R n)` from
`Nat.log 2 (R n) + 1` fair coins; run the hop environment `E j n d` when `j < R n`, and otherwise
decide `false`. -/
@[expose] noncomputable def averagedHopEnv (R : ℕ → ℕ)
    (E : ℕ → (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ DDHOTChallenge F d)) :
    (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ DDHOTChallenge F d) :=
  fun n d => do
    let j ← ProbComp.sampleDyadicIndex (R n)
    if j < R n then E j n d else pure (.inl false)

/-- The distribution of `averagedHopEnv R E n d` is the uniform average over
`Fin (dyadicSize (R n))` of the hop environments, padded by `false`. -/
theorem eval_averagedHopEnv (R : ℕ → ℕ)
    (E : ℕ → (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ DDHOTChallenge F d)) (n : ℕ)
    (d : F.Desc) :
    ProbComp.eval (averagedHopEnv F R E n d) =
      (PMF.uniformOfFintype (Fin (dyadicSize (R n)))).bind fun i =>
        if i.val < R n then ProbComp.eval (E i.val n d) else PMF.pure (.inl false) := by
  simp only [averagedHopEnv, ProbComp.eval_bind, eval_sampleDyadicIndex, PMF.bind_map,
    Function.comp_def]
  refine congrArg _ (funext fun i => ?_)
  split_ifs <;> simp

/-- The `j`-th programmatic hybrid environment of `(P n d).compose fun _ => F.ddhOTProbProtocol n d`
at coalition `I`, with real transfers before hop `j` and simulated transfers after it. -/
@[expose] noncomputable def composeDDHOTProbHopEnv
    {sc : (n : ℕ) → (d : F.Desc) → Schedule 2 (otSpec (F.Carrier d))}
    {In Coins₁ Out : ℕ → F.Desc → Fin 2 → Type}
    (P : (n : ℕ) → (d : F.Desc) →
      Protocol 2 (otSpec (F.Carrier d)) (sc n d) (In n d) (Coins₁ n d) (Out n d))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → In n d i)
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher ((P n d).compose fun _ => F.ddhOTProbProtocol n d) I)
    (j n : ℕ) (d : F.Desc) : ProbComp (Bool ⊕ DDHOTChallenge F d) :=
  composeRoundEnvProg (P n d) (otWorld (F.Carrier d))
    (fun _ J q => (F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q)
    (fun _ => ddhOTProbSimAll F n d) I (x n d) (D n d) j

/-- **Concrete averaged-hop composition bound at the corrupted receiver.** For an
`otSpec (F.Carrier d)`-hybrid protocol family `P d` with all oracle rounds reflexive and at most
`R nSec` of them, the setup-averaged advantage against `(P d).compose (F.ddhOTProbProtocol nSec d)`
at coalition `{1}` is at most the outer advantage plus `dyadicSize (R nSec)` times the DDH
advantage of the **one** distinguisher `F.roundEnvToDDHDistinguisher (averagedHopEnv F R E)`
plus `14 / 2 ^ nSec`, for any environment family `E` agreeing at `nSec` with the hop
environments. -/
theorem advantage_bind_compose_ddhOTProb_receiver_le_averagedHop (setup : ℕ → PMF F.Desc)
    (nSec : ℕ) (R : ℕ → ℕ) {sc : (d : F.Desc) → Schedule 2 (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin 2 → Type}
    (P : (d : F.Desc) → Protocol 2 (otSpec (F.Carrier d)) (sc d) (In d) (Coins₁ d) (Out d))
    (f : (d : F.Desc) → Functionality 2 (In d) (Out d))
    (S₁ : (d : F.Desc) → CoalitionSimulator (sc d) (In d) (Coins₁ d) (Out d) {1})
    (hR : ∀ d, (sc d).oracleRounds ≤ R nSec) (hrefl : ∀ d, AllReflOracleRounds (sc d))
    (x : (d : F.Desc) → (i : Fin 2) → In d i)
    (D : (d : F.Desc) →
      ProtocolDistinguisher ((P d).compose fun _ => F.ddhOTProbProtocol nSec d) {1})
    (E : ℕ → (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ DDHOTChallenge F d))
    (hE : ∀ j d, E j nSec d = composeRoundEnvProg (P d) (otWorld (F.Carrier d))
      (fun _ J q => (F.ddhOTProbProtocol nSec d).realJointProg noOracleWorld J q)
      (fun _ => ddhOTProbSimAll F nSec d) {1} (x d) (D d) j) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld) f
        {1} (fun d => composeSim (P d) (S₁ d) (fun _ => ddhOTProbSimAll F nSec d)) x D ≤
      setupSemiHonestAdvantageDep (setup nSec) P (fun d => otWorld (F.Carrier d)) f {1} S₁ x
          (fun d => composeDistinguisher (P d) (fun _ => ddhOTProbSimAll F nSec d) {1} (x d)
            (D d)) +
        (dyadicSize (R nSec) : ℝ≥0) *
          (ddhFamilyAdvantage F setup (F.roundEnvToDDHDistinguisher (averagedHopEnv F R E)) nSec +
            14 / 2 ^ nSec) := by
  set N := R nSec with hN
  set K := dyadicSize N with hK
  let env (j : ℕ) (d : F.Desc) := composeRoundEnv (P d) (otWorld (F.Carrier d)) noOracleWorld
    (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => ddhOTProbSimAll F nSec d)
    {1} (x d) (D d) j
  let κI (d : F.Desc) : Bool ⊕ DDHOTChallenge F d → Game := roundGame fun op J q =>
      ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (ddhOTProbSimAll F nSec d J) q)
  let κR (d : F.Desc) : Bool ⊕ DDHOTChallenge F d → Game := roundGame fun _ J q =>
      (F.ddhOTProbProtocol nSec d).realJoint noOracleWorld J q
  let H (j : ℕ) : Game := (setup nSec).bind fun d => (env j d).bind (κI d)
  have heval : ∀ j d, ProbComp.eval (E j nSec d) = env j d := fun j d => by
    rw [hE]
    exact eval_composeRoundEnvProg (P d) (otWorld (F.Carrier d)) noOracleWorld
      (fun _ => F.ddhOTProbProtocol nSec d)
      (fun _ J q => (F.ddhOTProbProtocol nSec d).eval_realJointProg noOracleWorld J q)
      (fun _ => ddhOTProbSimAll F nSec d) {1} (x d) (D d) j
  -- the composed ideal game is the outer ideal game against `composeDistinguisher`
  have hideal (d : F.Desc) :
      ((ProbComp.eval (idealJoint (f d) {1}
        (composeSim (P d) (S₁ d) (fun _ => ddhOTProbSimAll F nSec d)) (x d))).bind fun r =>
          ProbComp.eval (D d r)) =
      (ProbComp.eval (idealJoint (f d) {1} (S₁ d) (x d))).bind fun r =>
        ProbComp.eval (composeDistinguisher (P d) (fun _ => ddhOTProbSimAll F nSec d) {1} (x d)
          (D d) r) := by
    rw [← ProbComp.eval_bind, ← ProbComp.eval_bind, eval_idealJoint_composeSim_bind]
  have h0 : H 0 = (setup nSec).bind fun d =>
      ((P d).realJoint (otWorld (F.Carrier d)) {1} (x d)).bind fun r =>
        ProbComp.eval (composeDistinguisher (P d) (fun _ => ddhOTProbSimAll F nSec d) {1}
          (x d) (D d) r) :=
    congrArg (setup nSec).bind (funext fun d => composeRoundEnv_zero_bind_roundGame (P d)
      (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol nSec d)
      (fun _ => ddhOTProbSimAll F nSec d) {1} (x d) (D d))
  have hN' : H N = (setup nSec).bind fun d =>
      (((P d).compose fun _ => F.ddhOTProbProtocol nSec d).realJoint noOracleWorld {1}
        (x d)).bind fun r => ProbComp.eval (D d r) :=
    congrArg (setup nSec).bind (funext fun d =>
      composeRoundEnv_bind_roundGame_of_oracleRounds_le (P d) (otWorld (F.Carrier d))
        noOracleWorld (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => ddhOTProbSimAll F nSec d)
        {1} (x d) (D d) _ (hR d))
  have hsucc : ∀ j, H (j + 1) = (setup nSec).bind fun d => (env j d).bind (κR d) := fun j =>
    congrArg (setup nSec).bind (funext fun d => composeRoundEnv_succ_bind_roundGame (P d)
      (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol nSec d)
      (fun _ => ddhOTProbSimAll F nSec d) {1} (x d) (D d) j)
  -- pulling the uniform hop index inside the setup and the environment
  have havg : ∀ κ : (d : F.Desc) → Bool ⊕ DDHOTChallenge F d → Game,
      (∀ d, κ d (.inl false) = PMF.pure false) →
      ((PMF.uniformOfFintype (Fin K)).bind fun i =>
        if i.val < N then (setup nSec).bind (fun d => (env i.val d).bind (κ d))
        else PMF.pure false) =
      (setup nSec).bind fun d =>
        (ProbComp.eval (averagedHopEnv F R E nSec d)).bind (κ d) := by
    intro κ hκ
    calc _ = (PMF.uniformOfFintype (Fin K)).bind fun i => (setup nSec).bind fun d =>
          if i.val < N then (env i.val d).bind (κ d) else PMF.pure false := by
          refine congrArg _ (funext fun i => ?_)
          split_ifs
          · rfl
          · exact (PMF.bind_const _ _).symm
      _ = (setup nSec).bind fun d => (PMF.uniformOfFintype (Fin K)).bind fun i =>
          if i.val < N then (env i.val d).bind (κ d) else PMF.pure false := PMF.bind_comm _ _ _
      _ = _ := by
          refine congrArg _ (funext fun d => ?_)
          rw [eval_averagedHopEnv, PMF.bind_bind]
          refine congrArg _ (funext fun i => ?_)
          split_ifs
          · rw [heval]
          · rw [PMF.pure_bind, hκ]
  have hcoal : ∀ d c, Sum.inr c ∈ (ProbComp.eval (averagedHopEnv F R E nSec d)).support →
      c.coalition = {1} := by
    intro d c hc
    rw [eval_averagedHopEnv, PMF.mem_support_bind_iff] at hc
    obtain ⟨i, -, hc⟩ := hc
    split_ifs at hc with hi
    · have h1 := mem_support_composeRoundEnv_coalition_eq (P d) (otWorld (F.Carrier d))
        noOracleWorld (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => ddhOTProbSimAll F nSec d)
        {1} (x d) (D d) i.val (heval i.val d ▸ hc)
      rw [nthOracleSubCoalition_of_allReflOracleRounds (hrefl d)] at h1
      split_ifs at h1; exact (Option.some.inj h1).symm
    · simp at hc
  have hlast := F.advantage_bind_roundGame_ddhOTProb_le setup nSec
    (fun d => ddhOTProbSimAll F nSec d) (fun d => ddhOTProbSimAll_receiver F nSec d)
    (averagedHopEnv F R E) hcoal
  have hhyb := Game.advantage_hybrid_average H N K (lt_dyadicSize N).le
  simp only [hsucc] at hhyb
  rw [havg κI (fun _ => rfl), havg κR (fun _ => rfl), h0, hN'] at hhyb
  unfold setupSemiHonestAdvantage
  simp only [hideal]
  refine (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl ?_)
  rw [hhyb]
  gcongr

/-- **Asymptotic security of `(P n d).compose (F.ddhOTProbProtocol n d)` from one averaged DDH
distinguisher.** For polynomially bounded round counts `R`, all-reflexive outer schedules with at
most `R n` oracle rounds and every coalition `I`, if the outer setup-averaged advantage against
`composeDistinguisher` is negligible and, at the receiver `{1}`, the one averaged distinguisher
`F.roundEnvToDDHDistinguisher (averagedHopEnv F R (composeDDHOTProbHopEnv F P I x D))` is PPT,
then `F.DDH setup` makes the composed setup-averaged advantage negligible. -/
theorem negligible_advantage_compose_ddhOTProb_of_isPPT (setup : ℕ → PMF F.Desc)
    (hDDH : F.DDH setup) (R : ℕ → ℕ) (hRpoly : PolynomiallyBounded R)
    {sc : (n : ℕ) → (d : F.Desc) → Schedule 2 (otSpec (F.Carrier d))}
    {In Coins₁ Out : ℕ → F.Desc → Fin 2 → Type}
    (P : (n : ℕ) → (d : F.Desc) →
      Protocol 2 (otSpec (F.Carrier d)) (sc n d) (In n d) (Coins₁ n d) (Out n d))
    (f : (n : ℕ) → (d : F.Desc) → Functionality 2 (In n d) (Out n d))
    (S₁ : (n : ℕ) → (d : F.Desc) → (I : Finset (Fin 2)) →
      CoalitionSimulator (sc n d) (In n d) (Coins₁ n d) (Out n d) I)
    (hR : ∀ n d, (sc n d).oracleRounds ≤ R n) (hrefl : ∀ n d, AllReflOracleRounds (sc n d))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → In n d i)
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher ((P n d).compose fun _ => F.ddhOTProbProtocol n d) I)
    (hOuter : Negligible fun n =>
      setupSemiHonestAdvantageDep (setup n) (P n) (fun d => otWorld (F.Carrier d)) (f n) I
        (fun d => S₁ n d I) (x n)
        (fun d => composeDistinguisher (P n d) (fun _ => ddhOTProbSimAll F n d) I (x n d)
          (D n d)))
    (hppt : I = {1} →
      (F.roundEnvToDDHDistinguisher
        (averagedHopEnv F R (composeDDHOTProbHopEnv F P I x D))).IsPPT) :
    Negligible fun n =>
      setupSemiHonestAdvantage (setup n)
        (fun d => (P n d).compose fun _ => F.ddhOTProbProtocol n d) (fun _ => noOracleWorld) (f n) I
        (fun d => composeSim (P n d) (S₁ n d I) (fun _ => ddhOTProbSimAll F n d)) (x n) (D n) := by
  have hdy : PolynomiallyBounded fun n => 2 * (R n + 1) :=
    (PolynomiallyBounded.const 2).mul (hRpoly.add (.const 1))
  have hc (c : ℕ) : Negligible fun n => (c : ℝ≥0) / 2 ^ n := negligible_const_div_two_pow c
  by_cases h1 : I = {1}
  · subst h1
    have hB := ((hDDH _ (hppt rfl)).add (hc 14)).mul_polynomiallyBounded hdy
    refine negligible_of_le (hOuter.add hB) fun n => ?_
    refine (advantage_bind_compose_ddhOTProb_receiver_le_averagedHop F setup n R (P n) (f n)
      (fun d => S₁ n d {1}) (hR n) (hrefl n) (x n) (D n) (composeDDHOTProbHopEnv F P {1} x D)
      fun _ _ => rfl).trans ?_
    simp only [Pi.add_apply, Nat.cast_ofNat]
    rw [mul_comm]
    gcongr
    exact_mod_cast dyadicSize_le (R n)
  · have hgen (n : ℕ) := advantage_bind_compose_ddhOTProb_refl_le F setup n (R n) (P n) (f n)
      (S₁ n) (hR n) (hrefl n) I (fun _ => x n) (fun _ => D n)
    by_cases h0 : I = {0}
    · refine negligible_of_le (hOuter.add ((hc 2).mul_polynomiallyBounded hRpoly)) fun n => ?_
      have hle := hgen n
      dsimp only at hle
      rw [ite_eq_right h1, ite_eq_left h0] at hle
      exact hle.trans_eq (by push_cast; rw [mul_comm]; rfl)
    · refine negligible_of_le hOuter fun n => ?_
      have hle := hgen n
      dsimp only at hle
      rw [ite_eq_right h1, ite_eq_right h0, add_zero] at hle
      exact hle

/-- Non-vacuity: with zero rounds the averaged distinguisher decides `false` after one fair coin,
so it is PPT for every hop environment family. -/
example (E : ℕ → (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ DDHOTChallenge F d)) :
    (F.roundEnvToDDHDistinguisher (averagedHopEnv F (fun _ => 0) E)).IsPPT := by
  refine (ComputableInPolyTime.const false).isPPTOn.congr fun a => ?_
  simp [PrimeOrderGroupFamily.roundEnvToDDHDistinguisher, eval_averagedHopEnv]

end PaperLib.InformationTheory.Cryptography.ObliviousPRF
