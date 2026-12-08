/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Protocols.MPC.Asymptotic
public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.GMWBridge

import CslibFrontier.Crypto.Negligible.Dyadic

/-!
# Plain-Model DDH Composition of `otSpec Bool`-Hybrid Protocols as Protocol Families

Every `otSpec Bool`-hybrid protocol `P₀` yields a plain-model protocol family over a
`PrimeOrderGroupFamily` `F` (`plainDDHOTFamily F P₀ f`): at security parameter `n` and group
description `d`, every bit-OT call of `P₀` is realized by the bit-OT `bitDDHOTProtocol F n d`, which
runs the fair-coin DDH oblivious transfer `F.ddhOTProbProtocol n d` on the messages
`bitToGroup (F.generator d)` of the sender's bits and decodes the receiver's output with
`groupToBit (F.generator d)`. The composition is a single `Protocol.compose`, so the outer protocol
`P₀` (and its schedule, states and simulator) does not depend on the group description.

## Main results

* `realJoint_bitDDHOTProtocol`, `idealJoint_bitDDHOTSim`: the real and ideal joint distributions of
  the bit-OT are those of the DDH oblivious transfer on the encoded messages, relabelled.
* `advantage_realGame_idealGame_plainDDHOT_le`: for every coalition `I` at which `P₀` is perfectly
  private and **every** environment `Z` (efficient or not), the advantage between the real game and
  the ideal game with the composed simulator family `plainDDHOTSim` is at most the sum, over the
  oracle rounds `j` whose sub-coalition is the corrupted receiver, of the DDH advantage of the
  single reduction `F.roundEnvToDDHDistinguisher (plainDDHOTDDHRoundEnv … Z j)`, plus `2 / 2 ^ n`
  per sender-corrupted round and `14 / 2 ^ n` per receiver-corrupted round.
* `negligible_advantage_plainDDHOT`: under `F.DDH setup`, the advantage of every environment whose
  per-round reductions are PPT is negligible.
* `semiHonestSecure_plainDDHOT_of_isPPT`: `ProtocolFamily.SemiHonestSecure` follows from PPT
  certificates for the composed simulator family and for the per-round reductions of PPT
  environments.

## References

* O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University
  Press, 2004, Section 7.5 (Definition 7.5.1, Theorem 7.5.7).
* M. Naor and B. Pinkas, *Efficient Oblivious Transfer Protocols*, SODA '01, SIAM, 2001,
  pp. 448–457.
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, 2023,
  Section 23.5.7 (Figure 23.17, Theorem 23.7).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousTransfer

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

private theorem pmf_bind_congr_support' {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b; simp only [PMF.bind_apply]; refine tsum_congr fun a => ?_
  by_cases ha : p a = 0 <;> [simp [ha]; rw [h a ((PMF.mem_support_iff p a).mpr ha)]]

/-! ### Relabelling the outputs of a step-by-step computation -/

/-- Post-compose every party's output of `steps` with `g`. -/
@[expose] def mapStepsOutput {m : ℕ} {spec : MultiOracleSpec} {Out Out' : Fin m → Type}
    (g : (i : Fin m) → Out i → Out' i) :
    {State : Fin m → Type} → {sc : Schedule m spec} → Steps State Out sc → Steps State Out' sc
  | _, _, .done output => .done fun i s => g i (output i s)
  | _, _, .message send next => .message send (mapStepsOutput g next)
  | _, _, .oracle query next => .oracle query (mapStepsOutput g next)

theorem run_mapStepsOutput {m : ℕ} {spec : MultiOracleSpec} {State Out Out' : Fin m → Type}
    {sc : Schedule m spec} (g : (i : Fin m) → Out i → Out' i) (steps : Steps State Out sc)
    (st : (i : Fin m) → State i) : (mapStepsOutput g steps).run st = steps.run st := by
  induction steps with
  | done => rfl
  | message _ _ ih | oracle _ _ ih => simp [mapStepsOutput, Steps.run, ih]

theorem outputAt_mapStepsOutput {m : ℕ} {spec : MultiOracleSpec} {State Out Out' : Fin m → Type}
    {sc : Schedule m spec} (g : (i : Fin m) → Out i → Out' i) (steps : Steps State Out sc)
    (i : Fin m) (st_i : State i) (recv_i : sc.Received i) :
    (mapStepsOutput g steps).outputAt i st_i recv_i = g i (steps.outputAt i st_i recv_i) := by
  induction steps with
  | done => rfl
  | message _ _ ih | oracle _ _ ih => exact ih g (st_i, recv_i.1) recv_i.2

/-! ### Bit oblivious transfer from DDH oblivious transfer -/

section BitDDHOT

variable {G : Type}

/-- Encode bit-OT inputs as group-OT inputs: the sender's bits become `bitToGroup g`, the
receiver's choice bit is unchanged. -/
@[expose] def bitOTIn [Zero G] (g : G) : (s : Fin 2) → OTIn Bool s → OTIn G s :=
  fun s => Fin.cases (motive := fun s => OTIn Bool s → OTIn G s)
    (fun b => (bitToGroup g b.1, bitToGroup g b.2)) (fun _ σ => σ) s

/-- Encode bit-OT outputs as group-OT outputs along `bitToGroup g`. -/
@[expose] def bitOTOutEnc [Zero G] (g : G) : (s : Fin 2) → OTOut Bool s → OTOut G s :=
  fun s => Fin.cases (motive := fun s => OTOut Bool s → OTOut G s) (fun _ => ())
    (fun _ (b : Bool) => (bitToGroup g b : G)) s

/-- Decode group-OT outputs as bit-OT outputs along `groupToBit g`. -/
@[expose] def bitOTOutDec [DecidableEq G] (g : G) : (s : Fin 2) → OTOut G s → OTOut Bool s :=
  fun s => Fin.cases (motive := fun s => OTOut G s → OTOut Bool s) (fun _ => ())
    (fun _ (y : G) => (groupToBit g y : Bool)) s

theorem bitOTOutDec_bitOTOutEnc [Zero G] [DecidableEq G] {g : G} (hg : g ≠ 0) (s : Fin 2)
    (y : OTOut Bool s) : bitOTOutDec g s (bitOTOutEnc g s y) = y := by
  refine Fin.cases (motive := fun s => ∀ y : OTOut Bool s, bitOTOutDec g s (bitOTOutEnc g s y) = y)
    (fun _ => rfl) (fun j => ?_) s y
  intro b
  simp only [bitOTOutDec, bitOTOutEnc, Fin.cases_succ]
  exact groupToBit_leftInverse hg b

theorem otOutputs_bitOTIn [Zero G] (g : G) (x : (s : Fin 2) → OTIn Bool s) :
    otOutputs (fun s => bitOTIn g s (x s)) = fun s => bitOTOutEnc g s (otOutputs x s) := by
  funext s
  refine Fin.cases (motive := fun s => otOutputs (fun s => bitOTIn g s (x s)) s =
    bitOTOutEnc g s (otOutputs x s)) rfl (fun j => ?_) s
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  change (if (show Bool from x 1) = true then bitToGroup g (x 0).2 else bitToGroup g (x 0).1) =
    bitToGroup g (if (show Bool from x 1) = true then (x 0).2 else (x 0).1)
  split <;> rfl

/-- Replace the inputs of a coalition's views by the given bit-OT inputs. -/
@[expose] def bitOTViews {Coins : Fin 2 → Type} {sc : Schedule 2 noOracleSpec}
    (J : Finset (Fin 2)) (xJ : (s : J) → OTIn Bool s)
    (v : (s : J) → PartyView (OTIn G) Coins sc s) : (s : J) → PartyView (OTIn Bool) Coins sc s :=
  fun s => ⟨xJ s, (v s).coins, (v s).received⟩

end BitDDHOT

section Family

variable (F : PrimeOrderGroupFamily)

/-- **Bit oblivious transfer from fair-coin DDH oblivious transfer**: run
`F.ddhOTProbProtocol n d` on `bitOTIn (F.generator d)` of the bit-OT inputs and decode the
receiver's output with `groupToBit (F.generator d)`. Views keep the raw fair-coin bit strings and
the group-element messages of the DDH transfer. -/
@[expose] noncomputable def bitDDHOTProtocol (n : ℕ) (d : F.Desc) :
    Protocol 2 noOracleSpec (ddhOTSchedule (F.Carrier d)) (OTIn Bool)
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut Bool) where
  sampleCoins := (F.ddhOTProbProtocol n d).sampleCoins
  steps := mapStepsOutput (bitOTOutDec (F.generator d))
    ((F.ddhOTProbProtocol n d).steps.mapState fun i st => (bitOTIn (F.generator d) i st.1, st.2))

/-- All-coalition simulators of `bitDDHOTProtocol F n d`: run `ddhOTProbSimAll F n d J` on the
encoded inputs and outputs and relabel the views' inputs. -/
@[expose] noncomputable def bitDDHOTSim (n : ℕ) (d : F.Desc) (J : Finset (Fin 2)) :
    CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn Bool)
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut Bool) J :=
  fun xJ yJ => bitOTViews J xJ <$> ddhOTProbSimAll F n d J
    (fun s => bitOTIn (F.generator d) s (xJ s)) (fun s => bitOTOutEnc (F.generator d) s (yJ s))

/-- The real joint distribution of `bitDDHOTProtocol` is that of `F.ddhOTProbProtocol` on the
encoded inputs, with relabelled view inputs and decoded outputs. -/
theorem realJoint_bitDDHOTProtocol (n : ℕ) (d : F.Desc) (J : Finset (Fin 2))
    (x : (s : Fin 2) → OTIn Bool s) :
    (bitDDHOTProtocol F n d).realJoint noOracleWorld J x =
      ((F.ddhOTProbProtocol n d).realJoint noOracleWorld J
        (fun s => bitOTIn (F.generator d) s (x s))).map fun r =>
          (bitOTViews J (J.restrict x) r.1, fun s => bitOTOutDec (F.generator d) s (r.2 s)) := by
  simp only [Protocol.realJoint, Protocol.evalWith_eq, PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun c => ?_)
  simp only [bitDDHOTProtocol, Steps.evalWith, run_mapStepsOutput, Steps.run_mapState]
  refine congrArg (PMF.map · _) (funext fun recv => ?_)
  simp only [Function.comp_def, Prod.map, Protocol.outputOfView, outputAt_mapStepsOutput,
    Steps.outputAt_mapState, Finset.restrict_def, id]
  rfl

/-- The ideal joint distribution of `bitDDHOTSim` is that of `ddhOTProbSimAll` on the encoded
inputs, with relabelled view inputs and decoded outputs. -/
theorem idealJoint_bitDDHOTSim (n : ℕ) (d : F.Desc) (J : Finset (Fin 2))
    (x : (s : Fin 2) → OTIn Bool s) :
    ProbComp.eval (idealJoint (otFunctionality Bool) J (bitDDHOTSim F n d J) x) =
      (ProbComp.eval (idealJoint (otFunctionality (F.Carrier d)) J (ddhOTProbSimAll F n d J)
        (fun s => bitOTIn (F.generator d) s (x s)))).map fun r =>
          (bitOTViews J (J.restrict x) r.1, fun s => bitOTOutDec (F.generator d) s (r.2 s)) := by
  simp only [idealJoint, otFunctionality, Functionality.ofDeterministic, otOutputs_bitOTIn,
    bitDDHOTSim, pure_bind, bind_pure_comp, ProbComp.eval_map, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun v => ?_)
  simp only [Function.comp_def, Finset.restrict_def,
    bitOTOutDec_bitOTOutEnc (F.generator_ne_zero d)]

/-- The challenge type of a hybrid hop of a composition with bit transfers realized by
`bitDDHOTProtocol F n d`. -/
abbrev BitDDHOTChallenge (d : F.Desc) : Type :=
  RoundChallenge (spec₁ := otSpec Bool) (fun _ => ddhOTSchedule (F.Carrier d))
    (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))

/-- The challenge type of a hybrid hop of a composition with group transfers realized by
`F.ddhOTProbProtocol n d`, as `F.roundEnvToDDHDistinguisher` reads it. -/
abbrev DDHOTChallenge (d : F.Desc) : Type :=
  RoundChallenge (spec₁ := otSpec (F.Carrier d)) (fun _ => ddhOTSchedule (F.Carrier d))
    (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))

/-- Translate a challenged bit transfer into a challenged group transfer on the encoded query,
whose guessing stage relabels the views and decodes the answers. -/
@[expose] def bitToDDHChallenge (d : F.Desc) (c : BitDDHOTChallenge F d) : DDHOTChallenge F d where
  op := ()
  coalition := c.coalition
  query := fun s => bitOTIn (F.generator d) s (c.query s)
  guess := fun r => c.guess (bitOTViews c.coalition (c.coalition.restrict c.query) r.1,
    fun s => bitOTOutDec (F.generator d) s (r.2 s))

/-- The ideal round game of a challenged bit transfer is the ideal round game of the translated
group transfer. -/
theorem roundGame_ideal_bitToDDHChallenge (n : ℕ) (d : F.Desc) (r : Bool ⊕ BitDDHOTChallenge F d) :
    roundGame (fun op J q => ProbComp.eval (idealJoint (otWorld Bool op) J (bitDDHOTSim F n d J) q))
        r =
      roundGame (fun op J q => ProbComp.eval
          (idealJoint (otWorld (F.Carrier d) op) J (ddhOTProbSimAll F n d J) q))
        (Sum.map id (bitToDDHChallenge F d) r) := by
  cases r with
  | inl b => rfl
  | inr c =>
    simp only [roundGame, Sum.map_inr, Sum.elim_inr, otWorld, idealJoint_bitDDHOTSim,
      PMF.bind_map]
    rfl

/-- The real round game of a challenged bit transfer is the real round game of the translated
group transfer. -/
theorem roundGame_real_bitToDDHChallenge (n : ℕ) (d : F.Desc) (r : Bool ⊕ BitDDHOTChallenge F d) :
    roundGame (fun _ J q => (bitDDHOTProtocol F n d).realJoint noOracleWorld J q) r =
      roundGame (fun _ J q => (F.ddhOTProbProtocol n d).realJoint noOracleWorld J q)
        (Sum.map id (bitToDDHChallenge F d) r) := by
  cases r with
  | inl b => rfl
  | inr c =>
    simp only [roundGame, Sum.map_inr, Sum.elim_inr, realJoint_bitDDHOTProtocol, PMF.bind_map]
    rfl

variable {m : ℕ} {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}

/-- **Plain-model fair-coin DDH protocol family** of an `otSpec Bool`-hybrid protocol `P₀` for the
functionality `f`: at security parameter `n` and group description `d`, the protocol `P₀` with
every bit transfer realized by `bitDDHOTProtocol F n d`. -/
noncomputable abbrev plainDDHOTFamily (P₀ : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (f : Functionality m In Out) : ProtocolFamily m where
  Desc := F.Desc
  spec _ _ := noOracleSpec
  sc _ d := Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) sc₀
  In _ _ := In
  Coins _ _ := Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
    Coins₀ sc₀
  Out _ _ := Out
  protocol n d := P₀.compose fun _ => bitDDHOTProtocol F n d
  world _ _ := noOracleWorld
  functionality _ _ := f

/-- The composed simulator family of `plainDDHOTFamily F P₀ f` at the coalition `I`, built from a
simulator `S₀` of `P₀` and the all-coalition bit-transfer simulators `bitDDHOTSim`. -/
@[expose] noncomputable def plainDDHOTSim (P₀ : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (f : Functionality m In Out) {I : Finset (Fin m)}
    (S₀ : CoalitionSimulator sc₀ In Coins₀ Out I) :
    SimulatorFamily (plainDDHOTFamily F P₀ f) I :=
  fun n d => composeSim P₀ S₀ fun _ => bitDDHOTSim F n d

/-- The programmatic environment of the `j`-th hybrid hop against the environment `Z`: draw the
inputs and state from `Z.choose n d`, then run `composeRoundEnvProg` on `P₀` with real bit
transfers before hop `j` and the simulators `bitDDHOTSim` after it. -/
@[expose] noncomputable def plainDDHOTRoundEnv (P₀ : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (f : Functionality m In Out) (I : Finset (Fin m))
    (Z : Environment (plainDDHOTFamily F P₀ f) I) (j n : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ BitDDHOTChallenge F d) := do
  let c ← Z.choose n d
  composeRoundEnvProg P₀ (otWorld Bool)
    (fun _ J q => (bitDDHOTProtocol F n d).realJointProg noOracleWorld J q)
    (fun _ => bitDDHOTSim F n d) I c.inputs (Z.guess n d c.state) j

/-- The environment of the `j`-th hybrid hop with its challenge translated to a group transfer,
as read by `F.roundEnvToDDHDistinguisher`. -/
@[expose] noncomputable def plainDDHOTDDHRoundEnv
    (P₀ : Protocol m (otSpec Bool) sc₀ In Coins₀ Out) (f : Functionality m In Out)
    (I : Finset (Fin m)) (Z : Environment (plainDDHOTFamily F P₀ f) I) (j n : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ DDHOTChallenge F d) :=
  Sum.map id (bitToDDHChallenge F d) <$> plainDDHOTRoundEnv F P₀ f I Z j n d

/-- Every challenge in the support of `plainDDHOTRoundEnv` at hop `j` has the statically
determined sub-coalition `nthOracleSubCoalition I sc₀ j`. -/
theorem mem_support_plainDDHOTRoundEnv_coalition_eq
    (P₀ : Protocol m (otSpec Bool) sc₀ In Coins₀ Out) (f : Functionality m In Out)
    (I : Finset (Fin m)) (Z : Environment (plainDDHOTFamily F P₀ f) I) (j n : ℕ) (d : F.Desc)
    {c : BitDDHOTChallenge F d}
    (hc : Sum.inr c ∈ (ProbComp.eval (plainDDHOTRoundEnv F P₀ f I Z j n d)).support) :
    nthOracleSubCoalition I sc₀ j = some c.coalition := by
  simp only [plainDDHOTRoundEnv, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hc
  obtain ⟨ch, -, hc⟩ := hc
  rw [eval_composeRoundEnvProg _ _ _ _
    (fun _ J q => (bitDDHOTProtocol F n d).eval_realJointProg noOracleWorld J q)] at hc
  exact mem_support_composeRoundEnv_coalition_eq P₀ (otWorld Bool) noOracleWorld
    (fun _ => bitDDHOTProtocol F n d) (fun _ => bitDDHOTSim F n d) I ch.inputs
    (Z.guess n d ch.state) j hc

/-- Every challenge in the support of `plainDDHOTDDHRoundEnv` at hop `j` has the statically
determined sub-coalition `nthOracleSubCoalition I sc₀ j`. -/
theorem mem_support_plainDDHOTDDHRoundEnv_coalition_eq
    (P₀ : Protocol m (otSpec Bool) sc₀ In Coins₀ Out) (f : Functionality m In Out)
    (I : Finset (Fin m)) (Z : Environment (plainDDHOTFamily F P₀ f) I) (j n : ℕ) (d : F.Desc)
    {c : DDHOTChallenge F d}
    (hc : Sum.inr c ∈ (ProbComp.eval (plainDDHOTDDHRoundEnv F P₀ f I Z j n d)).support) :
    nthOracleSubCoalition I sc₀ j = some c.coalition := by
  simp only [plainDDHOTDDHRoundEnv, ProbComp.eval_map, PMF.support_map, Set.mem_image] at hc
  obtain ⟨r, hr, hrc⟩ := hc
  cases r with
  | inl b => cases hrc
  | inr c' =>
    cases hrc
    exact mem_support_plainDDHOTRoundEnv_coalition_eq F P₀ f I Z j n d hr

/-- **Concrete any-environment hybrid bound for `plainDDHOTFamily`.** If `P₀` is perfectly private
at the coalition `I` with simulator `S₀ I`, then for **every** environment `Z` (with no efficiency
assumption) and every setup law, the advantage between the real game and the ideal game with the
composed simulator family `plainDDHOTSim F P₀ f (S₀ I)` is at most the sum over the
receiver-corrupted oracle rounds `j` of the DDH advantage of
`F.roundEnvToDDHDistinguisher (plainDDHOTDDHRoundEnv … Z j)`, plus `2 / 2 ^ n` per sender-corrupted
round and `14 / 2 ^ n` per receiver-corrupted round. -/
theorem advantage_realGame_idealGame_plainDDHOT_le
    (P₀ : Protocol m (otSpec Bool) sc₀ In Coins₀ Out) (f : Functionality m In Out)
    (setup : ℕ → PMF F.Desc) (I : Finset (Fin m))
    (S₀ : (I : Finset (Fin m)) → CoalitionSimulator sc₀ In Coins₀ Out I)
    (hP₀ : ∀ x, ProbComp.eval (idealJoint f I (S₀ I) x) = P₀.realJoint (otWorld Bool) I x)
    (Z : Environment (plainDDHOTFamily F P₀ f) I) (n : ℕ) :
    Game.advantage ((plainDDHOTFamily F P₀ f).realGame setup I Z n)
        ((plainDDHOTFamily F P₀ f).idealGame setup I (plainDDHOTSim F P₀ f (S₀ I)) Z n) ≤
      (∑ j ∈ receiverOracleRounds I sc₀,
        ddhFamilyAdvantage F setup (F.roundEnvToDDHDistinguisher
          (plainDDHOTDDHRoundEnv F P₀ f I Z j)) n) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ n) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ n) := by
  let Fam := plainDDHOTFamily F P₀ f
  let α := Σ d : F.Desc, InputChoice Fam n d
  let p : PMF (Bool ⊕ α) := (setup n).bind fun d =>
    (ProbComp.eval (Z.choose n d)).map fun c => Sum.inr ⟨d, c⟩
  let E (j : ℕ) := plainDDHOTRoundEnv F P₀ f I Z j
  let E' (j : ℕ) := plainDDHOTDDHRoundEnv F P₀ f I Z j
  let env (j : ℕ) (a : α) := composeRoundEnv P₀ (otWorld Bool) noOracleWorld
    (fun _ => bitDDHOTProtocol F n a.1) (fun _ => bitDDHOTSim F n a.1) I a.2.inputs
    (Z.guess n a.1 a.2.state) j
  let ddh (j : ℕ) := ddhFamilyAdvantage F setup (F.roundEnvToDDHDistinguisher (E' j)) n
  have hcomp := advantage_bind_compose_le_add_sum_roundGame (p := p)
    (P := fun _ : α => P₀) (W₁ := fun _ => otWorld Bool) (W₂ := fun _ => noOracleWorld)
    (f := fun _ => f) (S₁ := fun _ I => S₀ I)
    (Sub := fun a _ => bitDDHOTProtocol F n a.1) (S₂ := fun a _ => bitDDHOTSim F n a.1)
    (I := fun _ => I) (x := fun a => a.2.inputs) (D := fun a => Z.guess n a.1 a.2.state)
    (N := sc₀.oracleRounds) (hN := fun _ => le_rfl)
  have hreal : (plainDDHOTFamily F P₀ f).realGame setup I Z n =
      p.bind (Sum.elim PMF.pure fun a =>
        ((P₀.compose fun _ => bitDDHOTProtocol F n a.1).realJoint noOracleWorld I
          a.2.inputs).bind fun r => ProbComp.eval (Z.guess n a.1 a.2.state r)) := by
    simp only [ProtocolFamily.realGame, p, PMF.bind_bind, PMF.bind_map, Function.comp_def,
      Sum.elim_inr]
    rfl
  have hideal : (plainDDHOTFamily F P₀ f).idealGame setup I (plainDDHOTSim F P₀ f (S₀ I)) Z n =
      p.bind (Sum.elim PMF.pure fun a =>
        (ProbComp.eval (idealJoint f I (composeSim P₀ (S₀ I) fun _ => bitDDHOTSim F n a.1)
          a.2.inputs)).bind fun r => ProbComp.eval (Z.guess n a.1 a.2.state r)) := by
    simp only [ProtocolFamily.idealGame, p, PMF.bind_bind, PMF.bind_map, Function.comp_def,
      Sum.elim_inr]
    rfl
  rw [hreal, hideal, Game.advantage_comm]
  simp only [hP₀, Game.advantage_self, zero_add] at hcomp
  refine hcomp.trans ?_
  have hsplit : (∑ j ∈ receiverOracleRounds I sc₀, ddh j) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ n) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ n) =
      ∑ j ∈ Finset.range sc₀.oracleRounds,
        (if nthOracleSubCoalition I sc₀ j = some {1} then ddh j + 14 / 2 ^ n
        else if nthOracleSubCoalition I sc₀ j = some {0} then 2 / 2 ^ n else 0) := by
    have hdisj : ∀ j ∈ Finset.range sc₀.oracleRounds,
        (if nthOracleSubCoalition I sc₀ j = some {1} then ddh j + 14 / 2 ^ n
        else if nthOracleSubCoalition I sc₀ j = some {0} then 2 / 2 ^ n else 0) =
        (if nthOracleSubCoalition I sc₀ j = some {1} then ddh j else 0) +
        (if nthOracleSubCoalition I sc₀ j = some {0} then 2 / 2 ^ n else 0) +
        (if nthOracleSubCoalition I sc₀ j = some {1} then 14 / 2 ^ n else 0) := fun j _ => by
      by_cases h1 : nthOracleSubCoalition I sc₀ j = some {1} <;>
        by_cases h0 : nthOracleSubCoalition I sc₀ j = some {0} <;> simp [h1, h0]
    rw [Finset.sum_congr rfl hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [receiverOracleRounds, senderOracleRounds, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
  change _ ≤ (∑ j ∈ receiverOracleRounds I sc₀, ddh j) + _ + _
  rw [hsplit]; refine Finset.sum_le_sum fun j _ => ?_
  have heval : ∀ d, ProbComp.eval (E j n d) =
      (ProbComp.eval (Z.choose n d)).bind fun c => env j ⟨d, c⟩ := fun d => by
    simp only [E, plainDDHOTRoundEnv, ProbComp.eval_bind]
    exact congrArg _ (funext fun c => eval_composeRoundEnvProg _ _ _ _
      (fun _ J q => (bitDDHOTProtocol F n d).eval_realJointProg noOracleWorld J q) _ _ _ _ _)
  have hp : ∀ (κ : (d : F.Desc) → Bool ⊕ BitDDHOTChallenge F d → Game),
      p.bind (Sum.elim PMF.pure fun a => (env j a).bind (κ a.1)) =
        (setup n).bind fun d => (ProbComp.eval (E j n d)).bind (κ d) := fun κ => by
    simp only [p, heval, PMF.bind_bind, PMF.bind_map, Function.comp_def, Sum.elim_inr]
    rfl
  have htrans : ∀ (κ : (d : F.Desc) → Bool ⊕ DDHOTChallenge F d → Game) d,
      (ProbComp.eval (E j n d)).bind (fun r => κ d (Sum.map id (bitToDDHChallenge F d) r)) =
        (ProbComp.eval (E' j n d)).bind (κ d) := fun κ d => by
    simp only [E', plainDDHOTDDHRoundEnv, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    rfl
  have hcoal : ∀ d c, Sum.inr c ∈ (ProbComp.eval (E' j n d)).support →
      nthOracleSubCoalition I sc₀ j = some c.coalition := fun d c hc =>
    mem_support_plainDDHOTDDHRoundEnv_coalition_eq F P₀ f I Z j n d hc
  rw [hp (fun d => roundGame fun op J q =>
      ProbComp.eval (idealJoint (otWorld Bool op) J (bitDDHOTSim F n d J) q)),
    hp (fun d => roundGame fun _ J q => (bitDDHOTProtocol F n d).realJoint noOracleWorld J q)]
  have hI : ∀ d, (ProbComp.eval (E j n d)).bind (roundGame fun op J q =>
        ProbComp.eval (idealJoint (otWorld Bool op) J (bitDDHOTSim F n d J) q)) =
      (ProbComp.eval (E' j n d)).bind (roundGame fun op J q => ProbComp.eval
        (idealJoint (otWorld (F.Carrier d) op) J (ddhOTProbSimAll F n d J) q)) := fun d => by
    rw [← htrans (fun d => roundGame fun op J q => ProbComp.eval
      (idealJoint (otWorld (F.Carrier d) op) J (ddhOTProbSimAll F n d J) q)) d]
    exact congrArg _ (funext fun r => roundGame_ideal_bitToDDHChallenge F n d r)
  have hR : ∀ d, (ProbComp.eval (E j n d)).bind (roundGame fun _ J q =>
        (bitDDHOTProtocol F n d).realJoint noOracleWorld J q) =
      (ProbComp.eval (E' j n d)).bind (roundGame fun _ J q =>
        (F.ddhOTProbProtocol n d).realJoint noOracleWorld J q) := fun d => by
    rw [← htrans (fun d => roundGame fun _ J q =>
      (F.ddhOTProbProtocol n d).realJoint noOracleWorld J q) d]
    exact congrArg _ (funext fun r => roundGame_real_bitToDDHChallenge F n d r)
  rw [congrArg (setup n).bind (funext hI), congrArg (setup n).bind (funext hR)]
  by_cases hrecv : nthOracleSubCoalition I sc₀ j = some {1}
  · simp only [hrecv, ↓reduceIte]
    have hE1 : ∀ d c, Sum.inr c ∈ (ProbComp.eval (E' j n d)).support → c.coalition = {1} :=
      fun d c hc => Option.some.inj ((hcoal d c hc).symm.trans hrecv)
    exact F.advantage_bind_roundGame_ddhOTProb_le setup n
      (fun d => ddhOTProbSimAll F n d) (fun d => ddhOTProbSimAll_receiver F n d) (E' j) hE1
  · by_cases hsend : nthOracleSubCoalition I sc₀ j = some {0}
    · simp only [hsend, ↓reduceIte]
      refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
      refine Game.advantage_bind_le_of_support (ProbComp.eval (E' j n d)) _ _ fun r hr => ?_
      cases r with
      | inl b => simp [roundGame]
      | inr c =>
        simp only [roundGame, Sum.elim_inr, otWorld]
        have hJ : c.coalition = {0} := Option.some.inj ((hcoal d c hr).symm.trans hsend)
        generalize c.guess = guess
        revert guess
        rw [hJ]
        intro guess
        simpa [semiHonestAdvantage, ProbComp.eval_bind, ddhOTProbSimAll_sender] using
          semiHonestAdvantage_ddhOTProb_sender_le F n d c.query guess
    · simp only [hrecv, hsend, ↓reduceIte]
      refine le_of_eq (Eq.trans (congrArg (Game.advantage · _) ?_) (Game.advantage_self _))
      refine congrArg (setup n).bind (funext fun d => pmf_bind_congr_support' _ fun r hr => ?_)
      cases r with
      | inl b => rfl
      | inr c =>
        have hcc := hcoal d c hr; simp only [roundGame, Sum.elim_inr, otWorld]
        rw [idealJoint_ddhOTProbSimAll_eq_realJoint_of_ne F n d
          (fun h1 => hrecv (hcc.trans (congrArg some h1)))
          (fun h0 => hsend (hcc.trans (congrArg some h0))) c.query]

private theorem negligible_of_le_sum_add_dyadic' {ε : ℕ → ℝ≥0} {s : Finset ℕ}
    {g : ℕ → ℕ → ℝ≥0} {c₁ c₂ : ℕ} (hg : ∀ j ∈ s, Negligible (g j))
    (hle : ∀ n, ε n ≤ (∑ j ∈ s, g j n) + (c₁ : ℝ≥0) * (2 / 2 ^ n) + (c₂ : ℝ≥0) * (14 / 2 ^ n)) :
    Negligible ε := by
  have hsum : Negligible fun n => ∑ j ∈ s, g j n := by
    rw [show (fun n => ∑ j ∈ s, g j n) = ∑ j ∈ s, g j by funext n; simp [Finset.sum_apply]]
    exact Negligible.sum s hg
  exact negligible_of_le ((hsum.add (negligible_of_le (negligible_const_div_two_pow (c₁ * 2))
    fun n => by simp [mul_div_assoc])).add (negligible_of_le
    (negligible_const_div_two_pow (c₂ * 14)) fun n => by simp [mul_div_assoc])) hle

/-- **Asymptotic security against one environment.** Under `F.DDH setup`, if `P₀` is perfectly
private at `I` and the per-round reductions
`F.roundEnvToDDHDistinguisher (plainDDHOTDDHRoundEnv … Z j)` of the receiver-corrupted rounds are
PPT, the advantage of `Z` between the real game and the ideal game with `plainDDHOTSim` is
negligible. -/
theorem negligible_advantage_plainDDHOT (P₀ : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (f : Functionality m In Out) {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    (I : Finset (Fin m)) (S₀ : (I : Finset (Fin m)) → CoalitionSimulator sc₀ In Coins₀ Out I)
    (hP₀ : ∀ x, ProbComp.eval (idealJoint f I (S₀ I) x) = P₀.realJoint (otWorld Bool) I x)
    (Z : Environment (plainDDHOTFamily F P₀ f) I)
    (hZ : ∀ j ∈ receiverOracleRounds I sc₀,
      (F.roundEnvToDDHDistinguisher (plainDDHOTDDHRoundEnv F P₀ f I Z j)).IsPPT) :
    Negligible fun n => Game.advantage ((plainDDHOTFamily F P₀ f).realGame setup I Z n)
      ((plainDDHOTFamily F P₀ f).idealGame setup I (plainDDHOTSim F P₀ f (S₀ I)) Z n) :=
  negligible_of_le_sum_add_dyadic' (fun j hj => hDDH _ (hZ j hj))
    (advantage_realGame_idealGame_plainDDHOT_le F P₀ f setup I S₀ hP₀ Z)

/-- **`ProtocolFamily.SemiHonestSecure` from PPT certificates.** Under `F.DDH setup`, if `P₀` is
perfectly private at `I`, the composed simulator family `plainDDHOTSim F P₀ f (S₀ I)` is PPT for
the encoding `E`, and every PPT environment's per-round reductions are PPT, then
`plainDDHOTFamily F P₀ f` is semi-honest secure against `I` for `E`. -/
theorem semiHonestSecure_plainDDHOT_of_isPPT (P₀ : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (f : Functionality m In Out) {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    (I : Finset (Fin m)) (S₀ : (I : Finset (Fin m)) → CoalitionSimulator sc₀ In Coins₀ Out I)
    (hP₀ : ∀ x, ProbComp.eval (idealJoint f I (S₀ I) x) = P₀.realJoint (otWorld Bool) I x)
    (E : (plainDDHOTFamily F P₀ f).Encoding) (hS : (plainDDHOTSim F P₀ f (S₀ I)).IsPPT E)
    (hred : ∀ Z : Environment (plainDDHOTFamily F P₀ f) I, Z.IsPPT E →
      ∀ j ∈ receiverOracleRounds I sc₀,
        (F.roundEnvToDDHDistinguisher (plainDDHOTDDHRoundEnv F P₀ f I Z j)).IsPPT) :
    (plainDDHOTFamily F P₀ f).SemiHonestSecure setup I E :=
  ⟨_, hS, fun Z hZ => negligible_advantage_plainDDHOT F P₀ f hDDH I S₀ hP₀ Z (hred Z hZ)⟩

/-- **Sender-only `SemiHonestSecure` without hardness.** If `P₀` is perfectly private at `I`, no
oracle round has `I` on the receiver side, and the composed simulator family is PPT for `E`, then
`plainDDHOTFamily F P₀ f` is semi-honest secure against `I` for every setup law. -/
theorem semiHonestSecure_plainDDHOT_of_receiverRounds_empty
    (P₀ : Protocol m (otSpec Bool) sc₀ In Coins₀ Out) (f : Functionality m In Out)
    (setup : ℕ → PMF F.Desc) (I : Finset (Fin m))
    (S₀ : (I : Finset (Fin m)) → CoalitionSimulator sc₀ In Coins₀ Out I)
    (hP₀ : ∀ x, ProbComp.eval (idealJoint f I (S₀ I) x) = P₀.realJoint (otWorld Bool) I x)
    (hno : receiverOracleRounds I sc₀ = ∅)
    (E : (plainDDHOTFamily F P₀ f).Encoding) (hS : (plainDDHOTSim F P₀ f (S₀ I)).IsPPT E) :
    (plainDDHOTFamily F P₀ f).SemiHonestSecure setup I E :=
  ⟨_, hS, fun Z _ => negligible_of_le_sum_add_dyadic' (s := ∅) (g := fun _ _ => 0) (c₂ := 0)
    (fun j hj => absurd hj (Finset.notMem_empty j)) fun n => by
      simpa [hno] using advantage_realGame_idealGame_plainDDHOT_le F P₀ f setup I S₀ hP₀ Z n⟩

end Family

end PaperLib.InformationTheory.Cryptography.ObliviousTransfer
