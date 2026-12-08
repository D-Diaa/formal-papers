/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.OTWorldKernel
public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.PlainDDHOTSimPPT

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition

/-!
# Uniform Strict-PPT DDH Reductions for Plain-Model DDH Compositions

The single DDH reduction of the `j`-th hybrid hop against an environment runs the outer protocol
with real bit transfers before the hop, embeds the DDH triple into the hop's transfer (corrupted
receiver) and simulates the later transfers. For a fixed outer state this is a fixed sequence of
DDH-transfer programs, so it is uniform strict PPT when the DDH-transfer programs are
(`BitDDHOTPrimitives`).

## Main definitions

* `BitDDHOTPrimitives`: the word-level PPT certificates of one bit transfer that the reduction
  needs.
* `hopDistinguisher`: the reduction of hop `j` from a fixed outer state.

## Main results

* `eval_hopDistinguisher_congr`: the reduction depends only on the distributions of its test.
* `isPPTOn_hopDistinguisher`: the reduction is uniform strict PPT for every test that is PPT on the
  words of the coalition's expanded transcript.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousTransfer

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.MPC.Composition

variable (F : PrimeOrderGroupFamily)

/-- The word-level PPT certificates of one fair-coin DDH bit transfer used by the hybrid
reductions: the simulators and the real runs on fixed bit queries are PPT in `(1ⁿ, d)`, the real
runs are perfectly correct, and the DDH reduction of a corrupted receiver samples the receiver's
view (`views`) by a PPT program on the DDH input before running its test. -/
structure BitDDHOTPrimitives where
  /-- The receiver's view sampled by `F.ddhOTProbReduction` on a DDH triple. -/
  views : (n : ℕ) → (d : F.Desc) → ((i : Fin 2) → OTIn (F.Carrier d) i) →
    F.Carrier d → F.Carrier d → F.Carrier d →
    ProbComp ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) i)
  /-- The simulators are PPT on fixed queries and answers. -/
  sim : ∀ (J : Finset (Fin 2)) (qJ : (s : J) → OTIn Bool s) (aJ : (s : J) → OTOut Bool s),
    IsPPTOn (encPair encUnary F.encDesc) (subWordsTableEnc J)
      (fun x => (fun v s => bitDDHOTSubWords F x.2 s (v s)) <$> bitDDHOTSim F x.1 x.2 J qJ aJ)
  /-- The real runs are PPT on fixed queries. -/
  real : ∀ (J : Finset (Fin 2)) (q : (s : Fin 2) → OTIn Bool s),
    IsPPTOn (encPair encUnary F.encDesc) (subWordsTableEnc J)
      (fun x => (fun r s => bitDDHOTSubWords F x.2 s (r.1 s)) <$>
        (bitDDHOTProtocol F x.1 x.2).realJointProg noOracleWorld J q)
  /-- The real runs are perfectly correct. -/
  correct : ∀ (n : ℕ) (d : F.Desc) (J : Finset (Fin 2)) (q : (s : Fin 2) → OTIn Bool s) r,
    r ∈ ((bitDDHOTProtocol F n d).realJoint noOracleWorld J q).support → r.2 = otOutputs q
  /-- The reduction of a corrupted receiver samples `views` and runs its test. -/
  reduction_eq : ∀ (n : ℕ) (d : F.Desc) (x : (i : Fin 2) → OTIn (F.Carrier d) i)
    (D : ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) i) ×
      ((i : Fin 2) → OTOut (F.Carrier d) i) → ProbComp Bool) (u v w : F.Carrier d),
    ProbComp.eval (F.ddhOTProbReduction n d x D u v w) =
      ProbComp.eval (views n d x u v w >>= fun vs => D (vs, otOutputs x))
  /-- The sampled receiver view is PPT on the DDH input for fixed bit queries. -/
  views_isPPT : ∀ q : (s : Fin 2) → OTIn Bool s,
    IsPPTOn F.encDDHInput (subWordsTableEnc {1}) fun x =>
      (fun vs s => (ddhOTCoinEncoding s (vs s).coins,
        Schedule.receivedWords _ (ddhOTMessageEncodings F x.groupParameters) (vs s).received)) <$>
        views x.secParam x.groupParameters
          (fun s => bitOTIn (F.generator x.groupParameters) s (q s))
          x.leftPublic x.rightPublic x.candidateShared

variable {m : ℕ} (I : Finset (Fin m))

/-- **The DDH reduction of hop `j` from a fixed outer state.** On the DDH input `x`, run the hybrid
environment of hop `j` from the states `st` with the test `D` (real bit transfers before the hop,
the simulators `bitDDHOTSim` after it), translate its challenge to a group transfer, and run
`F.ddhOTProbReduction` on it when the challenged sub-coalition is the corrupted receiver. -/
@[expose] noncomputable def hopDistinguisher {State Out : Fin m → Type}
    {sc : Schedule m (otSpec Bool)} (steps : Steps State Out sc) (j : ℕ)
    (st : (i : Fin m) → State i) (x : F.DDHInput)
    (D : ExpandedTranscript F I sc x.groupParameters × ((i : Fin m) → Out i) → ProbComp Bool) :
    ProbComp Bool := do
  let r ← roundEnvProg (otWorld Bool) (fun _ => bitDDHOTSim F x.secParam x.groupParameters)
    (fun _ J q => (bitDDHOTProtocol F x.secParam x.groupParameters).realJointProg noOracleWorld
      J q) I steps j st D
  match Sum.map id (bitToDDHChallenge F x.groupParameters) r with
  | .inl b => pure b
  | .inr c =>
    if h : c.coalition = {1} then
      F.ddhOTProbReduction x.secParam x.groupParameters c.query
        (fun r => c.guess (fun s => r.1 ⟨s.1, h ▸ s.2⟩, r.2))
        x.leftPublic x.rightPublic x.candidateShared
    else pure false

private theorem eval_ddhOTProbReduction_congr (n : ℕ) (d : F.Desc)
    (x : (i : Fin 2) → OTIn (F.Carrier d) i)
    {G G' : ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) i) ×
      ((i : Fin 2) → OTOut (F.Carrier d) i) → ProbComp Bool}
    (h : ∀ r, ProbComp.eval (G r) = ProbComp.eval (G' r)) (u v w : F.Carrier d) :
    ProbComp.eval (F.ddhOTProbReduction n d x G u v w) =
      ProbComp.eval (F.ddhOTProbReduction n d x G' u v w) := by
  simp only [PrimeOrderGroupFamily.ddhOTProbReduction, ddhOTReductionWithCoinsOf,
    ProbComp.eval_bind, h]

/-- The reduction of hop `j` depends only on the distributions of its test. -/
theorem eval_hopDistinguisher_congr {State Out : Fin m → Type} {sc : Schedule m (otSpec Bool)}
    (steps : Steps State Out sc) :
    ∀ (j : ℕ) (st : (i : Fin m) → State i) (x : F.DDHInput)
      {D D' : ExpandedTranscript F I sc x.groupParameters × ((i : Fin m) → Out i) →
        ProbComp Bool},
      (∀ res, ProbComp.eval (D res) = ProbComp.eval (D' res)) →
      ProbComp.eval (hopDistinguisher F I steps j st x D) =
        ProbComp.eval (hopDistinguisher F I steps j st x D') := by
  induction steps with
  | done output =>
    intro j st x D D' h
    simp only [hopDistinguisher, roundEnvProg, bind_map_left, Sum.map_inl, id, ProbComp.eval_bind]
    rw [h]
  | @message _ _ s₀ r₀ Msg sc' send next ih =>
    intro j st x D D' h
    exact ih j _ x fun res => h _
  | @oracle _ _ op parties sc' query next ih =>
    intro j st x D D' h
    cases j with
    | zero =>
      simp only [hopDistinguisher, roundEnvProg, pure_bind, Sum.map_inr, bitToDDHChallenge]
      split_ifs with h1
      · refine eval_ddhOTProbReduction_congr F _ _ _ (fun r => ?_) _ _ _
        simp only [roundDistinguisher, ProbComp.eval_bind, h]
      · rfl
    | succ j =>
      simp only [hopDistinguisher, roundEnvProg, bind_assoc]
      rw [ProbComp.eval_bind, ProbComp.eval_bind]
      refine congrArg _ (funext fun r => ?_)
      exact ih j _ x fun res => h _

private theorem pmf_bind_congr_support'' {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b; simp only [PMF.bind_apply]; refine tsum_congr fun a => ?_
  by_cases ha : p a = 0 <;> [simp [ha]; rw [h a ((PMF.mem_support_iff p a).mpr ha)]]

/-- Re-index a table of sub-view words along an equality of slot sets. -/
@[expose] def reindexSubWords {J J' : Finset (Fin 2)} (h : J = J')
    (T : (s : J') → List Bool × List (List Bool)) : (s : J) → List Bool × List (List Bool) :=
  fun s => T ⟨s.1, h ▸ s.2⟩

theorem computableInPolyTime_reindexSubWords {J J' : Finset (Fin 2)} (h : J = J') :
    ComputableInPolyTime (reindexSubWords h) (subWordsTableEnc J') (subWordsTableEnc J) :=
  ComputableInPolyTime.dpi fun s =>
    ComputableInPolyTime.dpi_apply (fun _ : J' => encPair encBits (encList encBits)) ⟨s.1, h ▸ s.2⟩

theorem otOutputs_bitOTOutDec_bitOTIn (d : F.Desc) (q : (s : Fin 2) → OTIn Bool s) :
    (fun s => bitOTOutDec (F.generator d) s
      (otOutputs (fun s => bitOTIn (F.generator d) s (q s)) s)) = otOutputs q := by
  funext s
  rw [otOutputs_bitOTIn, bitOTOutDec_bitOTOutEnc (F.generator_ne_zero d)]

/-- **PPT engine for the hybrid reductions.** For every fixed outer step-by-step computation, hop
index and outer state, and every test `D` whose distribution is that of a test `Dw` on the words of
the coalition's expanded transcript that is PPT for each fixed output tuple, the reduction of the
hop is uniform strict PPT on any input type `α` from which the DDH input is computable. -/
theorem isPPTOn_hopDistinguisher (prims : BitDDHOTPrimitives F)
    {State Out : Fin m → Type} {sc : Schedule m (otSpec Bool)} (steps : Steps State Out sc) :
    ∀ (oe : OuterMessageEncodings sc) (j : ℕ) (st : (i : Fin m) → State i)
      {α : Type} (encα : α ↪ List Bool) (ι : α → F.DDHInput),
      ComputableInPolyTime ι encα F.encDDHInput →
      ∀ (D : (a : α) → ExpandedTranscript F I sc (ι a).groupParameters × ((i : Fin m) → Out i) →
          ProbComp Bool)
        (Dw : α × ((i : I) → List (List Bool) × List (List Bool)) → ((i : Fin m) → Out i) →
          ProbComp Bool),
      (∀ y, IsPPTOn (encPair encα (wordsTableEnc I)) encBool fun p => Dw p y) →
      (∀ a res, ProbComp.eval (D a res) =
        ProbComp.eval (Dw (a, expandWords F I (ι a).groupParameters oe res.1) res.2)) →
      IsPPTOn encα encBool fun a => hopDistinguisher F I steps j st (ι a) (D a) := by
  induction steps with
  | done output =>
    intro oe j st α encα ι hι D Dw hDw hD
    refine ((hDw fun i => output i (st i)).preprocess
      (prepare := fun a => (a, fun _ => (([] : List (List Bool)), ([] : List (List Bool)))))
      (ComputableInPolyTime.pair (enc₁ := encα) (enc₂ := wordsTableEnc I)
        (enc := encPair encα (wordsTableEnc I)) .id' (ComputableInPolyTime.const _))).congr
      fun a => ?_
    simp only [hopDistinguisher, roundEnvProg, bind_map_left, Sum.map_inl, id, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_pure]
    rw [hD]
    rfl
  | @message _ _ s₀ r₀ Msg sc' send next ih =>
    intro oe j st α encα ι hι D Dw hDw hD
    let pre : (i : I) → List (List Bool) := fun i => if hi : i.1 = r₀ then
      [oe.1 (Round.deliverMessage (spec := noOracleSpec) (sender := s₀) (receiver := r₀)
        (send (st s₀)) i.1 hi)] else []
    refine (ih oe.2 j _ encα ι hι _
      (fun (p : α × ((i : I) → List (List Bool) × List (List Bool))) y =>
        Dw (p.1, prependReceived I pre p.2) y)
      (fun y => (hDw y).preprocess
        (prepare := fun (p : α × ((i : I) → List (List Bool) × List (List Bool))) =>
          (p.1, prependReceived I pre p.2))
        (ComputableInPolyTime.pair (enc₁ := encα) (enc₂ := wordsTableEnc I)
          (enc := encPair encα (wordsTableEnc I))
          (ComputableInPolyTime.fst _ _)
          ((computableInPolyTime_prependReceived I pre).comp (ComputableInPolyTime.snd _ _))))
      (fun a res => ?_)).congr fun a => rfl
    rw [hD]
    exact congrArg (fun W => ProbComp.eval (Dw (a, W) res.2))
      (expandWords_message F I _ oe _ res.1)
  | @oracle State' Out' op parties sc' query next ih =>
    intro oe j st α encα ι hι D Dw hDw hD
    have hnd : ComputableInPolyTime (fun a => ((ι a).secParam, (ι a).groupParameters)) encα
        (encPair encUnary F.encDesc) :=
      (F.encDDHInput_secParam_polyTime hι).prod (F.encDDHInput_groupParameters_polyTime hι)
    let q : (s : Fin 2) → OTIn Bool s := fun s => query s (st (parties s))
    let st₁ : (i : Fin m) → State' i × (Round.oracle op parties).Received i :=
      fun i => (st i, Round.deliverOracle parties (otOutputs q) i)
    cases j with
    | zero =>
      by_cases hJ : subCoalition parties I = {1}
      · let y : (i : Fin m) → Out' i :=
          fun i => next.outputAt i (st₁ i) (otWorldTranscript next st₁ i)
        have hsim := isPPTOn_expandSimSteps F I prims.sim next oe (I.restrict st₁)
          (I.restrict (otWorldTranscript next st₁))
        have hviews := (prims.views_isPPT q).preprocess (prepare := ι) hι
        have hW := hsim.preprocess
          (prepare := fun p : α × ((s : ({1} : Finset (Fin 2))) → List Bool × List (List Bool)) =>
            ((ι p.1).secParam, (ι p.1).groupParameters))
          (hnd.comp (ComputableInPolyTime.fst encα (subWordsTableEnc {1})))
        have hfin : ComputableInPolyTime
            (fun p : (α × ((s : ({1} : Finset (Fin 2))) → List Bool × List (List Bool))) ×
              ((i : I) → List (List Bool) × List (List Bool)) =>
              (p.1.1, mergeSubWords parties I (reindexSubWords hJ p.1.2) p.2))
            (encPair (encPair encα (subWordsTableEnc {1})) (wordsTableEnc I))
            (encPair encα (wordsTableEnc I)) :=
          ComputableInPolyTime.prod
            (ComputableInPolyTime.fst' (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.comp'
              (f := fun p : ((s : subCoalition parties I) → List Bool × List (List Bool)) ×
                ((i : I) → List (List Bool) × List (List Bool)) =>
                mergeSubWords parties I p.1 p.2)
              (g := fun p : (α × ((s : ({1} : Finset (Fin 2))) →
                List Bool × List (List Bool))) ×
                ((i : I) → List (List Bool) × List (List Bool)) =>
                (reindexSubWords hJ p.1.2, p.2))
              (computableInPolyTime_mergeSubWords parties I)
              (ComputableInPolyTime.prod
                ((computableInPolyTime_reindexSubWords hJ).comp
                  (ComputableInPolyTime.snd' (ComputableInPolyTime.fst _ _)))
                (ComputableInPolyTime.snd _ _)))
        refine (IsPPTOn.bind_with
          (second := fun a Tr =>
            (expandWords F I (ι a).groupParameters (sc := sc') oe <$>
              expandSimSteps (fun _ => bitDDHOTSim F (ι a).secParam (ι a).groupParameters) I
                next (I.restrict st₁) (I.restrict (otWorldTranscript next st₁))) >>= fun W =>
              Dw (a, mergeSubWords parties I (reindexSubWords hJ Tr) W) y)
          hviews (IsPPTOn.bind_with
            (second := fun p W => Dw (p.1, mergeSubWords parties I (reindexSubWords hJ p.2) W) y)
            hW ((hDw y).preprocess hfin))).congr fun a => ?_
        simp only [hopDistinguisher, roundEnvProg, pure_bind, Sum.map_inr, bitToDDHChallenge,
          hJ, ↓reduceDIte]
        rw [prims.reduction_eq]
        simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def,
          otOutputs_bitOTOutDec_bitOTIn, roundDistinguisher]
        refine congrArg _ (funext fun vs => ?_)
        rw [eval_kernelProg_otWorld, PMF.bind_map]
        refine congrArg _ (funext fun sub => ?_)
        rw [Function.comp_apply, hD]
        exact congrArg (fun W => ProbComp.eval (Dw (a, W) y))
          (expandWords_oracle F I _ oe (bitOTViews (subCoalition parties I)
            ((subCoalition parties I).restrict q) fun s => vs ⟨s.1, hJ ▸ s.2⟩) sub).symm
      · refine ((ComputableInPolyTime.const (encIn := encα) (encOut := encBool)
          false).isPPTOn).congr fun a => ?_
        simp only [hopDistinguisher, roundEnvProg, pure_bind, Sum.map_inr, bitToDDHChallenge, hJ,
          ↓reduceDIte]
    | succ j =>
      have hmerge : ComputableInPolyTime
          (fun p : (α × ((s : subCoalition parties I) → List Bool × List (List Bool))) ×
            ((i : I) → List (List Bool) × List (List Bool)) =>
            (p.1.1, mergeSubWords parties I p.1.2 p.2))
          (encPair (encPair encα (subWordsTableEnc (subCoalition parties I))) (wordsTableEnc I))
          (encPair encα (wordsTableEnc I)) :=
        ComputableInPolyTime.prod
          (ComputableInPolyTime.fst' (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.comp'
            (f := fun p : ((s : subCoalition parties I) → List Bool × List (List Bool)) ×
              ((i : I) → List (List Bool) × List (List Bool)) => mergeSubWords parties I p.1 p.2)
            (g := fun p : (α × ((s : subCoalition parties I) → List Bool × List (List Bool))) ×
              ((i : I) → List (List Bool) × List (List Bool)) => (p.1.2, p.2))
            (computableInPolyTime_mergeSubWords parties I)
            (ComputableInPolyTime.prod
              (ComputableInPolyTime.snd' (ComputableInPolyTime.fst _ _))
              (ComputableInPolyTime.snd _ _)))
      have hIH := ih oe j st₁ (encPair encα (subWordsTableEnc (subCoalition parties I)))
        (fun p => ι p.1)
        (hι.comp (ComputableInPolyTime.fst _ _))
        (fun p res => Dw (p.1, mergeSubWords parties I p.2
          (expandWords F I (ι p.1).groupParameters (sc := sc') oe res.1)) res.2)
        (fun p y => Dw (p.1.1, mergeSubWords parties I p.1.2 p.2) y)
        (fun y => (hDw y).preprocess hmerge) (fun _ _ => rfl)
      refine (IsPPTOn.bind_with
        (second := fun a T => hopDistinguisher F I next j st₁ (ι a) fun res =>
          Dw (a, mergeSubWords parties I T
            (expandWords F I (ι a).groupParameters (sc := sc') oe res.1)) res.2)
        ((prims.real (subCoalition parties I) q).preprocess hnd) hIH).congr fun a => ?_
      simp only [hopDistinguisher, roundEnvProg, bind_assoc, bind_map_left]
      rw [ProbComp.eval_bind, ProbComp.eval_bind]
      refine pmf_bind_congr_support'' _ fun r hr => ?_
      have hr2 : r.2 = otOutputs q := prims.correct _ _ (subCoalition parties I) q r
        (by rwa [Protocol.eval_realJointProg] at hr)
      have hst : (fun i => (st i, Round.deliverOracle parties r.2 i)) = st₁ := by rw [hr2]
      rw [hst]
      refine (eval_hopDistinguisher_congr F I next j st₁ (ι a) fun res => ?_).symm
      rw [hD]
      exact congrArg (fun W => ProbComp.eval (Dw (a, W) res.2))
        (expandWords_oracle F I _ oe r.1 res.1)

end PaperLib.InformationTheory.Cryptography.ObliviousTransfer
