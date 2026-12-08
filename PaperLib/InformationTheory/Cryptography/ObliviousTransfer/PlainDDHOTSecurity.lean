/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.PlainDDHOTComposition
public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.PlainDDHOTPrimitives
public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.PlainDDHOTReductionPPT

import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension

/-!
# Asymptotic Semi-Honest Security of Plain-Model DDH Compositions

Every `otSpec Bool`-hybrid protocol `P₀` that is perfectly private at a coalition `I` becomes, after
realizing each bit transfer by the fair-coin DDH oblivious transfer (`plainDDHOTFamily F P₀ f`), a
protocol family that is asymptotically semi-honest secure against `I` under the DDH assumption.
This module discharges the two efficiency hypotheses of `semiHonestSecure_plainDDHOT_of_isPPT`:
the composed simulator family is PPT (`isPPT_plainDDHOTSim`, with the bit-transfer certificates of
`bitDDHOTPrimitives`), and the per-hop DDH reduction of every PPT environment is PPT
(`isPPT_plainDDHOTDDHRoundEnv`).

## Main definitions

* `bitDDHOTPrimitives`: the word-level PPT certificates of the fair-coin DDH bit transfer.

## Main results

* `roundEnvToDDHDistinguisher_plainDDHOTDDHRoundEnv_eq`: the per-hop DDH distinguisher runs the
  environment's choosing stage, the outer coins and `hopDistinguisher`.
* `isPPT_plainDDHOTDDHRoundEnv`: the per-hop DDH reductions of PPT environments are PPT.
* `semiHonestSecure_plainDDHOT`: `ProtocolFamily.SemiHonestSecure` of `plainDDHOTFamily F P₀ f`
  under `F.DDH setup`.

## References

* O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University
  Press, 2004, Section 7.5 (Definition 7.5.1, Theorem 7.5.7).
* M. Naor and B. Pinkas, *Efficient Oblivious Transfer Protocols*, SODA '01, SIAM, 2001,
  pp. 448–457.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousTransfer

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.MPC.Composition

variable (F : PrimeOrderGroupFamily)

/-- **The word-level PPT certificates of the fair-coin DDH bit transfer**, assembled from the
per-transfer facts of `PlainDDHOTPrimitives.lean`: the receiver's view sampled inside
`ddhOTProbReduction` is `ddhOTProbReductionViews`. -/
noncomputable def bitDDHOTPrimitives : BitDDHOTPrimitives F where
  views := ddhOTProbReductionViews F
  sim := isPPTOn_bitDDHOTSim F
  real := isPPTOn_bitDDHOTRealViews F
  correct := snd_eq_of_mem_support_realJoint_bitDDHOTProtocol F
  reduction_eq n d x D u v w := by rw [ddhOTProbReduction_eq_bind]
  views_isPPT := isPPTOn_ddhOTProbReductionViews F

section Stage3

variable {m : ℕ} {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}

/-- The DDH distinguisher of hop `j` against the environment `Z` draws the environment's inputs and
state, draws the outer coins, and runs the reduction `hopDistinguisher` of hop `j` from the
resulting outer state, with the environment's guessing stage as the test. -/
theorem roundEnvToDDHDistinguisher_plainDDHOTDDHRoundEnv_eq
    (P₀ : Protocol m (otSpec Bool) sc₀ In Coins₀ Out) (f : Functionality m In Out)
    (I : Finset (Fin m)) (Z : Environment (plainDDHOTFamily F P₀ f) I) (j : ℕ) (x : F.DDHInput) :
    F.roundEnvToDDHDistinguisher (plainDDHOTDDHRoundEnv F P₀ f I Z j) x.secParam
        x.groupParameters x.leftPublic x.rightPublic x.candidateShared =
      (do
        let ch ← Z.choose x.secParam x.groupParameters
        let c₁ ← OracleComp.pi P₀.sampleCoins
        hopDistinguisher F I P₀.steps j (fun i => (ch.inputs i, c₁ i)) x fun res =>
          Z.guess x.secParam x.groupParameters ch.state
            (fun i : I => ⟨ch.inputs i.1, (c₁ i.1, (res.1 i).1), (res.1 i).2⟩, res.2)) := by
  simp only [PrimeOrderGroupFamily.roundEnvToDDHDistinguisher, plainDDHOTDDHRoundEnv,
    plainDDHOTRoundEnv, composeRoundEnvProg, hopDistinguisher, bind_map_left, bind_assoc]
  refine congrArg _ (funext fun ch => congrArg _ (funext fun c₁ =>
    congrArg _ (funext fun r => ?_)))
  rcases r with b | c
  · rfl
  · rfl

/-- **The per-hop DDH reductions of a PPT environment are PPT.** If the outer inputs range over
finite types and the outer coins of `P₀` are dyadic, then for every environment `Z` that is PPT for
`plainDDHOTEncoding F P₀ f E₀` and every hop `j`, the DDH distinguisher
`F.roundEnvToDDHDistinguisher (plainDDHOTDDHRoundEnv F P₀ f I Z j)` is uniform strict PPT. The
machine runs `Z`'s choosing stage, branches on the (finitely many) chosen inputs, samples the outer
coins from their fixed dyadic law and runs the PPT engine `isPPTOn_hopDistinguisher`, whose test is
`Z`'s guessing stage factored through the words of its input (`IsPPTOn.exists_bool_factor`). -/
theorem isPPT_plainDDHOTDDHRoundEnv (P₀ : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (f : Functionality m In Out) (E₀ : OuterEncoding sc₀ In Coins₀ Out) [∀ i, Finite (In i)]
    (hcoins : ∃ K, IsDyadicPMF (ProbComp.eval (OracleComp.pi P₀.sampleCoins)) K)
    (I : Finset (Fin m)) (Z : Environment (plainDDHOTFamily F P₀ f) I)
    (hZ : Z.IsPPT (plainDDHOTEncoding F P₀ f E₀)) (j : ℕ) :
    (F.roundEnvToDDHDistinguisher (plainDDHOTDDHRoundEnv F P₀ f I Z j)).IsPPT := by
  unfold PrimeOrderGroupFamily.DDHDistinguisher.IsPPT
  obtain ⟨K, hK⟩ := hcoins
  obtain ⟨Wz, hWz, hWzeq⟩ :=
    hZ.guess.exists_bool_factor (encGuessInput_apply (plainDDHOTEncoding F P₀ f E₀))
  let encT : (((i : Fin m) → In i) × List Bool) ↪ List Bool := encPair (encDPi E₀.input) encBits
  have hnd : ComputableInPolyTime (fun x : F.DDHInput => (x.secParam, x.groupParameters))
      F.encDDHInput (encPair encUnary F.encDesc) :=
    (F.encDDHInput_secParam_polyTime .id').prod (F.encDDHInput_groupParameters_polyTime .id')
  have hch : IsPPTOn F.encDDHInput encT _ := hZ.choose.preprocess hnd
  let branch : ((i : Fin m) → In i) → F.DDHInput × (((i : Fin m) → In i) × List Bool) →
      ProbComp Bool := fun x₀ p =>
    OracleComp.pi P₀.sampleCoins >>= fun c₁ =>
      hopDistinguisher F I P₀.steps j (fun i => (x₀ i, c₁ i)) p.1 fun res =>
        Z.guess p.1.secParam p.1.groupParameters p.2.2
          (fun i : I => ⟨x₀ i.1, (c₁ i.1, (res.1 i).1), (res.1 i).2⟩, res.2)
  let second : F.DDHInput → (((i : Fin m) → In i) × List Bool) → ProbComp Bool := fun x t =>
    branch t.1 (x, t)
  have hsecond : IsPPTOn (encPair F.encDDHInput encT) encBool (fun p => second p.1 p.2) := by
    have htag : ComputableInPolyTime
        (fun p : F.DDHInput × (((i : Fin m) → In i) × List Bool) => p.2.1)
        (encPair F.encDDHInput encT) (encDPi E₀.input) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    refine (IsPPTOn.finite_cases (tag := fun p => p.2.1) (branch := branch) htag
      fun x₀ => ?_).congr fun p => rfl
    refine isPPTOn_bind_dyadic (OracleComp.pi P₀.sampleCoins) hK fun c₁ _ => ?_
    refine isPPTOn_hopDistinguisher F I (bitDDHOTPrimitives F) P₀.steps E₀.messages j _
      (encPair F.encDDHInput encT) Prod.fst (ComputableInPolyTime.fst _ _) _
      (fun q y => Wz (q.1.1.secParam, q.1.1.groupParameters, q.1.2.2,
        encDPi (fun _ : I => Yao.encPlainViewWords)
          (finalizeViewWords E₀ (I.restrict x₀) (I.restrict c₁) q.2),
        encDPi (fun i => E₀.output i) y)) (fun y => ?_) (fun p res => ?_)
    · have hx : ComputableInPolyTime
          (fun q : (F.DDHInput × (((i : Fin m) → In i) × List Bool)) ×
            ((i : I) → List (List Bool) × List (List Bool)) => q.1.1)
          (encPair (encPair F.encDDHInput encT) (wordsTableEnc I)) F.encDDHInput :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hst : ComputableInPolyTime
          (fun q : (F.DDHInput × (((i : Fin m) → In i) × List Bool)) ×
            ((i : I) → List (List Bool) × List (List Bool)) => q.1.2.2)
          (encPair (encPair F.encDDHInput encT) (wordsTableEnc I)) encBits :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hv := ((computableInPolyTime_finalizeViewWords E₀ (I.restrict x₀)
        (I.restrict c₁)).encoding_comp).comp
          (ComputableInPolyTime.snd (encPair F.encDDHInput encT) (wordsTableEnc I))
      exact hWz.preprocess ((F.encDDHInput_secParam_polyTime hx).prod
        ((F.encDDHInput_groupParameters_polyTime hx).prod
          (hst.prod (hv.prod (ComputableInPolyTime.const _)))))
    · exact congrArg ProbComp.eval (hWzeq ⟨p.1.secParam, p.1.groupParameters, p.2.2,
        fun i => ⟨x₀ i.1, (c₁ i.1, (res.1 i).1), (res.1 i).2⟩, res.2⟩)
  refine (hch.bind_with hsecond).congr fun x => ?_
  rw [roundEnvToDDHDistinguisher_plainDDHOTDDHRoundEnv_eq]
  dsimp only
  erw [bind_map_left]
  rfl

/-- **Asymptotic semi-honest security of the plain-model DDH composition.** Under `F.DDH setup`, if
the `otSpec Bool`-hybrid protocol `P₀` is perfectly private at `I` with a simulator `S₀ I` that
samples dyadic distributions, its outer coins are dyadic, and its inputs and outputs range over
finite types, then `plainDDHOTFamily F P₀ f` is semi-honest secure against `I` for the encoding
`plainDDHOTEncoding F P₀ f E₀`. -/
theorem semiHonestSecure_plainDDHOT (P₀ : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (f : Functionality m In Out) (E₀ : OuterEncoding sc₀ In Coins₀ Out) [∀ i, Finite (In i)]
    [∀ i, Finite (Out i)] {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) (I : Finset (Fin m))
    (S₀ : (I : Finset (Fin m)) → CoalitionSimulator sc₀ In Coins₀ Out I)
    (hP₀ : ∀ x, ProbComp.eval (idealJoint f I (S₀ I) x) = P₀.realJoint (otWorld Bool) I x)
    (hS₀ : ∀ xI yI, ∃ K, IsDyadicPMF (ProbComp.eval (S₀ I xI yI)) K)
    (hcoins : ∃ K, IsDyadicPMF (ProbComp.eval (OracleComp.pi P₀.sampleCoins)) K) :
    (plainDDHOTFamily F P₀ f).SemiHonestSecure setup I (plainDDHOTEncoding F P₀ f E₀) :=
  semiHonestSecure_plainDDHOT_of_isPPT F P₀ f hDDH I S₀ hP₀ _
    (isPPT_plainDDHOTSim F P₀ f E₀ (S₀ I) hS₀ (bitDDHOTPrimitives F).sim)
    fun Z hZ j _ => isPPT_plainDDHOTDDHRoundEnv F P₀ f E₀ hcoins I Z hZ j

end Stage3

end PaperLib.InformationTheory.Cryptography.ObliviousTransfer
