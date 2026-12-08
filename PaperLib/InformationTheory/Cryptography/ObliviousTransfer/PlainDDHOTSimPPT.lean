/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.DyadicSampler
public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.PlainDDHOTEncoding

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Uniform Strict-PPT Simulators for Plain-Model DDH Compositions

## Main results

* `isPPTOn_expandSimSteps`: expanding a fixed outer transcript of an `otSpec Bool`-hybrid protocol
  with the bit-transfer simulators `bitDDHOTSim` is uniform strict PPT in `(1ⁿ, d)`.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousTransfer

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.MPC.Composition

section Words

variable {m : ℕ} {spec : MultiOracleSpec}

/-- Select, for party `i`, the value at the unique slot `s` with `parties s = i` (or `[]`). -/
@[expose] def selectSlot {β : Type} (parties : Fin 2 ↪ Fin m) (I : Finset (Fin m)) (i : I)
    (T : (s : subCoalition parties I) → List β) : List β :=
  if h0 : parties 0 = i.1 then T ⟨0, mem_subCoalition.2 (h0 ▸ i.2)⟩
  else if h1 : parties 1 = i.1 then T ⟨1, mem_subCoalition.2 (h1 ▸ i.2)⟩ else []

theorem subCoinsWords_head {Coins₂ : Unit → Fin 2 → Type}
    (e : (op : Unit) → (s : Fin 2) → Coins₂ op s ↪ List Bool) (parties : Fin 2 ↪ Fin m)
    (I : Finset (Fin m)) (i : I) (c : (s : subCoalition parties I) → Coins₂ () s.1) :
    (List.finRange 2).filterMap (fun s => if h : parties s = i.1 then
        some (e () s (pushTupleRestrict parties I c i s h)) else none) =
      selectSlot parties I i (fun s => [e () s.1 (c s)]) := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  simp only [selectSlot, List.finRange, List.ofFn_succ, List.ofFn_zero, List.filterMap_cons,
    List.filterMap_nil, pushTupleRestrict]
  by_cases h0 : parties 0 = i.1
  · have h1 : ¬ parties 1 = i.1 := fun h1 => hne (parties.injective (h0.trans h1.symm))
    simp [h0, h1]
  · by_cases h1 : parties 1 = i.1 <;> simp [h0, h1]

theorem selectSlot_nil {β : Type} (parties : Fin 2 ↪ Fin m) (I : Finset (Fin m)) (i : I) :
    selectSlot (β := β) parties I i (fun _ => []) = [] := by
  unfold selectSlot; split_ifs <;> rfl

theorem receivedWords_embed_restrict (parties : Fin 2 ↪ Fin m) (I : Finset (Fin m)) (i : I) :
    (sc : Schedule 2 noOracleSpec) → (e : sc.MessageEncodings) →
    (recv : (s : subCoalition parties I) → sc.Received s.1) →
    Schedule.receivedWords (sc.map (Round.embed parties))
        (Schedule.MessageEncodings.embed parties sc e)
        (pushScheduleReceivedRestrict parties I sc recv i) =
      selectSlot parties I i (fun s => Schedule.receivedWords sc e (recv s))
  | [], _, _ => (selectSlot_nil parties I i).symm
  | .message s₀ r₀ M :: rest, e, recv => by
    have ih := receivedWords_embed_restrict parties I i rest e.2 (fun s => (recv s).2)
    have hne : (0 : Fin 2) ≠ 1 := by decide
    change Schedule.receivedWords (Round.message (parties s₀) (parties r₀) M ::
        rest.map (Round.embed parties)) (e.1, Schedule.MessageEncodings.embed parties rest e.2)
        (pushRoundReceivedRestrict parties I (Round.message s₀ r₀ M) (fun s => (recv s).1) i,
          pushScheduleReceivedRestrict parties I rest (fun s => (recv s).2) i) = _
    simp only [Schedule.receivedWords]
    rw [ih]
    unfold selectSlot
    by_cases h0 : parties 0 = i.1
    · have h1 : ¬ parties 1 = i.1 := fun h1 => hne (parties.injective (h0.trans h1.symm))
      fin_cases r₀
      · simp [h0, pushRoundReceivedRestrict]
      · have : ¬ i.1 = parties 1 := fun h => h1 h.symm
        simp [h0, this]
    · by_cases h1 : parties 1 = i.1
      · fin_cases r₀
        · have : ¬ i.1 = parties 0 := fun h => h0 h.symm
          simp [h0, h1, this]
        · simp [h0, h1, pushRoundReceivedRestrict]
      · have hr : ¬ i.1 = parties r₀ := by
          fin_cases r₀
          · exact fun h => h0 h.symm
          · exact fun h => h1 h.symm
        simp [h0, h1, hr]
  | .oracle op _ :: _, _, _ => op.elim

/-- The encoding of a table of (coin words, received words) pairs indexed by a finset. -/
noncomputable abbrev wordsTableEnc {ι : Type} (I : Finset ι) :
    ((i : I) → List (List Bool) × List (List Bool)) ↪ List Bool :=
  encDPi fun _ : I => encPair (encList encBits) (encList encBits)

/-- The encoding of a table of one bit transfer's sub-view words indexed by a finset of slots. -/
noncomputable abbrev subWordsTableEnc (J : Finset (Fin 2)) :
    ((s : J) → List Bool × List (List Bool)) ↪ List Bool :=
  encDPi fun _ : J => encPair encBits (encList encBits)

/-- Prepend fixed received words `pre i` to every entry of a words table. -/
@[expose] def prependReceived (I : Finset (Fin m)) (pre : (i : I) → List (List Bool))
    (W : (i : I) → List (List Bool) × List (List Bool)) :
    (i : I) → List (List Bool) × List (List Bool) :=
  fun i => ((W i).1, pre i ++ (W i).2)

/-- Merge the sub-view words `T` of one bit transfer (on slots `subCoalition parties I`) in front of
a words table `W`. -/
@[expose] def mergeSubWords (parties : Fin 2 ↪ Fin m) (I : Finset (Fin m))
    (T : (s : subCoalition parties I) → List Bool × List (List Bool))
    (W : (i : I) → List (List Bool) × List (List Bool)) :
    (i : I) → List (List Bool) × List (List Bool) :=
  fun i => (selectSlot parties I i (fun s => [(T s).1]) ++ (W i).1,
    selectSlot parties I i (fun s => (T s).2) ++ (W i).2)

theorem computableInPolyTime_prependReceived (I : Finset (Fin m))
    (pre : (i : I) → List (List Bool)) :
    ComputableInPolyTime (prependReceived I pre) (wordsTableEnc I) (wordsTableEnc I) := by
  refine ComputableInPolyTime.dpi fun i => ?_
  have hW := ComputableInPolyTime.dpi_apply
    (fun _ : I => encPair (encList encBits) (encList encBits)) i
  simp only [prependReceived]
  fun_prop

theorem computableInPolyTime_mergeSubWords (parties : Fin 2 ↪ Fin m) (I : Finset (Fin m)) :
    ComputableInPolyTime (fun p => mergeSubWords parties I p.1 p.2)
      (encPair (subWordsTableEnc (subCoalition parties I)) (wordsTableEnc I))
      (wordsTableEnc I) := by
  refine ComputableInPolyTime.dpi fun i => ?_
  have hWi : ComputableInPolyTime (fun p : ((s : subCoalition parties I) →
      List Bool × List (List Bool)) × ((i : I) → List (List Bool) × List (List Bool)) => p.2 i)
      (encPair (subWordsTableEnc (subCoalition parties I)) (wordsTableEnc I))
      (encPair (encList encBits) (encList encBits)) :=
    (ComputableInPolyTime.dpi_apply
      (fun _ : I => encPair (encList encBits) (encList encBits)) i).comp
      (ComputableInPolyTime.snd _ _)
  have hslot : ∀ s, ComputableInPolyTime (fun p : ((s : subCoalition parties I) →
      List Bool × List (List Bool)) × ((i : I) → List (List Bool) × List (List Bool)) =>
      ((p.1 s).1 :: (p.2 i).1, (p.1 s).2 ++ (p.2 i).2))
      (encPair (subWordsTableEnc (subCoalition parties I)) (wordsTableEnc I))
      (encPair (encList encBits) (encList encBits)) := fun s => by
    have hTs := (ComputableInPolyTime.dpi_apply
      (fun _ : subCoalition parties I => encPair encBits (encList encBits)) s).comp
      (ComputableInPolyTime.fst (subWordsTableEnc (subCoalition parties I)) (wordsTableEnc I))
    exact ComputableInPolyTime.pair
      ((ComputableInPolyTime.cons encBits).comp
        (ComputableInPolyTime.pair (ComputableInPolyTime.fst' hTs)
          (ComputableInPolyTime.fst' hWi)))
      ((ComputableInPolyTime.listAppend encBits).comp
        (ComputableInPolyTime.pair (ComputableInPolyTime.snd' hTs)
          (ComputableInPolyTime.snd' hWi)))
  simp only [mergeSubWords, selectSlot]
  by_cases h0 : parties 0 = i.1
  · simpa only [h0, ↓reduceDIte, List.singleton_append] using
      hslot ⟨0, mem_subCoalition.2 (h0 ▸ i.2)⟩
  · by_cases h1 : parties 1 = i.1
    · simpa only [h0, h1, ↓reduceDIte, List.singleton_append] using
        hslot ⟨1, mem_subCoalition.2 (h1 ▸ i.2)⟩
    · simpa only [h0, h1, ↓reduceDIte, List.nil_append] using hWi

end Words

section Engine

variable (F : PrimeOrderGroupFamily) {m : ℕ} (I : Finset (Fin m))

/-- The coalition's expanded transcript along a hybrid schedule `sc` whose bit transfers are
realized by DDH transfers over `F.Carrier d`: subprotocol coins and composed received messages. -/
abbrev ExpandedTranscript (sc : Schedule m (otSpec Bool)) (d : F.Desc) : Type :=
  (i : I) → Schedule.SubCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) sc i.1 ×
    Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) sc) i.1

/-- The words table of a coalition's expanded transcript along a hybrid schedule `sc` whose bit
transfers are realized by DDH transfers over `F.Carrier d`: for each party, the words of its
subprotocol coins and of its received messages. -/
@[expose] noncomputable def expandWords {sc : Schedule m (otSpec Bool)} (d : F.Desc)
    (oe : OuterMessageEncodings sc)
    (sub : ExpandedTranscript F I sc d) :
    (i : I) → List (List Bool) × List (List Bool) :=
  fun i => (Schedule.subCoinsWords (fun _ => ddhOTCoinEncoding) sc (sub i).1,
    Schedule.receivedWords _ (oe.compose (fun _ => ddhOTMessageEncodings F d) sc) (sub i).2)

theorem expandWords_message {s₀ r₀ : Fin m} {Msg : Type} {sc : Schedule m (otSpec Bool)}
    (d : F.Desc) (oe : OuterMessageEncodings (Round.message s₀ r₀ Msg :: sc))
    (head : (i : I) → (Round.message (spec := otSpec Bool) s₀ r₀ Msg).Received i.1)
    (rest : ExpandedTranscript F I sc d) :
    expandWords F I d oe (fun i => ((rest i).1, (head i, (rest i).2))) =
      prependReceived I (fun i => if hi : i.1 = r₀ then [oe.1 (head i hi)] else [])
        (expandWords F I d oe.2 rest) := by
  funext i
  simp only [expandWords, prependReceived, OuterMessageEncodings.compose]
  refine Prod.ext rfl ?_
  change Schedule.receivedWords (Round.message (spec := noOracleSpec) s₀ r₀ Msg ::
      Schedule.compose (fun (_ : Unit) => ddhOTSchedule (F.Carrier d)) sc) _
      (head i, (rest i).2) = _
  simp only [Schedule.receivedWords]
  split <;> rfl

theorem expandWords_oracle {parties : Fin 2 ↪ Fin m} {sc : Schedule m (otSpec Bool)}
    (d : F.Desc) (oe : OuterMessageEncodings (Round.oracle (spec := otSpec Bool) () parties :: sc))
    (v : (s : subCoalition parties I) → PartyView (OTIn Bool)
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s.1)
    (rest : ExpandedTranscript F I sc d) :
    expandWords F I d oe (fun i =>
        ((pushTupleRestrict parties I (fun s => (v s).coins) i, (rest i).1),
          Schedule.Received.append
            (pushScheduleReceivedRestrict parties I (ddhOTSchedule (F.Carrier d))
              (fun s => (v s).received) i) (rest i).2)) =
      mergeSubWords parties I (fun s => bitDDHOTSubWords F d s.1 (v s))
        (expandWords F I d (sc := sc) oe rest) := by
  funext i
  simp only [expandWords, mergeSubWords, bitDDHOTSubWords]
  refine Prod.ext ?_ ?_
  · change (List.finRange 2).filterMap (fun s => if h : parties s = i.1 then
        some (ddhOTCoinEncoding s (pushTupleRestrict parties I (fun s => (v s).coins) i s h))
        else none) ++ _ = _
    rw [subCoinsWords_head (fun _ => ddhOTCoinEncoding) parties I i (fun s => (v s).coins)]
  · change Schedule.receivedWords ((ddhOTSchedule (F.Carrier d)).map (Round.embed parties) ++
        Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) sc)
        (Schedule.MessageEncodings.append _ (Schedule.MessageEncodings.embed parties
          (ddhOTSchedule (F.Carrier d)) (ddhOTMessageEncodings F d))
          (oe.compose (fun _ => ddhOTMessageEncodings F d) sc)) _ = _
    rw [Schedule.receivedWords_append, receivedWords_embed_restrict]

/-- **PPT engine for simulated transcripts.** If the bit-transfer simulators are uniform strict PPT
on fixed queries and answers (`hS₂`), then for every fixed outer step-by-step computation, fixed
coalition states and fixed outer transcript, expanding the transcript with `bitDDHOTSim` and writing
the words table is uniform strict PPT in `(1ⁿ, d)`. -/
theorem isPPTOn_expandSimSteps
    (hS₂ : ∀ (J : Finset (Fin 2)) (qJ : (s : J) → OTIn Bool s) (aJ : (s : J) → OTOut Bool s),
      IsPPTOn (encPair encUnary F.encDesc) (subWordsTableEnc J)
        (fun x => (fun v s => bitDDHOTSubWords F x.2 s (v s)) <$> bitDDHOTSim F x.1 x.2 J qJ aJ))
    {State Out : Fin m → Type} {sc : Schedule m (otSpec Bool)} (steps : Steps State Out sc) :
    ∀ (oe : OuterMessageEncodings sc) (stI : (i : I) → State i.1)
      (recvI : (i : I) → sc.Received i.1),
      IsPPTOn (encPair encUnary F.encDesc) (wordsTableEnc I) (fun x => expandWords F I x.2 oe <$>
        expandSimSteps (fun _ => bitDDHOTSim F x.1 x.2) I steps stI recvI) := by
  induction steps with
  | done output =>
    intro oe stI recvI
    refine ((ComputableInPolyTime.const (encIn := encPair encUnary F.encDesc)
      (encOut := wordsTableEnc I)
      (fun _ : I => (([] : List (List Bool)), ([] : List (List Bool))))).isPPTOn).congr
      fun x => ?_
    simp only [expandSimSteps, map_pure]
    rfl
  | @message _ _ s₀ r₀ Msg sc' send next ih =>
    intro oe stI recvI
    refine ((ih oe.2 (fun i => (stI i, (recvI i).1)) (fun i => (recvI i).2)).map
      (computableInPolyTime_prependReceived I
        (fun i => if hi : i.1 = r₀ then [oe.1 ((recvI i).1 hi)] else []))).congr fun x => ?_
    simp only [expandSimSteps, bind_pure_comp, Functor.map_map]
    exact congrArg ProbComp.eval (congrArg (· <$> _) (funext fun rest =>
      (expandWords_message F I x.2 oe (fun i => (recvI i).1) rest).symm))
  | @oracle _ _ op parties sc' query next ih =>
    intro oe stI recvI
    have h₂ := ih oe (fun i => (stI i, (recvI i).1)) (fun i => (recvI i).2)
    have h₁ := hS₂ (subCoalition parties I)
      (fun s => query s.1 (stI ⟨parties s.1, mem_subCoalition.1 s.2⟩))
      (fun s => (recvI ⟨parties s.1, mem_subCoalition.1 s.2⟩).1 s.1 rfl)
    have hproj : ComputableInPolyTime
        (fun q : ((ℕ × F.Desc) × ((s : subCoalition parties I) → List Bool × List (List Bool))) ×
          ((i : I) → List (List Bool) × List (List Bool)) => (q.1.2, q.2))
        (encPair (encPair (encPair encUnary F.encDesc) (subWordsTableEnc (subCoalition parties I)))
          (wordsTableEnc I))
        (encPair (subWordsTableEnc (subCoalition parties I)) (wordsTableEnc I)) := by
      fun_prop
    have hmerge := ComputableInPolyTime.comp'
      (f := fun p : ((s : subCoalition parties I) → List Bool × List (List Bool)) ×
        ((i : I) → List (List Bool) × List (List Bool)) => mergeSubWords parties I p.1 p.2)
      (g := fun q : ((ℕ × F.Desc) × ((s : subCoalition parties I) →
        List Bool × List (List Bool))) × ((i : I) → List (List Bool) × List (List Bool)) =>
        (q.1.2, q.2))
      (computableInPolyTime_mergeSubWords parties I) hproj
    refine ((IsPPTOn.bind_with (second := fun x T => (fun W => mergeSubWords parties I T W) <$>
      (expandWords F I x.2 (sc := sc') oe <$> expandSimSteps (fun _ => bitDDHOTSim F x.1 x.2) I next
        (fun i => (stI i, (recvI i).1)) fun i => (recvI i).2)) h₁
      ((h₂.preprocess (prepare := Prod.fst)
      (ComputableInPolyTime.fst _ _)).map_with (f := fun q W => mergeSubWords parties I q.2 W)
      hmerge))).congr fun x => ?_
    simp only [expandSimSteps, bind_pure_comp, Functor.map_map, map_bind, bind_map_left]
    refine congrArg ProbComp.eval (congrArg (_ >>= ·) (funext fun v => ?_))
    exact congrArg (· <$> _) (funext fun rest => (expandWords_oracle F I x.2 oe v rest).symm)

end Engine

section Simulator

variable (F : PrimeOrderGroupFamily) {m : ℕ} {sc₀ : Schedule m (otSpec Bool)}
  {In Coins₀ Out : Fin m → Type}

/-- The view words of the coalition from its inputs `xI`, outer coins `cI` and the words table `W`
of its expanded transcript. -/
@[expose] noncomputable def finalizeViewWords (E₀ : OuterEncoding sc₀ In Coins₀ Out)
    {I : Finset (Fin m)} (xI : (i : I) → In i) (cI : (i : I) → Coins₀ i)
    (W : (i : I) → List (List Bool) × List (List Bool)) : (i : I) → Yao.PlainViewWords :=
  fun i => { input := E₀.input i (xI i)
             coins := encPair encBits (encList encBits) (E₀.coins i (cI i), (W i).1)
             received := (W i).2 }

theorem computableInPolyTime_finalizeViewWords (E₀ : OuterEncoding sc₀ In Coins₀ Out)
    {I : Finset (Fin m)} (xI : (i : I) → In i) (cI : (i : I) → Coins₀ i) :
    ComputableInPolyTime (finalizeViewWords E₀ xI cI) (wordsTableEnc I)
      (encDPi fun _ : I => Yao.encPlainViewWords) := by
  refine ComputableInPolyTime.dpi fun i => ?_
  have hW := ComputableInPolyTime.dpi_apply
    (fun _ : I => encPair (encList encBits) (encList encBits)) i
  exact Yao.encPlainViewWords_mk_polyTime (ComputableInPolyTime.const _)
    (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.pair (enc₁ := encBits)
      (enc₂ := encList encBits) (enc := encPair encBits (encList encBits))
      (ComputableInPolyTime.const _) (ComputableInPolyTime.fst' hW)))
    (ComputableInPolyTime.snd' hW)

/-- **The composed simulator family of `plainDDHOTFamily` is uniform strict PPT.** If the outer
inputs and outputs range over finite types, the outer simulator `S₀` samples from dyadic
distributions (so a fair-coin machine samples it exactly) and the bit-transfer simulators are PPT
on fixed queries and answers (`hS₂`), then `plainDDHOTSim F P₀ f S₀` is PPT for
`plainDDHOTEncoding F P₀ f E₀`. -/
theorem isPPT_plainDDHOTSim (P₀ : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (f : Functionality m In Out) (E₀ : OuterEncoding sc₀ In Coins₀ Out)
    [∀ i, Finite (In i)] [∀ i, Finite (Out i)] {I : Finset (Fin m)}
    (S₀ : CoalitionSimulator sc₀ In Coins₀ Out I)
    (hS₀ : ∀ xI yI, ∃ K, IsDyadicPMF (ProbComp.eval (S₀ xI yI)) K)
    (hS₂ : ∀ (J : Finset (Fin 2)) (qJ : (s : J) → OTIn Bool s) (aJ : (s : J) → OTOut Bool s),
      IsPPTOn (encPair encUnary F.encDesc) (subWordsTableEnc J)
        (fun x => (fun v s => bitDDHOTSubWords F x.2 s (v s)) <$> bitDDHOTSim F x.1 x.2 J qJ aJ)) :
    (plainDDHOTSim F P₀ f S₀).IsPPT (plainDDHOTEncoding F P₀ f E₀) := by
  let E := plainDDHOTEncoding F P₀ f E₀
  have hn : ComputableInPolyTime (fun x : SimInput (plainDDHOTFamily F P₀ f) I => x.secParam)
      (encSimInput E) encUnary := encSimInput_secParam_polyTime E .id'
  have hd : ComputableInPolyTime (fun x : SimInput (plainDDHOTFamily F P₀ f) I => x.desc)
      (encSimInput E) F.encDesc := encSimInput_desc_polyTime E .id'
  have hin : ComputableInPolyTime (fun x : SimInput (plainDDHOTFamily F P₀ f) I => x.inputs)
      (encSimInput E) (encDPi fun i : I => E₀.input i) :=
    (encSimInput_inputs_polyTime E .id').of_enc_eq fun _ => rfl
  have hout : ComputableInPolyTime (fun x : SimInput (plainDDHOTFamily F P₀ f) I => x.outputs)
      (encSimInput E) (encDPi fun i : I => E₀.output i) :=
    (encSimInput_outputs_polyTime E .id').of_enc_eq fun _ => rfl
  have htag := ComputableInPolyTime.pair
    (enc := encPair (encDPi fun i : I => E₀.input i) (encDPi fun i : I => E₀.output i)) hin hout
  unfold SimulatorFamily.IsPPT
  refine IsPPTOn.finite_cases (α := SimInput (plainDDHOTFamily F P₀ f) I)
    (Tag := ((i : I) → In i) × ((i : I) → Out i))
    (tag := fun x => (x.inputs, x.outputs))
    (branch := fun t x => (fun v (i : I) => E.view.rep x.secParam x.desc i (v i)) <$>
      plainDDHOTSim F P₀ f S₀ x.secParam x.desc t.1 t.2) htag fun t => ?_
  obtain ⟨K, hK⟩ := hS₀ t.1 t.2
  refine (isPPTOn_bind_dyadic (S₀ t.1 t.2) hK
    (branch := fun v₁ (x : SimInput (plainDDHOTFamily F P₀ f) I) =>
      finalizeViewWords E₀ t.1 (fun i => (v₁ i).coins) <$>
      (expandWords F I x.desc E₀.messages <$>
        expandSimSteps (fun _ => bitDDHOTSim F x.secParam x.desc) I P₀.steps
          (fun i => (t.1 i, (v₁ i).coins)) (fun i => (v₁ i).received)))
    fun v₁ _ => ?_).congr fun x => ?_
  · exact ((isPPTOn_expandSimSteps F I hS₂ P₀.steps E₀.messages _ _).preprocess
      (prepare := fun x : SimInput (plainDDHOTFamily F P₀ f) I => (x.secParam, x.desc))
      (ComputableInPolyTime.pair hn hd)).map
      (computableInPolyTime_finalizeViewWords E₀ t.1 (fun i => (v₁ i).coins))
  · simp only [plainDDHOTSim, composeSim, map_bind, Functor.map_map, bind_pure_comp]
    rfl

end Simulator

end PaperLib.InformationTheory.Cryptography.ObliviousTransfer
