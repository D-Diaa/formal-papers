/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Protocols.MPC.Composition.ViewEncoding
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Encoding
public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.PlainDDHOTComposition

/-!
# Machine Encoding of Plain-Model DDH Compositions

This module fixes how machines read and write the public parameters, inputs, outputs and views of
`plainDDHOTFamily F P₀ f`, so that `Environment.IsPPT`, `SimulatorFamily.IsPPT` and
`ProtocolFamily.SemiHonestSecure` can be stated for it:

* group descriptions are written with `F.encDesc`;
* inputs and outputs are written with given word encodings of the outer protocol `P₀`
  (`OuterEncoding`);
* each party's view is the record `Yao.PlainViewWords` of its input word, the word of its composed
  coins (`Schedule.encComposedCoins` of the outer coins and the raw fair-coin bit strings of the DDH
  transfers) and the words of the messages it receives, in the order of the rounds
  (`Schedule.receivedWords`, with the outer messages written by `OuterEncoding.messages` and the
  group elements of the DDH transfers written by `F.encode d`).

The view of one DDH bit transfer for one slot is summarized by `bitDDHOTSubWords`: the word of its
coins and the words of its received messages, as they appear inside a composed view.

## Main definitions

* `OuterMessageEncodings`, `OuterMessageEncodings.compose`: word encodings of the messages of a
  hybrid schedule and of its composition with plain subprotocol schedules.
* `OuterEncoding`: word encodings of an outer protocol's inputs, outputs, coins and messages.
* `ddhOTMessageEncodings`, `ddhOTCoinEncoding`, `bitDDHOTSubWords`: the words of a DDH transfer.
* `plainDDHOTViewWords`, `plainDDHOTEncoding`: the encoding of `plainDDHOTFamily F P₀ f`.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousTransfer

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Turing.MultiTapeTM

/-- Word encodings of the message type of each message round of a hybrid schedule; oracle rounds
carry no encoding. -/
@[expose, reducible] def OuterMessageEncodings {m : ℕ} {spec : MultiOracleSpec} :
    Schedule m spec → Type
  | [] => Unit
  | .message _ _ Msg :: rest => (Msg ↪ List Bool) × OuterMessageEncodings rest
  | .oracle _ _ :: rest => OuterMessageEncodings rest

/-- The word encodings of the messages of `Schedule.compose sc₂ sc₁`: those of the message rounds
of `sc₁`, and those of `sc₂ op` lifted along `parties` for each oracle round
`.oracle op parties`. -/
@[expose] def OuterMessageEncodings.compose {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    (e₂ : (op : spec₁.Op) → (sc₂ op).MessageEncodings) :
    (sc₁ : Schedule m spec₁) → OuterMessageEncodings sc₁ →
      (Schedule.compose sc₂ sc₁).MessageEncodings
  | [], _ => ()
  | .message _ _ _ :: rest, e => (e.1, OuterMessageEncodings.compose e₂ rest e.2)
  | .oracle op parties :: rest, e =>
    Schedule.MessageEncodings.append _
      (Schedule.MessageEncodings.embed parties (sc₂ op) (e₂ op))
      (OuterMessageEncodings.compose e₂ rest e)

/-- Word encodings of the inputs, outputs, coins and messages of an outer protocol with schedule
`sc₀` and types `In`, `Coins₀`, `Out`. -/
structure OuterEncoding {m : ℕ} {spec : MultiOracleSpec} (sc₀ : Schedule m spec)
    (In Coins₀ Out : Fin m → Type) where
  /-- The encoding of each party's input. -/
  input : (i : Fin m) → In i ↪ List Bool
  /-- The encoding of each party's output. -/
  output : (i : Fin m) → Out i ↪ List Bool
  /-- The encoding of each party's outer coins. -/
  coins : (i : Fin m) → Coins₀ i ↪ List Bool
  /-- The encodings of the outer messages. -/
  messages : OuterMessageEncodings sc₀

variable (F : PrimeOrderGroupFamily)

/-- The word encodings of the three messages of a DDH transfer over `F.Carrier d`: a group element,
a pair of group elements and two pairs of group elements, each element written as its
`F.encode d` word. -/
@[expose] noncomputable def ddhOTMessageEncodings (d : F.Desc) :
    (ddhOTSchedule (F.Carrier d)).MessageEncodings :=
  let g : F.Carrier d ↪ List Bool := ⟨F.encode d, F.encode_injective d⟩
  (g, encPair g g, encPair (encPair g g) (encPair g g), ())

/-- The word encodings of the coins of a fair-coin DDH transfer: the sender's five raw bit strings
by `encDDHOTSenderBitCoins` and the receiver's raw bit string verbatim. -/
@[expose] def ddhOTCoinEncoding :
    (s : Fin 2) → DDHOTCoinsWith DDHOTSenderBitCoins (List Bool) s ↪ List Bool :=
  fun s => Fin.cases (motive := fun s => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool) s ↪
    List Bool) encDDHOTSenderBitCoins (fun _ => encBits) s

/-- The words of slot `s`'s view of one bit transfer as they appear inside a composed view: the word
of its coins and the words of the messages it receives. -/
@[expose] noncomputable def bitDDHOTSubWords (d : F.Desc) (s : Fin 2)
    (v : PartyView (OTIn Bool) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (ddhOTSchedule (F.Carrier d)) s) : List Bool × List (List Bool) :=
  (ddhOTCoinEncoding s v.coins,
    Schedule.receivedWords (ddhOTSchedule (F.Carrier d)) (ddhOTMessageEncodings F d) v.received)

variable {m : ℕ} {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}

/-- The words of party `i`'s view in `plainDDHOTFamily F P₀ f` at `n` and `d`: its input word, the
word of its composed coins and the words of the messages it receives. The words determine the
view. -/
@[expose] noncomputable def plainDDHOTViewWords (E₀ : OuterEncoding sc₀ In Coins₀ Out)
    (d : F.Desc) (i : Fin m) :
    PartyView In (Schedule.ComposedCoins
        (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) Coins₀ sc₀)
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) sc₀) i ↪ Yao.PlainViewWords where
  toFun v :=
    { input := E₀.input i v.input
      coins := Schedule.encComposedCoins (E₀.coins i) (fun _ => ddhOTCoinEncoding) v.coins
      received := Schedule.receivedWords _
        (E₀.messages.compose (fun _ => ddhOTMessageEncodings F d) sc₀) v.received }
  inj' v v' h := by
    obtain ⟨h₁, h₂, h₃⟩ := Yao.PlainViewWords.mk.inj h
    exact PartyView.ext ((E₀.input i).injective h₁)
      ((Schedule.encComposedCoins (E₀.coins i) (fun _ => ddhOTCoinEncoding)).injective h₂)
      (Schedule.receivedWords_injective _ _ h₃)

/-- **The encoding of `plainDDHOTFamily F P₀ f`** for machines, from word encodings `E₀` of the
outer protocol: group descriptions by `F.encDesc`, inputs and outputs by `E₀`, and views by
`plainDDHOTViewWords`, encoded by `Yao.encPlainViewWords`. -/
@[expose] noncomputable def plainDDHOTEncoding (P₀ : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (f : Functionality m In Out) (E₀ : OuterEncoding sc₀ In Coins₀ Out) :
    (plainDDHOTFamily F P₀ f).Encoding where
  desc := F.encDesc
  input := { Rep := In, enc := E₀.input, rep := fun _ _ _ => Function.Embedding.refl _ }
  output := { Rep := Out, enc := E₀.output, rep := fun _ _ _ => Function.Embedding.refl _ }
  view :=
    { Rep := fun _ => Yao.PlainViewWords
      enc := fun _ => Yao.encPlainViewWords
      rep := fun _ d i => plainDDHOTViewWords F E₀ d i }

end PaperLib.InformationTheory.Cryptography.ObliviousTransfer
