/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.PlainDDHOTEncoding

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup

/-!
# Efficiency and Correctness Primitives of the Fair-Coin DDH Bit Transfer

The bit transfer `bitDDHOTProtocol F n d` runs the fair-coin DDH oblivious transfer on the group
encodings `bitToGroup` of the sender's bits. This module certifies, for fixed queries and answers,
that the per-slot view words (`bitDDHOTSubWords`: the word of the coins and the words of the
received group elements) of its real runs, of its all-coalition simulators `bitDDHOTSim` and of the
view sampler inside the DDH reduction `ddhOTProbReduction` are uniform strict PPT in the security
parameter and the group description, and that the bit transfer is perfectly correct.

Every sampler draws at most six raw bit strings with `sampleExpBits` and writes group elements
obtained from the generator, the DDH input and the drawn exponents by additions and scalar
multiplications, so each certificate is a chain of `IsPPTOn.bind_with` steps ending in a
polynomial-time table of words.

## Main definitions

* `ddhOTProbReductionViews`: the receiver's view sampled by `ddhOTProbReduction`, with the DDH
  triple embedded in the unchosen branch.

## Main results

* `isPPTOn_bitDDHOTRealViews`: the view words of a coalition in the real run of
  `bitDDHOTProtocol F n d` on fixed inputs are uniform strict PPT in `(1ⁿ, d)`.
* `isPPTOn_bitDDHOTSim`: the view words of `bitDDHOTSim F n d J` on fixed inputs and outputs are
  uniform strict PPT in `(1ⁿ, d)`, for each of the four coalitions `J`.
* `snd_eq_of_mem_support_realJoint_bitDDHOTProtocol`: perfect correctness, the outputs of every
  real run are the ideal ones.
* `ddhOTProbReduction_eq_bind`: `ddhOTProbReduction` runs its distinguisher on
  `ddhOTProbReductionViews` and the ideal outputs.
* `isPPTOn_ddhOTProbReductionViews`: the view words sampled by `ddhOTProbReductionViews` on fixed
  bit queries are uniform strict PPT in the DDH input.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, 2023,
  Section 23.5.7 (Figure 23.17, Theorem 23.7).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousTransfer

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Turing.MultiTapeTM

variable (F : PrimeOrderGroupFamily)

/-- The words of slot `s`'s view of a group transfer: the word of its coins and the words of its
received messages, as in `bitDDHOTSubWords`. -/
private noncomputable def groupSubWords (d : F.Desc) (s : Fin 2)
    (v : PartyView (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (ddhOTSchedule (F.Carrier d)) s) : List Bool × List (List Bool) :=
  (ddhOTCoinEncoding s v.coins,
    Schedule.receivedWords (ddhOTSchedule (F.Carrier d)) (ddhOTMessageEncodings F d) v.received)

/-- The words of a sender's view with raw coins `c` and received Round 2 message `w`. -/
private noncomputable def senderSubWords (d : F.Desc) (c : DDHOTSenderBitCoins)
    (w : F.Carrier d × F.Carrier d) : List Bool × List (List Bool) :=
  (encDDHOTSenderBitCoins c, [encPair encBits encBits (F.encode d w.1, F.encode d w.2)])

/-- The words of a receiver's view with raw coin `bBits`, received Round 1 message `u` and received
Round 3 reply `reply`. -/
private noncomputable def receiverSubWords (d : F.Desc) (bBits : List Bool) (u : F.Carrier d)
    (reply : (F.Carrier d × F.Carrier d) × (F.Carrier d × F.Carrier d)) :
    List Bool × List (List Bool) :=
  (bBits, [F.encode d u, encPair (encPair encBits encBits) (encPair encBits encBits)
    ((F.encode d reply.1.1, F.encode d reply.1.2), (F.encode d reply.2.1, F.encode d reply.2.2))])

/-- The honest views of a DDH transfer on the encoded bit inputs. -/
private noncomputable abbrev bitViews (d : F.Desc) (q : (s : Fin 2) → OTIn Bool s)
    (c : DDHOTSenderBitCoins) (b : List Bool) :
    (s : Fin 2) → PartyView (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (ddhOTSchedule (F.Carrier d)) s :=
  ddhOTViewsWith (F.generator d) (DDHOTSenderBitCoins.toSenderCoins (F.order d))
    (fun bs => (BitString.binaryValue bs : ZMod (F.order d)))
    (fun s => bitOTIn (F.generator d) s (q s)) c b

/-- The view words of a real run of `bitDDHOTProtocol F n d` are those of the honest views on the
five sender bit strings and the receiver bit string. -/
private theorem eval_map_realJointProg (n : ℕ) (d : F.Desc) (J : Finset (Fin 2))
    (q : (s : Fin 2) → OTIn Bool s) :
    ProbComp.eval ((fun r (s : J) => bitDDHOTSubWords F d s (r.1 s)) <$>
      (bitDDHOTProtocol F n d).realJointProg noOracleWorld J q) =
    ProbComp.eval (do
      let c ← F.sampleDDHOTSenderBitCoins n d
      let b ← F.sampleExpBits n d
      pure fun s : J => groupSubWords F d s (bitViews F d q c b s)) := by
  rw [ProbComp.eval_map, Protocol.eval_realJointProg, realJoint_bitDDHOTProtocol, PMF.map_comp,
    Protocol.realJoint, PMF.map_comp, PrimeOrderGroupFamily.ddhOTProbProtocol,
    evalWith_ddhOTProtocolWith]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
  rfl

private theorem senderSubWords_polyTime {γ : Type} {enc : γ ↪ List Bool} {d : γ → F.Desc}
    {c : γ → DDHOTSenderBitCoins} {w : (a : γ) → F.Carrier (d a) × F.Carrier (d a)}
    (hc : ComputableInPolyTime c enc encDDHOTSenderBitCoins)
    (hw₁ : ComputableInPolyTime (fun a => F.encode (d a) (w a).1) enc encBits)
    (hw₂ : ComputableInPolyTime (fun a => F.encode (d a) (w a).2) enc encBits) :
    ComputableInPolyTime (fun a => senderSubWords F (d a) (c a) (w a)) enc
      (encPair encBits (encList encBits)) :=
  hc.encoding_comp.prod (ComputableInPolyTime.cons' (hw₁.prod hw₂).encoding_comp (.const []))

private theorem receiverSubWords_polyTime {γ : Type} {enc : γ ↪ List Bool} {d : γ → F.Desc}
    {b : γ → List Bool} {u : (a : γ) → F.Carrier (d a)}
    {reply : (a : γ) → (F.Carrier (d a) × F.Carrier (d a)) × (F.Carrier (d a) × F.Carrier (d a))}
    (hb : ComputableInPolyTime b enc encBits)
    (hu : ComputableInPolyTime (fun a => F.encode (d a) (u a)) enc encBits)
    (h₁ : ComputableInPolyTime (fun a => F.encode (d a) (reply a).1.1) enc encBits)
    (h₂ : ComputableInPolyTime (fun a => F.encode (d a) (reply a).1.2) enc encBits)
    (h₃ : ComputableInPolyTime (fun a => F.encode (d a) (reply a).2.1) enc encBits)
    (h₄ : ComputableInPolyTime (fun a => F.encode (d a) (reply a).2.2) enc encBits) :
    ComputableInPolyTime (fun a => receiverSubWords F (d a) (b a) (u a) (reply a)) enc
      (encPair encBits (encList encBits)) :=
  hb.prod (ComputableInPolyTime.cons' hu (ComputableInPolyTime.cons'
    ((h₁.prod h₂).prod (h₃.prod h₄)).encoding_comp (.const [])))

/-- Drawing the sender's five raw bit strings is uniform strict PPT. -/
private theorem isPPTOn_sampleDDHOTSenderBitCoins {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc} (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) :
    IsPPTOn enc encDDHOTSenderBitCoins (fun a => F.sampleDDHOTSenderBitCoins (n a) (d a)) := by
  have hs {δ : Type} {encδ : δ ↪ List Bool} {x : δ → γ} (hx : ComputableInPolyTime x encδ enc) :
      IsPPTOn encδ encBits fun a => F.sampleExpBits (n (x a)) (d (x a)) :=
    F.isPPTOn_sampleExpBits (hn.comp hx) (hd.comp hx)
  exact (hs .id').bind_with <| (hs (by fun_prop)).bind_with <| (hs (by fun_prop)).bind_with <|
    (hs (by fun_prop)).bind_with <| (hs (by fun_prop)).bind_with <|
      (encDDHOTSenderBitCoins_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop)).isPPTOn

/-- The view words of the honest views on fixed bit inputs are uniform strict PPT. -/
private theorem isPPTOn_bitViews (J : Finset (Fin 2)) (q : (s : Fin 2) → OTIn Bool s) :
    IsPPTOn (encPair encUnary F.encDesc) (encDPi fun _ : J => encPair encBits (encList encBits))
      (fun x => do
        let c ← F.sampleDDHOTSenderBitCoins x.1 x.2
        let b ← F.sampleExpBits x.1 x.2
        pure fun s : J => groupSubWords F x.2 s (bitViews F x.2 q c b s)) := by
  refine (isPPTOn_sampleDDHOTSenderBitCoins F (by fun_prop) (by fun_prop)).bind_with <|
    (F.isPPTOn_sampleExpBits (by fun_prop) (by fun_prop)).bind_with <|
      ComputableInPolyTime.isPPTOn (ComputableInPolyTime.dpi fun s => ?_)
  obtain ⟨i, hi⟩ := s
  obtain ⟨⟨b₀, b₁⟩, σ, rfl⟩ : ∃ (m : Bool × Bool) (σ : Bool), q = fun i =>
      Fin.cases (motive := fun i => OTIn Bool i) m (fun _ => σ) i :=
    ⟨q 0, q 1, funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i⟩
  fin_cases i
  · change ComputableInPolyTime (fun p : ((ℕ × F.Desc) × DDHOTSenderBitCoins) × List Bool =>
      senderSubWords F p.1.1.2 p.1.2 (ddhOTReceiverMsg (F.generator p.1.1.2) σ
        (BitString.binaryValue p.2 : ZMod (F.order p.1.1.2))
        ((BitString.binaryValue p.1.2.exponentBits : ZMod (F.order p.1.1.2)) •
          F.generator p.1.1.2))) _ _
    refine senderSubWords_polyTime F (by fun_prop) ?_ ?_ <;>
      cases σ <;> simp only [ddhOTReceiverMsg] <;> fun_prop
  · change ComputableInPolyTime (fun p : ((ℕ × F.Desc) × DDHOTSenderBitCoins) × List Bool =>
      receiverSubWords F p.1.1.2 p.2
        ((BitString.binaryValue p.1.2.exponentBits : ZMod (F.order p.1.1.2)) • F.generator p.1.1.2)
        (ddhOTSenderReplyUnchecked (F.generator p.1.1.2)
          (bitToGroup (F.generator p.1.1.2) b₀, bitToGroup (F.generator p.1.1.2) b₁)
          (DDHOTSenderBitCoins.toSenderCoins (F.order p.1.1.2) p.1.2)
          (ddhOTReceiverMsg (F.generator p.1.1.2) σ
            (BitString.binaryValue p.2 : ZMod (F.order p.1.1.2))
            ((BitString.binaryValue p.1.2.exponentBits : ZMod (F.order p.1.1.2)) •
              F.generator p.1.1.2)))) _ _
    refine receiverSubWords_polyTime F (by fun_prop) ?_ ?_ ?_ ?_ ?_ <;>
      cases σ <;> cases b₀ <;> cases b₁ <;>
      (try simp only [ddhOTReceiverMsg, ddhOTSenderReplyUnchecked, ddhOTEncryptBranch, bitToGroup,
        DDHOTSenderBitCoins.toSenderCoins]) <;> fun_prop

/-- **The real view words of the bit transfer are PPT**: on fixed inputs `q`, the words
`bitDDHOTSubWords` of the views of the coalition `J` in the real run of `bitDDHOTProtocol F n d`
are uniform strict PPT in `(1ⁿ, d)`. -/
theorem isPPTOn_bitDDHOTRealViews (J : Finset (Fin 2)) (q : (s : Fin 2) → OTIn Bool s) :
    IsPPTOn (encPair encUnary F.encDesc) (encDPi fun _ : J => encPair encBits (encList encBits))
      (fun x => (fun r (s : J) => bitDDHOTSubWords F x.2 s (r.1 s)) <$>
        (bitDDHOTProtocol F x.1 x.2).realJointProg noOracleWorld J q) :=
  (isPPTOn_bitViews F J q).congr fun x => (eval_map_realJointProg F x.1 x.2 J q).symm

/-- **Perfect correctness of the bit transfer**: in every real run of `bitDDHOTProtocol F n d`, the
outputs are the ideal ones `otOutputs q`. -/
theorem snd_eq_of_mem_support_realJoint_bitDDHOTProtocol (n : ℕ) (d : F.Desc)
    (J : Finset (Fin 2)) (q : (s : Fin 2) → OTIn Bool s)
    {r : ((s : J) → PartyView (OTIn Bool) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (ddhOTSchedule (F.Carrier d)) s) × ((s : Fin 2) → OTOut Bool s)}
    (hr : r ∈ ((bitDDHOTProtocol F n d).realJoint noOracleWorld J q).support) :
    r.2 = otOutputs q := by
  rw [realJoint_bitDDHOTProtocol, PMF.support_map] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  rw [Protocol.realJoint, PMF.support_map] at hr'
  obtain ⟨r'', hr'', rfl⟩ := hr'
  have h := ddhOTProtocolWith_output_of_mem_support _ _ _ hr''
  funext s
  simp only [Prod.map_snd, id, h, otOutputs_bitOTIn]
  exact bitOTOutDec_bitOTOutEnc (F.generator_ne_zero d) s _

/-- A distribution on a subsingleton is a point mass. -/
private theorem pmf_eq_pure_of_subsingleton {α : Type} [Subsingleton α] (p : PMF α) (a : α) :
    p = PMF.pure a := by
  obtain ⟨b, hb⟩ := p.support_nonempty
  obtain rfl := Subsingleton.elim a b
  refine PMF.ext fun c => ?_
  obtain rfl := Subsingleton.elim c a
  rw [PMF.pure_apply_self, (PMF.apply_eq_one_iff p c).2
    (Set.eq_singleton_iff_unique_mem.2 ⟨hb, fun y _ => Subsingleton.elim y c⟩)]

/-- The words of the receiver's view written by `ddhOTReceiverSimProb` on the choice bit `σ`, the
received bit `mb` and six raw bit strings. -/
private noncomputable def receiverSimWords (d : F.Desc) (σ mb : Bool)
    (aBits bBits rBits sBits kBits cBits : List Bool) : List Bool × List (List Bool) :=
  let q := F.order d
  let g := F.generator d
  let u := (BitString.binaryValue aBits : ZMod q) • g
  let e := (BitString.binaryValue rBits : ZMod q) • g + (BitString.binaryValue sBits : ZMod q) • u
  let ch := (e, (BitString.binaryValue bBits : ZMod q) • e + bitToGroup g mb)
  let other :=
    ((BitString.binaryValue kBits : ZMod q) • g, (BitString.binaryValue cBits : ZMod q) • g)
  receiverSubWords F d bBits u (if σ then (other, ch) else (ch, other))

private theorem receiverSimWords_polyTime (σ mb : Bool) {γ : Type} {enc : γ ↪ List Bool}
    {d : γ → F.Desc} {a b r s k c : γ → List Bool} (hd : ComputableInPolyTime d enc F.encDesc)
    (ha : ComputableInPolyTime a enc encBits) (hb : ComputableInPolyTime b enc encBits)
    (hr : ComputableInPolyTime r enc encBits) (hs : ComputableInPolyTime s enc encBits)
    (hk : ComputableInPolyTime k enc encBits) (hc : ComputableInPolyTime c enc encBits) :
    ComputableInPolyTime (fun p => receiverSimWords F (d p) σ mb (a p) (b p) (r p) (s p) (k p)
      (c p)) enc (encPair encBits (encList encBits)) := by
  simp only [receiverSimWords]
  refine receiverSubWords_polyTime F hb ?_ ?_ ?_ ?_ ?_ <;> cases σ <;> cases mb <;>
    (try simp only [bitToGroup, Bool.false_eq_true, ↓reduceIte]) <;> fun_prop

/-- The view words of `ddhOTReceiverSimProb` on fixed bits are uniform strict PPT. -/
private theorem isPPTOn_receiverSimWords (σ mb : Bool) :
    IsPPTOn (encPair encUnary F.encDesc)
      (encDPi fun _ : ({1} : Finset (Fin 2)) => encPair encBits (encList encBits))
      (fun x => do
        let a ← F.sampleExpBits x.1 x.2
        let b ← F.sampleExpBits x.1 x.2
        let r ← F.sampleExpBits x.1 x.2
        let s ← F.sampleExpBits x.1 x.2
        let k ← F.sampleExpBits x.1 x.2
        let c ← F.sampleExpBits x.1 x.2
        pure fun _ => receiverSimWords F x.2 σ mb a b r s k c) := by
  have hs {δ : Type} {encδ : δ ↪ List Bool} {x : δ → ℕ × F.Desc}
      (hx : ComputableInPolyTime x encδ (encPair encUnary F.encDesc)) :
      IsPPTOn encδ encBits fun a => F.sampleExpBits (x a).1 (x a).2 :=
    F.isPPTOn_sampleExpBits (by fun_prop) (by fun_prop)
  exact (hs .id').bind_with <| (hs (by fun_prop)).bind_with <| (hs (by fun_prop)).bind_with <|
    (hs (by fun_prop)).bind_with <| (hs (by fun_prop)).bind_with <| (hs (by fun_prop)).bind_with <|
      ComputableInPolyTime.isPPTOn (ComputableInPolyTime.dpi fun _ =>
        receiverSimWords_polyTime F _ _ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
          (by fun_prop) (by fun_prop) (by fun_prop))

/-- The view words of `bitDDHOTSim` at the receiver coalition are uniform strict PPT. -/
private theorem isPPTOn_receiverSim (qJ : (s : ({1} : Finset (Fin 2))) → OTIn Bool s)
    (aJ : (s : ({1} : Finset (Fin 2))) → OTOut Bool s) :
    IsPPTOn (encPair encUnary F.encDesc)
      (encDPi fun _ : ({1} : Finset (Fin 2)) => encPair encBits (encList encBits))
      (fun x => (fun v (s : ({1} : Finset (Fin 2))) => bitDDHOTSubWords F x.2 s (v s)) <$>
        bitDDHOTSim F x.1 x.2 {1} qJ aJ) := by
  refine (isPPTOn_receiverSimWords F (qJ ⟨1, Finset.mem_singleton_self 1⟩)
    (aJ ⟨1, Finset.mem_singleton_self 1⟩)).congr fun x => ?_
  simp only [bitDDHOTSim, ddhOTProbSimAll_receiver, PrimeOrderGroupFamily.ddhOTReceiverSimProb,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
    Functor.map_map]
  refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
    congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
        congrArg PMF.pure (funext fun s => ?_)))))))
  obtain ⟨i, hi⟩ := s
  obtain rfl := Finset.mem_singleton.1 hi
  rfl

private theorem ddhOTProbSimAll_univ (n : ℕ) (d : F.Desc) :
    ddhOTProbSimAll F n d Finset.univ =
      ddhOTFullSimWith (F.generator d) (F.sampleDDHOTSenderBitCoins n d) (F.sampleExpBits n d)
        (DDHOTSenderBitCoins.toSenderCoins (F.order d))
        (fun bs => (BitString.binaryValue bs : ZMod (F.order d))) := by
  simp [ddhOTProbSimAll, show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide,
    show (Finset.univ : Finset (Fin 2)) ≠ {0} by decide]

/-- **The simulated view words of the bit transfer are PPT**: on fixed inputs `qJ` and outputs `aJ`
of the coalition `J`, the words `bitDDHOTSubWords` of the views written by `bitDDHOTSim F n d J`
are uniform strict PPT in `(1ⁿ, d)`. -/
theorem isPPTOn_bitDDHOTSim (J : Finset (Fin 2)) (qJ : (s : J) → OTIn Bool s)
    (aJ : (s : J) → OTOut Bool s) :
    IsPPTOn (encPair encUnary F.encDesc) (encDPi fun _ : J => encPair encBits (encList encBits))
      (fun x => (fun v (s : J) => bitDDHOTSubWords F x.2 s (v s)) <$>
        bitDDHOTSim F x.1 x.2 J qJ aJ) := by
  rcases fin2_subset_cases J with rfl | rfl | rfl | rfl
  · have : IsEmpty (∅ : Finset (Fin 2)) := ⟨fun s => Finset.notMem_empty s.1 s.2⟩
    refine ((ComputableInPolyTime.const (fun s : (∅ : Finset (Fin 2)) => isEmptyElim s :
      (s : (∅ : Finset (Fin 2))) → List Bool × List (List Bool))).isPPTOn).congr fun x => ?_
    rw [ProbComp.eval_pure]
    exact (pmf_eq_pure_of_subsingleton _ _).symm
  · refine (isPPTOn_bitViews F {0} fun i =>
      Fin.cases (motive := fun i => OTIn Bool i) (false, false) (fun _ => false) i).congr
        fun x => ?_
    simp only [bitDDHOTSim, ddhOTProbSimAll_sender, PrimeOrderGroupFamily.ddhOTSenderSimProb,
      ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg PMF.pure (funext fun s => ?_)))
    obtain ⟨i, hi⟩ := s
    obtain rfl := Finset.mem_singleton.1 hi
    rfl
  · exact isPPTOn_receiverSim F qJ aJ
  · refine (isPPTOn_bitViews F Finset.univ fun i => qJ ⟨i, Finset.mem_univ i⟩).congr fun x => ?_
    simp only [bitDDHOTSim, ddhOTProbSimAll_univ, ddhOTFullSimWith, ProbComp.eval_map,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rfl

/-- **The view sampler of `ddhOTProbReduction`**: with the receiver corrupted and the DDH triple
`(u, v, w)` embedded into the unchosen branch, draw the receiver's raw coin bit string and two
chosen-branch bit strings with `sampleExpBits n d` and return the receiver's view built by
`ddhOTReductionWithCoinsOf`. -/
@[expose] noncomputable def ddhOTProbReductionViews (n : ℕ) (d : F.Desc)
    (x : (i : Fin 2) → OTIn (F.Carrier d) i) (u v w : F.Carrier d) :
    ProbComp ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) i) := do
  let bBits ← F.sampleExpBits n d
  let rBits ← F.sampleExpBits n d
  let sBits ← F.sampleExpBits n d
  let q := F.order d
  let b := (BitString.binaryValue bBits : ZMod q)
  let σ : Bool := x 1
  let e := (BitString.binaryValue rBits : ZMod q) • F.generator d +
    (BitString.binaryValue sBits : ZMod q) • u
  let ch := (e, b • e + if σ then (x 0).2 else (x 0).1)
  let other := (v, w - b • v + if σ then (x 0).1 else (x 0).2)
  pure (singletonView (ddhOTReceiverViewWith σ bBits u (if σ then (other, ch) else (ch, other))))

/-- `ddhOTProbReduction` runs its distinguisher on the views of `ddhOTProbReductionViews` and the
ideal outputs. -/
theorem ddhOTProbReduction_eq_bind (n : ℕ) (d : F.Desc) (x : (i : Fin 2) → OTIn (F.Carrier d) i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (ddhOTSchedule (F.Carrier d)) i) ×
      ((i : Fin 2) → OTOut (F.Carrier d) i) → ProbComp Bool)
    (u v w : F.Carrier d) :
    F.ddhOTProbReduction n d x D u v w =
      ddhOTProbReductionViews F n d x u v w >>= fun vs => D (vs, otOutputs x) := by
  simp only [PrimeOrderGroupFamily.ddhOTProbReduction, ddhOTReductionWithCoinsOf,
    ddhOTProbReductionViews, bind_assoc, pure_bind]

/-- The words of the receiver's view sampled by `ddhOTProbReductionViews` on the DDH input `x`,
the encoded messages of the bits `b₀, b₁`, the choice bit `σ` and three raw bit strings. -/
private noncomputable def reductionWords (x : F.DDHInput) (b₀ b₁ σ : Bool)
    (bBits rBits sBits : List Bool) : List Bool × List (List Bool) :=
  let d := x.groupParameters
  let q := F.order d
  let g := F.generator d
  let b := (BitString.binaryValue bBits : ZMod q)
  let e := (BitString.binaryValue rBits : ZMod q) • g +
    (BitString.binaryValue sBits : ZMod q) • x.leftPublic
  let ch := (e, b • e + if σ then bitToGroup g b₁ else bitToGroup g b₀)
  let other := (x.rightPublic, x.candidateShared - b • x.rightPublic +
    if σ then bitToGroup g b₀ else bitToGroup g b₁)
  receiverSubWords F d bBits x.leftPublic (if σ then (other, ch) else (ch, other))

private theorem reductionWords_polyTime (b₀ b₁ σ : Bool) {γ : Type} {enc : γ ↪ List Bool}
    {x : γ → F.DDHInput} {b r s : γ → List Bool} (hx : ComputableInPolyTime x enc F.encDDHInput)
    (hb : ComputableInPolyTime b enc encBits) (hr : ComputableInPolyTime r enc encBits)
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun p => reductionWords F (x p) b₀ b₁ σ (b p) (r p) (s p)) enc
      (encPair encBits (encList encBits)) := by
  have hd := F.encDDHInput_groupParameters_polyTime hx
  have hu := F.encDDHInput_leftPublic_polyTime hx
  have hv := F.encDDHInput_rightPublic_polyTime hx
  have hw := F.encDDHInput_candidateShared_polyTime hx
  simp only [reductionWords]
  refine receiverSubWords_polyTime F hb hu ?_ ?_ ?_ ?_ <;> cases σ <;> cases b₀ <;> cases b₁ <;>
    simp only [bitToGroup, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

/-- The view words of `ddhOTProbReductionViews` on fixed bits are uniform strict PPT. -/
private theorem isPPTOn_reductionWords (b₀ b₁ σ : Bool) :
    IsPPTOn F.encDDHInput
      (encDPi fun _ : ({1} : Finset (Fin 2)) => encPair encBits (encList encBits))
      (fun x => do
        let b ← F.sampleExpBits x.secParam x.groupParameters
        let r ← F.sampleExpBits x.secParam x.groupParameters
        let s ← F.sampleExpBits x.secParam x.groupParameters
        pure fun _ => reductionWords F x b₀ b₁ σ b r s) := by
  have hs {δ : Type} {encδ : δ ↪ List Bool} {x : δ → F.DDHInput}
      (hx : ComputableInPolyTime x encδ F.encDDHInput) :
      IsPPTOn encδ encBits fun a => F.sampleExpBits (x a).secParam (x a).groupParameters :=
    F.isPPTOn_sampleExpBits (F.encDDHInput_secParam_polyTime hx)
      (F.encDDHInput_groupParameters_polyTime hx)
  exact (hs .id').bind_with <| (hs (by fun_prop)).bind_with <| (hs (by fun_prop)).bind_with <|
    ComputableInPolyTime.isPPTOn (ComputableInPolyTime.dpi fun _ =>
      reductionWords_polyTime F _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

/-- **The views of the DDH reduction are PPT**: on the encodings `bitOTIn` of fixed bit queries
`q`, the coin and received-message words of the receiver's view sampled by
`ddhOTProbReductionViews` are uniform strict PPT in the DDH input. -/
theorem isPPTOn_ddhOTProbReductionViews (q : (s : Fin 2) → OTIn Bool s) :
    IsPPTOn F.encDDHInput
      (encDPi fun _ : ({1} : Finset (Fin 2)) => encPair encBits (encList encBits))
      (fun x => (fun vs (s : ({1} : Finset (Fin 2))) => (ddhOTCoinEncoding s (vs s).coins,
          Schedule.receivedWords _ (ddhOTMessageEncodings F x.groupParameters) (vs s).received)) <$>
        ddhOTProbReductionViews F x.secParam x.groupParameters
          (fun s => bitOTIn (F.generator x.groupParameters) s (q s))
          x.leftPublic x.rightPublic x.candidateShared) := by
  refine (isPPTOn_reductionWords F (q 0).1 (q 0).2 (q 1)).congr fun x => ?_
  simp only [ddhOTProbReductionViews, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]
  refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
    congrArg (PMF.bind _) (funext fun _ => congrArg PMF.pure (funext fun s => ?_))))
  obtain ⟨i, hi⟩ := s
  obtain rfl := Finset.mem_singleton.1 hi
  rfl

/-- Non-vacuity: over the Schnorr groups, the real view words of both parties of a bit transfer
with sender bits `(true, false)` and choice bit `true` are uniform strict PPT. -/
example : IsPPTOn (encPair encUnary schnorrGroups.encDesc)
    (encDPi fun _ : (Finset.univ : Finset (Fin 2)) => encPair encBits (encList encBits))
    (fun x => (fun r (s : (Finset.univ : Finset (Fin 2))) =>
        bitDDHOTSubWords schnorrGroups x.2 s (r.1 s)) <$>
      (bitDDHOTProtocol schnorrGroups x.1 x.2).realJointProg noOracleWorld Finset.univ
        (fun s => Fin.cases (motive := fun s => OTIn Bool s) (true, false) (fun _ => true) s)) :=
  isPPTOn_bitDDHOTRealViews schnorrGroups _ _

end PaperLib.InformationTheory.Cryptography.ObliviousTransfer
