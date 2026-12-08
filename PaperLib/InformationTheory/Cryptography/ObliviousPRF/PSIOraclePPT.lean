/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ObliviousPRF.PSIAsymptotic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# Word-Level PPT Receiver Tests for OPRF-Based PSI

The receiver privacy of the batched-OPRF-hybrid PSI protocol `oprfPSIProtocol` (instantiated with
the unit-exponent Naor–Reingold PRF) reduces, via `negligible_oprfPSI_hybrid_of_DDH_of_oracle`, to
the existence of a uniform oracle PPT word adversary computing the receiver test. This module
constructs that adversary for word-level inputs and word-level distinguishers, so receiver privacy
follows from `F.DDH setup` alone.

## Main definitions

* `canonWords`: sorted, duplicate-free listing of a list of words.
* `psiReceiverWords`: lossless (`psiReceiverWords_injective`) word encoding of the receiver view and
  outputs of `oprfPSIProtocol`.
* `psiWordInput`, `psiWordDistinguisher`: typed inputs and receiver distinguisher decoded from
  word inputs `xw` and a word distinguisher `Dw`.
* `psiWordAdversary`: queries the word oracle on the receiver and sender words (keeping a
  polynomial prefix `psiEncodeBound` of each reply), rebuilds the receiver-view words by sorting,
  deduplicating and membership filtering (`psiWordsOf`), and runs `Dw`.

## Main results

* `exists_length_encode_le`: group-element encodings have length polynomial in the encoded group
  description.
* `oraclePSITestMatch_psiWordAdversary`: the adversary computes the receiver test
  (`OraclePSITestMatch`).
* `isOraclePPT_psiWordAdversary`: the adversary is uniform oracle PPT.
* `negligible_oprfPSI_hybrid_of_DDH`: receiver privacy of `oprfPSIProtocol` from `F.DDH setup` for
  polynomial-time word inputs and uniform strict PPT word distinguishers.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousPRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Turing.MultiTapeTM
open PaperLib.InformationTheory.Cryptography.ObliviousTransfer
open scoped ENNReal NNReal

section Family

variable (F : PrimeOrderGroupFamily)

/-- **Polynomial encoding length.** Every group element of `F.Carrier d` has an encoding of length
polynomial in the length of the encoded group description: it is `F.smul` of a residue below the
order and the encoded generator, all three computable in polynomial time from `d`. -/
theorem exists_length_encode_le :
    ∃ c k : ℕ, ∀ (d : F.Desc) (x : F.Carrier d),
      (F.encode d x).length ≤ c * ((F.encDesc d).length + 1) ^ k := by
  let S : (Σ d : F.Desc, F.Carrier d) → ℕ := fun p => (F.encDesc p.1).length
  let v : (Σ d : F.Desc, F.Carrier d) → ℕ := fun p =>
    (Classical.choose (F.smul_generator_surjective p.1 p.2)).val
  have hsmul := F.computableInPolyTime_smul.polyBounded_length
  have hord : PolyBounded S fun p => (encNat (F.order p.1)).length :=
    F.computableInPolyTime_order.polyBounded_length.comp (g := Sigma.fst) PolyBounded.self
  have hgen : PolyBounded S fun p => (F.encode p.1 (F.generator p.1)).length :=
    F.computableInPolyTime_generator.polyBounded_length.comp (g := Sigma.fst) PolyBounded.self
  have hv : PolyBounded S fun p => (encNat (v p)).length :=
    hord.mono fun p => by
      simp only [encNat_apply]
      rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      exact Nat.size_le_size (ZMod.val_lt (n := F.order p.1) _).le
  have harg : PolyBounded S fun p => (encPair F.encDesc (encPair encNat encBits)
      (p.1, v p, F.encode p.1 (F.generator p.1))).length := by
    have h := ((PolyBounded.const 2).mul PolyBounded.self).add ((PolyBounded.const 2).add
      (((PolyBounded.const 2).mul hv).add hgen))
    refine h.mono fun p => ?_
    simp only [length_encPair, encBits]
    simp only [Function.Embedding.refl_apply]
    dsimp only [S]
    omega
  have hall : PolyBounded S fun p => (F.encode p.1 p.2).length := by
    refine (hsmul.comp harg).mono fun p => le_of_eq ?_
    have hx := Classical.choose_spec (F.smul_generator_surjective p.1 p.2)
    simp only [encBits, Function.Embedding.refl_apply, F.smul_encode, v,
      ZMod.natCast_zmod_val, hx]
  obtain ⟨c, k, h⟩ := hall.exists_le
  exact ⟨c, k, fun d x => h ⟨d, x⟩⟩

/-! ### Canonical word listings -/

/-- Lexicographically sorted, duplicate-free listing of a list of words. -/
@[expose] def canonWords (l : List (List Bool)) : List (List Bool) :=
  (l.eraseDupsBy fun a b => decide (a = b)).insertionSort (· ≤ ·)

/-- `canonWords l` is the sorted listing of the finite set of entries of `l`. -/
theorem canonWords_eq_sort (l : List (List Bool)) : canonWords l = l.toFinset.sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (Finset.pairwise_sort _ _)
    ((List.perm_insertionSort _ _).trans ((List.perm_ext_iff_of_nodup
      (List.nodup_eraseDupsBy_eq l) (Finset.sort_nodup _ _)).2 fun a => ?_))
  simp [List.mem_eraseDupsBy_eq, Finset.mem_sort]


private theorem ofFn_getD_eq_map {β : Type} {k : ℕ} (l : List (List Bool)) (hl : l.length = k)
    (g : List Bool → β) : List.ofFn (fun j : Fin k => g (l.getD j [])) = l.map g := by
  subst hl
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [List.getD_eq_getElem?_getD]

private theorem map_fst_filter_zip_map (l t : List (List Bool)) (e : List Bool → List Bool) :
    ((l.zip (l.map e)).filter fun p => decide (p.2 ∈ t)).map Prod.fst =
      l.filter fun a => decide (e a ∈ t) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : e a ∈ t <;> simp [h, ih]

private theorem length_eraseDupsBy_eq_card (l : List (List Bool)) :
    (l.eraseDupsBy fun a b => decide (a = b)).length = l.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_eraseDupsBy_eq l)]
  congr 1; ext a; simp [List.mem_eraseDupsBy_eq]

private theorem list_toFinset_map {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    (l : List α) : (l.map f).toFinset = l.toFinset.image f := by
  ext; simp

private theorem singletonView_apply_self {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins : Fin m → Type} {i : Fin m}
    (v : PartyView In Coins sc i) : singletonView v ⟨i, Finset.mem_singleton_self i⟩ = v := rfl

private theorem ofList_injOn {m : ℕ} (l : List (List Bool)) (hl : ∀ a ∈ l, a.length = m) :
    Set.InjOn (BitString.ofList m) (l.toFinset : Set (List Bool)) := fun a ha b hb hab => by
  simp only [Finset.mem_coe, List.mem_toFinset] at ha hb
  rw [← BitString.ofFn_ofList (hl a ha), ← BitString.ofFn_ofList (hl b hb), hab]

/-! ### Word encoding of the receiver view -/

/-- Word tuple of a PSI receiver view: receiver words, evaluation words, sorted tag words, sender
set size, sorted output words and output size. -/
abbrev PSIWords : Type :=
  List (List Bool) × List (List Bool) × List (List Bool) × ℕ × List (List Bool) × ℕ

/-- Bit encoding of `PSIWords`. -/
abbrev encPSIWords : PSIWords ↪ List Bool :=
  encPair (encList encBits) (encPair (encList encBits) (encPair (encList encBits)
    (encPair encUnary (encPair (encList encBits) encUnary))))

/-- Receiver-coalition view and output tuple of `oprfPSIProtocol` over the group of `d`. -/
abbrev PSIReceiverView (d : F.Desc) (L mY : ℕ) : Type :=
  ((i : ({1} : Finset (Fin 2))) → PartyView (PSIIn (BitString L) mY)
    (oprfPSICoins (NRUnitKey (F.order d) L))
    (oprfPSISchedule mY (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)) i) ×
  ((i : Fin 2) → PSIOut (BitString L) i)

/-- **Lossless word encoding of the receiver view** (`psiReceiverWords_injective`): receiver words,
encoded OPRF evaluations, the sorted encoded tag set with its size, and the sorted output set with
its size. -/
@[expose] def psiReceiverWords (d : F.Desc) {L mY : ℕ} (r : PSIReceiverView F d L mY) :
    PSIWords :=
  let v := r.1 ⟨1, Finset.mem_singleton_self 1⟩
  (List.ofFn fun j => List.ofFn (v.input j),
    List.ofFn fun j => F.encode d (v.received.1 1 rfl j),
    ((v.received.2.1 rfl).1.image (F.encode d)).sort (· ≤ ·),
    (v.received.2.1 rfl).2,
    ((r.2 1).1.image List.ofFn).sort (· ≤ ·),
    (r.2 1).2)

/-- The receiver-view word encoding is injective. -/
theorem psiReceiverWords_injective (d : F.Desc) (L mY : ℕ) :
    Function.Injective (psiReceiverWords F d (L := L) (mY := mY)) := by
  intro r r' h
  simp only [psiReceiverWords, Prod.mk.injEq, List.ofFn_inj] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hsort {α : Type} [DecidableEq α] {e : α → List Bool} (he : Function.Injective e)
      {s t : Finset α} (hst : (s.image e).sort (· ≤ ·) = (t.image e).sort (· ≤ ·)) : s = t := by
    have := congrArg List.toFinset hst
    rw [Finset.sort_toFinset, Finset.sort_toFinset] at this
    exact Finset.image_injective he this
  have hv : r.1 ⟨1, Finset.mem_singleton_self 1⟩ = r'.1 ⟨1, Finset.mem_singleton_self 1⟩ := by
    apply PartyView.ext
    · funext j; exact List.ofFn_injective (congrFun h1 j)
    · rfl
    · refine Prod.ext (Round.received_oracle_ext fun s hs => ?_)
        (Prod.ext (Round.received_message_ext fun hr => ?_) rfl)
      · obtain rfl : s = 1 := hs
        funext j; exact F.encode_injective d (congrFun h2 j)
      · exact Prod.ext (hsort (F.encode_injective d) h3) h4
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · obtain ⟨i, hi⟩ := i
    obtain rfl := Finset.mem_singleton.mp hi
    exact hv
  · fin_cases i
    · rfl
    · exact Prod.ext (hsort List.ofFn_injective h5) h6

/-! ### Word-level inputs, distinguisher and oracle adversary -/

variable (L mY : ℕ → ℕ) (xw : ℕ → List Bool → List (List Bool) × List (List Bool))

/-- Typed PSI inputs decoded from the word inputs `xw n (F.encDesc d)`: the sender set is the set
of decoded sender words, and receiver slot `j` decodes the `j`-th receiver word. -/
@[expose] def psiWordInput (n : ℕ) (d : F.Desc) : (i : Fin 2) → PSIIn (BitString (L n)) (mY n) i
  | ⟨0, _⟩ => ((xw n (F.encDesc d)).1.map (BitString.ofList (L n))).toFinset
  | ⟨1, _⟩ => fun j => BitString.ofList (L n) ((xw n (F.encDesc d)).2.getD j [])

/-- Typed receiver distinguisher running a word distinguisher `Dw` on the security parameter, the
encoded group description and the receiver-view words. -/
@[expose] def psiWordDistinguisher (Dw : ℕ × List Bool × PSIWords → ProbComp Bool) (n : ℕ)
    (d : F.Desc) :
    ProtocolDistinguisher (oprfPSIProtocol (F.generator d) (F.order d) (L n) (mY n)) {1} :=
  fun r => Dw (n, F.encDesc d, psiReceiverWords F d r)

/-- Receiver-view words computed from the word inputs `xs`, the evaluation words `ev` of the
receiver words and the tag words `tg` of the sender words. -/
@[expose] def psiWordsOf (xs : List (List Bool) × List (List Bool))
    (ev tg : List (List Bool)) : PSIWords :=
  (xs.2, ev, canonWords tg, (xs.1.eraseDupsBy fun a b => decide (a = b)).length,
    canonWords (((xs.2.zip ev).filter fun p => decide (p.2 ∈ tg)).map Prod.fst),
    (xs.1.eraseDupsBy fun a b => decide (a = b)).length)

/-- Polynomial bound on the encoding length of group elements from `exists_length_encode_le`. -/
noncomputable def psiEncodeBound (w : List Bool) : ℕ :=
  (exists_length_encode_le F).choose *
    (w.length + 1) ^ (exists_length_encode_le F).choose_spec.choose

/-- Every group-element encoding of the group of `d` fits in `psiEncodeBound F (F.encDesc d)`. -/
theorem length_encode_le_psiEncodeBound (d : F.Desc) (x : F.Carrier d) :
    (F.encode d x).length ≤ psiEncodeBound F (F.encDesc d) :=
  (exists_length_encode_le F).choose_spec.choose_spec d x

/-- One oracle round on a list of words, keeping `psiEncodeBound F w` bits of each reply. -/
@[expose] noncomputable def psiQueryAll (w : List Bool) (l : List (List Bool)) :
    WordOracleComp Unit (List (List Bool)) :=
  l.mapM fun a => List.take (psiEncodeBound F w) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), a)

/-- **Word-level oracle adversary.** On `(n, w)` it queries the oracle on the receiver words and on
the sender words of `xw n w`, builds the receiver-view words with `psiWordsOf` and runs `Dw`. -/
@[expose] noncomputable def psiWordAdversary (Dw : ℕ × List Bool × PSIWords → ProbComp Bool) :
    OracleDistinguisher := fun n w => do
  let ev ← psiQueryAll F w (xw n w).2
  let tg ← psiQueryAll F w (xw n w).1
  ProbOracleComp.sample (Dw (n, w, psiWordsOf (xw n w) ev tg))

/-- Against `F.naorReingoldWordOracle d fn`, querying words of the declared width `m` returns the
encoded evaluations of `fn` in full. -/
theorem interpret_psiQueryAll (d : F.Desc) {m : ℕ} (fn : BitString m → F.Carrier d)
    (l : List (List Bool)) (hl : ∀ a ∈ l, a.length = m) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun request =>
        PMF.pure (F.naorReingoldWordOracle d fn request.2)) (psiQueryAll F (F.encDesc d) l) =
      PMF.pure (l.map fun a => F.encode d (fn (BitString.ofList m a))) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hb := List.take_of_length_le (length_encode_le_psiEncodeBound F d
      (fn (BitString.ofList m a)))
    simp only [psiQueryAll, List.mapM_cons, OracleComp.interpret_bind, OracleComp.interpret_map,
      ProbOracleComp.interpret_query, PrimeOrderGroupFamily.naorReingoldWordOracle,
      hl a List.mem_cons_self, ↓reduceIte] at ih ⊢
    rw [ih fun b hb => hl b (List.mem_cons_of_mem _ hb)]
    simp [hb]

/-- **The word adversary computes the PSI receiver test.** If every input word of
`xw n (F.encDesc d)` has length `L n` and there are exactly `mY n` receiver words, then
`psiWordAdversary F xw Dw` run against `F.naorReingoldWordOracle d fn` has the distribution of the
receiver test `oprfPSIPRFTestProg` of the decoded inputs and the word distinguisher. -/
theorem oraclePSITestMatch_psiWordAdversary (Dw : ℕ × List Bool × PSIWords → ProbComp Bool)
    (hlen : ∀ n d, ∀ a ∈ (xw n (F.encDesc d)).1 ++ (xw n (F.encDesc d)).2, a.length = L n)
    (hrecv : ∀ n d, (xw n (F.encDesc d)).2.length = mY n) :
    OraclePSITestMatch F L mY (psiWordInput F L mY xw) (psiWordDistinguisher F L mY Dw)
      (psiWordAdversary F xw Dw) := by
  intro n d fn
  have h1 : ∀ a ∈ (xw n (F.encDesc d)).1, a.length = L n :=
    fun a ha => hlen n d a (List.mem_append_left _ ha)
  have h2 : ∀ a ∈ (xw n (F.encDesc d)).2, a.length = L n :=
    fun a ha => hlen n d a (List.mem_append_right _ ha)
  simp only [psiWordAdversary, OracleComp.interpret_bind]
  rw [interpret_psiQueryAll F d fn _ h2, interpret_psiQueryAll F d fn _ h1]
  simp only [Probability.PMF.monad_bind_eq_bind, PMF.pure_bind]
  rw [ProbOracleComp.interpret_sample, ← OracleComp.evalWith_eq_interpret]
  simp only [oprfPSIPRFTestProg, ↓reduceDIte, psiWordDistinguisher]
  refine congrArg (fun z => ProbComp.eval (Dw (n, F.encDesc d, z))) ?_
  set xs := xw n (F.encDesc d) with hxs
  set e : List Bool → List Bool := fun a => F.encode d (fn (BitString.ofList (L n) a)) with he
  have hys : List.ofFn (fun j : Fin (mY n) => List.ofFn (psiWordInput F L mY xw n d 1 j)) =
      xs.2 := by
    refine (ofFn_getD_eq_map xs.2 (hrecv n d)
      (fun a => List.ofFn (BitString.ofList (L n) a))).trans ?_
    exact (List.map_congr_left fun a ha => BitString.ofFn_ofList (h2 a ha)).trans (List.map_id _)
  have hcard : (xs.1.eraseDupsBy fun a b => decide (a = b)).length =
      (psiWordInput F L mY xw n d 0).card := by
    simp only [length_eraseDupsBy_eq_card, psiWordInput, list_toFinset_map]
    exact (Finset.card_image_of_injOn (ofList_injOn _ h1)).symm
  simp only [psiReceiverWords, psiWordsOf, Prod.mk.injEq, singletonView_apply_self]
  dsimp only [oprfPSIReceived, Round.deliverMessage, Round.deliverOracle, oprfPSIOutputs,
    oprfPSIReceiverOut]
  refine ⟨hys.symm, ?_, ?_, hcard, ?_, hcard⟩
  · exact (ofFn_getD_eq_map _ (hrecv n d) e).symm
  · rw [canonWords_eq_sort]
    congr 1
    simp only [psiWordInput, list_toFinset_map, Finset.image_image, Function.comp_def]
    rfl
  · rw [canonWords_eq_sort, map_fst_filter_zip_map]
    congr 1
    ext a
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image,
      List.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, b, hb, hbe⟩
      rw [← hys, List.mem_ofFn] at ha
      obtain ⟨j, rfl⟩ := ha
      refine ⟨_, ⟨j, ⟨BitString.ofList (L n) b, ?_, ?_⟩, rfl⟩, rfl⟩
      · simp only [psiWordInput, List.mem_toFinset, List.mem_map]
        exact ⟨b, hb, rfl⟩
      · have := F.encode_injective d hbe
        simpa only [BitString.ofList_ofFn] using this
    · rintro ⟨_, ⟨j, ⟨c, hc, hcj⟩, rfl⟩, rfl⟩
      refine ⟨hys ▸ List.mem_ofFn.2 ⟨j, rfl⟩, ?_⟩
      simp only [psiWordInput, List.mem_toFinset, List.mem_map] at hc
      obtain ⟨b, hb, rfl⟩ := hc
      refine ⟨b, hb, ?_⟩
      change F.encode d (fn _) = F.encode d (fn _)
      rw [BitString.ofList_ofFn, hcj]

/-! ### Polynomial-time certificates -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

/-- `canonWords` of a polynomial-time list of words is polynomial-time. -/
theorem computableInPolyTime_canonWords {l : γ → List (List Bool)}
    (hl : ComputableInPolyTime l enc (encList encBits)) :
    ComputableInPolyTime (fun z => canonWords (l z)) enc (encList encBits) :=
  ComputableInPolyTime.insertionSortWithInput (r := fun _ a b => a ≤ b)
    (ComputableInPolyTime.eraseDupsByWithInput hl
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.fst _ _).snd'
        (ComputableInPolyTime.snd _ _)))
    (ComputableInPolyTime.bits_lex_le.comp
      ((ComputableInPolyTime.fst _ _).snd'.prod (ComputableInPolyTime.snd _ _)))

/-- `psiWordsOf` of polynomial-time arguments is polynomial-time. -/
theorem computableInPolyTime_psiWordsOf {xs : γ → List (List Bool) × List (List Bool)}
    {ev tg : γ → List (List Bool)}
    (hxs : ComputableInPolyTime xs enc (encPair (encList encBits) (encList encBits)))
    (hev : ComputableInPolyTime ev enc (encList encBits))
    (htg : ComputableInPolyTime tg enc (encList encBits)) :
    ComputableInPolyTime (fun z => psiWordsOf (xs z) (ev z) (tg z)) enc encPSIWords := by
  have hcard : ComputableInPolyTime
      (fun z => ((xs z).1.eraseDupsBy fun a b => decide (a = b)).length) enc encUnary :=
    (ComputableInPolyTime.length_list encBits).comp
      (ComputableInPolyTime.eraseDupsByWithInput (r := fun _ a b => decide (a = b)) hxs.fst'
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.fst _ _).snd'
          (ComputableInPolyTime.snd _ _)))
  have hzip : ComputableInPolyTime (fun z => (xs z).2.zip (ev z)) enc
      (encList (encPair encBits encBits)) :=
    (ComputableInPolyTime.zip encBits encBits).comp (hxs.snd'.prod hev)
  have hfilt : ComputableInPolyTime
      (fun z => ((xs z).2.zip (ev z)).filter fun p => decide (p.2 ∈ tg z)) enc
      (encList (encPair encBits encBits)) :=
    ComputableInPolyTime.filterWithInput (test := fun z p => decide (p.2 ∈ tg z)) hzip
      (ComputableInPolyTime.decide_mem (htg.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _).snd')
  have hmap : ComputableInPolyTime
      (fun z => (((xs z).2.zip (ev z)).filter fun p => decide (p.2 ∈ tg z)).map Prod.fst) enc
      (encList encBits) :=
    ComputableInPolyTime.mapWith (f := fun q : γ × (List Bool × List Bool) => q.2.1)
      (ComputableInPolyTime.snd _ _).fst' ComputableInPolyTime.id' hfilt
  exact hxs.snd'.prod (hev.prod ((computableInPolyTime_canonWords htg).prod
    (hcard.prod ((computableInPolyTime_canonWords hmap).prod hcard))))

end PolyTime

/-- The encoding-length bound `psiEncodeBound F` is computable in unary in polynomial time. -/
theorem computableInPolyTime_psiEncodeBound :
    ComputableInPolyTime (psiEncodeBound F) encBits encUnary := by
  unfold psiEncodeBound
  exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const _)
    ((ComputableInPolyTime.unary_pow _).comp (ComputableInPolyTime.unary_add'
      ComputableInPolyTime.length_bits (ComputableInPolyTime.const 1)))

/-- **`psiWordAdversary` is uniform oracle PPT** whenever the word inputs `xw` are polynomial-time
computable and the word distinguisher `Dw` is uniform strict PPT. -/
theorem isOraclePPT_psiWordAdversary (Dw : ℕ × List Bool × PSIWords → ProbComp Bool)
    (hxw : ComputableInPolyTime (fun p : ℕ × List Bool => xw p.1 p.2) (encPair encUnary encBits)
      (encPair (encList encBits) (encList encBits)))
    (hDw : IsPPTOn (encPair encUnary (encPair encBits encPSIWords)) encBool Dw) :
    IsOraclePPT encBool (psiWordAdversary F xw Dw) := by
  have hlim : ComputableInPolyTime (fun p : ℕ × List Bool => psiEncodeBound F p.2)
      (encPair encUnary encBits) encUnary :=
    (computableInPolyTime_psiEncodeBound F).comp (ComputableInPolyTime.snd _ _)
  have hq1 : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) (encList encBits)
      (fun p => psiQueryAll F p.2 (xw p.1 p.2).2) :=
    IsOraclePPTOn.mapM_query_take () hxw.snd' hlim
  have hq2 : IsOraclePPTOn (Operation := Unit) (encPair (encPair encUnary encBits)
      (encList encBits)) (encList encBits) (fun q => psiQueryAll F q.1.2 (xw q.1.1 q.1.2).1) :=
    IsOraclePPTOn.mapM_query_take () (hxw.comp (ComputableInPolyTime.fst _ _)).fst'
      (hlim.comp (ComputableInPolyTime.fst _ _))
  have hprep : ComputableInPolyTime
      (fun z : ((ℕ × List Bool) × List (List Bool)) × List (List Bool) =>
        (z.1.1.1, z.1.1.2, psiWordsOf (xw z.1.1.1 z.1.1.2) z.1.2 z.2))
      (encPair (encPair (encPair encUnary encBits) (encList encBits)) (encList encBits))
      (encPair encUnary (encPair encBits encPSIWords)) := by
    have h11 := ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst
      (encPair (encPair encUnary encBits) (encList encBits)) (encList encBits)))
    exact h11.fst'.prod (h11.snd'.prod (computableInPolyTime_psiWordsOf
      (hxw.comp h11) (ComputableInPolyTime.fst _ _).snd' (ComputableInPolyTime.snd _ _)))
  have hlast : IsOraclePPTOn (Operation := Unit)
      (encPair (encPair (encPair encUnary encBits) (encList encBits)) (encList encBits)) encBool
      (fun z => ProbOracleComp.sample (Dw (z.1.1.1, z.1.1.2,
        psiWordsOf (xw z.1.1.1 z.1.1.2) z.1.2 z.2))) :=
    (hDw.preprocess hprep).isOraclePPTOn
  exact IsOraclePPTOn.isOraclePPT (hq1.bind_with (hq2.bind_with hlast))

/-- **OPRF-hybrid PSI receiver privacy from `F.DDH setup` alone for word-level PPT tests.** For a
polynomial-time input length `L`, polynomially bounded receiver and sender sizes `mY`, `maxX`,
polynomial-time word inputs `xw` (every word of length `L n`, exactly `mY n` receiver words, at most
`maxX n` sender words) and any uniform strict PPT word distinguisher `Dw` of the receiver-view words
(`psiReceiverWords`, a lossless encoding), the setup-averaged receiver advantage of
`oprfPSIProtocol` against the decoded inputs `psiWordInput` and the induced distinguisher
`psiWordDistinguisher` is negligible. -/
theorem negligible_oprfPSI_hybrid_of_DDH {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    {maxX : ℕ → ℕ} (hL : ComputableInPolyTime L encUnary encUnary)
    (hmY : PolynomiallyBounded mY) (hmaxX : PolynomiallyBounded maxX)
    (hxw : ComputableInPolyTime (fun p : ℕ × List Bool => xw p.1 p.2) (encPair encUnary encBits)
      (encPair (encList encBits) (encList encBits)))
    (hlen : ∀ n d, ∀ a ∈ (xw n (F.encDesc d)).1 ++ (xw n (F.encDesc d)).2, a.length = L n)
    (hrecv : ∀ n d, (xw n (F.encDesc d)).2.length = mY n)
    (hx : ∀ n d, (xw n (F.encDesc d)).1.length ≤ maxX n)
    (Dw : ℕ × List Bool × PSIWords → ProbComp Bool)
    (hDw : IsPPTOn (encPair encUnary (encPair encBits encPSIWords)) encBool Dw) :
    Negligible fun n => setupSemiHonestAdvantageDep (setup n)
      (fun d => oprfPSIProtocol (F.generator d) (F.order d) (L n) (mY n))
      (fun d => batchOPRFWorld (nrUnitEval (F.generator d))) (fun _ => psiFunctionality) {1}
      (fun d => oprfPSISim (F.generator d) (F.order d) (L n) (mY n) {1})
      (psiWordInput F L mY xw n) (psiWordDistinguisher F L mY Dw n) :=
  negligible_oprfPSI_hybrid_of_DDH_of_oracle F hDDH hL hmY hmaxX {1} (psiWordInput F L mY xw)
    (fun n d => (List.toFinset_card_le _).trans ((List.length_map _).trans_le (hx n d)))
    (psiWordDistinguisher F L mY Dw) fun _ => ⟨psiWordAdversary F xw Dw,
      isOraclePPT_psiWordAdversary F xw Dw hxw hDw,
      oraclePSITestMatch_psiWordAdversary F L mY xw Dw hlen hrecv⟩

end Family

/-- Non-vacuity: one sender word and one receiver word of length `n`, and the test "is the
intersection empty", satisfy every hypothesis of `negligible_oprfPSI_hybrid_of_DDH`. -/
example (F : PrimeOrderGroupFamily) {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) :
    Negligible fun n => setupSemiHonestAdvantageDep (setup n)
      (fun d => oprfPSIProtocol (F.generator d) (F.order d) n 1)
      (fun d => batchOPRFWorld (nrUnitEval (F.generator d))) (fun _ => psiFunctionality) {1}
      (fun d => oprfPSISim (F.generator d) (F.order d) n 1 {1})
      (psiWordInput F id (fun _ => 1) (fun n _ => ([List.replicate n false],
        [List.replicate n true])) n)
      (psiWordDistinguisher F id (fun _ => 1) (fun z => pure z.2.2.2.2.2.2.1.isEmpty) n) := by
  refine negligible_oprfPSI_hybrid_of_DDH F id (fun _ => 1) _ hDDH (maxX := fun _ => 1)
    ComputableInPolyTime.id' (.const 1) (.const 1) ?_ ?_ (fun _ _ => rfl) (fun _ _ => le_rfl) _ ?_
  · have hr (b : Bool) : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 b)
        (encPair encUnary encBits) encBits :=
      (ComputableInPolyTime.bitsReplicate b).comp (ComputableInPolyTime.fst _ _)
    exact (ComputableInPolyTime.cons' (hr false) (ComputableInPolyTime.const [])).prod
      (ComputableInPolyTime.cons' (hr true) (ComputableInPolyTime.const []))
  · intro n d a ha
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | rfl <;> simp
  · fun_prop

end PaperLib.InformationTheory.Cryptography.ObliviousPRF
