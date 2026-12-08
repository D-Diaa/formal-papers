/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.CrepeauRabinOT
public import CslibFrontier.Crypto.Protocols.MPC.Advantage

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform

/-!
# Rabin Oblivious Transfer from 1-out-of-2 Oblivious Transfer

This module formalizes the elementary half of Crépeau's (CRYPTO '87) equivalence between Rabin's
oblivious transfer (Rabin-OT, `rabinOTFunctionality`) and 1-out-of-2 oblivious transfer
($\mathrm{OT}_1^2$): two zero-error, message-free reductions realizing Rabin-OT in the
$\mathrm{OT}_1^2$-hybrid model, with exact (perfect) semi-honest privacy against all four static
coalitions `I : Finset (Fin 2)`.

1. **One call with optional bits** (`otToRabinProtocol`): the sender draws a fair coin `s` and
   submits `(some b, none)` if `s = false` and `(none, some b)` if `s = true` to one
   $\mathrm{OT}_1^2$ over `Option Bool`; the receiver draws a fair coin `c` as its choice bit and
   outputs its answer, which is `some b` exactly when `c = s`.
2. **Two calls with bits** (`otBoolToRabinProtocol`): both calls use the receiver's choice bit
   `c`; the first transfers the indicator pair `(!s, s)`, so the receiver learns `ok = (c == s)`,
   and the second transfers `b` on side `s` and `false` on side `!s`. The receiver outputs
   `some val` if `ok` and `none` otherwise.

Both reductions share the coin type `RabinOTCoins`, the view shape `rabinOTViews`, and the
generic simulator `rabinOTSim`; their privacy follows from the generic
`perfectSemiHonestPrivate_rabinOT_of_evalWith`, which only needs the exact execution law
(`evalWith_otToRabinProtocol`, `evalWith_otBoolToRabinProtocol`). Since Rabin-OT is a randomized
functionality, the simulator receives the coalition's sampled ideal outputs; the key step is the
coin reparametrization `rabinOTCoinEquiv`, `(u, v) ↦ (v, if u then v else !v)`, identifying the
ideal erasure coin `u` with the event `c = s`.

## Main definitions

* `RabinOTCoins`, `rabinOTViews`, `rabinOTSim`: the shared coin type (one fair bit per party),
  view shape, and generic all-coalition simulator.
* `otToRabinProtocol`, `otToRabinSim`: the one-call reduction over `Option Bool` and its
  simulators.
* `otBoolToRabinProtocol`, `otBoolToRabinSim`: the two-call reduction over `Bool` and its
  simulators.

## Main results

* `perfectSemiHonestPrivate_rabinOT_of_evalWith`, `map_snd_evalWith_rabinOT_of_evalWith`: generic
  perfect privacy and correctness from the exact execution law.
* `evalWith_otToRabinProtocol`, `perfectSemiHonestPrivate_otToRabin`,
  `semiHonestAdvantage_otToRabin_eq_zero`, `map_snd_evalWith_otToRabin`: the one-call reduction.
* `evalWith_otBoolToRabinProtocol`, `perfectSemiHonestPrivate_otBoolToRabin`,
  `semiHonestAdvantage_otBoolToRabin_eq_zero`, `map_snd_evalWith_otBoolToRabin`: the two-call
  reduction.

## Implementation notes

The reductions are stated in the hybrid model of `otSpec M` with the ideal world `otWorld M` and
the sequential schedule `seqBatchOTSchedule k M` (no plain messages). The encoding of the erasure
in the transferred values (optional bits, or an extra indicator transfer) is a choice of this
formalization that keeps both reductions free of plain messages.

## References

* C. Crépeau, *Equivalence Between Two Flavours of Oblivious Transfers*, Advances in Cryptology —
  CRYPTO '87, LNCS 293, Springer, 1988, pp. 350–354.
* M. O. Rabin, *How to Exchange Secrets with Oblivious Transfer*, Technical Report TR-81, Aiken
  Computation Laboratory, Harvard University, 1981.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousTransfer

open Cslib Cslib.Crypto.Protocols.MPC Cslib.Probability

/-! ### Coins, views and the generic simulator -/

/-- Private randomness of the reductions: the sender (party `0`) and the receiver (party `1`)
each draw one fair bit. -/
abbrev RabinOTCoins : Fin 2 → Type :=
  Fin.cases (motive := fun _ => Type) Bool (fun _ => Bool)

/-- Package the sender's bit `s` and the receiver's bit `c` into a coin tuple. -/
@[expose] def rabinOTCoins (p : Bool × Bool) (i : Fin 2) : RabinOTCoins i :=
  Fin.cases (motive := fun i => RabinOTCoins i) p.1 (fun _ => p.2) i

/-- Independent local coin samplers: each party draws a fair bit. -/
@[expose] noncomputable def rabinOTSampleCoins (i : Fin 2) : ProbComp (RabinOTCoins i) :=
  Fin.cases (motive := fun i => ProbComp (RabinOTCoins i)) (ProbComp.uniform Bool)
    (fun _ => ProbComp.uniform Bool) i

/-- The views of a reduction of Rabin-OT to `k` sequential calls to `otSpec M`, on sender bit
`b`, sender coin `s`, receiver coin `c` and receiver OT answers `r`. -/
@[expose] def rabinOTViews (k : ℕ) (M : Type) (b s c : Bool) (r : Fin k → M) (i : Fin 2) :
    PartyView (rabinOTSpec.Query ()) RabinOTCoins (seqBatchOTSchedule k M) i :=
  Fin.cases
    (motive := fun i => PartyView (rabinOTSpec.Query ()) RabinOTCoins (seqBatchOTSchedule k M) i)
    ⟨b, s, seqOTReceived k 0 (fun _ => ())⟩
    (fun j => match j with
      | ⟨0, _⟩ => ⟨(), c, seqOTReceived k 1 r⟩) i

/-- The restriction of `rabinOTViews` to a coalition `I` only depends on the sender's data
`(b, s)` if `0 ∈ I` and on the receiver's data `(c, r)` if `1 ∈ I`. -/
theorem restrict_rabinOTViews_congr {k : ℕ} {M : Type} (I : Finset (Fin 2))
    {b s c b' s' c' : Bool} {r r' : Fin k → M}
    (h0 : (0 : Fin 2) ∈ I → b = b' ∧ s = s') (h1 : (1 : Fin 2) ∈ I → c = c' ∧ r = r') :
    I.restrict (rabinOTViews k M b s c r) = I.restrict (rabinOTViews k M b' s' c' r') := by
  funext ⟨i, hi⟩
  fin_cases i
  · obtain ⟨rfl, rfl⟩ := h0 hi
    rfl
  · obtain ⟨rfl, rfl⟩ := h1 hi
    rfl

/-- Generic all-coalition simulator for the reductions of Rabin-OT to `k` calls of
`otSpec M`, where `enc y` gives the receiver's OT answers from its Rabin output `y`. It draws a
fair bit `v` as the sender's coin, and as the receiver's coin `v` if `y` is not an erasure and
`!v` otherwise; the sender bit and the Rabin output are read from the coalition's inputs and
outputs when available, and are irrelevant to the restricted views otherwise. -/
@[expose] noncomputable def rabinOTSim (k : ℕ) (M : Type) (enc : Option Bool → Fin k → M)
    (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule k M) (rabinOTSpec.Query ()) RabinOTCoins
      (rabinOTSpec.Answer ()) I :=
  fun xI yI => do
    let v ← ProbComp.uniform Bool
    let b : Bool := if h : (0 : Fin 2) ∈ I then xI ⟨0, h⟩ else false
    let y : Option Bool := if h : (1 : Fin 2) ∈ I then yI ⟨1, h⟩ else none
    return I.restrict (rabinOTViews k M b v (if y.isSome then v else !v) (enc y))

/-- The reparametrization `(u, v) ↦ (v, if u then v else !v)` of the coin pair: `v` is the
sender's coin and `u` records whether the receiver's coin agrees with it. -/
@[expose] def rabinOTCoinEquiv : Bool × Bool ≃ Bool × Bool where
  toFun p := (p.2, if p.1 then p.2 else !p.2)
  invFun q := (q.2 == q.1, q.1)
  left_inv := by intro ⟨u, v⟩; cases u <;> cases v <;> rfl
  right_inv := by intro ⟨s, c⟩; cases s <;> cases c <;> rfl

private theorem eval_pi_rabinOTSampleCoins :
    ProbComp.eval (OracleComp.pi rabinOTSampleCoins) =
      (PMF.uniformOfFintype (Bool × Bool)).map rabinOTCoins := by
  have : ∀ i : Fin 2, Fintype (RabinOTCoins i) := fun i =>
    Fin.cases (inferInstanceAs (Fintype Bool)) (fun _ => inferInstanceAs (Fintype Bool)) i
  ext c
  rw [ProbComp.eval_pi, PMF.pi_apply, Fin.prod_univ_two, PMF.map_apply]
  have hc : c = rabinOTCoins (c 0, c 1) := by
    ext i
    fin_cases i <;> rfl
  rw [tsum_eq_single ((c 0, c 1) : Bool × Bool)]
  · have h0 : ProbComp.eval (rabinOTSampleCoins 0) (c 0) = PMF.uniformOfFintype Bool (c 0) :=
      congrFun (congrArg DFunLike.coe (ProbComp.eval_uniform (α := Bool))) (c 0)
    have h1 : ProbComp.eval (rabinOTSampleCoins 1) (c 1) = PMF.uniformOfFintype Bool (c 1) :=
      congrFun (congrArg DFunLike.coe (ProbComp.eval_uniform (α := Bool))) (c 1)
    have hu : ∀ b : Bool, PMF.uniformOfFintype Bool b = 2⁻¹ := fun b => by
      simp [PMF.uniformOfFintype_apply]
    have hu2 : ∀ p : Bool × Bool, PMF.uniformOfFintype (Bool × Bool) p = 2⁻¹ * 2⁻¹ := fun p => by
      simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool]
      rw [← ENNReal.mul_inv (by simp) (by simp)]
      norm_num
    rw [h0, h1, ite_eq_left_of_eq_true _ _ (eq_true hc)]
    exact (congrArg₂ (· * ·) (hu _) (hu _)).trans (hu2 _).symm
  · intro p hp
    have hne : c ≠ rabinOTCoins p := fun h => hp (by
      rw [h]; rfl)
    simp [hne]

/-- **Generic perfect semi-honest privacy**: a protocol realizing Rabin-OT from `k` calls of
`otSpec M` whose execution draws uniform coins `(s, c)`, yields the views `rabinOTViews` with
receiver OT answers `enc` of its output, and outputs `rabinOTAnswer x (c == s)`, is perfectly
semi-honest private with the simulator `rabinOTSim k M enc`. -/
theorem perfectSemiHonestPrivate_rabinOT_of_evalWith {k : ℕ} {M : Type}
    (proto : Protocol 2 (otSpec M) (seqBatchOTSchedule k M) (rabinOTSpec.Query ())
      RabinOTCoins (rabinOTSpec.Answer ()))
    (enc : Option Bool → Fin k → M)
    (h : ∀ x, proto.evalWith (otWorld M) x =
      (PMF.uniformOfFintype (Bool × Bool)).map fun p =>
        (rabinOTViews k M (x 0) p.1 p.2 (enc (rabinOTAnswer x (p.2 == p.1) 1)),
          rabinOTAnswer x (p.2 == p.1))) :
    PerfectSemiHonestPrivate proto (otWorld M) rabinOTFunctionality (rabinOTSim k M enc) := by
  intro I x
  rw [eval_idealJoint, Protocol.realJoint, h, PMF.map_comp]
  change (ProbComp.eval (rabinOTWorld () x)).bind _ = _
  rw [eval_rabinOTWorld, PMF.bind_map]
  simp only [rabinOTSim, pmf_norm, ProbComp.eval_uniform]
  rw [PMF.map, ← Cslib.Probability.PMF.uniformOfFintype_bind_bind_equiv rabinOTCoinEquiv]
  refine congrArg _ (funext fun u => congrArg _ (funext fun v => ?_))
  simp only [Function.comp_apply, Prod.map, id]
  congr 1
  refine Prod.ext ?_ ?_
  · apply restrict_rabinOTViews_congr
    · intro h0
      simp only [h0, ↓reduceDIte]
      exact ⟨rfl, rfl⟩
    · intro h1
      simp only [h1, ↓reduceDIte]
      cases u <;> cases v <;> exact ⟨rfl, rfl⟩
  · cases u <;> cases v <;> rfl

/-- **Generic correctness**: under the execution law of
`perfectSemiHonestPrivate_rabinOT_of_evalWith`, the joint output law is exactly that of the ideal
Rabin-OT functionality. -/
theorem map_snd_evalWith_rabinOT_of_evalWith {k : ℕ} {M : Type}
    (proto : Protocol 2 (otSpec M) (seqBatchOTSchedule k M) (rabinOTSpec.Query ())
      RabinOTCoins (rabinOTSpec.Answer ()))
    (enc : Option Bool → Fin k → M) (x : (i : Fin 2) → rabinOTSpec.Query () i)
    (h : proto.evalWith (otWorld M) x =
      (PMF.uniformOfFintype (Bool × Bool)).map fun p =>
        (rabinOTViews k M (x 0) p.1 p.2 (enc (rabinOTAnswer x (p.2 == p.1) 1)),
          rabinOTAnswer x (p.2 == p.1))) :
    (proto.evalWith (otWorld M) x).map Prod.snd = ProbComp.eval (rabinOTFunctionality x) := by
  rw [h, PMF.map_comp]
  change _ = ProbComp.eval (rabinOTWorld () x)
  rw [eval_rabinOTWorld]
  conv_rhs => rw [← Cslib.Probability.PMF.uniformOfFintype_prod_map_fst (β := Bool), PMF.map_comp]
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv rabinOTCoinEquiv, PMF.map_comp]
  congr 1
  funext p
  obtain ⟨u, v⟩ := p
  cases u <;> cases v <;> rfl

/-! ### Rabin-OT from one $\mathrm{OT}_1^2$ of optional bits -/

/-- The sender's pair of optional bits: `(some b, none)` if `s = false` and `(none, some b)` if
`s = true`. -/
@[expose] def otToRabinSenderPair (b s : Bool) : Option Bool × Option Bool :=
  if s then (none, some b) else (some b, none)

/-- Per-party query of `otToRabinProtocol`: the sender submits `otToRabinSenderPair b s`, and the
receiver submits its coin `c` as its choice bit. -/
@[expose] def otToRabinQuery (s : Fin 2) :
    rabinOTSpec.Query () s × RabinOTCoins s → OTIn (Option Bool) s :=
  Fin.cases (motive := fun s => rabinOTSpec.Query () s × RabinOTCoins s → OTIn (Option Bool) s)
    (fun st => otToRabinSenderPair st.1 st.2) (fun _ st => st.2) s

/-- Per-party output of `otToRabinProtocol`: the sender outputs `()`, and the receiver outputs
its OT answer. -/
@[expose] def otToRabinOutput (s : Fin 2) :
    rabinOTSpec.Query () s × RabinOTCoins s → (Fin 1 → OTOut (Option Bool) s) →
      rabinOTSpec.Answer () s :=
  Fin.cases
    (motive := fun s => rabinOTSpec.Query () s × RabinOTCoins s →
      (Fin 1 → OTOut (Option Bool) s) → rabinOTSpec.Answer () s)
    (fun _ _ => ()) (fun _ _ ans => ans 0) s

/-- **Crépeau's reduction of Rabin-OT to $\mathrm{OT}_1^2$**, with messages `Option Bool`: the
sender draws `s`, the receiver draws `c`; in one call to `otSpec (Option Bool)` the sender submits
`otToRabinSenderPair b s` and the receiver the choice bit `c`. The receiver obtains `some b` iff
`c = s`, which happens with probability `1 / 2`, and `none` otherwise. -/
@[expose] noncomputable def otToRabinProtocol :
    Protocol 2 (otSpec (Option Bool)) (seqBatchOTSchedule 1 (Option Bool)) (rabinOTSpec.Query ())
      RabinOTCoins (rabinOTSpec.Answer ()) where
  sampleCoins := rabinOTSampleCoins
  steps := seqOTSteps 1 (fun _ => otToRabinQuery) otToRabinOutput

/-- Exact execution of `otToRabinProtocol`: the coins `(s, c)` are uniform, the views are
`rabinOTViews`, and the outputs are `rabinOTAnswer x (c == s)`. -/
theorem evalWith_otToRabinProtocol (x : (i : Fin 2) → rabinOTSpec.Query () i) :
    otToRabinProtocol.evalWith (otWorld (Option Bool)) x =
      (PMF.uniformOfFintype (Bool × Bool)).map fun p =>
        (rabinOTViews 1 (Option Bool) (x 0) p.1 p.2 (fun _ => rabinOTAnswer x (p.2 == p.1) 1),
          rabinOTAnswer x (p.2 == p.1)) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi rabinOTSampleCoins)).bind _ = _
  rw [eval_pi_rabinOTSampleCoins, PMF.bind_map, PMF.map]
  congr 1
  funext p
  dsimp only [Function.comp_def, otToRabinProtocol]
  rw [evalWith_seqOTSteps, PMF.pure_map]
  congr 1
  obtain ⟨s, c⟩ := p
  refine Prod.ext ?_ ?_
  · funext i
    fin_cases i
    · rfl
    · cases s <;> cases c <;> rfl
  · funext i
    dsimp only [Protocol.outputOfView]
    rw [outputAt_seqOTSteps]
    fin_cases i
    · rfl
    · cases s <;> cases c <;> rfl

/-- All-coalition simulator for `otToRabinProtocol`. -/
@[expose] noncomputable def otToRabinSim (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule 1 (Option Bool)) (rabinOTSpec.Query ()) RabinOTCoins
      (rabinOTSpec.Answer ()) I :=
  rabinOTSim 1 (Option Bool) (fun y _ => y) I

/-- **Perfect semi-honest privacy of the one-call reduction**: `otToRabinProtocol` perfectly
realizes `rabinOTFunctionality` in the `otWorld (Option Bool)` hybrid model against every static
coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_otToRabin :
    PerfectSemiHonestPrivate otToRabinProtocol (otWorld (Option Bool)) rabinOTFunctionality
      otToRabinSim :=
  perfectSemiHonestPrivate_rabinOT_of_evalWith otToRabinProtocol (fun y _ => y)
    evalWith_otToRabinProtocol

/-- Exact correctness of `otToRabinProtocol`: its joint output law is the ideal Rabin-OT law. -/
theorem map_snd_evalWith_otToRabin (x : (i : Fin 2) → rabinOTSpec.Query () i) :
    (otToRabinProtocol.evalWith (otWorld (Option Bool)) x).map Prod.snd =
      ProbComp.eval (rabinOTFunctionality x) :=
  map_snd_evalWith_rabinOT_of_evalWith otToRabinProtocol (fun y _ => y) x
    (evalWith_otToRabinProtocol x)

/-- Zero semi-honest distinguishing advantage for `otToRabinProtocol` against every distinguisher
and every coalition `I : Finset (Fin 2)`. -/
theorem semiHonestAdvantage_otToRabin_eq_zero (I : Finset (Fin 2))
    (x : (i : Fin 2) → rabinOTSpec.Query () i)
    (D : ((i : I) → PartyView (rabinOTSpec.Query ()) RabinOTCoins
      (seqBatchOTSchedule 1 (Option Bool)) i) × ((i : Fin 2) → rabinOTSpec.Answer () i) →
        ProbComp Bool) :
    semiHonestAdvantage otToRabinProtocol (otWorld (Option Bool)) rabinOTFunctionality I
      (otToRabinSim I) x D = 0 :=
  perfectSemiHonestPrivate_otToRabin.semiHonestAdvantage_eq_zero I x D

/-- `otToRabinProtocol` makes exactly one call to `otSpec (Option Bool)`. -/
theorem oracleRounds_otToRabin : (seqBatchOTSchedule 1 (Option Bool)).oracleRounds = 1 := rfl

/-! ### Rabin-OT from two $\mathrm{OT}_1^2$ of bits -/

/-- The sender's pair of bits in call `j`: `(!s, s)` in call `0` and
`(if !s then b else false, if s then b else false)` in call `1`. -/
@[expose] def otBoolToRabinSenderPair (j : Fin 2) (b s : Bool) : Bool × Bool :=
  Fin.cases (motive := fun _ => Bool × Bool) (!s, s)
    (fun _ => (if !s then b else false, if s then b else false)) j

/-- Per-party query of `otBoolToRabinProtocol` in call `j`. -/
@[expose] def otBoolToRabinQuery (j : Fin 2) (s : Fin 2) :
    rabinOTSpec.Query () s × RabinOTCoins s → OTIn Bool s :=
  Fin.cases (motive := fun s => rabinOTSpec.Query () s × RabinOTCoins s → OTIn Bool s)
    (fun st => otBoolToRabinSenderPair j st.1 st.2) (fun _ st => st.2) s

/-- The receiver's output in `otBoolToRabinProtocol` from its answers `ok = ans 0` and
`val = ans 1`: `some val` if `ok` and `none` otherwise. -/
@[expose] def otBoolToRabinReceiverOutput (ans : Fin 2 → Bool) : Option Bool :=
  if ans 0 then some (ans 1) else none

/-- Per-party output of `otBoolToRabinProtocol`: the sender outputs `()`, and the receiver outputs
`some val` if its first answer `ok` is `true` and `none` otherwise, `val` being its second
answer. -/
@[expose] def otBoolToRabinOutput (s : Fin 2) :
    rabinOTSpec.Query () s × RabinOTCoins s → (Fin 2 → OTOut Bool s) →
      rabinOTSpec.Answer () s :=
  Fin.cases
    (motive := fun s => rabinOTSpec.Query () s × RabinOTCoins s →
      (Fin 2 → OTOut Bool s) → rabinOTSpec.Answer () s)
    (fun _ _ => ()) (fun _ _ ans => otBoolToRabinReceiverOutput ans) s

/-- Crépeau's reduction of Rabin-OT to two calls of $\mathrm{OT}_1^2$ over `Bool`, both with the
receiver's choice bit `c`: the first call transfers the indicator pair `(!s, s)`, telling the
receiver whether `c = s`, and the second transfers `b` on side `s` and `false` on side `!s`. -/
@[expose] noncomputable def otBoolToRabinProtocol :
    Protocol 2 (otSpec Bool) (seqBatchOTSchedule 2 Bool) (rabinOTSpec.Query ())
      RabinOTCoins (rabinOTSpec.Answer ()) where
  sampleCoins := rabinOTSampleCoins
  steps := seqOTSteps 2 otBoolToRabinQuery otBoolToRabinOutput

/-- The receiver's two OT answers in `otBoolToRabinProtocol`, as a function of its Rabin output
`y`: `(y.isSome, y.getD false)`. -/
@[expose] def otBoolToRabinEnc (y : Option Bool) : Fin 2 → Bool :=
  ![y.isSome, y.getD false]

/-- Exact execution of `otBoolToRabinProtocol`. -/
theorem evalWith_otBoolToRabinProtocol (x : (i : Fin 2) → rabinOTSpec.Query () i) :
    otBoolToRabinProtocol.evalWith (otWorld Bool) x =
      (PMF.uniformOfFintype (Bool × Bool)).map fun p =>
        (rabinOTViews 2 Bool (x 0) p.1 p.2 (otBoolToRabinEnc (rabinOTAnswer x (p.2 == p.1) 1)),
          rabinOTAnswer x (p.2 == p.1)) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi rabinOTSampleCoins)).bind _ = _
  rw [eval_pi_rabinOTSampleCoins, PMF.bind_map, PMF.map]
  congr 1
  funext p
  dsimp only [Function.comp_def, otBoolToRabinProtocol]
  rw [evalWith_seqOTSteps, PMF.pure_map]
  congr 1
  obtain ⟨s, c⟩ := p
  refine Prod.ext ?_ ?_
  · funext i
    fin_cases i
    · rfl
    · simp only [rabinOTViews]
      congr 2
      funext j
      fin_cases j <;> cases s <;> cases c <;> rfl
  · funext i
    dsimp only [Protocol.outputOfView]
    rw [outputAt_seqOTSteps]
    fin_cases i
    · rfl
    · cases s <;> cases c <;> rfl

/-- All-coalition simulator for `otBoolToRabinProtocol`. -/
@[expose] noncomputable def otBoolToRabinSim (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule 2 Bool) (rabinOTSpec.Query ()) RabinOTCoins
      (rabinOTSpec.Answer ()) I :=
  rabinOTSim 2 Bool otBoolToRabinEnc I

/-- **Perfect semi-honest privacy of the two-call reduction**: `otBoolToRabinProtocol` perfectly
realizes `rabinOTFunctionality` in the `otWorld Bool` hybrid model against every static coalition
`I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_otBoolToRabin :
    PerfectSemiHonestPrivate otBoolToRabinProtocol (otWorld Bool) rabinOTFunctionality
      otBoolToRabinSim :=
  perfectSemiHonestPrivate_rabinOT_of_evalWith otBoolToRabinProtocol otBoolToRabinEnc
    evalWith_otBoolToRabinProtocol

/-- Exact correctness of `otBoolToRabinProtocol`: its joint output law is the ideal Rabin-OT
law. -/
theorem map_snd_evalWith_otBoolToRabin (x : (i : Fin 2) → rabinOTSpec.Query () i) :
    (otBoolToRabinProtocol.evalWith (otWorld Bool) x).map Prod.snd =
      ProbComp.eval (rabinOTFunctionality x) :=
  map_snd_evalWith_rabinOT_of_evalWith otBoolToRabinProtocol otBoolToRabinEnc x
    (evalWith_otBoolToRabinProtocol x)

/-- Zero semi-honest distinguishing advantage for `otBoolToRabinProtocol` against every
distinguisher and every coalition `I : Finset (Fin 2)`. -/
theorem semiHonestAdvantage_otBoolToRabin_eq_zero (I : Finset (Fin 2))
    (x : (i : Fin 2) → rabinOTSpec.Query () i)
    (D : ((i : I) → PartyView (rabinOTSpec.Query ()) RabinOTCoins (seqBatchOTSchedule 2 Bool) i) ×
      ((i : Fin 2) → rabinOTSpec.Answer () i) → ProbComp Bool) :
    semiHonestAdvantage otBoolToRabinProtocol (otWorld Bool) rabinOTFunctionality I
      (otBoolToRabinSim I) x D = 0 :=
  perfectSemiHonestPrivate_otBoolToRabin.semiHonestAdvantage_eq_zero I x D

/-- `otBoolToRabinProtocol` makes exactly two calls to `otSpec Bool`. -/
theorem oracleRounds_otBoolToRabin : (seqBatchOTSchedule 2 Bool).oracleRounds = 2 := rfl

/-! ### Unconditional Non-Vacuity Witnesses -/

/-- The protocols have the coin type `Fin.cases Bool (fun _ => Bool)` of the specification. -/
noncomputable example :
    Protocol 2 (otSpec (Option Bool)) (seqBatchOTSchedule 1 (Option Bool)) (rabinOTSpec.Query ())
        (Fin.cases Bool (fun _ => Bool)) (rabinOTSpec.Answer ()) ×
      Protocol 2 (otSpec Bool) (seqBatchOTSchedule 2 Bool) (rabinOTSpec.Query ())
        (Fin.cases Bool (fun _ => Bool)) (rabinOTSpec.Answer ()) :=
  (otToRabinProtocol, otBoolToRabinProtocol)

/-- Non-vacuity witness 1: one-call reduction, with correctness on the sender bit `true`. -/
example :
    PerfectSemiHonestPrivate otToRabinProtocol (otWorld (Option Bool)) rabinOTFunctionality
        otToRabinSim ∧
      (otToRabinProtocol.evalWith (otWorld (Option Bool)) (Fin.cases true fun _ => ())).map
          Prod.snd = ProbComp.eval (rabinOTFunctionality (Fin.cases true fun _ => ())) ∧
      (seqBatchOTSchedule 1 (Option Bool)).oracleRounds = 1 :=
  ⟨perfectSemiHonestPrivate_otToRabin, map_snd_evalWith_otToRabin _, oracleRounds_otToRabin⟩

/-- Non-vacuity witness 2: two-call reduction, with correctness on the sender bit `false`. -/
example :
    PerfectSemiHonestPrivate otBoolToRabinProtocol (otWorld Bool) rabinOTFunctionality
        otBoolToRabinSim ∧
      (otBoolToRabinProtocol.evalWith (otWorld Bool) (Fin.cases false fun _ => ())).map
          Prod.snd = ProbComp.eval (rabinOTFunctionality (Fin.cases false fun _ => ())) ∧
      (seqBatchOTSchedule 2 Bool).oracleRounds = 2 :=
  ⟨perfectSemiHonestPrivate_otBoolToRabin, map_snd_evalWith_otBoolToRabin _,
    oracleRounds_otBoolToRabin⟩

end PaperLib.InformationTheory.Cryptography.ObliviousTransfer
