/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Computational.DiffieHellman.Order
public import CslibFrontier.Crypto.Computational.NaorReingold
public import CslibFrontier.Crypto.Computational.NaorReingold.Security
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential
public import CslibFrontier.Crypto.Protocols.MPC.Composition
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridGame
public import CslibFrontier.Crypto.Protocols.MPC.DDHOT.Simulators
public import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.DDHProb
public import CslibFrontier.Probability.PMF.Uniform
public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.GMWBridge

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.ZMod.Units

/-!
# Freedman–Ishai–Pinkas–Reingold (2005) Standard-Model Oblivious PRF

Formalizes the Freedman–Ishai–Pinkas–Reingold (TCC 2005, §4.1) semi-honest oblivious pseudorandom
function (OPRF) from the Naor–Reingold (FOCS 1997 / JACM 2004) DDH-based PRF and 1-out-of-2 OT,
with plain-model Naor–Pinkas (SODA 2001) DDH-OT instantiations and reusable OPRF worlds:

1. **Ideal OPRF functionalities** (`oprfSpec`, `batchOPRFSpec`, `seqBatchOPRF`, `multiKeyOPRFSpec`,
   `seqMultiKeyOPRF`): exact zero-error semi-honest privacy across all 4 coalitions.
2. **Unit-exponent Naor–Reingold & FIPR §4.1** (`NRUnitKey`, `nrUnitEval`, `fiprOPRFBatchProtocol`,
   `fiprOPRFSeqOTProtocol`): unconditional correctness and exact zero-error privacy in
   `batchOTWorld L (ZMod q)ˣ` and `otWorld (ZMod q)ˣ`.
3. **Computable bit-decomposition OT bridge** (`encodedBitOTOfGroupOT`, `zmodUnitsToBits`,
   `bitsToZModUnits`, `zmodUnitsOTOfGroupOT`, `fiprOPRFGroupOTProtocol`): reduces `(ZMod q)ˣ`-OT
   to `B` calls to `otSpec G` whenever `q ≤ 2 ^ B` and `g ≠ 0` (zero `Classical.choose`).
4. **Plain-model DDH-OT instantiations** (`fiprOPRFDDHOTProtocol`, `fiprOPRFDDHOTProbProtocol`,
   `advantage_bind_compose_ddhOTProb_refl_le`): fixed-group exact hybrid reduction (`= 0` for
   `I ≠ {1}`, `= (L * B) * ddhAdv` for `I = {1}`) and `PrimeOrderGroupFamily` concrete + asymptotic
   `Negligible` bounds.
5. **Pseudorandomness of `NRUnitKey`** (`advantage_nrUnitFn_nrFn_le`, `advantage_nrUnitFn_le_sum`,
   `DDH.negligible_nrUnitWordGame`): unit restriction incurs TV loss `≤ L / q` for prime `q`,
   yielding concrete prefix-hybrid DDH bounds and asymptotic `IsOraclePPT` PRF security.

## Scope and modeling boundaries

* **Semi-honest two-party security.** All protocol results are in the static semi-honest model of
  `CslibFrontier.Crypto.Protocols.MPC` over all 4 coalitions `I : Finset (Fin 2)`.
* **Key distribution `NRUnitKey`.** Bit-position exponents lie in `(ZMod q)ˣ` so blinding products
  invert unconditionally; `α₀ : ZMod q` is unrestricted. Section 5 bridges to full `ZMod q` keys.
* **Concrete vs. asymptotic plain-model bounds.** Concrete reductions hold for arbitrary
  distinguishers. In `negligible_advantage_fiprOPRFDDHOTProb`, `L B : ℕ → ℕ` grow polynomially
  with `nSec` (`F.order d ≤ 2 ^ B nSec`); because outer `FIPRCoins` draw exact uniform `(ZMod q)ˣ`
  masks (non-dyadic for non-Fermat primes `q`) rather than fair-coin bitstrings, the asymptotic
  corollary takes a uniform `Negligible` DDH-advantage bound rather than strict fair-coin
  `DDHDistinguisher.IsPPT`.

## References

* M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious Pseudorandom
  Functions*, TCC 2005, LNCS 3378, Springer, 2005, pp. 303–324.
* M. Naor and O. Reingold, *Number-theoretic constructions of efficient pseudo-random functions*,
  Journal of the ACM 51(2), 2004, pp. 231–262 (preliminary version in FOCS 1997, pp. 458–467).
* M. Naor and B. Pinkas, *Efficient Oblivious Transfer Protocols*, SODA '01, SIAM, 2001,
  pp. 448–457.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousPRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Composition
open Cslib.Probability Cslib.ProbComp Turing.MultiTapeTM
open PaperLib.InformationTheory.Cryptography.ObliviousTransfer
open scoped ENNReal NNReal Cslib.Probability.PMF

private theorem pmf_bind_congr_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b; simp only [PMF.bind_apply]; refine tsum_congr fun a => ?_
  by_cases ha : p a = 0 <;> [simp [ha]; rw [h a ((PMF.mem_support_iff p a).mpr ha)]]

private theorem pmf_map_const {α β : Type} (p : PMF α) (b : β) :
    p.map (fun _ => b) = PMF.pure b := by
  rw [PMF.map, show PMF.pure ∘ (fun _ : α => b) = fun _ => PMF.pure b from rfl, PMF.bind_const]

/-! ### Section 1: Ideal OPRF Functionalities and Sequential Batch / Multi-Key Reductions -/

/-- Two-party ideal oracle specification for single-query OPRF evaluation. -/
@[expose, reducible] def oprfSpec (K X Y : Type) : MultiOracleSpec where
  Op := Unit; arity _ := 2
  Query _ := Fin.cases K (fun _ => X); Answer _ := Fin.cases Unit (fun _ => Y)

/-- Deterministic outputs of the ideal single-query OPRF functionality for `F : K → X → Y`. -/
@[expose] def oprfAnswer {K X Y : Type} (F : K → X → Y)
    (x : (i : Fin 2) → (oprfSpec K X Y).Query () i) : (i : Fin 2) → (oprfSpec K X Y).Answer () i :=
  Fin.cases (motive := fun i => (oprfSpec K X Y).Answer () i) () (fun _ => F (x 0) (x 1))

/-- Ideal two-party functionality for single-query OPRF evaluation of `F`. -/
@[expose] def oprfFunctionality {K X Y : Type} (F : K → X → Y) :
    Functionality 2 ((oprfSpec K X Y).Query ()) ((oprfSpec K X Y).Answer ()) :=
  Functionality.ofDeterministic (oprfAnswer F)

/-- Ideal memoryless oracle world of `oprfSpec K X Y` realizing `F`. -/
@[expose] def oprfWorld {K X Y : Type} (F : K → X → Y) : MultiOracleWorld (oprfSpec K X Y) :=
  fun _ => oprfFunctionality F

/-- Two-party ideal oracle specification for `t`-batched shared-key OPRF evaluation. -/
@[expose, reducible] def batchOPRFSpec (t : ℕ) (K X Y : Type) : MultiOracleSpec where
  Op := Unit; arity _ := 2
  Query _ := Fin.cases K (fun _ => Fin t → X); Answer _ := Fin.cases Unit (fun _ => Fin t → Y)

/-- Deterministic outputs of the ideal `t`-batched shared-key OPRF functionality. -/
@[expose] def batchOPRFAnswer {t : ℕ} {K X Y : Type} (F : K → X → Y)
    (x : (i : Fin 2) → (batchOPRFSpec t K X Y).Query () i) :
    (i : Fin 2) → (batchOPRFSpec t K X Y).Answer () i :=
  Fin.cases (motive := fun i => (batchOPRFSpec t K X Y).Answer () i) () (fun _ j => F (x 0) (x 1 j))

/-- Ideal two-party functionality for `t`-batched shared-key OPRF evaluation. -/
@[expose] def batchOPRFFunctionality {t : ℕ} {K X Y : Type} (F : K → X → Y) :
    Functionality 2 ((batchOPRFSpec t K X Y).Query ()) ((batchOPRFSpec t K X Y).Answer ()) :=
  Functionality.ofDeterministic (batchOPRFAnswer (t := t) F)

/-- Ideal memoryless oracle world of `batchOPRFSpec t K X Y` realizing `F`. -/
@[expose] def batchOPRFWorld {t : ℕ} {K X Y : Type} (F : K → X → Y) :
    MultiOracleWorld (batchOPRFSpec t K X Y) := fun _ => batchOPRFFunctionality F

/-- Two-party ideal oracle specification for `n`-instance independent-key OPRF evaluation. -/
@[expose, reducible] def multiKeyOPRFSpec (n : ℕ) (K X Y : Type) : MultiOracleSpec where
  Op := Unit; arity _ := 2
  Query _ := Fin.cases (Fin n → K) (fun _ => Fin n → X)
  Answer _ := Fin.cases Unit (fun _ => Fin n → Y)

/-- Deterministic outputs of the ideal `n`-instance independent-key OPRF functionality. -/
@[expose] def multiKeyOPRFAnswer {n : ℕ} {K X Y : Type} (F : K → X → Y)
    (x : (i : Fin 2) → (multiKeyOPRFSpec n K X Y).Query () i) :
    (i : Fin 2) → (multiKeyOPRFSpec n K X Y).Answer () i :=
  Fin.cases (motive := fun i => (multiKeyOPRFSpec n K X Y).Answer () i) ()
    (fun _ j => F (x 0 j) (x 1 j))

/-- Ideal two-party functionality for `n`-instance independent-key OPRF evaluation. -/
@[expose] def multiKeyOPRFFunctionality {n : ℕ} {K X Y : Type} (F : K → X → Y) :
    Functionality 2 ((multiKeyOPRFSpec n K X Y).Query ())
      ((multiKeyOPRFSpec n K X Y).Answer ()) :=
  Functionality.ofDeterministic (multiKeyOPRFAnswer (n := n) F)

/-- Ideal memoryless oracle world of `multiKeyOPRFSpec n K X Y` realizing `F`. -/
@[expose] def multiKeyOPRFWorld {n : ℕ} {K X Y : Type} (F : K → X → Y) :
    MultiOracleWorld (multiKeyOPRFSpec n K X Y) := fun _ => multiKeyOPRFFunctionality F

/-- Schedule of `t` sequential single-query OPRF oracle calls between party `0` and party `1`. -/
abbrev seqOPRFSchedule (t : ℕ) (K X Y : Type) : Schedule 2 (oprfSpec K X Y) :=
  List.replicate t (.oracle () (Function.Embedding.refl (Fin 2)))

/-- `t` sequential single-query OPRF steps driven by `query` and finalized by `output`. -/
@[expose] def seqOPRFSteps {K X Y : Type} {Out : Fin 2 → Type} : (t : ℕ) → {State : Fin 2 → Type} →
    (Fin t → (s : Fin 2) → State s → (oprfSpec K X Y).Query () s) →
    ((s : Fin 2) → State s → (Fin t → (oprfSpec K X Y).Answer () s) → Out s) →
    Steps State Out (seqOPRFSchedule t K X Y)
  | 0, _, _, output => .done fun s st => output s st Fin.elim0
  | t + 1, _, query, output =>
    Steps.oracle (spec := oprfSpec K X Y) (op := ()) (parties := Function.Embedding.refl (Fin 2))
      (fun s st => query 0 s st)
      (seqOPRFSteps t (fun j s st => query j.succ s st.1)
        fun s st ans => output s st.1 (Fin.cons (st.2 s rfl) ans))

/-- Received transcript of party `i` along `seqOPRFSchedule t K X Y`. -/
@[expose] def seqOPRFReceived {K X Y : Type} : (t : ℕ) → (i : Fin 2) →
    (Fin t → (oprfSpec K X Y).Answer () i) → (seqOPRFSchedule t K X Y).Received i
  | 0, _, _ => ()
  | t + 1, i, ans =>
    (fun s hs => (show s = i from hs) ▸ ans 0, seqOPRFReceived t i fun j => ans j.succ)

private theorem evalWith_seqOPRFSteps {K X Y : Type} {Out : Fin 2 → Type} (F : K → X → Y)
    (t : ℕ) {State : Fin 2 → Type}
    (query : Fin t → (s : Fin 2) → State s → (oprfSpec K X Y).Query () s)
    (output : (s : Fin 2) → State s → (Fin t → (oprfSpec K X Y).Answer () s) → Out s)
    (st : (i : Fin 2) → State i) :
    (seqOPRFSteps t query output).evalWith (oprfWorld F) st =
      PMF.pure fun i => seqOPRFReceived t i fun j =>
        oprfAnswer F (fun s => query j s (st s)) i := by
  induction t generalizing State with
  | zero => rfl
  | succ t ih =>
    rw [seqOPRFSteps, Steps.evalWith_oracle]
    simp only [oprfWorld, oprfFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure,
      PMF.pure_bind, ih, PMF.pure_map]
    refine congrArg PMF.pure (funext fun i => Prod.ext (funext fun s => funext fun hs => ?_) rfl)
    subst hs; rfl

private theorem outputAt_seqOPRFSteps {K X Y : Type} {Out : Fin 2 → Type}
    (t : ℕ) {State : Fin 2 → Type}
    (query : Fin t → (s : Fin 2) → State s → (oprfSpec K X Y).Query () s)
    (output : (s : Fin 2) → State s → (Fin t → (oprfSpec K X Y).Answer () s) → Out s)
    (i : Fin 2) (st : State i) (ans : Fin t → (oprfSpec K X Y).Answer () i) :
    (seqOPRFSteps t query output).outputAt i st (seqOPRFReceived t i ans) = output i st ans := by
  induction t generalizing State with
  | zero => exact congrArg (output i st) (funext fun j => j.elim0)
  | succ t ih =>
    rw [seqOPRFSteps, seqOPRFReceived, Steps.outputAt, ih]
    exact congrArg (output i st) (Fin.cons_self_tail ans)

/-- Assemble a `t`-vector OPRF answer from `t` single-query answers. -/
@[expose] def oprfVecAnswerOfRounds {t : ℕ} {K X Y : Type} (s : Fin 2) :
    (Fin t → (oprfSpec K X Y).Answer () s) → (batchOPRFSpec t K X Y).Answer () s :=
  Fin.cases (motive := fun s => (Fin t → (oprfSpec K X Y).Answer () s) →
      (batchOPRFSpec t K X Y).Answer () s) (fun _ => ()) (fun _ ans => ans) s

/-- Unpack per-round `oprfSpec` answers from a `t`-vector OPRF output. -/
@[expose] def oprfVecRoundAnswers {t : ℕ} {K X Y : Type} (s : Fin 2) :
    (batchOPRFSpec t K X Y).Answer () s → Fin t → (oprfSpec K X Y).Answer () s :=
  Fin.cases (motive := fun s => (batchOPRFSpec t K X Y).Answer () s →
      Fin t → (oprfSpec K X Y).Answer () s) (fun _ _ => ()) (fun _ y => y) s

private theorem evalWith_seqOPRFVec {t : ℕ} {K X Y : Type} {In : Fin 2 → Type} (F : K → X → Y)
    (query : Fin t → (s : Fin 2) → In s × Unit → (oprfSpec K X Y).Query () s)
    (ans : ((i : Fin 2) → In i) → (i : Fin 2) → (batchOPRFSpec t K X Y).Answer () i)
    (hq : ∀ x i, (fun j => oprfAnswer F (fun s => query j s (x s, ())) i) =
      oprfVecRoundAnswers i (ans x i)) (x : (i : Fin 2) → In i) :
    ({ sampleCoins := fun _ => pure (),
       steps := seqOPRFSteps t query (fun s _ a => oprfVecAnswerOfRounds s a) :
       Protocol 2 (oprfSpec K X Y) (seqOPRFSchedule t K X Y) In (fun _ => Unit)
         ((batchOPRFSpec t K X Y).Answer ()) }).evalWith (oprfWorld F) x =
      PMF.pure
        (fun i => ⟨x i, (), seqOPRFReceived t i (oprfVecRoundAnswers i (ans x i))⟩, ans x) := by
  rw [Protocol.evalWith_eq]
  refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const _ _)
  simp only [evalWith_seqOPRFSteps, PMF.pure_map, hq]
  exact congrArg PMF.pure (Prod.ext rfl (funext fun i =>
    (outputAt_seqOPRFSteps t _ _ i _ _).trans (by induction i using Fin.cases <;> rfl)))

/-- Realize `t`-batched shared-key OPRF by `t` sequential calls to `oprfSpec K X Y`. -/
@[expose] def seqBatchOPRF (t : ℕ) (K X Y : Type) :
    Protocol 2 (oprfSpec K X Y) (seqOPRFSchedule t K X Y) ((batchOPRFSpec t K X Y).Query ())
      (fun _ => Unit) ((batchOPRFSpec t K X Y).Answer ()) where
  sampleCoins _ := pure ()
  steps := seqOPRFSteps t (fun j s => Fin.cases (motive := fun s =>
      (batchOPRFSpec t K X Y).Query () s × Unit → (oprfSpec K X Y).Query () s)
      (fun st => st.1) (fun _ st => st.1 j) s) (fun s _ ans => oprfVecAnswerOfRounds s ans)

/-- Exact all-coalition simulator for `seqBatchOPRF`. -/
@[expose] def seqBatchOPRFSim (t : ℕ) (K X Y : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqOPRFSchedule t K X Y) ((batchOPRFSpec t K X Y).Query ())
      (fun _ => Unit) ((batchOPRFSpec t K X Y).Answer ()) I :=
  fun x y => pure fun i => ⟨x i, (), seqOPRFReceived t i.1 (oprfVecRoundAnswers i.1 (y i))⟩

/-- Exact execution law of `seqBatchOPRF t K X Y` in `oprfWorld F`. -/
theorem evalWith_seqBatchOPRF (t : ℕ) {K X Y : Type} (F : K → X → Y)
    (x : (i : Fin 2) → (batchOPRFSpec t K X Y).Query () i) :
    (seqBatchOPRF t K X Y).evalWith (oprfWorld F) x =
      PMF.pure (fun i => ⟨x i, (), seqOPRFReceived t i
        (oprfVecRoundAnswers i (batchOPRFAnswer (t := t) F x i))⟩, batchOPRFAnswer (t := t) F x) :=
  evalWith_seqOPRFVec F _ (batchOPRFAnswer F)
    (fun _ i => by induction i using Fin.cases with | zero => rfl | succ i => fin_cases i; rfl) x

/-- **Exact zero-error semi-honest privacy of `seqBatchOPRF`** in `oprfWorld F` (all coalitions). -/
theorem perfectSemiHonestPrivate_seqBatchOPRF (t : ℕ) {K X Y : Type} (F : K → X → Y) :
    PerfectSemiHonestPrivate (seqBatchOPRF t K X Y) (oprfWorld F)
      (batchOPRFFunctionality (t := t) F) (seqBatchOPRFSim t K X Y) := by
  intro I x; rw [eval_idealJoint, Protocol.realJoint, evalWith_seqBatchOPRF]
  simp [batchOPRFFunctionality, Functionality.ofDeterministic, seqBatchOPRFSim, PMF.pure_map]; rfl

/-- Realize `n`-instance independent-key OPRF by `n` sequential calls to `oprfSpec K X Y`. -/
@[expose] def seqMultiKeyOPRF (n : ℕ) (K X Y : Type) :
    Protocol 2 (oprfSpec K X Y) (seqOPRFSchedule n K X Y) ((multiKeyOPRFSpec n K X Y).Query ())
      (fun _ => Unit) ((multiKeyOPRFSpec n K X Y).Answer ()) where
  sampleCoins _ := pure ()
  steps := seqOPRFSteps n (fun j s => Fin.cases (motive := fun s =>
      (multiKeyOPRFSpec n K X Y).Query () s × Unit → (oprfSpec K X Y).Query () s)
      (fun st => st.1 j) (fun _ st => st.1 j) s) (fun s _ ans => oprfVecAnswerOfRounds s ans)

/-- Exact all-coalition simulator for `seqMultiKeyOPRF`. -/
@[expose] def seqMultiKeyOPRFSim (n : ℕ) (K X Y : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqOPRFSchedule n K X Y) ((multiKeyOPRFSpec n K X Y).Query ())
      (fun _ => Unit) ((multiKeyOPRFSpec n K X Y).Answer ()) I :=
  fun x y => pure fun i => ⟨x i, (), seqOPRFReceived n i.1 (oprfVecRoundAnswers i.1 (y i))⟩

/-- Exact execution law of `seqMultiKeyOPRF n K X Y` in `oprfWorld F`. -/
theorem evalWith_seqMultiKeyOPRF (n : ℕ) {K X Y : Type} (F : K → X → Y)
    (x : (i : Fin 2) → (multiKeyOPRFSpec n K X Y).Query () i) :
    (seqMultiKeyOPRF n K X Y).evalWith (oprfWorld F) x =
      PMF.pure (fun i => ⟨x i, (), seqOPRFReceived n i
        (oprfVecRoundAnswers i (multiKeyOPRFAnswer (n := n) F x i))⟩,
        multiKeyOPRFAnswer (n := n) F x) :=
  evalWith_seqOPRFVec F _ (multiKeyOPRFAnswer F)
    (fun _ i => by induction i using Fin.cases with | zero => rfl | succ i => fin_cases i; rfl) x

/-- **Exact zero-error semi-honest privacy of `seqMultiKeyOPRF`** in `oprfWorld F`. -/
theorem perfectSemiHonestPrivate_seqMultiKeyOPRF (n : ℕ) {K X Y : Type} (F : K → X → Y) :
    PerfectSemiHonestPrivate (seqMultiKeyOPRF n K X Y) (oprfWorld F)
      (multiKeyOPRFFunctionality (n := n) F) (seqMultiKeyOPRFSim n K X Y) := by
  intro I x; rw [eval_idealJoint, Protocol.realJoint, evalWith_seqMultiKeyOPRF]
  simp [multiKeyOPRFFunctionality, Functionality.ofDeterministic, seqMultiKeyOPRFSim, PMF.pure_map]
  rfl

/-! ### Section 2: Unit-Exponent Naor–Reingold Key Space and FIPR (2005) §4.1 Protocol -/

/-- Unit-exponent Naor–Reingold key space `ZMod q × (Fin L → (ZMod q)ˣ)` used by FIPR (2005) §4.1.
-/
abbrev NRUnitKey (q L : ℕ) : Type := ZMod q × (Fin L → (ZMod q)ˣ)

/-- Unit-exponent Naor–Reingold exponent product `k.1 * ∏ i, if x i then (k.2 i : ZMod q) else 1`.
-/
@[expose] def nrUnitExp {q L : ℕ} (k : NRUnitKey q L) (x : BitString L) : ZMod q :=
  k.1 * ∏ i : Fin L, if x i then (k.2 i : ZMod q) else 1

/-- Unit-exponent Naor–Reingold evaluation `nrUnitExp k x • g`. -/
@[expose] def nrUnitEval {G : Type} [AddCommGroup G] {q L : ℕ} [Module (ZMod q) G]
    (g : G) (k : NRUnitKey q L) (x : BitString L) : G := nrUnitExp k x • g

/-- `nrUnitEval` agrees definitionally with `PrimeOrderGroupFamily.naorReingoldEval`. -/
theorem nrUnitEval_eq_naorReingoldEval (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    (k : NRUnitKey (F.order d) L) (x : BitString L) :
    nrUnitEval (F.generator d) k x =
      F.naorReingoldEval d k.1 (fun i => (k.2 i : ZMod (F.order d))) x := rfl

/-- Schedule of FIPR (2005) §4.1 in the `batchOTSpec L (ZMod q)ˣ`-hybrid model. -/
abbrev fiprBatchOTSchedule (G : Type) (q L : ℕ) : Schedule 2 (batchOTSpec L (ZMod q)ˣ) :=
  [.oracle () (Function.Embedding.refl (Fin 2)), .message 0 1 G]

/-- Private coin types of FIPR (2005) §4.1: sender draws `r : Fin L → (ZMod q)ˣ`, receiver `()`. -/
abbrev FIPRCoins (q L : ℕ) : Fin 2 → Type
  | ⟨0, _⟩ => Fin L → (ZMod q)ˣ | ⟨1, _⟩ => Unit

/-- Pack sender blinding coins `r` and empty receiver coins into `(i : Fin 2) → FIPRCoins q L i`.
-/
@[expose] def fiprCoinsOf {q L : ℕ} (r : Fin L → (ZMod q)ˣ) : (i : Fin 2) → FIPRCoins q L i
  | ⟨0, _⟩ => r | ⟨1, _⟩ => ()

/-- Blinding product `(∏ j, z j : (ZMod q)ˣ)` as a scalar in `ZMod q`. -/
@[expose] def unitsProdScalar {q L : ℕ} (z : Fin L → (ZMod q)ˣ) : ZMod q :=
  ((∏ j : Fin L, z j : (ZMod q)ˣ) : ZMod q)

/-- Inverse blinding product `((∏ j, z j)⁻¹ : (ZMod q)ˣ)` as a scalar in `ZMod q`. -/
@[expose] def unitsProdInvScalar {q L : ℕ} (z : Fin L → (ZMod q)ˣ) : ZMod q :=
  (((∏ j : Fin L, z j)⁻¹ : (ZMod q)ˣ) : ZMod q)

/-- Masked receiver OT values `z j = r j * (if x j then k.2 j else 1)` in `(ZMod q)ˣ`. -/
@[expose] def fiprMaskedUnits {q L : ℕ} (k : NRUnitKey q L) (r : Fin L → (ZMod q)ˣ)
    (x : BitString L) : Fin L → (ZMod q)ˣ := fun j => if x j then r j * k.2 j else r j

/-- Sender's round-2 group element `(k.1 * (∏ j, r j)⁻¹) • g`. -/
@[expose] def fiprSenderMsg {G : Type} [AddCommGroup G] {q L : ℕ} [Module (ZMod q) G]
    (g : G) (k : NRUnitKey q L) (r : Fin L → (ZMod q)ˣ) : G := (k.1 * unitsProdInvScalar r) • g

/-- Received transcript of party `i` along `fiprBatchOTSchedule G q L`. -/
@[expose] def fiprReceived {G : Type} {q L : ℕ} (z : Fin L → (ZMod q)ˣ) (h : G) (i : Fin 2) :
    (fiprBatchOTSchedule G q L).Received i :=
  (Round.deliverOracle (spec := batchOTSpec L (ZMod q)ˣ) (op := ()) (Function.Embedding.refl _)
      (Fin.cases (motive := (batchOTSpec L (ZMod q)ˣ).Answer ()) () (fun _ => z)) i,
    (Round.deliverMessage (spec := batchOTSpec L (ZMod q)ˣ) (sender := 0) (receiver := 1) h i, ()))

private theorem fipr_prod_masked {q L : ℕ} (k : NRUnitKey q L) (r : Fin L → (ZMod q)ˣ)
    (x : BitString L) : (∏ j : Fin L, fiprMaskedUnits k r x j) =
      (∏ j : Fin L, r j) * ∏ j : Fin L, if x j then k.2 j else 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by cases hx : x j <;> simp [fiprMaskedUnits, hx]

private theorem fipr_prod_key_val {q L : ℕ} (k : NRUnitKey q L) (x : BitString L) :
    (((∏ j : Fin L, if x j then k.2 j else 1 : (ZMod q)ˣ) : ZMod q)) =
      ∏ i : Fin L, if x i then (k.2 i : ZMod q) else 1 := by
  change (Units.coeHom (ZMod q)) (∏ j : Fin L, if x j then k.2 j else 1) = _
  rw [map_prod]; exact Finset.prod_congr rfl fun j _ => by cases x j <;> simp

private theorem fipr_correctness_scalar {q L : ℕ} (k : NRUnitKey q L) (r : Fin L → (ZMod q)ˣ)
    (x : BitString L) :
    unitsProdScalar (fiprMaskedUnits k r x) * (k.1 * unitsProdInvScalar r) = nrUnitExp k x := by
  unfold unitsProdScalar unitsProdInvScalar nrUnitExp
  have hprod : (∏ j : Fin L, fiprMaskedUnits k r x j) * (∏ j : Fin L, r j)⁻¹ =
      ∏ j : Fin L, if x j then k.2 j else 1 := by
    rw [fipr_prod_masked, mul_right_comm, mul_inv_cancel, one_mul]
  rw [← fipr_prod_key_val, ← hprod, Units.val_mul]; ring

private theorem fipr_senderMsg_eq_inv_smul_eval {G : Type} [AddCommGroup G] {q L : ℕ}
    [Module (ZMod q) G] (g : G) (k : NRUnitKey q L) (r : Fin L → (ZMod q)ˣ) (x : BitString L) :
    fiprSenderMsg g k r = unitsProdInvScalar (fiprMaskedUnits k r x) • nrUnitEval g k x := by
  unfold fiprSenderMsg nrUnitEval unitsProdInvScalar nrUnitExp
  rw [smul_smul, ← fipr_prod_key_val]; congr 1
  have hprod : (∏ j : Fin L, fiprMaskedUnits k r x j)⁻¹ *
      (∏ j : Fin L, if x j then k.2 j else 1) = (∏ j : Fin L, r j)⁻¹ := by
    rw [fipr_prod_masked, mul_inv_rev, mul_comm (∏ j : Fin L, if x j then k.2 j else 1)⁻¹,
      mul_assoc, inv_mul_cancel, mul_one]
  rw [← hprod, Units.val_mul]; ring

section FIPRProtocol

variable {G : Type} [AddCommGroup G] (g : G) (q L : ℕ) [NeZero q] [Module (ZMod q) G]

/-- **FIPR (2005) §4.1 OPRF protocol** in the `batchOTSpec L (ZMod q)ˣ`-hybrid model. -/
@[expose] noncomputable def fiprOPRFBatchProtocol :
    Protocol 2 (batchOTSpec L (ZMod q)ˣ) (fiprBatchOTSchedule G q L)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Query ()) (FIPRCoins q L)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Answer ()) where
  sampleCoins := fun i => match i with
    | ⟨0, _⟩ => ProbComp.uniform (Fin L → (ZMod q)ˣ)
    | ⟨1, _⟩ => pure ()
  steps :=
    Steps.oracle (spec := batchOTSpec L (ZMod q)ˣ) (op := ())
      (parties := Function.Embedding.refl (Fin 2))
      (fun s => match s with
        | ⟨0, _⟩ => fun st j b => if b then st.2 j * st.1.2 j else st.2 j
        | ⟨1, _⟩ => fun st => st.1)
      (Steps.message (sender := (0 : Fin 2)) (receiver := (1 : Fin 2)) (Msg := G)
        (fun st => fiprSenderMsg g st.1.1 st.1.2)
        (Steps.done fun i => match i with
          | ⟨0, _⟩ => fun _ => ()
          | ⟨1, _⟩ => fun st => unitsProdScalar (st.1.2 1 rfl) • st.2 rfl))

/-- Exact execution law and unconditional correctness of `fiprOPRFBatchProtocol` in
`batchOTWorld L (ZMod q)ˣ` (no primality or nonzero-key assumptions). -/
theorem evalWith_fiprOPRFBatch
    (x : (i : Fin 2) → (oprfSpec (NRUnitKey q L) (BitString L) G).Query () i) :
    (fiprOPRFBatchProtocol g q L).evalWith (batchOTWorld L (ZMod q)ˣ) x =
      (PMF.uniformOfFintype (Fin L → (ZMod q)ˣ)).map fun r =>
        (fun i => ⟨x i, fiprCoinsOf r i,
            fiprReceived (fiprMaskedUnits (x 0) r (x 1)) (fiprSenderMsg g (x 0) r) i⟩,
          oprfAnswer (nrUnitEval g) x) := by
  have hfin : ∀ i : Fin 2, Finite (FIPRCoins q L i) := fun i => by
    fin_cases i
    · change Finite (Fin L → (ZMod q)ˣ); infer_instance
    · change Finite Unit; infer_instance
  rw [Protocol.evalWith_eq]
  have hpi : ProbComp.eval (OracleComp.pi (fiprOPRFBatchProtocol g q L).sampleCoins) =
      (PMF.uniformOfFintype (Fin L → (ZMod q)ˣ)).map fiprCoinsOf := by
    ext c
    have hc : c = fiprCoinsOf (c 0) := by
      funext i; fin_cases i
      · rfl
      · cases c 1; rfl
    rw [ProbComp.eval_pi, PMF.pi_apply, Fin.prod_univ_two, PMF.map_apply]
    change (ProbComp.eval (ProbComp.uniform (Fin L → (ZMod q)ˣ))) (c 0) *
        (ProbComp.eval (pure () : ProbComp Unit)) (c 1) = _
    have hc1 : c 1 = () := by cases c 1; rfl
    rw [ProbComp.eval_uniform, ProbComp.eval_pure, hc1, PMF.pure_apply, ite_eq_left rfl, mul_one,
      tsum_eq_single (c 0)]
    · rw [ite_eq_left hc]
    · intro r hr; exact ite_eq_right fun h => hr (congrFun h 0).symm
  rw [hpi, PMF.bind_map, PMF.map]
  congr 1; funext r
  have hsteps : (fiprOPRFBatchProtocol g q L).steps.evalWith (batchOTWorld L (ZMod q)ˣ)
        (fun i => (x i, fiprCoinsOf r i)) =
      PMF.pure (fiprReceived (fiprMaskedUnits (x 0) r (x 1)) (fiprSenderMsg g (x 0) r)) := by
    dsimp only [fiprOPRFBatchProtocol]
    rw [Steps.evalWith_oracle]
    simp only [batchOTWorld, ProbComp.eval_pure, PMF.pure_bind, Steps.evalWith_message,
      Steps.evalWith_done, PMF.pure_map]
    refine congrArg PMF.pure (funext fun i =>
      Prod.ext (Round.received_oracle_ext fun s _ => by fin_cases s <;> rfl) rfl)
  dsimp only [Function.comp_def]; rw [hsteps, PMF.pure_map]
  congr 1; refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i
  · rfl
  · change unitsProdScalar (fiprMaskedUnits (x 0) r (x 1)) •
        (((x 0).1 * unitsProdInvScalar r) • g) = nrUnitExp (x 0) (x 1) • g
    rw [smul_smul]; exact congrArg (· • g) (fipr_correctness_scalar (x 0) r (x 1))

/-- Exact all-coalition simulator for `fiprOPRFBatchProtocol` covering all four coalitions. -/
@[expose] noncomputable def fiprOPRFBatchSim (I : Finset (Fin 2)) :
    CoalitionSimulator (fiprBatchOTSchedule G q L)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Query ()) (FIPRCoins q L)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Answer ()) I :=
  if h1 : I = {1} then
    h1 ▸ fun xI yI => ProbComp.uniform (Fin L → (ZMod q)ˣ) >>= fun z =>
      let y : G := yI ⟨1, by simp⟩
      pure fun i => ⟨xI i, fiprCoinsOf z i.1, fiprReceived z (unitsProdInvScalar z • y) i.1⟩
  else if h0 : I = {0} then
    h0 ▸ fun xI _ => ProbComp.uniform (Fin L → (ZMod q)ˣ) >>= fun r =>
      pure fun i => ⟨xI i, fiprCoinsOf r i.1, fiprReceived (fun _ => 1) 0 i.1⟩
  else if hu : I = Finset.univ then
    hu ▸ fun xI _ => ProbComp.uniform (Fin L → (ZMod q)ˣ) >>= fun r =>
      let k := xI ⟨0, Finset.mem_univ _⟩; let xv := xI ⟨1, Finset.mem_univ _⟩
      pure fun i => ⟨xI i, fiprCoinsOf r i.1,
        fiprReceived (fiprMaskedUnits k r xv) (fiprSenderMsg g k r) i.1⟩
  else
    (fin2_eq_empty_of_ne h1 h0 hu) ▸ fun _ _ => pure fun i => nomatch i.2

/-- **Exact zero-error semi-honest privacy of `fiprOPRFBatchProtocol`** in
`batchOTWorld L (ZMod q)ˣ` for all four coalitions `I : Finset (Fin 2)` (FIPR 2005, §4.1). -/
theorem perfectSemiHonestPrivate_fiprOPRFBatch :
    PerfectSemiHonestPrivate (fiprOPRFBatchProtocol g q L)
      (batchOTWorld L (ZMod q)ˣ) (oprfFunctionality (nrUnitEval g))
      (fiprOPRFBatchSim g q L) := by
  intro I x
  rcases fin2_subset_cases I with rfl | rfl | rfl | rfl
  · rw [eval_idealJoint, Protocol.realJoint, evalWith_fiprOPRFBatch]
    dsimp only [oprfFunctionality, Functionality.ofDeterministic, fiprOPRFBatchSim]
    rw [dite_eq_right (by decide : (∅ : Finset (Fin 2)) ≠ {1}),
      dite_eq_right (by decide : (∅ : Finset (Fin 2)) ≠ {0}),
      dite_eq_right (by decide : (∅ : Finset (Fin 2)) ≠ Finset.univ)]
    simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, PMF.map_comp]
    symm
    have hconst : (Prod.map (∅ : Finset (Fin 2)).restrict id ∘ fun r =>
        (fun i => (⟨x i, fiprCoinsOf r i,
          fiprReceived (fiprMaskedUnits (x 0) r (x 1)) (fiprSenderMsg g (x 0) r) i⟩ :
          PartyView _ _ _ i), oprfAnswer (nrUnitEval g) x)) =
        fun _ => ((fun i : (∅ : Finset (Fin 2)) => nomatch i.2), oprfAnswer (nrUnitEval g) x) :=
      funext fun _ => Prod.ext (funext fun i => nomatch i.2) rfl
    rw [hconst, pmf_map_const]
  · rw [eval_idealJoint, Protocol.realJoint, evalWith_fiprOPRFBatch]
    dsimp only [oprfFunctionality, Functionality.ofDeterministic, fiprOPRFBatchSim]
    rw [dite_eq_right (by decide : ({0} : Finset (Fin 2)) ≠ {1}), dite_eq_left rfl]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_bind, PMF.map, Function.comp_def]
    congr 1; funext r; congr 1; apply Prod.ext
    · funext ⟨i, hi⟩
      have hi0 : i = 0 := Finset.mem_singleton.mp hi; subst hi0
      refine PartyView.ext rfl rfl (Prod.ext (Round.received_oracle_ext fun s hs => ?_)
        (Prod.ext (Round.received_message_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _) rfl))
      fin_cases s
      · rfl
      · simp at hs
    · rfl
  · rw [eval_idealJoint, Protocol.realJoint, evalWith_fiprOPRFBatch]
    dsimp only [oprfFunctionality, Functionality.ofDeterministic, fiprOPRFBatchSim]
    rw [dite_eq_left rfl]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_bind, PMF.map, Function.comp_def]
    symm
    relabel_uniform (fun r : Fin L → (ZMod q)ˣ => fiprMaskedUnits (x 0) r (x 1)) with z
    · intro r₁ r₂ h; funext j; have hj := congrFun h j
      cases hx : x 1 j <;> simp only [fiprMaskedUnits, hx, ↓reduceIte, Bool.false_eq_true] at hj
      · exact hj
      · exact mul_right_cancel hj
    · congr 1; apply Prod.ext
      · funext ⟨i, hi⟩
        have hi1 : i = 1 := Finset.mem_singleton.mp hi; subst hi1
        refine PartyView.ext rfl rfl ?_
        change fiprReceived (fiprMaskedUnits (x 0) z (x 1)) (fiprSenderMsg g (x 0) z) 1 =
          fiprReceived (fiprMaskedUnits (x 0) z (x 1))
            (unitsProdInvScalar (fiprMaskedUnits (x 0) z (x 1)) • nrUnitEval g (x 0) (x 1)) 1
        rw [fipr_senderMsg_eq_inv_smul_eval g (x 0) z (x 1)]
      · rfl
  · rw [eval_idealJoint, Protocol.realJoint, evalWith_fiprOPRFBatch]
    dsimp only [oprfFunctionality, Functionality.ofDeterministic, fiprOPRFBatchSim]
    rw [dite_eq_right (by decide : (Finset.univ : Finset (Fin 2)) ≠ {1}),
      dite_eq_right (by decide : (Finset.univ : Finset (Fin 2)) ≠ {0}), dite_eq_left rfl]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_bind, PMF.map, Function.comp_def]
    rfl

/-- FIPR (2005) §4.1 OPRF protocol in the single-transfer `otSpec (ZMod q)ˣ`-hybrid model. -/
@[expose] noncomputable def fiprOPRFSeqOTProtocol :=
  (fiprOPRFBatchProtocol g q L).compose (fun _ => seqBatchOT L (ZMod q)ˣ)

/-- All-coalition simulator for `fiprOPRFSeqOTProtocol`. -/
@[expose] noncomputable def fiprOPRFSeqOTSim (I : Finset (Fin 2)) :=
  composeSim (fiprOPRFBatchProtocol g q L) (fiprOPRFBatchSim g q L I)
    (fun _ => seqBatchOTSim L (ZMod q)ˣ)

/-- **Exact zero-error semi-honest privacy of `fiprOPRFSeqOTProtocol`** in `otWorld (ZMod q)ˣ`. -/
theorem perfectSemiHonestPrivate_fiprOPRFSeqOT :
    PerfectSemiHonestPrivate (fiprOPRFSeqOTProtocol g q L)
      (otWorld (ZMod q)ˣ) (oprfFunctionality (nrUnitEval g)) (fiprOPRFSeqOTSim g q L) :=
  (perfectSemiHonestPrivate_fiprOPRFBatch g q L).compose
    (fun _ => perfectSemiHonestPrivate_seqBatchOT L (ZMod q)ˣ)

end FIPRProtocol

/-! ### Section 3: Computable Bit-Decomposition OT Bridge `(ZMod q)ˣ`-OT → `otSpec G` -/

/-- Query map for `encodedBitOTOfGroupOT`. -/
@[expose] def encodedBitOTQuery {G M : Type} [Zero G] (g : G) {B : ℕ} (enc : M → BitString B)
    (j : Fin B) (s : Fin 2) : OTIn M s × Unit → OTIn G s :=
  Fin.cases (motive := fun s => OTIn M s × Unit → OTIn G s)
    (fun st => (bitToGroup g (enc st.1.1 j), bitToGroup g (enc st.1.2 j))) (fun _ st => st.1) s

/-- Output map for `encodedBitOTOfGroupOT`. -/
@[expose] def encodedBitOTOutput {G M : Type} [DecidableEq G] (g : G) {B : ℕ}
    (dec : BitString B → M) (s : Fin 2) : OTIn M s × Unit → (Fin B → OTOut G s) → OTOut M s :=
  Fin.cases (motive := fun s => OTIn M s × Unit → (Fin B → OTOut G s) → OTOut M s)
    (fun _ _ => ()) (fun _ _ ans => dec fun j => groupToBit g (ans j)) s

/-- Per-round `otSpec G` answer of party `i` corresponding to ideal `OTOut M i` value `y`. -/
@[expose] def encodedBitOTRoundAns {G M : Type} [Zero G] (g : G) {B : ℕ} (enc : M → BitString B)
    (i : Fin 2) (y : OTOut M i) (j : Fin B) : OTOut G i :=
  Fin.cases (motive := fun i => OTOut M i → OTOut G i)
    (fun _ => ()) (fun _ m => (bitToGroup g (enc m j) : G)) i y

/-- Realize `otFunctionality M` from `B` calls to `otSpec G` via split bit encoding
`(enc, dec)`. -/
@[expose] def encodedBitOTOfGroupOT {G M : Type} [Zero G] [DecidableEq G] (g : G) (B : ℕ)
    (enc : M → BitString B) (dec : BitString B → M) :
    Protocol 2 (otSpec G) (seqBatchOTSchedule B G) (OTIn M) (fun _ => Unit) (OTOut M) where
  sampleCoins _ := pure ()
  steps := seqOTSteps B (encodedBitOTQuery g enc) (encodedBitOTOutput g dec)

/-- Exact all-coalition simulator for `encodedBitOTOfGroupOT`. -/
@[expose] def encodedBitOTOfGroupOTSim {G M : Type} [Zero G] (g : G) (B : ℕ)
    (enc : M → BitString B) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule B G) (OTIn M) (fun _ => Unit) (OTOut M) I :=
  fun xI yI => pure fun i => ⟨xI i, (), seqOTReceived B i.1 (encodedBitOTRoundAns g enc i.1 (yI i))⟩

/-- Exact execution law of `encodedBitOTOfGroupOT` in `otWorld G`. -/
theorem evalWith_encodedBitOTOfGroupOT {G M : Type} [Zero G] [DecidableEq G] {g : G} (hg : g ≠ 0)
    (B : ℕ) (enc : M → BitString B) (dec : BitString B → M) (hinv : Function.LeftInverse dec enc)
    (x : (i : Fin 2) → OTIn M i) :
    (encodedBitOTOfGroupOT g B enc dec).evalWith (otWorld G) x =
      PMF.pure (fun i => ⟨x i, (), seqOTReceived B i
        (encodedBitOTRoundAns g enc i (otOutputs x i))⟩, otOutputs x) := by
  have hq : ∀ i j, otOutputs (fun s => encodedBitOTQuery g enc j s (x s, ())) i =
      encodedBitOTRoundAns g enc i (otOutputs x i) j := fun i j => by
    fin_cases i
    · rfl
    · let b : Bool := x 1
      change (if b then bitToGroup g (enc (x 0).2 j) else bitToGroup g (enc (x 0).1 j)) =
        bitToGroup g (enc (if b then (x 0).2 else (x 0).1) j)
      cases b <;> rfl
  rw [Protocol.evalWith_eq]
  refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const _ _)
  dsimp only [encodedBitOTOfGroupOT]; rw [evalWith_seqOTSteps, PMF.pure_map]
  congr 1; refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [PartyView.mk.injEq, true_and]; congr 1; funext j; exact hq i j
  · dsimp only [Protocol.outputOfView]; rw [outputAt_seqOTSteps]
    fin_cases i
    · rfl
    · change dec (fun j => groupToBit g (otOutputs (fun s =>
        encodedBitOTQuery g enc j s (x s, ())) 1)) = otOutputs x 1
      simp only [hq 1]
      change dec (fun j => groupToBit g (bitToGroup g (enc (otOutputs x 1) j))) = otOutputs x 1
      simp only [groupToBit_leftInverse hg _]; exact hinv (otOutputs x 1)

/-- **Exact zero-error semi-honest privacy of `encodedBitOTOfGroupOT`** in `otWorld G`. -/
theorem perfectSemiHonestPrivate_encodedBitOTOfGroupOT {G M : Type} [Zero G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (B : ℕ) (enc : M → BitString B) (dec : BitString B → M)
    (hinv : Function.LeftInverse dec enc) :
    PerfectSemiHonestPrivate (encodedBitOTOfGroupOT g B enc dec) (otWorld G)
      (otFunctionality M) (encodedBitOTOfGroupOTSim g B enc) := by
  intro I x
  rw [eval_idealJoint, Protocol.realJoint, evalWith_encodedBitOTOfGroupOT hg B enc dec hinv x]
  simp [otFunctionality, Functionality.ofDeterministic, encodedBitOTOfGroupOTSim, PMF.pure_map]; rfl

/-- Little-endian natural number value of a `B`-bit string `bs : BitString B`. -/
@[expose] def bitsToNat {B : ℕ} (bs : BitString B) : ℕ :=
  ∑ i : Fin B, if bs i then 2 ^ i.1 else 0

private theorem bitsToNat_testBit : ∀ (B n : ℕ), n < 2 ^ B →
    bitsToNat (fun i : Fin B => Nat.testBit n i.1) = n
  | 0, n, hn => by simp [bitsToNat]; omega
  | B + 1, n, hn => by
    unfold bitsToNat; rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
    have hsub : (∑ i : Fin B, if n.testBit (i.1 + 1) then 2 * 2 ^ i.1 else 0) =
        2 * bitsToNat (fun i : Fin B => (n / 2).testBit i.1) := by
      unfold bitsToNat; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Nat.testBit_succ]; split_ifs <;> ring
    have hrec := bitsToNat_testBit B (n / 2) (by rw [pow_succ'] at hn; omega)
    have h0 : (if n.testBit 0 then 1 else 0) = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.testBit_zero, h]
    rw [hsub, hrec, h0]; omega

/-- Computable `B`-bit little-endian encoding of a unit `u : (ZMod q)ˣ`. -/
@[expose] def zmodUnitsToBits (q B : ℕ) (u : (ZMod q)ˣ) : BitString B :=
  fun i => Nat.testBit (u : ZMod q).val i.1

/-- Computable decoder from `BitString B` back to `(ZMod q)ˣ` via `ZMod.unitOfCoprime`. -/
@[expose] def bitsToZModUnits (q B : ℕ) (bs : BitString B) : (ZMod q)ˣ :=
  let m := bitsToNat bs; if h : Nat.Coprime m q then ZMod.unitOfCoprime m h else 1

/-- Whenever `q ≤ 2 ^ B`, `bitsToZModUnits q B` is a left inverse of `zmodUnitsToBits q B`. -/
theorem bitsToZModUnits_leftInverse (q B : ℕ) [NeZero q] (hq : q ≤ 2 ^ B) :
    Function.LeftInverse (bitsToZModUnits q B) (zmodUnitsToBits q B) := by
  intro u
  have hm : bitsToNat (zmodUnitsToBits q B u) = (u : ZMod q).val :=
    bitsToNat_testBit B (u : ZMod q).val (lt_of_lt_of_le (ZMod.val_lt _) hq)
  have hcop : Nat.Coprime (u : ZMod q).val q := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact u.isUnit
  ext; dsimp only [bitsToZModUnits]; rw [hm, dite_eq_left hcop]; simp [ZMod.coe_unitOfCoprime]

/-- Computable reduction realizing `otFunctionality (ZMod q)ˣ` from `B` calls to `otSpec G`. -/
@[expose] def zmodUnitsOTOfGroupOT {G : Type} [Zero G] [DecidableEq G] (g : G) (q B : ℕ) :
    Protocol 2 (otSpec G) (seqBatchOTSchedule B G)
      (OTIn (ZMod q)ˣ) (fun _ => Unit) (OTOut (ZMod q)ˣ) :=
  encodedBitOTOfGroupOT g B (zmodUnitsToBits q B) (bitsToZModUnits q B)

/-- Exact all-coalition simulator for `zmodUnitsOTOfGroupOT`. -/
@[expose] def zmodUnitsOTOfGroupOTSim {G : Type} [Zero G] (g : G) (q B : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule B G) (OTIn (ZMod q)ˣ) (fun _ => Unit)
      (OTOut (ZMod q)ˣ) I := encodedBitOTOfGroupOTSim g B (zmodUnitsToBits q B) I

/-- **Exact zero-error semi-honest privacy of `zmodUnitsOTOfGroupOT`** in `otWorld G`. -/
theorem perfectSemiHonestPrivate_zmodUnitsOTOfGroupOT {G : Type} [Zero G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) {q B : ℕ} [NeZero q] (hq : q ≤ 2 ^ B) :
    PerfectSemiHonestPrivate (zmodUnitsOTOfGroupOT g q B) (otWorld G)
      (otFunctionality (ZMod q)ˣ) (zmodUnitsOTOfGroupOTSim g q B) :=
  perfectSemiHonestPrivate_encodedBitOTOfGroupOT hg B (zmodUnitsToBits q B)
    (bitsToZModUnits q B) (bitsToZModUnits_leftInverse q B hq)

/-- Schedule of `fiprOPRFGroupOTProtocol`: `L * B` calls to `otSpec G` plus one `G` message. -/
abbrev fiprOPRFGroupOTSchedule (G : Type) (q L B : ℕ) : Schedule 2 (otSpec G) :=
  Schedule.compose (fun _ => seqBatchOTSchedule B G)
    (Schedule.compose (fun _ => seqBatchOTSchedule L (ZMod q)ˣ) (fiprBatchOTSchedule G q L))

/-- FIPR (2005) §4.1 OPRF protocol in the `otSpec G`-hybrid model (`L * B` calls to `otSpec G`). -/
@[expose] noncomputable def fiprOPRFGroupOTProtocol {G : Type} [AddCommGroup G] [DecidableEq G]
    (g : G) (q L B : ℕ) [NeZero q] [Module (ZMod q) G] :=
  (fiprOPRFSeqOTProtocol g q L).compose (fun _ => zmodUnitsOTOfGroupOT g q B)

/-- Exact all-coalition simulator for `fiprOPRFGroupOTProtocol`. -/
@[expose] noncomputable def fiprOPRFGroupOTSim {G : Type} [AddCommGroup G]
    (g : G) (q L B : ℕ) [NeZero q] [Module (ZMod q) G] (I : Finset (Fin 2)) :=
  composeSim (fiprOPRFSeqOTProtocol g q L) (fiprOPRFSeqOTSim g q L I)
    (fun _ => zmodUnitsOTOfGroupOTSim g q B)

/-- **Exact zero-error semi-honest privacy of `fiprOPRFGroupOTProtocol`** in `otWorld G`. -/
theorem perfectSemiHonestPrivate_fiprOPRFGroupOT {G : Type} [AddCommGroup G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) {q L B : ℕ} [NeZero q] [Module (ZMod q) G] (hq : q ≤ 2 ^ B) :
    PerfectSemiHonestPrivate (fiprOPRFGroupOTProtocol g q L B) (otWorld G)
      (oprfFunctionality (nrUnitEval g)) (fiprOPRFGroupOTSim g q L B) :=
  (perfectSemiHonestPrivate_fiprOPRFSeqOT g q L).compose
    (fun _ => perfectSemiHonestPrivate_zmodUnitsOTOfGroupOT hg hq)

/-! ### Section 4: Static Refl-Oracle Tracking and Plain-Model DDH-OT Instantiations -/

/-- A schedule whose oracle rounds all preserve slot indices (`(parties s).1 = s.1`). -/
@[expose] def AllReflOracleRounds {m : ℕ} {spec : MultiOracleSpec} (sc : Schedule m spec) : Prop :=
  ∀ r ∈ sc, ∀ (op : spec.Op) (parties : Fin (spec.arity op) ↪ Fin m),
    r = .oracle op parties → ∀ s : Fin (spec.arity op), (parties s).1 = s.1

/-- Static oracle-round count of `seqOPRFSchedule t K X Y`. -/
@[simp] theorem oracleRounds_seqOPRFSchedule (t : ℕ) (K X Y : Type) :
    (seqOPRFSchedule t K X Y).oracleRounds = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [seqOPRFSchedule, List.replicate_succ, Schedule.oracleRounds, ih, add_comm]

/-- Static oracle-round count of `fiprOPRFGroupOTSchedule G q L B` is `L * B`. -/
theorem oracleRounds_fiprOPRFGroupOTSchedule (G : Type) (q L B : ℕ) :
    (fiprOPRFGroupOTSchedule G q L B).oracleRounds = L * B := by
  unfold fiprOPRFGroupOTSchedule
  rw [oracleRounds_compose_const (c := B) _ _ (fun _ => by simp),
    oracleRounds_compose_const (c := L) _ _ (fun _ => by simp)]
  simp only [Schedule.oracleRounds, mul_one, zero_add]; exact mul_comm B L

/-- `AllReflOracleRounds` holds for `List.replicate k (.oracle op parties)`. -/
theorem allReflOracleRounds_replicate_refl {m : ℕ} {spec : MultiOracleSpec} (k : ℕ) (op : spec.Op)
    (parties : Fin (spec.arity op) ↪ Fin m) (hp : ∀ s, (parties s).1 = s.1) :
    AllReflOracleRounds (List.replicate k (Round.oracle op parties)) := by
  intro r hr op' parties' heq s
  rw [List.eq_of_mem_replicate hr] at heq; cases heq; exact hp s

/-- `AllReflOracleRounds` is preserved by `Schedule.compose`. -/
theorem allReflOracleRounds_compose {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    (h₁ : AllReflOracleRounds sc₁) (h₂ : ∀ op, AllReflOracleRounds (sc₂ op)) :
    AllReflOracleRounds (Schedule.compose sc₂ sc₁) := by
  induction sc₁ with
  | nil => intro r hr; cases hr
  | cons r rs ih =>
    have hrest : AllReflOracleRounds rs := fun r' hr' => h₁ r' (List.mem_cons_of_mem _ hr')
    cases r with
    | message sender receiver Msg =>
      intro r' hr' op' parties heq
      rcases List.mem_cons.mp hr' with rfl | hmem
      · cases heq
      · exact ih hrest r' hmem op' parties heq
    | oracle op parties =>
      have hp := h₁ (.oracle op parties) List.mem_cons_self op parties rfl
      intro r' hr' op' parties' heq s
      rcases List.mem_append.mp hr' with hmem | hmem
      · rcases List.mem_map.mp hmem with ⟨r₀, hr₀, rfl⟩
        cases r₀ with
        | message _ _ _ => cases heq
        | oracle op₀ parties₀ =>
          cases heq; change (parties (parties₀ s)).1 = s.1
          rw [hp (parties₀ s)]; exact h₂ op _ hr₀ _ _ rfl s
      · exact ih hrest r' hmem op' parties' heq s

/-- `AllReflOracleRounds` holds for `fiprBatchOTSchedule G q L`. -/
theorem allReflOracleRounds_fiprBatchOTSchedule (G : Type) (q L : ℕ) :
    AllReflOracleRounds (fiprBatchOTSchedule G q L) := by
  intro r hr op parties heq s
  rcases List.mem_cons.mp hr with rfl | hr'
  · cases heq; rfl
  · rcases List.mem_cons.mp hr' with rfl | hr''
    · cases heq
    · cases hr''

/-- `AllReflOracleRounds` holds for `fiprOPRFGroupOTSchedule G q L B`. -/
theorem allReflOracleRounds_fiprOPRFGroupOTSchedule (G : Type) (q L B : ℕ) :
    AllReflOracleRounds (fiprOPRFGroupOTSchedule G q L B) :=
  allReflOracleRounds_compose
    (allReflOracleRounds_compose (allReflOracleRounds_fiprBatchOTSchedule G q L)
      (fun _ => allReflOracleRounds_replicate_refl (spec := otSpec (ZMod q)ˣ) L ()
        (Function.Embedding.refl (Fin 2)) (fun _ => rfl)))
    (fun _ => allReflOracleRounds_replicate_refl (spec := otSpec G) B ()
      (Function.Embedding.refl (Fin 2)) (fun _ => rfl))

/-- Under `AllReflOracleRounds`, every `otSpec G` oracle round `j < sc.oracleRounds` has static
sub-coalition `some I`. -/
theorem nthOracleSubCoalition_of_allReflOracleRounds {G : Type} {sc : Schedule 2 (otSpec G)}
    (hrefl : AllReflOracleRounds sc) (I : Finset (Fin 2)) (j : ℕ) :
    nthOracleSubCoalition I sc j = if j < sc.oracleRounds then some I else none := by
  induction sc generalizing j with
  | nil => simp [nthOracleSubCoalition, Schedule.oracleRounds]
  | cons r rs ih =>
    have hrest : AllReflOracleRounds rs := fun r' hr' => hrefl r' (List.mem_cons_of_mem _ hr')
    cases r with
    | message sender receiver Msg =>
      rw [nthOracleSubCoalition, Schedule.oracleRounds]; exact ih hrest j
    | oracle op parties =>
      have hp : parties = Function.Embedding.refl (Fin 2) :=
        Function.Embedding.ext fun s => Fin.ext
          (hrefl (.oracle op parties) List.mem_cons_self op parties rfl s)
      subst hp
      cases j with
      | zero =>
        simp only [nthOracleSubCoalition, Schedule.oracleRounds, Nat.zero_lt_succ, ↓reduceIte]
        congr 1; ext s; simp [subCoalition]
      | succ j =>
        simp only [nthOracleSubCoalition, Schedule.oracleRounds, Nat.succ_lt_succ_iff]
        exact ih hrest j

/-- Under `AllReflOracleRounds`, `receiverOracleRounds I sc` is `Finset.range sc.oracleRounds` when
`I = {1}` and `∅` otherwise. -/
theorem receiverOracleRounds_of_allReflOracleRounds {G : Type} {sc : Schedule 2 (otSpec G)}
    (hrefl : AllReflOracleRounds sc) (I : Finset (Fin 2)) :
    receiverOracleRounds I sc = if I = {1} then Finset.range sc.oracleRounds else ∅ := by
  ext j; simp only [receiverOracleRounds, Finset.mem_filter, Finset.mem_range]
  by_cases hI : I = {1}
  · simp [hI, nthOracleSubCoalition_of_allReflOracleRounds hrefl]
  · simp only [hI, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
    intro hj; rw [nthOracleSubCoalition_of_allReflOracleRounds hrefl, ite_eq_left hj]
    exact fun h => hI (Option.some.inj h)

section FixedDDHOPRF

variable {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q L B : ℕ)
  [NeZero q] [Module (ZMod q) G]

/-- Plain-model fixed-group FIPR (2005) OPRF composed with Naor–Pinkas `ddhOTProtocol g q`. -/
@[expose] noncomputable def fiprOPRFDDHOTProtocol :=
  (fiprOPRFGroupOTProtocol g q L B).compose (fun _ => ddhOTProtocol g q)

/-- Composed all-coalition simulator for `fiprOPRFDDHOTProtocol`. -/
@[expose] noncomputable def fiprOPRFDDHOTSim (I : Finset (Fin 2)) :=
  composeSim (fiprOPRFGroupOTProtocol g q L B) (fiprOPRFGroupOTSim g q L B I)
    (fun _ => ddhOTSimAll g q)

/-- Single uniform-hop hybrid DDH distinguisher for `fiprOPRFDDHOTProtocol`. -/
@[expose] noncomputable def fiprOPRFDDHOTHybridDistinguisher (I : Finset (Fin 2))
    (x : (i : Fin 2) → (oprfSpec (NRUnitKey q L) (BitString L) G).Query () i)
    (D : ProtocolDistinguisher (fiprOPRFDDHOTProtocol g q L B) I) : G → G → G → ProbComp Bool :=
  fixedDDHOTHybridDistinguisher g q (fiprOPRFGroupOTProtocol g q L B) I x D

/-- **Exact zero-error plain-model privacy of `fiprOPRFDDHOTProtocol` for `I ≠ {1}`**. -/
theorem semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver
    (hg : g ≠ 0) (hq : q ≤ 2 ^ B) (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y) {I : Finset (Fin 2)}
    (hI : I ≠ {1}) (x : (i : Fin 2) → (oprfSpec (NRUnitKey q L) (BitString L) G).Query () i)
    (D : ProtocolDistinguisher (fiprOPRFDDHOTProtocol g q L B) I) :
    semiHonestAdvantage (fiprOPRFDDHOTProtocol g q L B) noOracleWorld
      (oprfFunctionality (nrUnitEval g)) I (fiprOPRFDDHOTSim g q L B I) x D = 0 := by
  have hle := semiHonestAdvantage_compose_ddhOT_le_sum (g := g) (q := q) hgen
    (fiprOPRFGroupOTProtocol g q L B) (oprfFunctionality (nrUnitEval g))
    (fiprOPRFGroupOTSim g q L B) I x (perfectSemiHonestPrivate_fiprOPRFGroupOT hg hq I x) D
  rw [receiverOracleRounds_of_allReflOracleRounds
    (allReflOracleRounds_fiprOPRFGroupOTSchedule G q L B) I, ite_eq_right hI,
    Finset.sum_empty] at hle
  exact le_antisymm hle zero_le

/-- **Exact fixed-group plain-model DDH-OPRF hybrid equality** (`= (L * B) * ddhAdv`). -/
theorem semiHonestAdvantage_fiprOPRFDDHOT_eq_mul_ddhAdvantage
    (hg : g ≠ 0) (hq : q ≤ 2 ^ B) (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y) (I : Finset (Fin 2))
    (x : (i : Fin 2) → (oprfSpec (NRUnitKey q L) (BitString L) G).Query () i)
    (D : ProtocolDistinguisher (fiprOPRFDDHOTProtocol g q L B) I) :
    semiHonestAdvantage (fiprOPRFDDHOTProtocol g q L B) noOracleWorld
        (oprfFunctionality (nrUnitEval g)) I (fiprOPRFDDHOTSim g q L B I) x D =
      ((L * B : ℕ) : ℝ≥0) * ddhAdvantage q g (fiprOPRFDDHOTHybridDistinguisher g q L B I x D) := by
  unfold fiprOPRFDDHOTProtocol fiprOPRFDDHOTSim fiprOPRFDDHOTHybridDistinguisher
  rw [semiHonestAdvantage_compose_ddhOT_eq_mul_ddhAdvantage (g := g) (q := q) hgen
    (fiprOPRFGroupOTProtocol g q L B) (oprfFunctionality (nrUnitEval g))
    (fiprOPRFGroupOTSim g q L B) I x (perfectSemiHonestPrivate_fiprOPRFGroupOT hg hq I x) D]
  exact congrArg (fun n : ℕ => (n : ℝ≥0) * _) (oracleRounds_fiprOPRFGroupOTSchedule G q L B)

end FixedDDHOPRF

/-- Setup-averaged distinguishing advantage allowing `spec d` to depend on `d`. -/
noncomputable abbrev setupSemiHonestAdvantageDep {Desc : Type} {m : ℕ}
    {spec : Desc → MultiOracleSpec} {sc : (d : Desc) → Schedule m (spec d)}
    {In Coins Out : Desc → Fin m → Type} (setup : PMF Desc)
    (P : (d : Desc) → Protocol m (spec d) (sc d) (In d) (Coins d) (Out d))
    (W : (d : Desc) → MultiOracleWorld (spec d)) (f : (d : Desc) → Functionality m (In d) (Out d))
    (I : Finset (Fin m)) (S : (d : Desc) → CoalitionSimulator (sc d) (In d) (Coins d) (Out d) I)
    (x : (d : Desc) → (i : Fin m) → In d i) (D : (d : Desc) → ProtocolDistinguisher (P d) I) :
    ℝ≥0 :=
  Game.advantage
    (setup.bind fun d =>
      (ProbComp.eval (idealJoint (f d) I (S d) (x d))).bind fun r => ProbComp.eval (D d r))
    (setup.bind fun d => ((P d).realJoint (W d) I (x d)).bind fun r => ProbComp.eval (D d r))

/-- **Generic `d`-dependent setup-averaged composition bound with fair-coin `ddhOTProbProtocol`**
for any 2-party `otSpec (F.Carrier d)`-hybrid protocol family `P d` whose oracle rounds satisfy
`AllReflOracleRounds` with count `≤ R`. -/
theorem advantage_bind_compose_ddhOTProb_refl_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec R : ℕ)
    {sc : (d : F.Desc) → Schedule 2 (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin 2 → Type}
    (P : (d : F.Desc) → Protocol 2 (otSpec (F.Carrier d)) (sc d) (In d) (Coins₁ d) (Out d))
    (f : (d : F.Desc) → Functionality 2 (In d) (Out d))
    (S₁ : (d : F.Desc) → (I : Finset (Fin 2)) →
      CoalitionSimulator (sc d) (In d) (Coins₁ d) (Out d) I)
    (hR : ∀ d, (sc d).oracleRounds ≤ R) (hrefl : ∀ d, AllReflOracleRounds (sc d))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → In d i)
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher ((P d).compose fun _ => F.ddhOTProbProtocol n d) I) :
    let E : ℕ → (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge
        (spec₁ := otSpec (F.Carrier d)) (fun _ => ddhOTSchedule (F.Carrier d))
        (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))) :=
      fun j n d => composeRoundEnvProg (P d) (otWorld (F.Carrier d))
        (fun _ J q => (F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q)
        (fun _ => ddhOTProbSimAll F n d) I (x n d) (D n d) j
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld) f I
        (fun d => composeSim (P d) (S₁ d I) (fun _ => ddhOTProbSimAll F nSec d))
        (x nSec) (D nSec) ≤
      setupSemiHonestAdvantageDep (setup nSec) P (fun d => otWorld (F.Carrier d)) f I
          (fun d => S₁ d I) (x nSec)
          (fun d => composeDistinguisher (P d) (fun _ => ddhOTProbSimAll F nSec d)
            I (x nSec d) (D nSec d)) +
        if I = {1} then
          (∑ j ∈ Finset.range R,
            ddhFamilyAdvantage F setup (F.roundEnvToDDHDistinguisher (E j)) nSec) +
            (R : ℝ≥0) * (14 / 2 ^ nSec)
        else if I = {0} then (R : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  intro E
  let env (j : ℕ) (d : F.Desc) := composeRoundEnv (P d) (otWorld (F.Carrier d)) noOracleWorld
    (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => ddhOTProbSimAll F nSec d)
    I (x nSec d) (D nSec d) j
  have hcomp := advantage_bind_compose_le_add_sum_roundGame
    (p := (setup nSec).map Sum.inr) (P := P) (W₁ := fun d => otWorld (F.Carrier d))
    (W₂ := fun _ => noOracleWorld) (f := f) (S₁ := S₁)
    (Sub := fun d _ => F.ddhOTProbProtocol nSec d) (S₂ := fun d _ => ddhOTProbSimAll F nSec d)
    (I := fun _ => I) (x := fun d => x nSec d) (D := fun d => D nSec d) (N := R) (hN := hR)
  simp only [PMF.bind_map, Function.comp_def, Sum.elim_inr] at hcomp
  refine hcomp.trans (add_le_add_right ?_ _)
  have heval : ∀ j d, ProbComp.eval (E j nSec d) = env j d := fun j d =>
    eval_composeRoundEnvProg (P d) (otWorld (F.Carrier d)) noOracleWorld
      (fun _ => F.ddhOTProbProtocol nSec d)
      (fun _ J q => (F.ddhOTProbProtocol nSec d).eval_realJointProg noOracleWorld J q)
      (fun _ => ddhOTProbSimAll F nSec d) I (x nSec d) (D nSec d) j
  have hcoal : ∀ j d c, Sum.inr c ∈ (ProbComp.eval (E j nSec d)).support → c.coalition = I := by
    intro j d c hc
    have h1 := mem_support_composeRoundEnv_coalition_eq (P d) (otWorld (F.Carrier d)) noOracleWorld
      (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => ddhOTProbSimAll F nSec d)
      I (x nSec d) (D nSec d) j (heval j d ▸ hc)
    rw [nthOracleSubCoalition_of_allReflOracleRounds (hrefl d)] at h1
    split_ifs at h1 with hj; exact (Option.some.inj h1).symm
  by_cases h1 : I = {1}
  · rw [ite_eq_left h1, show (∑ j ∈ Finset.range R,
        ddhFamilyAdvantage F setup (F.roundEnvToDDHDistinguisher (E j)) nSec) +
        (R : ℝ≥0) * (14 / 2 ^ nSec) = ∑ j ∈ Finset.range R,
        (ddhFamilyAdvantage F setup (F.roundEnvToDDHDistinguisher (E j)) nSec + 14 / 2 ^ nSec) by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun j _ => ?_
    simpa only [heval] using F.advantage_bind_roundGame_ddhOTProb_le setup nSec
      (fun d => ddhOTProbSimAll F nSec d) (fun d => ddhOTProbSimAll_receiver F nSec d) (E j)
      (fun d c hc => (hcoal j d c hc).trans h1)
  · by_cases h0 : I = {0}
    · rw [ite_eq_right h1, ite_eq_left h0,
        show (R : ℝ≥0) * (2 / 2 ^ nSec) = ∑ _j ∈ Finset.range R, (2 / 2 ^ nSec : ℝ≥0) by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
      refine Finset.sum_le_sum fun j _ => Game.advantage_bind_le_nnreal (setup nSec) _ _ fun d => ?_
      change Game.advantage ((env j d).bind _) ((env j d).bind _) ≤ 2 / 2 ^ nSec; rw [← heval j d]
      refine Game.advantage_bind_le_of_support (ProbComp.eval (E j nSec d)) _ _ fun r hr => ?_
      cases r with
      | inl b => simp [roundGame]
      | inr c =>
        rcases c with ⟨op, J, q, guess⟩; simp only [roundGame, Sum.elim_inr, otWorld]
        obtain rfl : J = {0} := (hcoal j d ⟨op, J, q, guess⟩ hr).trans h0
        simpa only [semiHonestAdvantage, ProbComp.eval_bind, ddhOTProbSimAll_sender] using
          semiHonestAdvantage_ddhOTProb_sender_le F nSec d q guess
    · rw [ite_eq_right h1, ite_eq_right h0]
      refine (Finset.sum_le_sum (g := fun _ => (0 : ℝ≥0)) fun j _ => ?_).trans_eq (by simp)
      change Game.advantage ((setup nSec).bind fun d => (env j d).bind _)
        ((setup nSec).bind fun d => (env j d).bind _) ≤ 0
      have heq : ((setup nSec).bind fun d => (env j d).bind (roundGame fun op J q =>
            ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (ddhOTProbSimAll F nSec d J) q)))
          = ((setup nSec).bind fun d => (env j d).bind (roundGame fun _ J q =>
              (F.ddhOTProbProtocol nSec d).realJoint noOracleWorld J q)) := by
        refine congrArg (setup nSec).bind (funext fun d => pmf_bind_congr_support _ fun r hr => ?_)
        cases r with
        | inl b => rfl
        | inr c =>
          have hcc := hcoal j d c (heval j d ▸ hr); simp only [roundGame, Sum.elim_inr, otWorld]
          rw [idealJoint_ddhOTProbSimAll_eq_realJoint_of_ne F nSec d
            (hcc ▸ h1) (hcc ▸ h0) c.query]
      rw [heq, Game.advantage_self]

section ProbDDHOPRF

variable (F : PrimeOrderGroupFamily)

/-- Plain-model fair-coin `PrimeOrderGroupFamily` FIPR (2005) OPRF over `ddhOTProbProtocol`. -/
@[expose] noncomputable def fiprOPRFDDHOTProbProtocol (nSec : ℕ) (d : F.Desc) (L B : ℕ) :=
  (fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B).compose
    (fun _ => F.ddhOTProbProtocol nSec d)

/-- Composed all-coalition simulator for `fiprOPRFDDHOTProbProtocol`. -/
@[expose] noncomputable def fiprOPRFDDHOTProbSim (nSec : ℕ) (d : F.Desc) (L B : ℕ)
    (I : Finset (Fin 2)) :=
  composeSim (fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B)
    (fiprOPRFGroupOTSim (F.generator d) (F.order d) L B I) (fun _ => ddhOTProbSimAll F nSec d)

/-- Programmatic `j`-th round environment for `fiprOPRFDDHOTProbProtocol` with parameter schedules
`L B : ℕ → ℕ`. -/
@[expose] noncomputable def fiprOPRFDDHOTProbRoundEnv (L B : ℕ → ℕ) (I : Finset (Fin 2))
    (x : (nSec : ℕ) → (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) (L nSec)) (BitString (L nSec)) (F.Carrier d)).Query () i)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (fiprOPRFDDHOTProbProtocol F nSec d (L nSec) (B nSec)) I)
    (j nSec : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))) :=
  composeRoundEnvProg (fiprOPRFGroupOTProtocol (F.generator d) (F.order d) (L nSec) (B nSec))
    (otWorld (F.Carrier d))
    (fun _ J q => (F.ddhOTProbProtocol nSec d).realJointProg noOracleWorld J q)
    (fun _ => ddhOTProbSimAll F nSec d) I (x nSec d) (D nSec d) j

/-- **Concrete setup-averaged bound for `fiprOPRFDDHOTProbProtocol`** over all 4 coalitions. -/
theorem advantage_fiprOPRFDDHOTProb_le (setup : ℕ → PMF F.Desc) (nSec L B : ℕ)
    (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B) (I : Finset (Fin 2))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)).Query () i)
    (D : (n : ℕ) → (d : F.Desc) → ProtocolDistinguisher (fiprOPRFDDHOTProbProtocol F n d L B) I) :
    setupSemiHonestAdvantage (setup nSec) (fun d => fiprOPRFDDHOTProbProtocol F nSec d L B)
        (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) I
        (fun d => fiprOPRFDDHOTProbSim F nSec d L B I) (x nSec) (D nSec) ≤
      if I = {1} then
        (∑ j ∈ Finset.range (L * B), ddhFamilyAdvantage F setup
          (F.roundEnvToDDHDistinguisher
            (fiprOPRFDDHOTProbRoundEnv F (fun _ => L) (fun _ => B) I x D j)) nSec) +
          ((L * B : ℕ) : ℝ≥0) * (14 / 2 ^ nSec)
      else if I = {0} then ((L * B : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  have hgen := advantage_bind_compose_ddhOTProb_refl_le F setup nSec (L * B)
    (fun d => fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B)
    (fun d => oprfFunctionality (nrUnitEval (F.generator d)))
    (fun d => fiprOPRFGroupOTSim (F.generator d) (F.order d) L B)
    (fun d => le_of_eq (oracleRounds_fiprOPRFGroupOTSchedule (F.Carrier d) (F.order d) L B))
    (fun d => allReflOracleRounds_fiprOPRFGroupOTSchedule (F.Carrier d) (F.order d) L B) I x D
  have houter : setupSemiHonestAdvantageDep (setup nSec)
      (fun d => fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B)
      (fun d => otWorld (F.Carrier d)) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) I
      (fun d => fiprOPRFGroupOTSim (F.generator d) (F.order d) L B I) (x nSec)
      (fun d => composeDistinguisher (fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B)
        (fun _ => ddhOTProbSimAll F nSec d) I (x nSec d) (D nSec d)) = 0 := by
    unfold setupSemiHonestAdvantageDep
    rw [pmf_bind_congr_support (setup nSec) fun d hd => by
      rw [perfectSemiHonestPrivate_fiprOPRFGroupOT (F.generator_ne_zero d) (hB d hd) I (x nSec d)],
      Game.advantage_self]
  unfold fiprOPRFDDHOTProbProtocol fiprOPRFDDHOTProbSim fiprOPRFDDHOTProbRoundEnv
  simpa only [houter, zero_add] using hgen

/-- Exact `= 0` setup-averaged advantage of `fiprOPRFDDHOTProbProtocol` for `I ∈ {∅, Finset.univ}`.
-/
theorem advantage_fiprOPRFDDHOTProb_eq_zero_of_ne (setup : ℕ → PMF F.Desc) (nSec L B : ℕ)
    (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B) {I : Finset (Fin 2)}
    (h1 : I ≠ {1}) (h0 : I ≠ {0})
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)).Query () i)
    (D : (n : ℕ) → (d : F.Desc) → ProtocolDistinguisher (fiprOPRFDDHOTProbProtocol F n d L B) I) :
    setupSemiHonestAdvantage (setup nSec) (fun d => fiprOPRFDDHOTProbProtocol F nSec d L B)
      (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) I
      (fun d => fiprOPRFDDHOTProbSim F nSec d L B I) (x nSec) (D nSec) = 0 := by
  have hle := advantage_fiprOPRFDDHOTProb_le F setup nSec L B hB I x D
  rw [ite_eq_right h1, ite_eq_right h0] at hle; exact le_antisymm hle zero_le

/-- Unconditional statistical sender privacy of `fiprOPRFDDHOTProbProtocol`. -/
theorem advantage_fiprOPRFDDHOTProb_sender_le (setup : ℕ → PMF F.Desc) (nSec L B : ℕ)
    (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)).Query () i)
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (fiprOPRFDDHOTProbProtocol F n d L B) {0}) :
    setupSemiHonestAdvantage (setup nSec) (fun d => fiprOPRFDDHOTProbProtocol F nSec d L B)
        (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) {0}
        (fun d => fiprOPRFDDHOTProbSim F nSec d L B {0}) (x nSec) (D nSec) ≤
      ((L * B : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) := by
  have hle := advantage_fiprOPRFDDHOTProb_le F setup nSec L B hB {0} x D
  rw [ite_eq_right (by decide : ({0} : Finset (Fin 2)) ≠ {1}), ite_eq_left rfl] at hle; exact hle

/-- **Asymptotic plain-model security of `fiprOPRFDDHOTProbProtocol`** for polynomially bounded
input-length and bit-width schedules `L B : ℕ → ℕ` with `F.order d ≤ 2 ^ B nSec` on
`(setup nSec).support`. -/
theorem negligible_advantage_fiprOPRFDDHOTProb (setup : ℕ → PMF F.Desc) (L B : ℕ → ℕ)
    (hL : PolynomiallyBounded L) (hB_poly : PolynomiallyBounded B)
    (hB : ∀ nSec, ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B nSec) (I : Finset (Fin 2))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) (L n)) (BitString (L n)) (F.Carrier d)).Query () i)
    (D : (n : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (fiprOPRFDDHOTProbProtocol F n d (L n) (B n)) I)
    (hOT : I = {1} → ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ nSec, ∀ j < L nSec * B nSec,
      ddhFamilyAdvantage F setup
        (F.roundEnvToDDHDistinguisher (fiprOPRFDDHOTProbRoundEnv F L B I x D j)) nSec ≤ ε nSec) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => fiprOPRFDDHOTProbProtocol F nSec d (L nSec) (B nSec))
        (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) I
        (fun d => fiprOPRFDDHOTProbSim F nSec d (L nSec) (B nSec) I) (x nSec) (D nSec) := by
  have hLB : PolynomiallyBounded (fun n => L n * B n) := hL.mul hB_poly
  have hdy (c : ℕ) : Negligible fun n => ((L n * B n : ℕ) : ℝ≥0) * ((c : ℝ≥0) / 2 ^ n) := by
    have h0 := (hLB.mul (.const c)).negligible_div_two_pow
    refine negligible_of_le h0 fun n => le_of_eq ?_; push_cast; ring
  by_cases h1 : I = {1}
  · rcases hOT h1 with ⟨ε, hε, hε_le⟩
    refine negligible_of_le (Negligible.add (Negligible.sum_range_of_le hLB hε hε_le)
      (hdy 14)) fun nSec => ?_
    have hle := advantage_fiprOPRFDDHOTProb_le F setup nSec (L nSec) (B nSec) (hB nSec) I
      (fun _ => x nSec) (fun _ => D nSec)
    rw [ite_eq_left h1] at hle; exact hle
  · by_cases h0 : I = {0}
    · refine negligible_of_le (hdy 2) fun nSec => ?_
      have hle := advantage_fiprOPRFDDHOTProb_le F setup nSec (L nSec) (B nSec) (hB nSec) I
        (fun _ => x nSec) (fun _ => D nSec)
      rw [ite_eq_right h1, ite_eq_left h0] at hle; exact hle
    · refine negligible_of_le negligible_zero fun nSec => ?_
      rw [advantage_fiprOPRFDDHOTProb_eq_zero_of_ne F setup nSec (L nSec) (B nSec) (hB nSec)
        h1 h0 (fun _ => x nSec) (fun _ => D nSec)]

end ProbDDHOPRF

/-! ### Section 5: Pseudorandomness of `NRUnitKey` from Naor–Reingold and DDH -/

private theorem one_sub_pow_le_mul_div (q L : ℕ) (hq : 0 < q) :
    (1 : ℝ) - (((q - 1 : ℕ) : ℝ) / (q : ℝ)) ^ L ≤ (L : ℝ) / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [show (((q - 1 : ℕ) : ℝ) / (q : ℝ)) = 1 - 1 / (q : ℝ) by
    rw [Nat.cast_sub hq, Nat.cast_one, sub_div, div_self (ne_of_gt hqpos)]]
  induction L with
  | zero => simp
  | succ L ih =>
    have hnn : (0 : ℝ) ≤ 1 - 1 / (q : ℝ) := by
      have : 1 / (q : ℝ) ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast hq); linarith
    have hstep := mul_le_mul_of_nonneg_right (show 1 - (L : ℝ) / (q : ℝ) ≤
      (1 - 1 / (q : ℝ)) ^ L by linarith) hnn
    have hquad : (1 - (L : ℝ) / (q : ℝ)) * (1 - 1 / (q : ℝ)) =
        1 - ((L + 1 : ℕ) : ℝ) / (q : ℝ) + ((L : ℝ) / (q : ℝ)) * (1 / (q : ℝ)) := by
      push_cast; ring
    have : (0 : ℝ) ≤ ((L : ℝ) / (q : ℝ)) * (1 / (q : ℝ)) := by positivity
    rw [pow_succ]; linarith

/-- **Unit-vector vs. full-vector total variation bound** (`≤ L / q` for prime `q`). -/
theorem advantage_uniform_units_fun_le (q L : ℕ) [Fact q.Prime]
    (f : (Fin L → ZMod q) → PMF Bool) :
    Game.advantage
      ((PMF.uniformOfFintype (Fin L → (ZMod q)ˣ)).bind fun u => f (fun i => (u i : ZMod q)))
      ((PMF.uniformOfFintype (Fin L → ZMod q)).bind f) ≤ (L : ℝ≥0) / (q : ℝ≥0) := by
  have hqprime : q.Prime := Fact.out
  have hqpos : 0 < q := hqprime.pos; have hq1pos : 0 < q - 1 := Nat.sub_pos_of_lt hqprime.one_lt
  have : NeZero q := ⟨hqprime.ne_zero⟩
  let valMap : (Fin L → (ZMod q)ˣ) → (Fin L → ZMod q) := fun u i => (u i : ZMod q)
  have hvalInj : Function.Injective valMap := fun _ _ h => funext fun i => Units.ext (congrFun h i)
  let S : Finset (Fin L → ZMod q) := Finset.univ.image valMap
  have hcardU : Fintype.card (Fin L → (ZMod q)ˣ) = (q - 1) ^ L := by
    simp [Fintype.card_pi, ZMod.card_units_eq_totient, Nat.totient_prime hqprime]
  have hcardZ : Fintype.card (Fin L → ZMod q) = q ^ L := by simp [Fintype.card_pi, ZMod.card]
  have hcardS : S.card = (q - 1) ^ L := by
    rw [Finset.card_image_of_injective _ hvalInj, Finset.card_univ, hcardU]
  have hA_eq : ∑ u : Fin L → (ZMod q)ˣ, (f (valMap u) true).toReal = ∑ α ∈ S, (f α true).toReal :=
    (Finset.sum_image (f := fun α => (f α true).toReal) (fun _ _ _ _ h => hvalInj h)).symm
  let A : ℝ := ∑ α ∈ S, (f α true).toReal; let B : ℝ := ∑ α ∈ Sᶜ, (f α true).toReal
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hf_le1 : ∀ α, (f α true).toReal ≤ 1 := fun α =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (f α) true)
  have hA_le : A ≤ ((q - 1 : ℕ) : ℝ) ^ L :=
    (Finset.sum_le_sum fun α _ => hf_le1 α).trans_eq (by simp [hcardS])
  have hB_le : B ≤ (q : ℝ) ^ L - ((q - 1 : ℕ) : ℝ) ^ L :=
    (Finset.sum_le_sum fun α _ => hf_le1 α).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_compl,
        Nat.cast_sub (Finset.card_le_univ S), hcardZ, hcardS]; push_cast; rfl)
  have hp1 : (((PMF.uniformOfFintype (Fin L → (ZMod q)ˣ)).bind fun u =>
      f (valMap u)) true).toReal = A / ((q - 1 : ℕ) : ℝ) ^ L := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
      (fun u _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, hcardU, ← Finset.mul_sum, hA_eq, div_eq_inv_mul]; push_cast; rfl
  have hp2 : (((PMF.uniformOfFintype (Fin L → ZMod q)).bind f) true).toReal =
      (A + B) / (q : ℝ) ^ L := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
      (fun α _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, hcardZ, ← Finset.mul_sum, div_eq_inv_mul]
    rw [show ∑ α : Fin L → ZMod q, (f α true).toReal = A + B from
      (Finset.sum_add_sum_compl S (fun α => (f α true).toReal)).symm]; push_cast; rfl
  rw [← NNReal.coe_le_coe, Game.coe_advantage]; unfold Game.succProbability
  change |(((PMF.uniformOfFintype (Fin L → (ZMod q)ˣ)).bind fun u => f (valMap u)) true).toReal -
      (((PMF.uniformOfFintype (Fin L → ZMod q)).bind f) true).toReal| ≤ (L : ℝ) / (q : ℝ)
  rw [hp1, hp2]
  have hqm1pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) ^ L := by positivity
  have hqLpos : (0 : ℝ) < (q : ℝ) ^ L := by positivity
  let δ : ℝ := 1 - (((q - 1 : ℕ) : ℝ) / (q : ℝ)) ^ L
  have hδ0 : 0 ≤ δ := by
    have : (((q - 1 : ℕ) : ℝ) / (q : ℝ)) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hqpos)).mpr (by exact_mod_cast Nat.sub_le q 1)
    have : (((q - 1 : ℕ) : ℝ) / (q : ℝ)) ^ L ≤ 1 := pow_le_one₀ (by positivity) this; linarith
  have hdiff : A / ((q - 1 : ℕ) : ℝ) ^ L - (A + B) / (q : ℝ) ^ L =
      (A / ((q - 1 : ℕ) : ℝ) ^ L) * δ - B / (q : ℝ) ^ L := by
    simp only [δ, div_pow]; field_simp [ne_of_gt hqm1pos, ne_of_gt hqLpos]; ring
  have ht1_lo : 0 ≤ (A / ((q - 1 : ℕ) : ℝ) ^ L) * δ := by positivity
  have ht1_hi : (A / ((q - 1 : ℕ) : ℝ) ^ L) * δ ≤ δ :=
    mul_le_of_le_one_left hδ0 ((div_le_one hqm1pos).mpr hA_le)
  have ht2_lo : 0 ≤ B / (q : ℝ) ^ L := by positivity
  have ht2_hi : B / (q : ℝ) ^ L ≤ δ := (div_le_iff₀ hqLpos).mpr
    (hB_le.trans_eq (by simp only [δ, div_pow]; field_simp [ne_of_gt hqLpos]))
  rw [hdiff]
  exact le_trans (abs_le.mpr ⟨by linarith, by linarith⟩) (one_sub_pow_le_mul_div q L hqpos)

private theorem uniformOfFintype_prod_bind {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (f : α × β → PMF γ) :
    (PMF.uniformOfFintype (α × β)).bind f =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b => f (a, b) := by
  ext c; simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
    tsum_fintype, Fintype.sum_prod_type]
  rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]
  refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

section NRUnitSecurity

variable (F : PrimeOrderGroupFamily)

/-- Real `NRUnitKey` function-test game for an arbitrary randomized test `test`. -/
@[expose] noncomputable def nrUnitFnRealGame (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) : Game :=
  (PMF.uniformOfFintype (NRUnitKey (F.order d) L)).bind fun k => test (nrUnitEval (F.generator d) k)

/-- Full `ZMod (F.order d)` Naor–Reingold function-test game for `test`. -/
@[expose] noncomputable def nrFnRealGame (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α₀ =>
    (PMF.uniformOfFintype (Fin L → ZMod (F.order d))).bind fun α => test (F.naorReingoldEval d α₀ α)

/-- Ideal uniform random group-function game for `test`. -/
@[expose] noncomputable def nrFnIdealGame (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) : Game :=
  (PMF.uniformOfFintype (BitString L → ZMod (F.order d))).bind fun B =>
    test (fun x => B x • F.generator d)

/-- Depth-`k` prefix-hybrid function-test game (`0 ≤ k ≤ L`). -/
@[expose] noncomputable def nrFnHybridGame (d : F.Desc) (L k : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) : Game :=
  (PMF.uniformOfFintype (BitString k → ZMod (F.order d))).bind fun B =>
    (PMF.uniformOfFintype (Fin L → ZMod (F.order d))).bind fun α =>
      test (F.naorReingoldHybridEval d k B α)

/-- **Statistical bridge `NRUnitKey` ↔ full `ZMod (F.order d)` Naor–Reingold** (`≤ L / q`). -/
theorem advantage_nrUnitFn_nrFn_le (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) :
    Game.advantage (nrUnitFnRealGame F d L test) (nrFnRealGame F d L test) ≤
      (L : ℝ≥0) / (F.order d : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [show nrUnitFnRealGame F d L test = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α₀ =>
      (PMF.uniformOfFintype (Fin L → (ZMod (F.order d))ˣ)).bind fun u =>
        test (F.naorReingoldEval d α₀ (fun i => (u i : ZMod (F.order d)))) from
    uniformOfFintype_prod_bind _]
  exact Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun α₀ =>
    advantage_uniform_units_fun_le (F.order d) L (fun α => test (F.naorReingoldEval d α₀ α))

/-- Level-`k` Multi-DDH test induced by a general function test `test`. -/
@[expose] noncomputable def nrFnLevelTest (d : F.Desc) {L : ℕ} (k : ℕ) (hk : k < L)
    (test : (BitString L → F.Carrier d) → PMF Bool) (_u : F.Carrier d)
    (T : BitString k → F.Carrier d × F.Carrier d) : PMF Bool :=
  (PMF.uniformOfFintype (Fin L → ZMod (F.order d))).bind fun α =>
    test (F.naorReingoldTableEval d k hk T α)

/-- Single-level DDH tuple distinguisher at depth `k < L` for a general function test `test`. -/
@[expose] noncomputable def nrFnLevelDDHDistinguisher (d : F.Desc) {L : ℕ} (k : ℕ) (hk : k < L)
    (test : (BitString L → F.Carrier d) → PMF Bool)
    (t : F.Carrier d × F.Carrier d × F.Carrier d) : PMF Bool :=
  (F.multiDDHRerandomizeLaw d (BitString k) t.1 t.2.1 t.2.2).bind (nrFnLevelTest F d k hk test t.1)

/-- Total-parameterized hop DDH tuple distinguisher for `nrFnHybridGame`. -/
@[expose] noncomputable def nrFnHopDDHDistinguisher (d : F.Desc) (L k : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool)
    (t : F.Carrier d × F.Carrier d × F.Carrier d) : PMF Bool :=
  if hk : k < L then nrFnLevelDDHDistinguisher F d k hk test t else PMF.pure false

private theorem nrFnHybridGame_zero (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) :
    nrFnHybridGame F d L 0 test = nrFnRealGame F d L test := by
  unfold nrFnHybridGame nrFnRealGame
  relabel_uniform (fun B : BitString 0 → ZMod (F.order d) => B Fin.elim0) with α₀
  · intro _ _ h; funext x; rw [Subsingleton.elim x Fin.elim0]; exact h
  · simp [Fintype.card_pi]
  · congr 1; funext α; congr 1; funext x
    simp [PrimeOrderGroupFamily.naorReingoldHybridEval, PrimeOrderGroupFamily.naorReingoldEval,
      Subsingleton.elim (BitString.zeroExtend (d' := 0) x) Fin.elim0]

private theorem nrFnHybridGame_self (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) :
    nrFnHybridGame F d L L test = nrFnIdealGame F d L test := by
  unfold nrFnHybridGame nrFnIdealGame; congr 1; funext B
  simp [show ∀ α : Fin L → ZMod (F.order d),
    F.naorReingoldHybridEval d L B α = fun x => B x • F.generator d from fun _ => funext fun x => by
      simp [PrimeOrderGroupFamily.naorReingoldHybridEval, BitString.zeroExtend_self],
    PMF.bind_const]

private theorem multiDDHRealTupleLaw_nrFnLevelTest (d : F.Desc) {L : ℕ} (k : ℕ) (hk : k < L)
    (test : (BitString L → F.Carrier d) → PMF Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α_k =>
      (F.multiDDHRealTupleLaw d (BitString k) α_k).bind
        (nrFnLevelTest F d k hk test (α_k • F.generator d))) = nrFnHybridGame F d L k test := by
  unfold nrFnLevelTest
  simp only [PrimeOrderGroupFamily.multiDDHRealTupleLaw, nrFnHybridGame, PMF.bind_map,
    Function.comp_def]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))
    (PMF.uniformOfFintype (BitString k → ZMod (F.order d)))]
  congr 1 with B : 1
  have hfn (α_k : ZMod (F.order d)) (α : Fin L → ZMod (F.order d)) :
      F.naorReingoldTableEval d k hk
        (fun i => (B i • F.generator d, (α_k * B i) • F.generator d)) α =
      F.naorReingoldHybridEval d k B (Function.update α ⟨k, hk⟩ α_k) := by
    funext x
    rw [PrimeOrderGroupFamily.naorReingoldTableEval, PrimeOrderGroupFamily.naorReingoldHybridEval,
      F.naorReingoldSuffixExp_eq_mul_succ d hk (Function.update α ⟨k, hk⟩ α_k) x,
      F.naorReingoldSuffixExp_succ_update d hk α α_k x]
    simp only [Function.update_self]; cases x ⟨k, hk⟩ <;> simp [smul_smul, mul_comm, mul_left_comm]
  simp_rw [hfn]; symm; exact PMF.bind_uniformOfFintype_update (⟨k, hk⟩ : Fin L) _

private theorem multiDDHRandomTupleLaw_nrFnLevelTest (d : F.Desc) {L : ℕ} (k : ℕ) (hk : k < L)
    (test : (BitString L → F.Carrier d) → PMF Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α_k =>
      (F.multiDDHRandomTupleLaw d (BitString k)).bind
        (nrFnLevelTest F d k hk test (α_k • F.generator d))) =
      nrFnHybridGame F d L (k + 1) test := by
  unfold nrFnLevelTest; rw [PMF.bind_const]
  simp only [PrimeOrderGroupFamily.multiDDHRandomTupleLaw, nrFnHybridGame]
  relabel_uniform (fun (T : BitString k → ZMod (F.order d) × ZMod (F.order d))
      (p : BitString (k + 1)) =>
    if p (Fin.last k) then (T (Fin.init p)).2 else (T (Fin.init p)).1) with B
  · intro _ _ h; funext s
    have hf := congrFun h (Fin.snoc s false); have ht := congrFun h (Fin.snoc s true)
    simp only [Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, Fin.init_snoc] at hf ht
    exact Prod.ext hf ht
  · simp only [Fintype.card_pi, Fintype.card_prod, Finset.prod_const, Finset.card_univ, ← sq,
      ← pow_mul]
    congr 1; simp [pow_succ']
  · congr 1 with α : 1; congr 1 with x : 1
    rw [PrimeOrderGroupFamily.naorReingoldTableEval, PrimeOrderGroupFamily.naorReingoldHybridEval,
      BitString.init_zeroExtend_succ, BitString.last_zeroExtend_succ hk]
    rcases Bool.eq_false_or_eq_true (x ⟨k, hk⟩) with hxk | hxk <;>
      simp [hxk, smul_smul, mul_comm]

/-- **Concrete fixed-group prefix-hybrid DDH bound for `nrFnRealGame`** against any `test`. -/
theorem advantage_nrFn_le_sum (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) :
    Game.advantage (nrFnRealGame F d L test) (nrFnIdealGame F d L test) ≤
      (∑ k ∈ Finset.range L, Game.advantage
        ((F.ddhRealTupleLaw d).bind (nrFnHopDDHDistinguisher F d L k test))
        ((F.ddhRandomTupleLaw d).bind (nrFnHopDDHDistinguisher F d L k test))) +
        (L : ℝ≥0) / (F.order d : ℝ≥0) := by
  rw [← nrFnHybridGame_zero F d L test, ← nrFnHybridGame_self F d L test]
  refine (Game.advantage_hybrid_le_sum (fun k => nrFnHybridGame F d L k test) L).trans
    ((Finset.sum_le_sum (g := fun k => Game.advantage
        ((F.ddhRealTupleLaw d).bind (nrFnHopDDHDistinguisher F d L k test))
        ((F.ddhRandomTupleLaw d).bind (nrFnHopDDHDistinguisher F d L k test)) +
        (F.order d : ℝ≥0)⁻¹) fun k hk => ?_).trans_eq ?_)
  · have hlt : k < L := Finset.mem_range.mp hk
    rw [show nrFnHopDDHDistinguisher F d L k test =
      nrFnLevelDDHDistinguisher F d k hlt test from funext fun _ => dite_eq_left hlt,
      ← multiDDHRealTupleLaw_nrFnLevelTest F d k hlt test,
      ← multiDDHRandomTupleLaw_nrFnLevelTest F d k hlt test]
    exact F.advantage_multiDDH_le d (BitString k) (nrFnLevelTest F d k hlt test)
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]

/-- **Concrete fixed-group prefix-hybrid DDH bound for `NRUnitKey`** (`≤ ∑ ddh + 2 * L / q`). -/
theorem advantage_nrUnitFn_le_sum (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) :
    Game.advantage (nrUnitFnRealGame F d L test) (nrFnIdealGame F d L test) ≤
      (∑ k ∈ Finset.range L, Game.advantage
        ((F.ddhRealTupleLaw d).bind (nrFnHopDDHDistinguisher F d L k test))
        ((F.ddhRandomTupleLaw d).bind (nrFnHopDDHDistinguisher F d L k test))) +
        2 * (L : ℝ≥0) / (F.order d : ℝ≥0) :=
  (Game.advantage_triangle _ (nrFnRealGame F d L test) _).trans
    ((add_le_add (advantage_nrUnitFn_nrFn_le F d L test)
      (advantage_nrFn_le_sum F d L test)).trans_eq (by ring))

/-- Setup-parameterized word-level real `NRUnitKey` PRF game against `OracleDistinguisher`. -/
@[expose] noncomputable def nrUnitWordRealGame (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ) : Game := do
  let d ← setup n; let k ← PMF.uniformOfFintype (NRUnitKey (F.order d) (inLen n))
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun request =>
      PMF.pure (F.naorReingoldWordOracle d (nrUnitEval (F.generator d) k) request.2))
    (adversary n (F.encDesc d))

/-- Pointwise-averaged bound between `nrUnitWordRealGame` and `F.naorReingoldWordRealGame`. -/
theorem advantage_nrUnitWordRealGame_le (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ) :
    Game.advantage (nrUnitWordRealGame F setup inLen adversary n)
        (F.naorReingoldWordRealGame setup inLen adversary n) ≤
      (inLen n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  let run (d : F.Desc) (fn : BitString (inLen n) → F.Carrier d) : PMF Bool :=
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun request =>
        PMF.pure (F.naorReingoldWordOracle d fn request.2)) (adversary n (F.encDesc d))
  let g₁ (d : F.Desc) : Game := nrUnitFnRealGame F d (inLen n) (run d)
  let g₂ (d : F.Desc) : Game := nrFnRealGame F d (inLen n) (run d)
  have hpoint : ∀ d : F.Desc, g₁ d true ≤ g₂ d true + (inLen n : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ ∧
      g₂ d true ≤ g₁ d true + (inLen n : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := fun d => by
    have hq0 : (F.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    simpa only [div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_inv hq0] using
      Game.apply_true_le_of_advantage_le (advantage_nrUnitFn_nrFn_le F d (inLen n) (run d))
  have hfin : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((tsum_le_tsum fun d => mul_le_mul_of_nonneg_left
      (ENNReal.inv_le_one.mpr (by exact_mod_cast (F.prime_order d).one_le)) zero_le).trans_eq
      (by simp [PMF.tsum_coe]))
  let E : ℝ≥0∞ := (inLen n : ℝ≥0∞) * ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹
  have hE_ne : E ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin
  have hdir (a b : F.Desc → Game)
      (hab : ∀ d, a d true ≤ b d true + (inLen n : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) :
      (((setup n).bind a) true).toReal ≤ (((setup n).bind b) true).toReal + E.toReal := by
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) hE_ne]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, hE_ne⟩) ?_
    simp only [PMF.bind_apply, E, ← ENNReal.tsum_mul_left, ← tsum_add]
    exact tsum_le_tsum fun d => (mul_le_mul_of_nonneg_left (hab d) zero_le).trans_eq (by ring)
  have h12' := hdir g₁ g₂ fun d => (hpoint d).1; have h21' := hdir g₂ g₁ fun d => (hpoint d).2
  change Game.advantage ((setup n).bind g₁) ((setup n).bind g₂) ≤ _
  rw [← NNReal.coe_le_coe, Game.coe_advantage]; unfold Game.succProbability
  change |(((setup n).bind g₁) true).toReal - (((setup n).bind g₂) true).toReal| ≤
    ((inLen n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ≥0)
  rw [show (((inLen n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ≥0) : ℝ) =
      E.toReal by simp only [E, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Asymptotic DDH security of the unit-exponent Naor–Reingold PRF (`nrUnitWordRealGame`)**. -/
theorem DDH.negligible_nrUnitWordGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {inLen : ℕ → ℕ}
    (hDDH : F.DDH setup) (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    Negligible fun n => Game.advantage (nrUnitWordRealGame F setup inLen adversary n)
        (F.naorReingoldWordIdealGame setup inLen adversary n) :=
  negligible_of_le
    ((hDDH.negligible_expected_inv_order.polynomiallyBounded_mul hinLen.polynomiallyBounded).add
      (hDDH.negligible_naorReingoldWordGame_ideal hinLen hadversary)) fun n =>
    (Game.advantage_triangle _ (F.naorReingoldWordRealGame setup inLen adversary n) _).trans
      (add_le_add (advantage_nrUnitWordRealGame_le F setup inLen adversary n) le_rfl)

end NRUnitSecurity

/-! ### Section 6: Unconditional End-to-End Non-Vacuity Witnesses -/

/-- Unconditional fixed-group witness on `G = ZMod 5`, `q = 5`, `g = 1`, `L = 2`, `B = 3`. -/
example :
    PerfectSemiHonestPrivate (fiprOPRFBatchProtocol (1 : ZMod 5) 5 2) (batchOTWorld 2 (ZMod 5)ˣ)
      (oprfFunctionality (nrUnitEval (1 : ZMod 5))) (fiprOPRFBatchSim (1 : ZMod 5) 5 2) ∧
    PerfectSemiHonestPrivate (fiprOPRFGroupOTProtocol (1 : ZMod 5) 5 2 3) (otWorld (ZMod 5))
      (oprfFunctionality (nrUnitEval (1 : ZMod 5))) (fiprOPRFGroupOTSim (1 : ZMod 5) 5 2 3) ∧
    ∀ (I : Finset (Fin 2))
      (x : (i : Fin 2) → (oprfSpec (NRUnitKey 5 2) (BitString 2) (ZMod 5)).Query () i)
      (D : ProtocolDistinguisher (fiprOPRFDDHOTProtocol (1 : ZMod 5) 5 2 3) I),
      semiHonestAdvantage (fiprOPRFDDHOTProtocol (1 : ZMod 5) 5 2 3) noOracleWorld
        (oprfFunctionality (nrUnitEval (1 : ZMod 5))) I (fiprOPRFDDHOTSim (1 : ZMod 5) 5 2 3 I)
        x D = ((2 * 3 : ℕ) : ℝ≥0) * ddhAdvantage 5 (1 : ZMod 5)
          (fiprOPRFDDHOTHybridDistinguisher (1 : ZMod 5) 5 2 3 I x D) :=
  ⟨perfectSemiHonestPrivate_fiprOPRFBatch (1 : ZMod 5) 5 2,
    perfectSemiHonestPrivate_fiprOPRFGroupOT (by decide) (by decide), fun I x D =>
    semiHonestAdvantage_fiprOPRFDDHOT_eq_mul_ddhAdvantage (1 : ZMod 5) 5 2 3
      (by decide) (by decide) (fun y => ⟨y, by simp⟩) I x D⟩

/-- Unconditional `PrimeOrderGroupFamily` witness on `schnorrGroups` at `(23, 11, 2)`, `L=2, B=4`.
-/
example (nSec : ℕ) :
    ∃ (F : PrimeOrderGroupFamily) (d₀ : F.Desc), F = schnorrGroups ∧ F.order d₀ = 11 ∧
      ∀ (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) →
          (oprfSpec (NRUnitKey (F.order d) 2) (BitString 2) (F.Carrier d)).Query () i)
        (D : (n : ℕ) → (d : F.Desc) →
          ProtocolDistinguisher (fiprOPRFDDHOTProbProtocol F n d 2 4) {0}),
        setupSemiHonestAdvantage (PMF.pure d₀) (fun d => fiprOPRFDDHOTProbProtocol F nSec d 2 4)
            (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) {0}
            (fun d => fiprOPRFDDHOTProbSim F nSec d 2 4 {0}) (x nSec) (D nSec) ≤
          ((2 * 4 : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) := by
  let d₀ : schnorrGroups.Desc :=
    ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  exact ⟨schnorrGroups, d₀, rfl, rfl, fun x D =>
    advantage_fiprOPRFDDHOTProb_sender_le schnorrGroups (fun _ => PMF.pure d₀) nSec 2 4
      (fun d hd => by
        rw [PMF.support_pure, Set.mem_singleton_iff] at hd
        exact hd ▸ (by decide : schnorrGroups.order d₀ ≤ 2 ^ 4)) x D⟩

end PaperLib.InformationTheory.Cryptography.ObliviousPRF
