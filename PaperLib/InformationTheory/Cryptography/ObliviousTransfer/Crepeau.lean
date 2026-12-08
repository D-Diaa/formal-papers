/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ObliviousTransfer.CrepeauRabinOT
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import Mathlib.Algebra.Ring.BooleanRing

import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Languages.Probabilistic.Vector

/-!
# Crépeau's Reduction from 1-out-of-2 Oblivious Transfer to Rabin Oblivious Transfer

This module formalizes Crépeau's (CRYPTO 1987, Theorem 1) reduction realizing 1-out-of-2 bit
oblivious transfer ($\mathrm{OT}_1^2$) from `3 * k` invocations of Rabin's erasure oblivious
transfer (`rabinOTSpec`), with statistical semi-honest security against every static coalition
and against computationally unbounded distinguishers:

1. **Sequential Rabin transfers** (`rabinSeqSchedule`, `seqRabinSteps`, `seqRabinReceived`,
   `evalWith_seqRabinSteps`): `n` sequential Rabin transfers whose `n` erasure coins are
   independent and uniform.
2. **Crépeau's protocol** (`crepeauOTProtocol`): the sender `(m₀, m₁)` feeds `3 * k` uniform bits
   `xs` to the Rabin transfers; the receiver with choice bit `c` and a uniform permutation `π`
   selects `(I₀, I₁)` (`crepeauSelectSubsets`) so that, on the good event (`CrepeauGood`: at least
   `k` received and at least `k` erased transfers), `I_c` consists of `k` received indices and
   `I_{!c}` of erased ones; the sender answers `z_b = m_b ⊕ ⨁_{j ∈ I_b} xs j` (`crepeauMask`) and
   the receiver unmasks `z_c` (`crepeauReceiverOutput`).
3. **Exact execution** (`evalWith_crepeauOTProtocol`): views and outputs are deterministic
   functions of the uniform joint randomness `ω = (xs, π, u)` (`CrepeauOmega`).
4. **Hoeffding bound** (`crepeau_badEvent_le`, `crepeauOmega_bad_le`): the bad event has
   probability at most `2 * exp (-k / 6)`, from
   `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul` with `γ = 1 / 6`.
5. **Couplings** (`crepeauSwap`, `crepeauSenderCoupling`, `crepeauShift`, `crepeauFlipMask`,
   `advantage_map_le_of_coupling`): a corrupted sender is handled by an involution of `(π, u)`
   exchanging `A` and `B`; a corrupted receiver by flipping the sender's bit at an erased index of
   `I_{!c}`, which needs `0 < k`.
6. **Security** (`semiHonestAdvantage_crepeauOT_le`, `crepeauOT_receiverPrivacy_exact`,
   `crepeauOT_output_error_le`, `crepeau_malicious_erased_exists`): statistical semi-honest
   security for every coalition with advantage at most `2 * exp (-k / 6)`, exact zero-error privacy
   of the receiver's choice bit against the sender, statistical correctness, and the pigeonhole
   obstruction for a receiver with fewer than `2 * k` received transfers.

The reverse direction ($\mathrm{OT}_1^2$ to Rabin oblivious transfer) is in
`PaperLib.InformationTheory.Cryptography.ObliviousTransfer.CrepeauOTToRabin`, and the composition
with the GMW protocol in `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.CrepeauGMW`.

## Formalization notes

* The receiver's coins are a uniform permutation `π` of the `3 * k` indices; on the good event `A`
  and `B` are the first `k` received and erased indices in the order of `π`, and otherwise the
  fallback blocks `{π j | j < k}` and `{π j | k ≤ j < 2 * k}`. Privacy of `c` is exact because
  `crepeauSwap` exchanges `A` and `B` while preserving the uniform distribution of `(π, u)`.
* The good event is `k ≤ #received ∧ k ≤ #erased`; the stated Hoeffding event
  `#received < k ∨ 2 * k ≤ #received` contains its complement.
* Security is semi-honest and statistical, against unbounded distinguishers; the simulators
  (`crepeauOTSim`) are unrestricted `ProbComp` programs.

## Main definitions

* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.CrepeauCoins`,
  `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.crepeauSelectSubsets`,
  `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.crepeauOTSchedule`,
  `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.crepeauOTProtocol`,
  `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.crepeauOTSim`
* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.CrepeauGood`,
  `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.crepeauSwap`,
  `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.crepeauShift`

## Main results

* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.evalWith_crepeauOTProtocol`
* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.crepeau_badEvent_le`
* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.semiHonestAdvantage_crepeauOT_le`
* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.crepeauOT_receiverPrivacy_exact`
* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.crepeauOT_output_error_le`
* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.crepeau_malicious_erased_exists`

## References

* C. Crépeau, *Equivalence Between Two Flavours of Oblivious Transfers*, Advances in Cryptology —
  CRYPTO '87, LNCS 293, Springer, 1988, pp. 350–354.
* M. O. Rabin, *How to Exchange Secrets with Oblivious Transfer*, Technical Report TR-81, Aiken
  Computation Laboratory, Harvard University, 1981.
* W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of the
  American Statistical Association 58(301), 1963, pp. 13–30.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousTransfer

open Cslib Cslib.Crypto.Protocols.MPC Cslib.Probability

/-! ### Sequential Rabin oblivious transfer rounds -/

/-- The schedule of `n` sequential Rabin oblivious transfers, with the sender in slot `0` and the
receiver in slot `1` of every transfer. -/
@[expose, reducible] def rabinSeqSchedule (n : ℕ) : Schedule 2 rabinOTSpec :=
  List.replicate n (.oracle () (Function.Embedding.refl (Fin 2)))

/-- `n` sequential Rabin transfers from the states `State`: in round `j` party `s` submits
`query j s` of its initial state, and at the end party `s` outputs `output s` of its initial state
and of its `n` answers, in the order of the rounds. -/
@[expose] def seqRabinSteps {Out : Fin 2 → Type} : (n : ℕ) → {State : Fin 2 → Type} →
    (Fin n → (s : Fin 2) → State s → rabinOTSpec.Query () s) →
    ((s : Fin 2) → State s → (Fin n → rabinOTSpec.Answer () s) → Out s) →
    Steps State Out (rabinSeqSchedule n)
  | 0, _, _, output => .done fun s st => output s st Fin.elim0
  | n + 1, _, query, output =>
    Steps.oracle (spec := rabinOTSpec) (op := ()) (parties := Function.Embedding.refl (Fin 2))
      (fun s st => query 0 s st)
      (seqRabinSteps n (fun j s st => query j.succ s st.1)
        fun s st ans => output s st.1 (Fin.cons (st.2 s rfl) ans))

/-- The transcript that party `i` receives along `rabinSeqSchedule n` when its answer in round
`j` is `ans j`. -/
@[expose] def seqRabinReceived : (n : ℕ) → (i : Fin 2) → (Fin n → rabinOTSpec.Answer () i) →
    (rabinSeqSchedule n).Received i
  | 0, _, _ => ()
  | n + 1, i, ans =>
    (fun s hs => (show s = i from hs) ▸ ans 0, seqRabinReceived n i fun j => ans j.succ)

/-- A uniform `Fin (n + 1) → Bool` is a uniform head bit consed onto a uniform tail. -/
private theorem uniformOfFintype_fin_succ_bool (n : ℕ) :
    PMF.uniformOfFintype (Fin (n + 1) → Bool) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (PMF.uniformOfFintype (Fin n → Bool)).map (Fin.cons b) := by
  rw [← PMF.pi_uniformOfFintype, PMF.pi_fin_succ, PMF.pi_uniformOfFintype]

/-- In the Rabin world the `n` erasure coins of `seqRabinSteps` are independent and uniform: party
`i` receives in round `j` its part of `rabinOTAnswer` on the queries of round `j` and the `j`-th
erasure coin. -/
theorem evalWith_seqRabinSteps {Out : Fin 2 → Type} (n : ℕ) {State : Fin 2 → Type}
    (query : Fin n → (s : Fin 2) → State s → rabinOTSpec.Query () s)
    (output : (s : Fin 2) → State s → (Fin n → rabinOTSpec.Answer () s) → Out s)
    (st : (i : Fin 2) → State i) :
    (seqRabinSteps n query output).evalWith rabinOTWorld st =
      (PMF.uniformOfFintype (Fin n → Bool)).map fun u i =>
        seqRabinReceived n i fun j => rabinOTAnswer (fun s => query j s (st s)) (u j) i := by
  induction n generalizing State with
  | zero =>
    rw [seqRabinSteps, Steps.evalWith_done]
    exact (PMF.map_const _ _).symm
  | succ n ih =>
    rw [seqRabinSteps, Steps.evalWith_oracle, eval_rabinOTWorld, PMF.bind_map]
    simp only [Function.comp_def, ih, PMF.map_comp]
    rw [uniformOfFintype_fin_succ_bool, PMF.map_bind]
    congr 1
    funext b
    rw [PMF.map_comp]
    congr 1
    funext u
    funext i
    refine Prod.ext (funext fun s => funext fun hs => ?_) rfl
    subst hs
    rfl

/-- The output of party `i` after `seqRabinSteps`, on the transcript in which its answers are
`ans`, is `output i` of its state and `ans`. -/
theorem outputAt_seqRabinSteps {Out : Fin 2 → Type} (n : ℕ) {State : Fin 2 → Type}
    (query : Fin n → (s : Fin 2) → State s → rabinOTSpec.Query () s)
    (output : (s : Fin 2) → State s → (Fin n → rabinOTSpec.Answer () s) → Out s)
    (i : Fin 2) (st : State i) (ans : Fin n → rabinOTSpec.Answer () i) :
    (seqRabinSteps n query output).outputAt i st (seqRabinReceived n i ans) =
      output i st ans := by
  induction n generalizing State with
  | zero => exact congrArg (output i st) (funext fun j => j.elim0)
  | succ n ih =>
    rw [seqRabinSteps, seqRabinReceived, Steps.outputAt, ih]
    exact congrArg (output i st) (Fin.cons_self_tail ans)

/-- `rabinSeqSchedule n` performs exactly `n` oracle rounds. -/
theorem oracleRounds_rabinSeqSchedule (n : ℕ) : (rabinSeqSchedule n).oracleRounds = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

/-! ### Crépeau's protocol -/

/-- Private randomness of Crépeau's protocol with security parameter `k`: the sender (party `0`)
draws `3 * k` uniform bits, to be fed to the `3 * k` Rabin transfers, and the receiver (party `1`)
draws a uniform permutation of the `3 * k` transfer indices, used to select its index subsets. -/
abbrev CrepeauCoins (k : ℕ) : Fin 2 → Type :=
  Fin.cases (Fin (3 * k) → Bool) (fun _ => Equiv.Perm (Fin (3 * k)))

/-- Package the sender's bits `xs` and the receiver's permutation `π` into a coin tuple. -/
@[expose] def crepeauCoins {k : ℕ} (xs : Fin (3 * k) → Bool) (π : Equiv.Perm (Fin (3 * k)))
    (i : Fin 2) : CrepeauCoins k i :=
  Fin.cases (motive := CrepeauCoins k) xs (fun _ => π) i

/-- Independent local coin samplers of Crépeau's protocol. -/
@[expose] noncomputable def crepeauSampleCoins (k : ℕ) (i : Fin 2) : ProbComp (CrepeauCoins k i) :=
  Fin.cases (motive := fun i => ProbComp (CrepeauCoins k i))
    (ProbComp.uniform (Fin (3 * k) → Bool))
    (fun _ => ProbComp.uniform (Equiv.Perm (Fin (3 * k)))) i

/-- The first `k` elements of `s` in the natural order of `Fin n`: the elements of `s` with fewer
than `k` smaller elements in `s`. -/
@[expose] def crepeauFirst {n : ℕ} (k : ℕ) (s : Finset (Fin n)) : Finset (Fin n) :=
  s.filter fun j => (s.filter (· < j)).card < k

/-- The set of received (non-erased) transfer indices for the erasure pattern `u`. -/
@[expose] def crepeauReceivedSet {n : ℕ} (u : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j => u j = true

/-- The set of erased transfer indices for the erasure pattern `u`. -/
@[expose] def crepeauErasedSet {n : ℕ} (u : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j => u j = false

/-- The good event of Crépeau's protocol: at least `k` of the `3 * k` transfers are received and at
least `k` are erased. -/
@[expose] def CrepeauGood (k : ℕ) (u : Fin (3 * k) → Bool) : Prop :=
  k ≤ (crepeauReceivedSet u).card ∧ k ≤ (crepeauErasedSet u).card

instance (k : ℕ) (u : Fin (3 * k) → Bool) : Decidable (CrepeauGood k u) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The receiver's pair `(A, B)` of index subsets before ordering by its choice bit: on the good
event, `A` is the first `k` received indices and `B` the first `k` erased indices in the order of
the permutation `π`; otherwise `A = {π j | j < k}` and `B = {π j | k ≤ j < 2 * k}`. -/
@[expose] def crepeauPair (k : ℕ) (u : Fin (3 * k) → Bool) (π : Equiv.Perm (Fin (3 * k))) :
    Finset (Fin (3 * k)) × Finset (Fin (3 * k)) :=
  if CrepeauGood k u then
    ((crepeauFirst k (crepeauReceivedSet (u ∘ π))).map π.toEmbedding,
      (crepeauFirst k (crepeauErasedSet (u ∘ π))).map π.toEmbedding)
  else
    ((Finset.univ.filter fun j : Fin (3 * k) => j.1 < k).map π.toEmbedding,
      (Finset.univ.filter fun j : Fin (3 * k) => k ≤ j.1 ∧ j.1 < 2 * k).map π.toEmbedding)

/-- **Receiver subset selection** in Crépeau's protocol: the receiver with choice bit `c`, erasure
pattern `u` and permutation `π` sends `(I₀, I₁) = (A, B)` if `c = false` and `(B, A)` if
`c = true`, where `(A, B) = crepeauPair k u π`; on the good event `I_c` consists of received indices
and `I_{!c}` of erased ones. -/
@[expose] def crepeauSelectSubsets (k : ℕ) (c : Bool) (u : Fin (3 * k) → Bool)
    (π : Equiv.Perm (Fin (3 * k))) : Finset (Fin (3 * k)) × Finset (Fin (3 * k)) :=
  if c then ((crepeauPair k u π).2, (crepeauPair k u π).1) else crepeauPair k u π

/-- The sender's masked messages `(m₀ + ⊕_{j ∈ I₀} xs j, m₁ + ⊕_{j ∈ I₁} xs j)`, with `+` the
exclusive or of `Bool`. -/
@[expose] def crepeauMask {n : ℕ} (m : Bool × Bool) (xs : Fin n → Bool)
    (I : Finset (Fin n) × Finset (Fin n)) : Bool × Bool :=
  (m.1 + ∑ j ∈ I.1, xs j, m.2 + ∑ j ∈ I.2, xs j)

/-- The receiver's output: unmask `z_c` with the bits it received at the indices of `I_c`, reading
an erasure as `false`. -/
@[expose] def crepeauReceiverOutput (k : ℕ) (c : Bool) (π : Equiv.Perm (Fin (3 * k)))
    (ans : Fin (3 * k) → Option Bool) (z : Bool × Bool) : Bool :=
  let I := crepeauSelectSubsets k c (fun j => (ans j).isSome) π
  (if c then z.2 else z.1) + ∑ j ∈ (if c then I.2 else I.1), (ans j).getD false

/-- The two message rounds of Crépeau's protocol: the receiver sends `(I₀, I₁)`, then the sender
sends `(z₀, z₁)`. -/
@[expose, reducible] def crepeauMsgSchedule (k : ℕ) : Schedule 2 rabinOTSpec :=
  [.message 1 0 (Finset (Fin (3 * k)) × Finset (Fin (3 * k))), .message 0 1 (Bool × Bool)]

/-- The schedule of Crépeau's protocol: `3 * k` sequential Rabin transfers, then one message from
the receiver to the sender carrying `(I₀, I₁)`, then one message from the sender to the receiver
carrying `(z₀, z₁)`. -/
@[expose, reducible] def crepeauOTSchedule (k : ℕ) : Schedule 2 rabinOTSpec :=
  rabinSeqSchedule (3 * k) ++ crepeauMsgSchedule k

/-- Party state after the `3 * k` Rabin transfers: input, coins, and the `3 * k` answers. -/
abbrev CrepeauMid (k : ℕ) (s : Fin 2) : Type :=
  ((otSpec Bool).Query () s × CrepeauCoins k s) × (Fin (3 * k) → rabinOTSpec.Answer () s)

/-- Query of party `s` in Rabin transfer `j`: the sender submits its `j`-th coin bit and the
receiver submits `()`. -/
@[expose] def crepeauQuery {k : ℕ} (j : Fin (3 * k)) (s : Fin 2) :
    (otSpec Bool).Query () s × CrepeauCoins k s → rabinOTSpec.Query () s :=
  Fin.cases (motive := fun s => (otSpec Bool).Query () s × CrepeauCoins k s →
      rabinOTSpec.Query () s)
    (fun st => st.2 j) (fun _ _ => ()) s

/-- Final output extraction of Crépeau's protocol. -/
@[expose] def crepeauOutput (k : ℕ) (s : Fin 2) :
    ((CrepeauMid k s ×
      (Round.message (spec := rabinOTSpec) 1 0
        (Finset (Fin (3 * k)) × Finset (Fin (3 * k)))).Received s) ×
      (Round.message (spec := rabinOTSpec) 0 1 (Bool × Bool)).Received s) →
      (otSpec Bool).Answer () s :=
  Fin.cases (motive := fun s => ((CrepeauMid k s ×
      (Round.message (spec := rabinOTSpec) 1 0
        (Finset (Fin (3 * k)) × Finset (Fin (3 * k)))).Received s) ×
      (Round.message (spec := rabinOTSpec) 0 1 (Bool × Bool)).Received s) →
      (otSpec Bool).Answer () s)
    (fun _ => ())
    (fun j st => crepeauReceiverOutput k st.1.1.1.1 st.1.1.1.2 st.1.1.2
      (st.2 (by rw [Subsingleton.elim j 0]; rfl))) s

/-- The two message rounds of Crépeau's protocol after the Rabin transfers. -/
@[expose] def crepeauTail (k : ℕ) :
    Steps (CrepeauMid k) ((otSpec Bool).Answer ()) (crepeauMsgSchedule k) :=
  Steps.message (sender := 1) (receiver := 0)
    (fun st => crepeauSelectSubsets k st.1.1 (fun j => (st.2 j).isSome) st.1.2)
    (Steps.message (sender := 0) (receiver := 1)
      (fun st => crepeauMask st.1.1.1 st.1.1.2 (st.2 rfl))
      (Steps.done (crepeauOutput k)))

/-- **Crépeau's protocol** (CRYPTO 1987, Theorem 1) realizing 1-out-of-2 bit oblivious transfer
from `3 * k` Rabin oblivious transfers of uniform sender bits, one receiver message `(I₀, I₁)` and
one sender message `(z₀, z₁)`. -/
@[expose] noncomputable def crepeauOTProtocol (k : ℕ) :
    Protocol 2 rabinOTSpec (crepeauOTSchedule k) ((otSpec Bool).Query ()) (CrepeauCoins k)
      ((otSpec Bool).Answer ()) where
  sampleCoins := crepeauSampleCoins k
  steps := (seqRabinSteps (3 * k) crepeauQuery (fun _ st ans => (st, ans))).append (crepeauTail k)

/-! ### Exact execution characterization -/

/-- The joint randomness of an execution of Crépeau's protocol: the sender's bits `xs`, the
receiver's permutation `π` and the erasure pattern `u` of the `3 * k` Rabin transfers. -/
abbrev CrepeauOmega (k : ℕ) : Type :=
  (Fin (3 * k) → Bool) × Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool)

/-- The answer of Rabin transfer `j` to party `i` on inputs `x` and randomness `ω`. -/
@[expose] def crepeauRealAns (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i)
    (ω : CrepeauOmega k) (i : Fin 2) (j : Fin (3 * k)) : rabinOTSpec.Answer () i :=
  rabinOTAnswer (fun s => crepeauQuery j s (x s, crepeauCoins ω.1 ω.2.1 s)) (ω.2.2 j) i

/-- The receiver's subsets `(I₀, I₁)` on inputs `x` and randomness `ω`. -/
@[expose] def crepeauSets (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i)
    (ω : CrepeauOmega k) : Finset (Fin (3 * k)) × Finset (Fin (3 * k)) :=
  crepeauSelectSubsets k (x 1) ω.2.2 ω.2.1

/-- The sender's masked messages `(z₀, z₁)` on inputs `x` and randomness `ω`. -/
@[expose] def crepeauZ (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i)
    (ω : CrepeauOmega k) : Bool × Bool :=
  crepeauMask (x 0) ω.1 (crepeauSets k x ω)

/-- The transcript received by party `i` on inputs `x` and randomness `ω`. -/
@[expose] def crepeauReceived (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i)
    (ω : CrepeauOmega k) (i : Fin 2) : (crepeauOTSchedule k).Received i :=
  Schedule.Received.append (seqRabinReceived (3 * k) i (crepeauRealAns k x ω i))
    (Round.deliverMessage (crepeauSets k x ω) i, Round.deliverMessage (crepeauZ k x ω) i, ())

/-- The view of party `i` on inputs `x` and randomness `ω`. -/
@[expose] def crepeauView (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i)
    (ω : CrepeauOmega k) (i : Fin 2) :
    PartyView ((otSpec Bool).Query ()) (CrepeauCoins k) (crepeauOTSchedule k) i :=
  ⟨x i, crepeauCoins ω.1 ω.2.1 i, crepeauReceived k x ω i⟩

/-- The outputs of both parties on inputs `x` and randomness `ω`. -/
@[expose] def crepeauOutputs (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i)
    (ω : CrepeauOmega k) (i : Fin 2) : (otSpec Bool).Answer () i :=
  Fin.cases (motive := fun i => (otSpec Bool).Answer () i) ()
    (fun _ => crepeauReceiverOutput k (x 1) ω.2.1 (crepeauRealAns k x ω 1) (crepeauZ k x ω)) i

/-- The receiver reads the erasure pattern off its answers. -/
theorem isSome_crepeauRealAns (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i)
    (ω : CrepeauOmega k) : (fun j => (crepeauRealAns k x ω 1 j).isSome) = ω.2.2 := by
  funext j
  simp only [crepeauRealAns, rabinOTAnswer_one]
  cases ω.2.2 j <;> rfl

private theorem eval_pi_crepeauSampleCoins (k : ℕ) :
    ProbComp.eval (OracleComp.pi (crepeauSampleCoins k)) =
      (PMF.uniformOfFintype (Fin (3 * k) → Bool)).bind fun xs =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin (3 * k)))).map (crepeauCoins xs) := by
  have : ∀ i : Fin 2, Fintype (CrepeauCoins k i) := fun i =>
    Fin.cases (inferInstanceAs (Fintype (Fin (3 * k) → Bool)))
      (fun _ => inferInstanceAs (Fintype (Equiv.Perm (Fin (3 * k))))) i
  ext c
  have hc : c = crepeauCoins (c 0) (c 1) := by
    funext i
    fin_cases i <;> rfl
  rw [ProbComp.eval_pi, PMF.pi_apply, Fin.prod_univ_two, PMF.bind_apply,
    tsum_eq_single (show Fin (3 * k) → Bool from c 0)]
  · rw [PMF.map_apply, tsum_eq_single (show Equiv.Perm (Fin (3 * k)) from c 1)]
    · split_ifs with h
      · change ProbComp.eval (ProbComp.uniform (Fin (3 * k) → Bool)) (c 0) *
          ProbComp.eval (ProbComp.uniform (Equiv.Perm (Fin (3 * k)))) (c 1) = _
        rw [ProbComp.eval_uniform, ProbComp.eval_uniform]
      · exact absurd hc h
    · intro π hπ
      split_ifs with h
      · exact absurd (by rw [h]; rfl) hπ
      · rfl
  · intro xs hxs
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro π
    split_ifs with h
    · exact absurd (by rw [h]; rfl) hxs
    · rfl

/-- The interaction of Crépeau's protocol from the coins `crepeauCoins xs π`: the transcripts are
`crepeauReceived` of a uniform erasure pattern. -/
theorem evalWith_crepeauOTProtocol_steps (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i)
    (xs : Fin (3 * k) → Bool) (π : Equiv.Perm (Fin (3 * k))) :
    (crepeauOTProtocol k).steps.evalWith rabinOTWorld (fun i => (x i, crepeauCoins xs π i)) =
      (PMF.uniformOfFintype (Fin (3 * k) → Bool)).map fun u =>
        crepeauReceived k x (xs, π, u) := by
  simp only [crepeauOTProtocol]
  rw [Steps.evalWith_append, evalWith_seqRabinSteps, PMF.bind_map]
  simp only [Function.comp_def, outputAt_seqRabinSteps, crepeauTail, Steps.evalWith_message,
    Steps.evalWith_done, PMF.pure_map]
  refine congrArg _ (funext fun u => ?_)
  have h : (fun j => (rabinOTAnswer (fun s => crepeauQuery j s (x s, crepeauCoins xs π s))
      (u j) 1).isSome) = u := isSome_crepeauRealAns k x (xs, π, u)
  rw [h]
  rfl

/-- **Exact execution of Crépeau's protocol** in the Rabin world: the views and outputs are the
deterministic functions `crepeauView` and `crepeauOutputs` of the uniform joint randomness
`ω = (xs, π, u)`. -/
theorem evalWith_crepeauOTProtocol (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i) :
    (crepeauOTProtocol k).evalWith rabinOTWorld x =
      (PMF.uniformOfFintype (CrepeauOmega k)).map fun ω =>
        (crepeauView k x ω, crepeauOutputs k x ω) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (crepeauSampleCoins k))).bind _ = _
  rw [eval_pi_crepeauSampleCoins, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, evalWith_crepeauOTProtocol_steps, PMF.map_comp]
  simp only [PMF.uniformOfFintype_bind_map]
  refine congrArg (fun F => PMF.map F _) (funext fun ω => Prod.ext rfl (funext fun i => ?_))
  simp only [Protocol.outputOfView, crepeauOTProtocol, crepeauReceived, Steps.outputAt_append,
    outputAt_seqRabinSteps]
  fin_cases i <;> rfl

/-! ### Simulators -/

/-- The input tuple on which the simulator of the coalition `I` replays Crépeau's protocol, built
from the coalition's inputs `xI` and outputs `yI` only: a corrupted party keeps its input; an honest
receiver is replaced by choice bit `false`; an honest sender facing a corrupted receiver with choice
bit `c` and output `y` is replaced by the messages `(y, false)` if `c = false` and `(false, y)` if
`c = true`. -/
@[expose] def crepeauSimInput (I : Finset (Fin 2)) (xI : (i : I) → (otSpec Bool).Query () i)
    (yI : (i : I) → (otSpec Bool).Answer () i) : (i : Fin 2) → (otSpec Bool).Query () i :=
  Fin.cases (motive := fun i => (otSpec Bool).Query () i)
    (if h0 : (0 : Fin 2) ∈ I then xI ⟨0, h0⟩
      else if h1 : (1 : Fin 2) ∈ I then
        (if (show Bool from xI ⟨1, h1⟩) = true then (false, (show Bool from yI ⟨1, h1⟩))
          else ((show Bool from yI ⟨1, h1⟩), false))
      else (false, false))
    (fun _ => if h1 : (1 : Fin 2) ∈ I then (show Bool from xI ⟨1, h1⟩) else false)

/-- The simulator of the coalition `I` for Crépeau's protocol: it samples fresh joint randomness
`ω` and returns the coalition's views of an honest execution on `crepeauSimInput I xI yI`. -/
@[expose] noncomputable def crepeauOTSim (k : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (crepeauOTSchedule k) ((otSpec Bool).Query ()) (CrepeauCoins k)
      ((otSpec Bool).Answer ()) I :=
  fun xI yI => do
    let ω ← ProbComp.uniform (CrepeauOmega k)
    return fun i => crepeauView k (crepeauSimInput I xI yI) ω i.1


/-! ### The bad event and its Hoeffding bound -/

/-- **Hoeffding bound on Crépeau's bad event**: among `3 * k` independent fair erasures, fewer than
`k` or at least `2 * k` received transfers occur with probability at most `2 * exp (-k / 6)`. -/
theorem crepeau_badEvent_le (k : ℕ) :
    ((ProbComp.eval (ProbComp.uniform (Fin (3 * k) → Bool))).toOuterMeasure
      {u | (Finset.univ.filter fun j => u j = true).card < k ∨
        2 * k ≤ (Finset.univ.filter fun j => u j = true).card}).toReal ≤
      2 * Real.exp (-(k : ℝ) / 6) := by
  rw [ProbComp.eval_uniform, ← PMF.pi_uniformOfFintype]
  have h := PMF.pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin (3 * k) => PMF.uniformOfFintype Bool)
    (fun _ a => if a then (1 : ℝ) else 0) (by intro _ a _; cases a <;> simp)
    (γ := 1 / 6) (by norm_num)
  have hmean : (∑ i : Fin (3 * k), ∑ a : Bool,
      ((PMF.uniformOfFintype Bool) a).toReal * (if a then (1 : ℝ) else 0)) = 3 * k / 2 := by
    simp [PMF.uniformOfFintype_apply]
    ring
  have hsum : ∀ u : Fin (3 * k) → Bool,
      (∑ i, (if u i then (1 : ℝ) else 0)) =
        ((Finset.univ.filter fun j => u j = true).card : ℝ) := by
    intro u
    rw [Finset.sum_boole]
  have hexp : -2 * (Fintype.card (Fin (3 * k)) : ℝ) * (1 / 6) ^ 2 = -(k : ℝ) / 6 := by
    simp only [Fintype.card_fin]
    push_cast
    ring
  rw [hexp] at h
  refine le_trans (ENNReal.toReal_mono ?_ (MeasureTheory.OuterMeasure.mono _ ?_)) h
  · exact PMF.toOuterMeasure_ne_top _ _
  · intro u hu
    simp only [Set.mem_ofPred_eq, hmean, hsum, Fintype.card_fin] at hu ⊢
    push_cast
    rcases hu with hu | hu
    · have : ((Finset.univ.filter fun j => u j = true).card : ℝ) + 1 ≤ k := by
        exact_mod_cast hu
      rw [abs_sub_comm]
      exact le_abs.mpr (Or.inl (by linarith))
    · have : (2 * k : ℝ) ≤ (Finset.univ.filter fun j => u j = true).card := by
        exact_mod_cast hu
      exact le_abs.mpr (Or.inl (by linarith))


/-! ### Combinatorics of the subset selection -/

theorem crepeauFirst_subset {n : ℕ} (k : ℕ) (s : Finset (Fin n)) : crepeauFirst k s ⊆ s :=
  Finset.filter_subset _ _

theorem min'_mem_crepeauFirst {n k : ℕ} (hk : 0 < k) (s : Finset (Fin n)) (hs : s.Nonempty) :
    s.min' hs ∈ crepeauFirst k s := by
  refine Finset.mem_filter.mpr ⟨s.min'_mem hs, ?_⟩
  rw [Finset.card_eq_zero.mpr]
  · exact hk
  · exact Finset.filter_eq_empty_iff.mpr fun j hj => not_lt.mpr (s.min'_le j hj)

theorem crepeauReceivedSet_not {n : ℕ} (u : Fin n → Bool) :
    crepeauReceivedSet (fun j => !u j) = crepeauErasedSet u := by
  ext j
  simp [crepeauReceivedSet, crepeauErasedSet]

theorem crepeauErasedSet_not {n : ℕ} (u : Fin n → Bool) :
    crepeauErasedSet (fun j => !u j) = crepeauReceivedSet u := by
  ext j
  simp [crepeauReceivedSet, crepeauErasedSet]

theorem crepeauGood_not_iff {k : ℕ} (u : Fin (3 * k) → Bool) :
    CrepeauGood k (fun j => !u j) ↔ CrepeauGood k u := by
  simp only [CrepeauGood, crepeauReceivedSet_not, crepeauErasedSet_not]
  exact and_comm

/-- On the good event, `A` consists of received indices. -/
theorem crepeauPair_fst_subset {k : ℕ} {u : Fin (3 * k) → Bool} (hu : CrepeauGood k u)
    (π : Equiv.Perm (Fin (3 * k))) : (crepeauPair k u π).1 ⊆ crepeauReceivedSet u := by
  intro j hj
  simp only [crepeauPair, hu, ↓reduceIte, Finset.mem_map_equiv] at hj
  have := crepeauFirst_subset k _ hj
  simpa [crepeauReceivedSet] using this

/-- On the good event, `B` consists of erased indices. -/
theorem crepeauPair_snd_subset {k : ℕ} {u : Fin (3 * k) → Bool} (hu : CrepeauGood k u)
    (π : Equiv.Perm (Fin (3 * k))) : (crepeauPair k u π).2 ⊆ crepeauErasedSet u := by
  intro j hj
  simp only [crepeauPair, hu, ↓reduceIte, Finset.mem_map_equiv] at hj
  have := crepeauFirst_subset k _ hj
  simpa [crepeauErasedSet] using this

/-- On the good event with `0 < k`, `B` is nonempty. -/
theorem crepeauPair_snd_nonempty {k : ℕ} (hk : 0 < k) {u : Fin (3 * k) → Bool}
    (hu : CrepeauGood k u) (π : Equiv.Perm (Fin (3 * k))) : (crepeauPair k u π).2.Nonempty := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le hk hu.2)
  have hne : (crepeauErasedSet (u ∘ π)).Nonempty :=
    ⟨π.symm j, by simpa [crepeauErasedSet] using hj⟩
  refine ⟨π ((crepeauErasedSet (u ∘ π)).min' hne), ?_⟩
  simp only [crepeauPair, hu, ↓reduceIte]
  exact Finset.mem_map_of_mem _ (min'_mem_crepeauFirst hk _ hne)


/-! ### Exact receiver privacy: the swap involution -/

/-- The involution of `Fin (3 * k)` exchanging the blocks `[0, k)` and `[k, 2 * k)`. -/
@[expose] def crepeauBlockSwapFun (k : ℕ) (j : Fin (3 * k)) : Fin (3 * k) :=
  if h : j.1 < k then ⟨j.1 + k, by omega⟩ else if j.1 < 2 * k then ⟨j.1 - k, by omega⟩ else j

theorem crepeauBlockSwapFun_involutive (k : ℕ) : Function.Involutive (crepeauBlockSwapFun k) := by
  rintro ⟨j, hj⟩
  by_cases h1 : j < k
  · have h2 : ¬j + k < k := by omega
    have h3 : j + k < 2 * k := by omega
    simp [crepeauBlockSwapFun, h1, h2, h3]
  · by_cases h2 : j < 2 * k
    · have h3 : j - k < k := by omega
      simp only [crepeauBlockSwapFun, h1, h2, h3, ↓reduceDIte, ↓reduceIte, Fin.mk.injEq]
      omega
    · simp [crepeauBlockSwapFun, h1, h2]

/-- The block exchange as a permutation. -/
@[expose] def crepeauBlockSwap (k : ℕ) : Equiv.Perm (Fin (3 * k)) :=
  (crepeauBlockSwapFun_involutive k).toPerm

private theorem map_blockSwap_lt (k : ℕ) :
    (Finset.univ.filter fun j : Fin (3 * k) => j.1 < k).map (crepeauBlockSwap k).toEmbedding =
      Finset.univ.filter fun j : Fin (3 * k) => k ≤ j.1 ∧ j.1 < 2 * k := by
  ext ⟨j, hj⟩
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and, crepeauBlockSwap,
    Function.Involutive.toPerm_symm, Function.Involutive.coe_toPerm, crepeauBlockSwapFun]
  split_ifs <;> simp_all <;> omega

private theorem map_blockSwap_mid (k : ℕ) :
    (Finset.univ.filter fun j : Fin (3 * k) => k ≤ j.1 ∧ j.1 < 2 * k).map
        (crepeauBlockSwap k).toEmbedding =
      Finset.univ.filter fun j : Fin (3 * k) => j.1 < k := by
  ext ⟨j, hj⟩
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and, crepeauBlockSwap,
    Function.Involutive.toPerm_symm, Function.Involutive.coe_toPerm, crepeauBlockSwapFun]
  split_ifs <;> simp_all <;> omega

/-- The swap involution on `(π, u)`: on the good event it complements the erasure pattern, and
otherwise it exchanges the two fallback blocks of `π`. -/
@[expose] def crepeauSwapFun (k : ℕ) (p : Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool)) :
    Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool) :=
  if CrepeauGood k p.2 then (p.1, fun j => !p.2 j) else (p.1 * crepeauBlockSwap k, p.2)

theorem crepeauSwapFun_involutive (k : ℕ) : Function.Involutive (crepeauSwapFun k) := by
  rintro ⟨π, u⟩
  by_cases hu : CrepeauGood k u
  · have hu' : CrepeauGood k (fun j => !u j) := (crepeauGood_not_iff u).mpr hu
    simp [crepeauSwapFun, hu, hu']
  · have hτ : crepeauBlockSwap k * crepeauBlockSwap k = 1 :=
      Equiv.ext fun j => crepeauBlockSwapFun_involutive k j
    simp [crepeauSwapFun, hu, mul_assoc, hτ]

/-- The swap involution as a permutation. -/
@[expose] def crepeauSwap (k : ℕ) :
    Equiv.Perm (Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool)) :=
  (crepeauSwapFun_involutive k).toPerm

/-- The swap involution exchanges `A` and `B`. -/
theorem crepeauPair_crepeauSwap (k : ℕ) (p : Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool)) :
    crepeauPair k (crepeauSwap k p).2 (crepeauSwap k p).1 =
      ((crepeauPair k p.2 p.1).2, (crepeauPair k p.2 p.1).1) := by
  rcases p with ⟨π, u⟩
  by_cases hu : CrepeauGood k u
  · have hu' : CrepeauGood k (fun j => !u j) := (crepeauGood_not_iff u).mpr hu
    simp only [crepeauSwap, Function.Involutive.coe_toPerm, crepeauSwapFun, hu, ↓reduceIte,
      crepeauPair, hu']
    have h1 : crepeauReceivedSet ((fun j => !u j) ∘ π) = crepeauErasedSet (u ∘ π) :=
      crepeauReceivedSet_not (u ∘ π)
    have h2 : crepeauErasedSet ((fun j => !u j) ∘ π) = crepeauReceivedSet (u ∘ π) :=
      crepeauErasedSet_not (u ∘ π)
    rw [h1, h2]
  · simp only [crepeauSwap, Function.Involutive.coe_toPerm, crepeauSwapFun, hu, ↓reduceIte,
      crepeauPair]
    rw [Equiv.Perm.mul_def, Equiv.trans_toEmbedding, ← Finset.map_map, ← Finset.map_map,
      map_blockSwap_lt, map_blockSwap_mid]

/-- The swap involution maps the receiver's subsets for choice bit `true` to those for `false`. -/
theorem crepeauSelectSubsets_crepeauSwap (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool)) :
    crepeauSelectSubsets k true (crepeauSwap k p).2 (crepeauSwap k p).1 =
      crepeauSelectSubsets k false p.2 p.1 := by
  simp only [crepeauSelectSubsets, crepeauPair_crepeauSwap, ↓reduceIte, Bool.false_eq_true]


/-! ### Distinguishing advantage under a coupling -/

/-- Two kernels that agree off `bad` have advantage at most the probability of `bad`. -/
theorem advantage_bind_le_of_eq_off {Ω : Type*} (d : PMF Ω) (f g : Ω → PMF Bool) (bad : Set Ω)
    (h : ∀ ω, ω ∉ bad → f ω = g ω) :
    (Crypto.Game.advantage (d.bind f) (d.bind g) : ℝ) ≤ (d.toOuterMeasure bad).toReal := by
  have key : ∀ f g : Ω → PMF Bool, (∀ ω, ω ∉ bad → f ω = g ω) →
      (d.bind f) true ≤ (d.bind g) true + d.toOuterMeasure bad := by
    intro f g h
    rw [PMF.bind_apply, PMF.bind_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    refine tsum_le_tsum fun ω => ?_
    by_cases hω : ω ∈ bad
    · rw [Set.indicator_of_mem hω]
      calc d ω * f ω true ≤ d ω * 1 := mul_le_mul_right (PMF.coe_le_one _ _) _
        _ = d ω := mul_one _
        _ ≤ _ := le_add_self
    · rw [Set.indicator_of_notMem hω, h ω hω, add_zero]
  exact Crypto.Game.advantage_le_of_apply_le (PMF.toOuterMeasure_ne_top _ _) (key f g h)
    (key g f fun ω hω => (h ω hω).symm)

/-- **Coupling bound.** If `F ω = G (σ ω)` off `bad` for a permutation `σ`, then every test
distinguishes the images of the uniform distribution under `F` and `G` with advantage at most the
probability of `bad`. -/
theorem advantage_map_le_of_coupling {Ω β : Type*} [Fintype Ω] [Nonempty Ω] (F G : Ω → β)
    (σ : Ω ≃ Ω) (bad : Set Ω) (h : ∀ ω, ω ∉ bad → F ω = G (σ ω)) (D : β → PMF Bool) :
    (Crypto.Game.advantage (((PMF.uniformOfFintype Ω).map F).bind D)
      (((PMF.uniformOfFintype Ω).map G).bind D) : ℝ) ≤
      ((PMF.uniformOfFintype Ω).toOuterMeasure bad).toReal := by
  have hG : (PMF.uniformOfFintype Ω).map G = (PMF.uniformOfFintype Ω).map (G ∘ σ) := by
    rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
  rw [hG, PMF.bind_map, PMF.bind_map]
  exact advantage_bind_le_of_eq_off _ _ _ bad fun ω hω => by
    simp only [Function.comp_apply, h ω hω]

theorem card_crepeauReceivedSet_add_card_crepeauErasedSet {n : ℕ} (u : Fin n → Bool) :
    (crepeauReceivedSet u).card + (crepeauErasedSet u).card = n := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j : Fin n => u j = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- The bad event of the joint randomness has probability at most `2 * exp (-k / 6)`. -/
theorem crepeauOmega_bad_le (k : ℕ) :
    ((PMF.uniformOfFintype (CrepeauOmega k)).toOuterMeasure
      {ω | ¬CrepeauGood k ω.2.2}).toReal ≤ 2 * Real.exp (-(k : ℝ) / 6) := by
  have hmap : (PMF.uniformOfFintype (CrepeauOmega k)).map (fun ω => ω.2.2) =
      PMF.uniformOfFintype (Fin (3 * k) → Bool) := by
    rw [show (fun ω : CrepeauOmega k => ω.2.2) = Prod.snd ∘ Prod.snd from rfl, ← PMF.map_comp,
      PMF.uniformOfFintype_prod_map_snd, PMF.uniformOfFintype_prod_map_snd]
  calc _ = ((PMF.uniformOfFintype (Fin (3 * k) → Bool)).toOuterMeasure
        {u | ¬CrepeauGood k u}).toReal := by
        rw [← hmap, PMF.toOuterMeasure_map_apply]
        rfl
    _ ≤ ((ProbComp.eval (ProbComp.uniform (Fin (3 * k) → Bool))).toOuterMeasure
        {u | (Finset.univ.filter fun j => u j = true).card < k ∨
          2 * k ≤ (Finset.univ.filter fun j => u j = true).card}).toReal := by
        rw [ProbComp.eval_uniform]
        refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.OuterMeasure.mono _ fun u hu => ?_)
        have hc := card_crepeauReceivedSet_add_card_crepeauErasedSet u
        simp only [Set.mem_ofPred_eq, CrepeauGood, not_and_or, not_le] at hu ⊢
        change (crepeauReceivedSet u).card < k ∨ 2 * k ≤ (crepeauReceivedSet u).card
        omega
    _ ≤ _ := crepeau_badEvent_le k

/-! ### Correctness on the good event -/

theorem isSome_ite_some {n : ℕ} (u xs : Fin n → Bool) :
    (fun j => (if u j then some (xs j) else none).isSome) = u := by
  funext j
  cases u j <;> rfl

/-- On the good event the receiver outputs `m_c`. -/
theorem crepeauReceiverOutput_correct {k : ℕ} (m : Bool × Bool) (c : Bool)
    (xs : Fin (3 * k) → Bool) (π : Equiv.Perm (Fin (3 * k))) {u : Fin (3 * k) → Bool}
    (hu : CrepeauGood k u) :
    crepeauReceiverOutput k c π (fun j => if u j then some (xs j) else none)
      (crepeauMask m xs (crepeauSelectSubsets k c u π)) = if c then m.2 else m.1 := by
  have hA : ∀ j ∈ (crepeauPair k u π).1,
      (if u j then some (xs j) else none).getD false = xs j := by
    intro j hj
    have := crepeauPair_fst_subset hu π hj
    simp only [crepeauReceivedSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
    simp [this]
  simp only [crepeauReceiverOutput, isSome_ite_some]
  cases c
  · simp only [crepeauSelectSubsets, crepeauMask, Bool.false_eq_true, ↓reduceIte,
      Finset.sum_congr rfl hA, add_assoc, BooleanRing.add_self, add_zero]
  · simp only [crepeauSelectSubsets, crepeauMask, ↓reduceIte, Finset.sum_congr rfl hA, add_assoc,
      BooleanRing.add_self, add_zero]

/-- On the good event both outputs are the ideal outputs. -/
theorem crepeauOutputs_eq_of_good {k : ℕ} (x : (i : Fin 2) → (otSpec Bool).Query () i)
    (ω : CrepeauOmega k) (hu : CrepeauGood k ω.2.2) : crepeauOutputs k x ω = otOutputs x := by
  funext i
  fin_cases i
  · rfl
  · exact crepeauReceiverOutput_correct (x 0) (x 1) ω.1 ω.2.1 hu


/-! ### Congruences of views -/

/-- The receiver's Rabin answers. -/
theorem crepeauRealAns_one (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i)
    (ω : CrepeauOmega k) :
    crepeauRealAns k x ω 1 = fun j => if ω.2.2 j then some (ω.1 j) else none := rfl

/-- The sender's transcript depends only on the receiver's subsets. -/
theorem crepeauReceived_zero_congr {k : ℕ} {x x' : (i : Fin 2) → (otSpec Bool).Query () i}
    {ω ω' : CrepeauOmega k} (h : crepeauSets k x ω = crepeauSets k x' ω') :
    crepeauReceived k x ω 0 = crepeauReceived k x' ω' 0 := by
  have h1 : crepeauRealAns k x ω 0 = crepeauRealAns k x' ω' 0 := funext fun _ => rfl
  have h2 : Round.deliverMessage (spec := rabinOTSpec) (sender := (0 : Fin 2)) (receiver := 1)
      (crepeauZ k x ω) 0 = Round.deliverMessage (crepeauZ k x' ω') 0 :=
    Round.received_message_eq_of_ne (by decide) _ _
  simp only [crepeauReceived]
  rw [h, h1, h2]

/-- The receiver's transcript depends only on its Rabin answers and the masked messages. -/
theorem crepeauReceived_one_congr {k : ℕ} {x x' : (i : Fin 2) → (otSpec Bool).Query () i}
    {ω ω' : CrepeauOmega k} (hans : crepeauRealAns k x ω 1 = crepeauRealAns k x' ω' 1)
    (hz : crepeauZ k x ω = crepeauZ k x' ω') :
    crepeauReceived k x ω 1 = crepeauReceived k x' ω' 1 := by
  have h2 : Round.deliverMessage (spec := rabinOTSpec) (sender := (1 : Fin 2)) (receiver := 0)
      (crepeauSets k x ω) 1 = Round.deliverMessage (crepeauSets k x' ω') 1 :=
    Round.received_message_eq_of_ne (by decide) _ _
  simp only [crepeauReceived]
  rw [hans, hz, h2]


/-! ### Sender view: the swap coupling -/

/-- The coupling for a corrupted sender: the swap involution on `(π, u)` when the receiver's choice
bit is `c = true`, and the identity when `c = false`. -/
@[expose] def crepeauSenderCoupling (k : ℕ) (c : Bool) : Equiv.Perm (CrepeauOmega k) :=
  if c then Equiv.prodCongr (Equiv.refl _) (crepeauSwap k) else Equiv.refl _

theorem crepeauSelectSubsets_senderCoupling (k : ℕ) (c : Bool) (ω : CrepeauOmega k) :
    crepeauSelectSubsets k c (crepeauSenderCoupling k c ω).2.2 (crepeauSenderCoupling k c ω).2.1 =
      crepeauSelectSubsets k false ω.2.2 ω.2.1 := by
  cases c
  · rfl
  · exact crepeauSelectSubsets_crepeauSwap k ω.2

theorem crepeauGood_senderCoupling {k : ℕ} (c : Bool) {ω : CrepeauOmega k}
    (hu : CrepeauGood k ω.2.2) : CrepeauGood k (crepeauSenderCoupling k c ω).2.2 := by
  cases c
  · exact hu
  · simp only [crepeauSenderCoupling, ↓reduceIte, Equiv.prodCongr_apply, crepeauSwap,
      Function.Involutive.coe_toPerm, crepeauSwapFun, hu, Prod.map_snd]
    exact (crepeauGood_not_iff _).mpr hu

/-- The sender's view under the swap coupling is its view against choice bit `false`. -/
theorem crepeauView_zero_senderCoupling (k : ℕ) (x x' : (i : Fin 2) → (otSpec Bool).Query () i)
    (h0 : x' 0 = x 0) (h1 : (show Bool from x' 1) = false) (ω : CrepeauOmega k) :
    crepeauView k x (crepeauSenderCoupling k (x 1) ω) 0 = crepeauView k x' ω 0 := by
  have hc : (crepeauSenderCoupling k (x 1) ω).1 = ω.1 := by
    unfold crepeauSenderCoupling
    split_ifs <;> rfl
  refine PartyView.ext h0.symm (by simp only [crepeauView, crepeauCoins, hc]; rfl)
    (crepeauReceived_zero_congr ?_)
  exact (crepeauSelectSubsets_senderCoupling k (x 1) ω).trans
    (congrArg (fun c => crepeauSelectSubsets k c ω.2.2 ω.2.1) h1.symm)

/-! ### Receiver view: the flip coupling -/

/-- The flip mask: on the good event with nonempty `B`, the bit `b` at the least index of `B`
(an erased index), and `0` elsewhere. -/
@[expose] def crepeauFlipMask (k : ℕ) (b : Bool)
    (p : Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool)) (j : Fin (3 * k)) : Bool :=
  if h : CrepeauGood k p.2 ∧ (crepeauPair k p.2 p.1).2.Nonempty then
    (if j = (crepeauPair k p.2 p.1).2.min' h.2 then b else 0)
  else 0

/-- Adding a mask `g (π, u)` to the sender's bits is an involution of the joint randomness. -/
@[expose] def crepeauShift (k : ℕ)
    (g : Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool) → Fin (3 * k) → Bool) :
    Equiv.Perm (CrepeauOmega k) :=
  Function.Involutive.toPerm (fun ω => (ω.1 + g ω.2, ω.2)) (by
    rintro ⟨xs, p⟩
    ext j <;> simp [add_assoc, BooleanRing.add_self])

private theorem flip_facts {k : ℕ} (hk : 0 < k) {u : Fin (3 * k) → Bool}
    (hu : CrepeauGood k u) (π : Equiv.Perm (Fin (3 * k))) :
    ∃ h : CrepeauGood k u ∧ (crepeauPair k u π).2.Nonempty,
      (crepeauPair k u π).2.min' h.2 ∈ (crepeauPair k u π).2 ∧
      (crepeauPair k u π).2.min' h.2 ∉ (crepeauPair k u π).1 ∧
      u ((crepeauPair k u π).2.min' h.2) = false := by
  refine ⟨⟨hu, crepeauPair_snd_nonempty hk hu π⟩, Finset.min'_mem _ _, ?_, ?_⟩
  · intro hA
    have h1 := crepeauPair_fst_subset hu π hA
    have h2 := crepeauPair_snd_subset hu π (Finset.min'_mem _ (crepeauPair_snd_nonempty hk hu π))
    simp only [crepeauReceivedSet, crepeauErasedSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  · have h2 := crepeauPair_snd_subset hu π (Finset.min'_mem _ (crepeauPair_snd_nonempty hk hu π))
    simpa [crepeauErasedSet] using h2

theorem sum_add_crepeauFlipMask {k : ℕ} (b : Bool)
    (p : Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool)) (xs : Fin (3 * k) → Bool)
    (h : CrepeauGood k p.2 ∧ (crepeauPair k p.2 p.1).2.Nonempty) (T : Finset (Fin (3 * k))) :
    ∑ j ∈ T, (xs + crepeauFlipMask k b p) j =
      ∑ j ∈ T, xs j + (if (crepeauPair k p.2 p.1).2.min' h.2 ∈ T then b else 0) := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, crepeauFlipMask, h, and_self, ↓reduceDIte,
    Finset.sum_ite_eq']

/-- Under the flip coupling the masked messages against `m` are those against `m'`, where `m'`
keeps `m_c` and replaces `m_{!c}` by `false`. -/
theorem crepeauMask_flip {k : ℕ} (hk : 0 < k) (m : Bool × Bool) (c : Bool)
    (xs : Fin (3 * k) → Bool) (π : Equiv.Perm (Fin (3 * k))) {u : Fin (3 * k) → Bool}
    (hu : CrepeauGood k u) :
    crepeauMask m (xs + crepeauFlipMask k (if c then m.1 else m.2) (π, u))
        (crepeauSelectSubsets k c u π) =
      crepeauMask (if c then (false, m.2) else (m.1, false)) xs (crepeauSelectSubsets k c u π) := by
  obtain ⟨h, hB, hA, -⟩ := flip_facts hk hu π
  cases c
  · simp only [crepeauMask, crepeauSelectSubsets, Bool.false_eq_true, ↓reduceIte,
      sum_add_crepeauFlipMask _ (π, u) xs h, hB, hA, add_zero, Prod.mk.injEq, true_and]
    generalize ∑ j ∈ (crepeauPair k u π).2, xs j = s
    cases m.2 <;> cases s <;> rfl
  · simp only [crepeauMask, crepeauSelectSubsets, ↓reduceIte,
      sum_add_crepeauFlipMask _ (π, u) xs h, hB, hA, add_zero, Prod.mk.injEq, and_true]
    generalize ∑ j ∈ (crepeauPair k u π).2, xs j = s
    cases m.1 <;> cases s <;> rfl

/-- The receiver's view under the flip coupling against `x` is its view against `x'`. -/
theorem crepeauView_one_flip {k : ℕ} (hk : 0 < k) (x x' : (i : Fin 2) → (otSpec Bool).Query () i)
    (h0 : x' 0 = if (show Bool from x 1) = true then (false, (x 0).2) else ((x 0).1, false))
    (h1 : x' 1 = x 1) (ω : CrepeauOmega k) (hu : CrepeauGood k ω.2.2) :
    crepeauView k x (crepeauShift k (crepeauFlipMask k
        (if (show Bool from x 1) = true then (x 0).1 else (x 0).2)) ω) 1 =
      crepeauView k x' ω 1 := by
  obtain ⟨h, hB, hA, hu0⟩ := flip_facts hk hu ω.2.1
  refine PartyView.ext h1.symm rfl (crepeauReceived_one_congr ?_ ?_)
  · rw [crepeauRealAns_one, crepeauRealAns_one]
    funext j
    simp only [crepeauShift, Function.Involutive.coe_toPerm, Pi.add_apply]
    by_cases hj : ω.2.2 j = true
    · have hne : j ≠ (crepeauPair k ω.2.2 ω.2.1).2.min' h.2 := by
        rintro rfl
        rw [hu0] at hj
        exact Bool.noConfusion hj
      simp [hj, crepeauFlipMask, h, hne]
    · simp [hj]
  · simp only [crepeauZ, crepeauSets, crepeauShift, Function.Involutive.coe_toPerm, h0, h1]
    exact crepeauMask_flip hk (x 0) (x 1) ω.1 ω.2.1 hu


/-! ### Ideal and real joint distributions -/

/-- The real joint distribution of Crépeau's protocol. -/
theorem realJoint_crepeauOTProtocol (k : ℕ) (I : Finset (Fin 2))
    (x : (i : Fin 2) → (otSpec Bool).Query () i) :
    (crepeauOTProtocol k).realJoint rabinOTWorld I x =
      (PMF.uniformOfFintype (CrepeauOmega k)).map fun ω =>
        (I.restrict (crepeauView k x ω), crepeauOutputs k x ω) := by
  rw [Protocol.realJoint, evalWith_crepeauOTProtocol, PMF.map_comp]
  rfl

/-- The ideal joint distribution of Crépeau's simulator. -/
theorem eval_idealJoint_crepeauOTSim (k : ℕ) (I : Finset (Fin 2))
    (x : (i : Fin 2) → (otSpec Bool).Query () i) :
    ProbComp.eval (idealJoint (otWorld Bool ()) I (crepeauOTSim k I) x) =
      (PMF.uniformOfFintype (CrepeauOmega k)).map fun ω =>
        (I.restrict (crepeauView k (crepeauSimInput I (I.restrict x) (I.restrict (otOutputs x)))
          ω), otOutputs x) := by
  rw [eval_idealJoint]
  simp only [otWorld, otFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure,
    PMF.pure_bind, crepeauOTSim, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map_bind,
    PMF.pure_map]
  rfl

private theorem fin2_subset_cases' (J : Finset (Fin 2)) :
    J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · left; ext i; fin_cases i <;> simp [h0, h1]

/-- For every coalition, a coupling of the ideal and real executions that agrees on the good
event. -/
theorem crepeau_coupling {k : ℕ} (hk : 0 < k) (I : Finset (Fin 2))
    (x : (i : Fin 2) → (otSpec Bool).Query () i) :
    ∃ σ : Equiv.Perm (CrepeauOmega k), ∀ ω, ω ∉ {ω : CrepeauOmega k | ¬CrepeauGood k ω.2.2} →
      (I.restrict (crepeauView k (crepeauSimInput I (I.restrict x) (I.restrict (otOutputs x))) ω),
          otOutputs x) =
        (I.restrict (crepeauView k x (σ ω)), crepeauOutputs k x (σ ω)) := by
  rcases fin2_subset_cases' I with rfl | rfl | rfl | rfl
  · refine ⟨Equiv.refl _, fun ω hω => ?_⟩
    simp only [Set.mem_ofPred_eq, not_not] at hω
    exact Prod.ext (funext fun i => absurd i.2 (Finset.notMem_empty _))
      (crepeauOutputs_eq_of_good x ω hω).symm
  · refine ⟨crepeauSenderCoupling k (x 1), fun ω hω => ?_⟩
    simp only [Set.mem_ofPred_eq, not_not] at hω
    refine Prod.ext (funext fun ⟨i, hi⟩ => ?_)
      (crepeauOutputs_eq_of_good x _ (crepeauGood_senderCoupling (x 1) hω)).symm
    obtain rfl : i = 0 := Finset.mem_singleton.mp hi
    exact (crepeauView_zero_senderCoupling k x _ (by simp [crepeauSimInput]; rfl)
      (by simp [crepeauSimInput]; rfl) ω).symm
  · refine ⟨crepeauShift k (crepeauFlipMask k
      (if (show Bool from x 1) = true then (x 0).1 else (x 0).2)), fun ω hω => ?_⟩
    simp only [Set.mem_ofPred_eq, not_not] at hω
    refine Prod.ext (funext fun ⟨i, hi⟩ => ?_)
      (crepeauOutputs_eq_of_good x (crepeauShift k _ ω) hω).symm
    obtain rfl : i = 1 := Finset.mem_singleton.mp hi
    refine (crepeauView_one_flip hk x _ ?_ ?_ ω hω).symm
    · simp only [crepeauSimInput, Finset.mem_singleton, Fin.isValue, zero_ne_one, ↓reduceDIte,
        Finset.restrict, otOutputs]
      by_cases h : (show Bool from x 1) = true
      · simp only [h, ↓reduceIte]
        rfl
      · simp only [h, ↓reduceIte, Bool.false_eq_true]
        rfl
    · simp [crepeauSimInput]
      rfl
  · refine ⟨Equiv.refl _, fun ω hω => ?_⟩
    simp only [Set.mem_ofPred_eq, not_not] at hω
    have hx : crepeauSimInput Finset.univ (Finset.univ.restrict x)
        (Finset.univ.restrict (otOutputs x)) = x := by
      funext i
      fin_cases i <;> (simp [crepeauSimInput]; rfl)
    rw [hx]
    exact Prod.ext rfl (crepeauOutputs_eq_of_good x ω hω).symm

/-! ### Statistical semi-honest security -/

/-- **Statistical semi-honest security of Crépeau's protocol** (Crépeau, CRYPTO 1987, Theorem 1):
for `0 < k`, every static coalition `I`, every input tuple `x` and every (computationally unbounded)
distinguisher `D`, the semi-honest advantage against `crepeauOTProtocol k` in the Rabin world, for
the ideal 1-out-of-2 bit oblivious transfer with simulator `crepeauOTSim k I`, is at most
`2 * exp (-k / 6)`. -/
theorem semiHonestAdvantage_crepeauOT_le {k : ℕ} (hk : 0 < k) (I : Finset (Fin 2))
    (x : (s : Fin 2) → (otSpec Bool).Query () s)
    (D : ((i : I) → PartyView ((otSpec Bool).Query ()) (CrepeauCoins k) (crepeauOTSchedule k) i) ×
      ((i : Fin 2) → (otSpec Bool).Answer () i) → ProbComp Bool) :
    (semiHonestAdvantage (crepeauOTProtocol k) rabinOTWorld (otWorld Bool ()) I (crepeauOTSim k I)
      x D : ℝ) ≤ 2 * Real.exp (-(k : ℝ) / 6) := by
  unfold semiHonestAdvantage
  rw [ProbComp.eval_bind, eval_idealJoint_crepeauOTSim, realJoint_crepeauOTProtocol]
  obtain ⟨σ, hσ⟩ := crepeau_coupling hk I x
  exact (advantage_map_le_of_coupling _ _ σ _ hσ _).trans (crepeauOmega_bad_le k)

/-! ### Exact receiver privacy, statistical correctness, and the malicious-receiver obstruction -/

/-- **Exact (zero-error) privacy of the receiver's choice bit**: the corrupted sender's view has the
same distribution whether the receiver's choice bit is `false` or `true`, with no error term. -/
theorem crepeauOT_receiverPrivacy_exact (k : ℕ) (m₀ m₁ : Bool) :
    ((crepeauOTProtocol k).realJoint rabinOTWorld {0}
        (Fin.cases (motive := fun i => (otSpec Bool).Query () i) (m₀, m₁) (fun _ => false))).map
        Prod.fst =
      ((crepeauOTProtocol k).realJoint rabinOTWorld {0}
        (Fin.cases (motive := fun i => (otSpec Bool).Query () i) (m₀, m₁) (fun _ => true))).map
        Prod.fst := by
  rw [realJoint_crepeauOTProtocol, realJoint_crepeauOTProtocol, PMF.map_comp, PMF.map_comp]
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (crepeauSenderCoupling k true), PMF.map_comp]
  refine congrArg (fun F => PMF.map F _) (funext fun ω => ?_)
  funext ⟨i, hi⟩
  obtain rfl : i = 0 := Finset.mem_singleton.mp hi
  exact (crepeauView_zero_senderCoupling k
    (Fin.cases (motive := fun i => (otSpec Bool).Query () i) (m₀, m₁) (fun _ => true))
    (Fin.cases (motive := fun i => (otSpec Bool).Query () i) (m₀, m₁) (fun _ => false))
    rfl rfl ω).symm

/-- **Statistical correctness**: the outputs of Crépeau's protocol differ from the ideal outputs
with probability at most `2 * exp (-k / 6)`. -/
theorem crepeauOT_output_error_le (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i) :
    (((crepeauOTProtocol k).evalWith rabinOTWorld x).toOuterMeasure
      {r | r.2 ≠ otOutputs x}).toReal ≤ 2 * Real.exp (-(k : ℝ) / 6) := by
  rw [evalWith_crepeauOTProtocol, PMF.toOuterMeasure_map_apply]
  refine le_trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.OuterMeasure.mono _ fun ω hω => ?_)) (crepeauOmega_bad_le k)
  exact fun hu => hω (crepeauOutputs_eq_of_good x ω hu)

/-- **Malicious-receiver pigeonhole obstruction**: if fewer than `2 * k` transfers are received, any
two disjoint `k`-subsets contain an erased index. This is why the good event requires the received
count to stay below `2 * k`. -/
theorem crepeau_malicious_erased_exists {k : ℕ} {U I₀ I₁ : Finset (Fin (3 * k))}
    (hU : U.card < 2 * k) (h0 : I₀.card = k) (h1 : I₁.card = k) (hdisj : Disjoint I₀ I₁) :
    ∃ j ∈ I₀ ∪ I₁, j ∉ U := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  have := Finset.card_le_card (show I₀ ∪ I₁ ⊆ U from h)
  rw [Finset.card_union_of_disjoint hdisj, h0, h1] at this
  omega

private theorem oracleRounds_append_crepeauMsgSchedule (k : ℕ) (sc : Schedule 2 rabinOTSpec) :
    (sc ++ crepeauMsgSchedule k).oracleRounds = sc.oracleRounds := by
  induction sc with
  | nil => rfl
  | cons r sc ih =>
    cases r with
    | message => exact ih
    | oracle => exact congrArg (· + 1) ih

/-- Crépeau's protocol makes exactly `3 * k` Rabin oblivious transfer calls. -/
theorem oracleRounds_crepeauOTSchedule (k : ℕ) : (crepeauOTSchedule k).oracleRounds = 3 * k := by
  rw [crepeauOTSchedule, oracleRounds_append_crepeauMsgSchedule, oracleRounds_rabinSeqSchedule]

/-! ### Non-vacuity -/

/-- At `k = 18` the security bound `2 * exp (-k / 6) = 2 * exp (-3)` is below `1`. -/
theorem two_mul_exp_neg_eighteen_div_six_lt_one : 2 * Real.exp (-((18 : ℕ) : ℝ) / 6) < 1 := by
  have h3 : (3 : ℝ) + 1 < Real.exp 3 := Real.add_one_lt_exp (by norm_num)
  have he : Real.exp (-((18 : ℕ) : ℝ) / 6) = (Real.exp 3)⁻¹ := by
    rw [← Real.exp_neg]
    norm_num
  rw [he]
  have hpos : 0 < Real.exp 3 := Real.exp_pos 3
  rw [mul_inv_lt_iff₀ hpos]
  linarith

/-- Non-vacuity witness: at `k = 18` (`54` Rabin transfers) every coalition's advantage against
every distinguisher, and the output error, are bounded by a constant strictly below `1`. -/
example (I : Finset (Fin 2)) (x : (s : Fin 2) → (otSpec Bool).Query () s)
    (D : ((i : I) → PartyView ((otSpec Bool).Query ()) (CrepeauCoins 18)
      (crepeauOTSchedule 18) i) × ((i : Fin 2) → (otSpec Bool).Answer () i) → ProbComp Bool) :
    (semiHonestAdvantage (crepeauOTProtocol 18) rabinOTWorld (otWorld Bool ()) I
        (crepeauOTSim 18 I) x D : ℝ) < 1 ∧
      (((crepeauOTProtocol 18).evalWith rabinOTWorld x).toOuterMeasure
        {r | r.2 ≠ otOutputs x}).toReal < 1 ∧
      (crepeauOTSchedule 18).oracleRounds = 54 :=
  ⟨(semiHonestAdvantage_crepeauOT_le (by norm_num) I x D).trans_lt
      two_mul_exp_neg_eighteen_div_six_lt_one,
    (crepeauOT_output_error_le 18 x).trans_lt two_mul_exp_neg_eighteen_div_six_lt_one,
    oracleRounds_crepeauOTSchedule 18⟩

end PaperLib.InformationTheory.Cryptography.ObliviousTransfer
