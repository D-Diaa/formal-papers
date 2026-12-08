/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential
public import CslibFrontier.Crypto.Protocols.MPC.Composition
public import CslibFrontier.Crypto.Protocols.MPC.SharedMul
public import Mathlib.Algebra.Ring.BooleanRing

import Cslib.Foundations.Data.BitString
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.ZMod.Basic

/-!
# Brassard–Crépeau–Robert Reduction from 1-out-of-2 to 1-out-of-N Oblivious Transfer

This module formalizes the information-theoretic linear-masking reduction of Brassard, Crépeau,
and Robert (FOCS 1986, CRYPTO '86) realizing 1-out-of-`N` oblivious transfer ($\mathrm{OT}_1^N$)
over an arbitrary finite additive abelian group `M` from `N - 1` sequential invocations of
1-out-of-2 oblivious transfer ($\mathrm{OT}_1^2$) over `M`, with zero additional communication
rounds and exact zero-error semi-honest privacy against all four static coalitions:

1. **General $\mathrm{OT}_1^N$ specification and ideal functionality** (`ot1NSpec`, `ot1NAnswer`,
   `ot1NWorld`, `ot1NFunctionality`): generalizes `Cslib.Crypto.Protocols.MPC.ot14Spec` to
   arbitrary message count `N : ℕ` and message type `M : Type`, matching `ot14Spec` and
   `ot14World` definitionally at `N = 4, M = Bool` (`ot1NSpec_four_bool`, `ot1NWorld_four_bool`).
2. **BCR linear-masking protocol** (`bcrOT1NProtocol`): implements `ot1NFunctionality (k + 2) M`
   over any `[AddCommGroup M] [Fintype M]` using `k + 1` sequential calls to `otSpec M`
   (`seqBatchOTSchedule (k + 1) M`), `k` uniform sender masks (`BCRCoins k M`), and no extra
   messages.
3. **Closed-form mask reparametrization** (`bcrMaskForward`, `bcrMaskInv`, `bcrMaskEquiv`):
   an explicit non-recursive lower-unitriangular affine bijection on `Fin k → M` proving that the
   receiver's `k` non-target OT answers are jointly uniform and independent of all unchosen
   messages.
4. **All-coalition simulator and perfect semi-honest privacy** (`bcrOT1NSim`,
   `perfectSemiHonestPrivate_bcrOT1N`, `semiHonestAdvantage_bcrOT1N_eq_zero`): exact `PMF`
   equality between ideal and real joint view-and-output distributions for every coalition
   `I : Finset (Fin 2)`.
5. **Zero-cast $\mathrm{OT}_1^4$ and power-of-two specializations** (`bcrOT14Protocol`,
   `bcrOT14Sim`, `perfectSemiHonestPrivate_bcrOT14`, `bcrOT1Pow2Protocol`, `bcrOT1Pow2Sim`,
   `perfectSemiHonestPrivate_bcrOT1Pow2`): direct plug-in realization of `ot14World ()` using
   3 calls to `otSpec Bool`, and realization of $\mathrm{OT}_1^{2^{d+1}}$ using `2 ^ (d + 1) - 1`
   calls to `otSpec M`.

## Main definitions

* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.ot1NSpec`,
  `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.ot1NAnswer`,
  `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.ot1NWorld`,
  `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.ot1NFunctionality`
* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.BCRCoins`,
  `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.bcrOT1NProtocol`,
  `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.bcrMaskEquiv`,
  `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.bcrOT1NSim`
* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.bcrOT14Protocol`,
  `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.bcrOT14Sim`
* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.bcrOT1Pow2Protocol`,
  `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.bcrOT1Pow2Sim`

## Main results

* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.ot1NSpec_four_bool`,
  `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.ot1NWorld_four_bool`
* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.evalWith_bcrOT1NProtocol`
* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.perfectSemiHonestPrivate_bcrOT1N`
* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.perfectSemiHonestPrivate_bcrOT14`
* `PaperLib.InformationTheory.Cryptography.ObliviousTransfer.perfectSemiHonestPrivate_bcrOT1Pow2`

## References

* G. Brassard, C. Crépeau, and J.-M. Robert, *Information Theoretic Reductions Among Disclosure
  Problems*, 27th Annual Symposium on Foundations of Computer Science (FOCS 1986), IEEE,
  pp. 168–173.
* G. Brassard, C. Crépeau, and J.-M. Robert, *All-or-Nothing Disclosure of Secrets*, Advances in
  Cryptology — CRYPTO '86, LNCS 263, Springer, 1987, pp. 234–238.
* S. Even, O. Goldreich, and A. Lempel, *A Randomized Protocol for Signing Contracts*,
  Communications of the ACM 28(6), 1985, pp. 637–647.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousTransfer

open Cslib Cslib.Crypto.Protocols.MPC Cslib.Probability

/-! ### General 1-out-of-`N` Oblivious Transfer Specification -/

/-- 2-party 1-out-of-`N` oblivious transfer oracle specification over message type `M`:
slot `0` (sender) submits an `N`-tuple `Fin N → M` and receives `Unit`; slot `1` (receiver)
submits an index `Fin N` and receives the selected message `M`. -/
@[expose, reducible] def ot1NSpec (N : ℕ) (M : Type) : MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ := Fin.cases (Fin N → M) (fun _ => Fin N)
  Answer _ := Fin.cases Unit (fun _ => M)

/-- Deterministic answer tuple for `ot1NSpec N M`: `()` to the sender (slot `0`) and
`q 0 (q 1)` to the receiver (slot `1`). -/
@[expose] def ot1NAnswer {N : ℕ} {M : Type}
    (q : (s : Fin 2) → (ot1NSpec N M).Query () s) (s : Fin 2) :
    (ot1NSpec N M).Answer () s :=
  Fin.cases () (fun _ => q 0 (q 1)) s

/-- Ideal memoryless oracle world for `ot1NSpec N M`. -/
@[expose] def ot1NWorld (N : ℕ) (M : Type) : MultiOracleWorld (ot1NSpec N M) :=
  fun _ q => pure (ot1NAnswer q)

/-- Ideal 2-party 1-out-of-`N` oblivious transfer functionality over `M`. -/
@[expose] def ot1NFunctionality (N : ℕ) (M : Type) :
    Functionality 2 ((ot1NSpec N M).Query ()) ((ot1NSpec N M).Answer ()) :=
  Functionality.ofDeterministic ot1NAnswer

/-- At `N = 4` and `M = Bool`, `ot1NSpec` is definitionally `ot14Spec`. -/
theorem ot1NSpec_four_bool : ot1NSpec 4 Bool = ot14Spec := rfl

/-- At `N = 4` and `M = Bool`, `ot1NAnswer` is definitionally `ot14Answer`. -/
theorem ot1NAnswer_four_bool : @ot1NAnswer 4 Bool = ot14Answer := rfl

/-- At `N = 4` and `M = Bool`, `ot1NWorld` is definitionally `ot14World`. -/
theorem ot1NWorld_four_bool : ot1NWorld 4 Bool = ot14World := rfl

/-- At `N = 4` and `M = Bool`, `ot1NFunctionality` is definitionally `ot14World ()`. -/
theorem ot1NFunctionality_four_bool : ot1NFunctionality 4 Bool = ot14World () := rfl

/-! ### Brassard–Crépeau–Robert (1986) Linear-Masking Protocol -/

/-- Private randomness types for the BCR reduction implementing $\mathrm{OT}_1^{k+2}$ over `M`:
the sender (party `0`) draws `k` uniform masks `Fin k → M`, and the receiver (party `1`) uses no
coins. -/
abbrev BCRCoins (k : ℕ) (M : Type) : Fin 2 → Type :=
  Fin.cases (Fin k → M) (fun _ => Unit)

/-- Package the sender's `k` masks `r : Fin k → M` and the receiver's `() : Unit` into a 2-party
coin tuple. -/
@[expose] def bcrCoins {k : ℕ} {M : Type} (r : Fin k → M) (i : Fin 2) : BCRCoins k M i :=
  Fin.cases r (fun _ => ()) i

/-- Independent local coin samplers for the BCR reduction: party `0` samples `Fin k → M`
uniformly, and party `1` returns `()`. -/
@[expose] noncomputable def bcrSampleCoins (k : ℕ) (M : Type) [AddCommGroup M] [Fintype M]
    (i : Fin 2) : ProbComp (BCRCoins k M i) :=
  Fin.cases (ProbComp.uniform (Fin k → M)) (fun _ => pure ()) i

/-- Cumulative sum of the first `j` sender masks: $\sum_{u < j} r_u$. -/
@[expose] def bcrPrefixMask {k : ℕ} {M : Type} [AddCommGroup M]
    (r : Fin k → M) (j : Fin (k + 1)) : M :=
  ∑ u : Fin k with u.1 < j.1, r u

/-- Sender's pair of inputs to the `j`-th $\mathrm{OT}_1^2$ oracle call in the BCR reduction:
for `j < k`, `(m j + ∑_{u < j} r u, r j)`; for the final call `j = k`,
`(m k + ∑_{u < k} r u, m (k + 1) + ∑_{u < k} r u)`. -/
@[expose] def bcrSenderQuery {k : ℕ} {M : Type} [AddCommGroup M]
    (j : Fin (k + 1)) (m : Fin (k + 2) → M) (r : Fin k → M) : M × M :=
  (m j.castSucc + bcrPrefixMask r j,
    if h : j.1 < k then r ⟨j.1, h⟩ else m ⟨k + 1, by omega⟩ + bcrPrefixMask r j)

/-- Receiver's choice bit in the `j`-th $\mathrm{OT}_1^2$ oracle call: `true` while `j < idx`
(collecting the mask `r j`, or `m (k + 1) + ∑ r` at `j = k`), and `false` once `j ≥ idx`. -/
@[expose] def bcrReceiverQuery {k : ℕ} (j : Fin (k + 1)) (idx : Fin (k + 2)) : Bool :=
  decide (j.1 < idx.1)

/-- Combined per-party query for round `j : Fin (k + 1)` of the BCR reduction. -/
@[expose] def bcrQuery {k : ℕ} {M : Type} [AddCommGroup M]
    (j : Fin (k + 1)) (s : Fin 2) :
    (ot1NSpec (k + 2) M).Query () s × BCRCoins k M s → OTIn M s :=
  Fin.cases
    (motive := fun s => (ot1NSpec (k + 2) M).Query () s × BCRCoins k M s → OTIn M s)
    (fun st => bcrSenderQuery j st.1 st.2)
    (fun _ st => bcrReceiverQuery j st.1) s

/-- Receiver's output reconstruction in the BCR reduction: at target round `j* = min idx k`,
subtract the sum of all earlier OT answers (which equal the masks `r u` for `u < j*`) from
`ans j*`. -/
@[expose] def bcrReceiverOutput {k : ℕ} {M : Type} [AddCommGroup M]
    (idx : Fin (k + 2)) (ans : Fin (k + 1) → M) : M :=
  let jStar : Fin (k + 1) := ⟨min idx.1 k, by omega⟩
  ans jStar - ∑ u : Fin (k + 1) with u.1 < jStar.1, ans u

/-- Combined per-party output extraction for the BCR reduction. -/
@[expose] def bcrOutput {k : ℕ} {M : Type} [AddCommGroup M] (s : Fin 2) :
    (ot1NSpec (k + 2) M).Query () s × BCRCoins k M s →
      (Fin (k + 1) → OTOut M s) → (ot1NSpec (k + 2) M).Answer () s :=
  Fin.cases
    (motive := fun s => (ot1NSpec (k + 2) M).Query () s × BCRCoins k M s →
      (Fin (k + 1) → OTOut M s) → (ot1NSpec (k + 2) M).Answer () s)
    (fun _ _ => ())
    (fun _ st ans => bcrReceiverOutput (M := M) st.1 ans) s

/-- The Brassard–Crépeau–Robert (1986) linear-masking protocol realizing $\mathrm{OT}_1^{k+2}$
over any finite additive abelian group `M` from `k + 1` sequential invocations of `otSpec M`
and zero extra communication rounds. -/
@[expose] noncomputable def bcrOT1NProtocol (k : ℕ) (M : Type) [AddCommGroup M] [Fintype M] :
    Protocol 2 (otSpec M) (seqBatchOTSchedule (k + 1) M)
      ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M) ((ot1NSpec (k + 2) M).Answer ()) where
  sampleCoins := bcrSampleCoins k M
  steps := seqOTSteps (k + 1) bcrQuery bcrOutput

/-- `seqBatchOTSchedule k M` performs exactly `k` oracle rounds. -/
theorem oracleRounds_seqBatchOTSchedule (k : ℕ) (M : Type) :
    (seqBatchOTSchedule k M).oracleRounds = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [seqBatchOTSchedule, List.replicate_succ, Schedule.oracleRounds]

/-- `bcrOT1NProtocol k M` performs exactly `k + 1` calls to `otSpec M` (optimal `N - 1` for
`N = k + 2`). -/
theorem oracleRounds_bcrOT1N (k : ℕ) (M : Type) :
    (seqBatchOTSchedule (k + 1) M).oracleRounds = k + 1 :=
  oracleRounds_seqBatchOTSchedule (k + 1) M

/-! ### Exact Execution Characterization and Correctness -/

/-- The receiver's actual sequence of `k + 1` OT answers on inputs `(m, idx)` and sender masks
`r`. -/
@[expose] def bcrReceiverRealAns {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M) (j : Fin (k + 1)) : M :=
  if j.1 < idx.1 then
    if h : j.1 < k then r ⟨j.1, h⟩ else m ⟨k + 1, by omega⟩ + bcrPrefixMask r j
  else
    m j.castSucc + bcrPrefixMask r j

private theorem otOutputs_bcrQuery_one {k : ℕ} {M : Type} [AddCommGroup M]
    (x : (i : Fin 2) → (ot1NSpec (k + 2) M).Query () i)
    (r : Fin k → M) (j : Fin (k + 1)) :
    otOutputs (fun s => bcrQuery j s (x s, bcrCoins r s)) 1 =
      bcrReceiverRealAns (x 0) (x 1) r j := by
  change (if decide (j.1 < (x 1).1) then (bcrSenderQuery j (x 0) r).2
    else (bcrSenderQuery j (x 0) r).1) = bcrReceiverRealAns (x 0) (x 1) r j
  by_cases hlt : j.1 < (x 1).1 <;> simp [bcrSenderQuery, bcrReceiverRealAns, hlt]

/-- Explicit case characterization of `bcrReceiverRealAns` relative to `jStar = min idx k`. -/
theorem bcrReceiverRealAns_at_jStar {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M) :
    bcrReceiverRealAns m idx r ⟨min idx.1 k, by omega⟩ =
      m idx + bcrPrefixMask r ⟨min idx.1 k, by omega⟩ := by
  by_cases hle : idx.1 ≤ k
  · have hmin : min idx.1 k = idx.1 := min_eq_left hle
    simp [bcrReceiverRealAns, hmin]
  · have hidx_eq : idx.1 = k + 1 := by omega
    have hidx : (⟨k + 1, by omega⟩ : Fin (k + 2)) = idx := by
      ext; dsimp; omega
    simp [bcrReceiverRealAns, hidx_eq, hidx]

/-- For every round `j` strictly before `jStar = min idx k`, the receiver receives mask `r j`. -/
theorem bcrReceiverRealAns_of_lt {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M)
    (j : Fin (k + 1)) (hj : j.1 < min idx.1 k) :
    bcrReceiverRealAns m idx r j = r ⟨j.1, by omega⟩ := by
  have h1 : j.1 < idx.1 := by omega
  have h2 : j.1 < k := by omega
  simp [bcrReceiverRealAns, h1, h2]

/-- Exact correctness of `bcrReceiverOutput`: on real OT answers, the receiver recovers `m idx`
with zero error. -/
theorem bcrReceiverOutput_realAns {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M) :
    bcrReceiverOutput idx (bcrReceiverRealAns m idx r) = m idx := by
  unfold bcrReceiverOutput
  dsimp only
  rw [bcrReceiverRealAns_at_jStar]
  have hsum : (∑ u : Fin (k + 1) with u.1 < min idx.1 k, bcrReceiverRealAns m idx r u) =
      bcrPrefixMask r ⟨min idx.1 k, by omega⟩ := by
    unfold bcrPrefixMask
    refine Finset.sum_bij (fun u hu => ⟨u.1, by simp at hu; omega⟩) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu
    · intro u₁ _ u₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨⟨v.1, by omega⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hv
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact bcrReceiverRealAns_of_lt m idx r u hu
  rw [hsum, add_sub_cancel_right]

/-- Honest view of party `i` in `bcrOT1NProtocol k M` on inputs `x` and sender masks `r`. -/
@[expose] def bcrView (k : ℕ) (M : Type) [AddCommGroup M]
    (x : (i : Fin 2) → (ot1NSpec (k + 2) M).Query () i)
    (r : Fin k → M) (i : Fin 2) :
    PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M) (seqBatchOTSchedule (k + 1) M) i :=
  Fin.cases
    (motive := fun i => PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M)
      (seqBatchOTSchedule (k + 1) M) i)
    ⟨x 0, r, seqOTReceived (k + 1) 0 (fun _ => ())⟩
    (fun j => match j with
      | ⟨0, _⟩ => ⟨x 1, (), seqOTReceived (k + 1) 1 (bcrReceiverRealAns (M := M) (x 0) (x 1) r)⟩) i

private theorem eval_pi_bcrSampleCoins (k : ℕ) (M : Type) [AddCommGroup M] [Fintype M] :
    ProbComp.eval (OracleComp.pi (bcrSampleCoins k M)) =
      (PMF.uniformOfFintype (Fin k → M)).map bcrCoins := by
  have : ∀ i : Fin 2, Fintype (BCRCoins k M i) := fun i =>
    Fin.cases (inferInstanceAs (Fintype (Fin k → M))) (fun _ => inferInstanceAs (Fintype Unit)) i
  ext c
  rw [ProbComp.eval_pi, PMF.pi_apply, Fin.prod_univ_two, PMF.map_apply]
  let r0 : Fin k → M := c 0
  have hc : c = bcrCoins r0 := by
    ext i
    fin_cases i <;> rfl
  rw [tsum_eq_single r0]
  · have h0 : ProbComp.eval (bcrSampleCoins k M 0) (c 0) =
        PMF.uniformOfFintype (Fin k → M) r0 :=
      congrFun (congrArg DFunLike.coe (ProbComp.eval_uniform (α := Fin k → M))) r0
    have h1 : ProbComp.eval (bcrSampleCoins k M 1) (c 1) = 1 :=
      PMF.pure_apply_self ()
    rw [h0, h1, mul_one]
    simp [hc]
  · intro r hr
    have hne : c ≠ bcrCoins r := fun h => hr (congrFun h 0).symm
    simp [hne]

/-- Exact characterization of the execution of `bcrOT1NProtocol k M` in `otWorld M`:
sampling `r : Fin k → M` uniformly determines both parties' views (`bcrView k M x r`) and
produces the exact ideal output tuple `ot1NAnswer x`. -/
theorem evalWith_bcrOT1NProtocol (k : ℕ) (M : Type) [AddCommGroup M] [Fintype M]
    (x : (i : Fin 2) → (ot1NSpec (k + 2) M).Query () i) :
    (bcrOT1NProtocol k M).evalWith (otWorld M) x =
      (PMF.uniformOfFintype (Fin k → M)).map fun r => (bcrView k M x r, ot1NAnswer x) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (bcrSampleCoins k M))).bind _ = _
  rw [eval_pi_bcrSampleCoins, PMF.bind_map, PMF.map]
  congr 1
  funext r
  dsimp only [Function.comp_def, bcrOT1NProtocol]
  rw [evalWith_seqOTSteps, PMF.pure_map]
  congr 1
  have hview : (fun i =>
      (⟨x i, bcrCoins r i,
        seqOTReceived (k + 1) i fun j => otOutputs (fun s => bcrQuery j s (x s, bcrCoins r s)) i⟩ :
        PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M)
          (seqBatchOTSchedule (k + 1) M) i)) =
      bcrView k M x r := by
    funext i
    fin_cases i
    · rfl
    · simp only [bcrView, bcrCoins]
      congr 1
      apply congrArg (seqOTReceived (k + 1) 1)
      funext j
      exact otOutputs_bcrQuery_one x r j
  refine Prod.ext hview ?_
  funext i
  dsimp only [Protocol.outputOfView]
  rw [outputAt_seqOTSteps]
  fin_cases i
  · rfl
  · change bcrReceiverOutput (M := M) (x 1)
        (fun j => otOutputs (fun s => bcrQuery j s (x s, bcrCoins r s)) 1) =
      x 0 (x 1)
    have h1 : (fun j => otOutputs (fun s => bcrQuery j s (x s, bcrCoins r s)) 1) =
        bcrReceiverRealAns (x 0) (x 1) r :=
      funext (otOutputs_bcrQuery_one x r)
    rw [h1]
    exact bcrReceiverOutput_realAns (x 0) (x 1) r

/-! ### Closed-Form Lower-Unitriangular Affine Bijection on Sender Masks -/

/-- Forward lower-unitriangular affine map `Fin k → M` sending sender masks `r` to the `k`
non-target OT answers seen by the receiver on `(m, idx)`:
- for `t < min idx k`, coordinate `t` is `r t`;
- for `min idx k ≤ t`, coordinate `t` is `m (t + 1) + ∑_{u ≤ t} r u`. -/
@[expose] def bcrMaskForward {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M) (t : Fin k) : M :=
  if t.1 < min idx.1 k then
    r t
  else
    m ⟨t.1 + 1, by omega⟩ + ∑ u : Fin k with u.1 ≤ t.1, r u

/-- Closed-form (non-recursive) inverse of `bcrMaskForward`:
- for `t < min idx k`, `z t`;
- for `t = min idx k`, `z t - m (t + 1) - ∑_{u < min idx k} z u`;
- for `min idx k < t`, `(z t - m (t + 1)) - (z (t - 1) - m t)`. -/
@[expose] def bcrMaskInv {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (z : Fin k → M) (t : Fin k) : M :=
  let jStar := min idx.1 k
  if t.1 < jStar then
    z t
  else if t.1 = jStar then
    z t - m ⟨t.1 + 1, by omega⟩ - ∑ u : Fin k with u.1 < jStar, z u
  else
    (z t - m ⟨t.1 + 1, by omega⟩) - (z ⟨t.1 - 1, by omega⟩ - m ⟨t.1, by omega⟩)

private theorem sum_le_eq_add_sum_lt {k : ℕ} {M : Type} [AddCommGroup M]
    (f : Fin k → M) (t : Fin k) :
    (∑ u : Fin k with u.1 ≤ t.1, f u) = f t + ∑ u : Fin k with u.1 < t.1, f u := by
  have hfilter : (Finset.univ.filter fun u : Fin k => u.1 ≤ t.1) =
      insert t (Finset.univ.filter fun u : Fin k => u.1 < t.1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_insert]
  simp

private theorem sum_le_sub_one_eq_sum_lt {k : ℕ} {M : Type} [AddCommGroup M]
    (f : Fin k → M) (t : Fin k) (ht : 0 < t.1) :
    (∑ u : Fin k with u.1 ≤ t.1 - 1, f u) = ∑ u : Fin k with u.1 < t.1, f u := by
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- `bcrMaskInv m idx` is a left inverse of `bcrMaskForward m idx`. -/
theorem bcrMaskInv_leftInverse {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) :
    Function.LeftInverse (bcrMaskInv m idx) (bcrMaskForward m idx) := by
  intro r
  funext t
  unfold bcrMaskInv
  dsimp only
  split_ifs with hlt heq
  · simp [bcrMaskForward, hlt]
  · have hsum : (∑ u : Fin k with u.1 < min idx.1 k, bcrMaskForward m idx r u) =
        ∑ u : Fin k with u.1 < t.1, r u := by
      rw [← heq]
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hu' : u.1 < min idx.1 k := by omega
      simp [bcrMaskForward, hu']
    have hnot : ¬ t.1 < min idx.1 k := by omega
    rw [hsum]
    simp only [bcrMaskForward, hnot, ↓reduceIte, add_sub_cancel_left]
    rw [sum_le_eq_add_sum_lt, add_sub_cancel_right]
  · have hnot1 : ¬ t.1 < min idx.1 k := by omega
    have hnot2 : ¬ (t.1 - 1) < min idx.1 k := by omega
    have hprev : (⟨(t.1 - 1) + 1, by omega⟩ : Fin (k + 2)) = ⟨t.1, by omega⟩ := by
      ext; dsimp; omega
    simp only [bcrMaskForward, hnot1, hnot2, ↓reduceIte, hprev, add_sub_cancel_left]
    rw [sum_le_eq_add_sum_lt, sum_le_sub_one_eq_sum_lt r t (by omega), add_sub_cancel_right]

private theorem sum_bcrMaskInv_le {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (z : Fin k → M) :
    ∀ n : ℕ, (hn1 : min idx.1 k ≤ n) → (hn2 : n < k) →
      (∑ u : Fin k with u.1 ≤ n, bcrMaskInv m idx z u) =
        z ⟨n, hn2⟩ - m ⟨n + 1, by omega⟩ := by
  intro n
  induction n with
  | zero =>
    intro hn1 hn2
    have hj0 : min idx.1 k = 0 := by omega
    have hsum : (∑ u : Fin k with u.1 ≤ 0, bcrMaskInv m idx z u) =
        bcrMaskInv m idx z ⟨0, hn2⟩ := by
      rw [sum_le_eq_add_sum_lt (t := ⟨0, hn2⟩)]
      simp
    rw [hsum]
    simp [bcrMaskInv, hj0]
  | succ n ih =>
    intro hn1 hn2
    by_cases hbase : n + 1 = min idx.1 k
    · rw [sum_le_eq_add_sum_lt (t := ⟨n + 1, hn2⟩)]
      have hlt_sum : (∑ u : Fin k with u.1 < n + 1, bcrMaskInv m idx z u) =
          ∑ u : Fin k with u.1 < min idx.1 k, z u := by
        rw [← hbase]
        refine Finset.sum_congr rfl fun u hu => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hu' : u.1 < min idx.1 k := by omega
        simp [bcrMaskInv, hu']
      rw [hlt_sum]
      simp only [bcrMaskInv, hbase, lt_self_iff_false, ↓reduceIte]
      abel
    · have hn_ge : min idx.1 k ≤ n := by omega
      have hstep := ih hn_ge (by omega)
      rw [sum_le_eq_add_sum_lt (t := ⟨n + 1, hn2⟩)]
      have hlt_eq : (∑ u : Fin k with u.1 < n + 1, bcrMaskInv m idx z u) =
          ∑ u : Fin k with u.1 ≤ n, bcrMaskInv m idx z u := by
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hlt_eq, hstep]
      have hnot1 : ¬ (n + 1 < min idx.1 k) := by omega
      have hnot2 : ¬ (n + 1 = min idx.1 k) := hbase
      simp only [bcrMaskInv, hnot1, hnot2, ↓reduceIte, Nat.add_sub_cancel]
      abel

/-- `bcrMaskInv m idx` is a right inverse of `bcrMaskForward m idx`. -/
theorem bcrMaskInv_rightInverse {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) :
    Function.RightInverse (bcrMaskInv m idx) (bcrMaskForward m idx) := by
  intro z
  funext t
  unfold bcrMaskForward
  split_ifs with hlt
  · simp [bcrMaskInv, hlt]
  · rw [sum_bcrMaskInv_le m idx z t.1 (by omega) t.2]
    simp

/-- Closed-form lower-unitriangular affine equivalence `(Fin k → M) ≃ (Fin k → M)` mapping
the sender's `k` masks to the receiver's `k` non-target OT answers. -/
@[expose] def bcrMaskEquiv {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) : (Fin k → M) ≃ (Fin k → M) where
  toFun := bcrMaskForward m idx
  invFun := bcrMaskInv m idx
  left_inv := bcrMaskInv_leftInverse m idx
  right_inv := bcrMaskInv_rightInverse m idx

/-! ### All-Coalition Simulator and Perfect Semi-Honest Privacy -/

/-- Simulated receiver OT answers built solely from the receiver's input `idx`, ideal output `y`,
and `k` uniform group elements `z : Fin k → M`:
- for `j < min idx k`, `z j`;
- at `j = min idx k`, `y + ∑_{u < min idx k} z u`;
- for `min idx k < j`, `z (j - 1)`. -/
@[expose] def bcrReceiverSimAns {k : ℕ} {M : Type} [AddCommGroup M]
    (idx : Fin (k + 2)) (y : M) (z : Fin k → M) (j : Fin (k + 1)) : M :=
  if hlt : j.1 < min idx.1 k then
    z ⟨j.1, by omega⟩
  else if heq : j.1 = min idx.1 k then
    y + ∑ u : Fin k with u.1 < min idx.1 k, z u
  else
    z ⟨j.1 - 1, by omega⟩

/-- Reparametrizing `bcrReceiverSimAns` by `bcrMaskForward m idx r` recovers the real receiver
OT answers `bcrReceiverRealAns m idx r`. -/
theorem bcrReceiverSimAns_bcrMaskForward {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M) :
    bcrReceiverSimAns idx (m idx) (bcrMaskForward m idx r) =
      bcrReceiverRealAns m idx r := by
  funext j
  unfold bcrReceiverSimAns
  split_ifs with hlt heq
  · rw [bcrReceiverRealAns_of_lt m idx r j hlt]
    simp [bcrMaskForward, hlt]
  · have hj : j = ⟨min idx.1 k, by omega⟩ := Fin.ext heq
    rw [hj, bcrReceiverRealAns_at_jStar]
    unfold bcrPrefixMask
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [bcrMaskForward, hu]
  · have hnot_idx : ¬ j.1 < idx.1 := by omega
    have hnot_prev : ¬ (j.1 - 1) < min idx.1 k := by omega
    have hidx_eq : (⟨(j.1 - 1) + 1, by omega⟩ : Fin (k + 2)) = j.castSucc := by
      ext; simp only [Fin.val_castSucc]; omega
    simp only [bcrMaskForward, hnot_prev, ↓reduceIte, hidx_eq, bcrReceiverRealAns, hnot_idx]
    unfold bcrPrefixMask
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- Sender-only view constructed from sender input `m` and masks `r`. -/
@[expose] def bcrSenderView (k : ℕ) (M : Type)
    (m : Fin (k + 2) → M) (r : Fin k → M) :
    PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M) (seqBatchOTSchedule (k + 1) M) 0 :=
  ⟨m, r, seqOTReceived (k + 1) 0 (fun _ => ())⟩

/-- Simulated receiver-only view constructed from receiver input `idx`, ideal output `y`, and
uniform vector `z : Fin k → M`. -/
@[expose] def bcrReceiverSimView (k : ℕ) (M : Type) [AddCommGroup M]
    (idx : Fin (k + 2)) (y : M) (z : Fin k → M) :
    PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M) (seqBatchOTSchedule (k + 1) M) 1 :=
  ⟨idx, (), seqOTReceived (k + 1) 1 (bcrReceiverSimAns (M := M) idx y z)⟩

private theorem fin2_eq_zero_of_not_mem_one {I : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ I) (i : I) : i.1 = 0 := by
  have hi := i.2
  have hlt := i.1.2
  rcases i with ⟨⟨val, hlt'⟩, hi⟩
  interval_cases val
  · rfl
  · exact absurd hi h1

private theorem fin2_eq_one_of_not_mem_zero {I : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ I) (i : I) : i.1 = 1 := by
  rcases i with ⟨⟨val, hlt'⟩, hi⟩
  interval_cases val
  · exact absurd hi h0
  · rfl

private theorem fin2_false_of_not_mem_both {I : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ I) (h1 : (1 : Fin 2) ∉ I) (i : I) : False := by
  rcases i with ⟨⟨val, hlt'⟩, hi⟩
  interval_cases val
  · exact h0 hi
  · exact h1 hi

/-- All-4-coalitions simulator for `bcrOT1NProtocol k M`:
- `0 ∈ I, 1 ∈ I` (`Finset.univ`): honest replay on `(xI 0, xI 1)` with uniform `r : Fin k → M`;
- `0 ∈ I, 1 ∉ I` (`{0}`): sample uniform `r : Fin k → M` and return the sender view;
- `0 ∉ I, 1 ∈ I` (`{1}`): sample uniform `z : Fin k → M` and return `bcrReceiverSimView`;
- `0 ∉ I, 1 ∉ I` (`∅`): return the unique empty tuple of views. -/
@[expose] noncomputable def bcrOT1NSim (k : ℕ) (M : Type) [AddCommGroup M] [Fintype M]
    (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule (k + 1) M)
      ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M) ((ot1NSpec (k + 2) M).Answer ()) I :=
  fun xI yI =>
    if h0 : (0 : Fin 2) ∈ I then
      if h1 : (1 : Fin 2) ∈ I then do
        let r ← ProbComp.uniform (Fin k → M)
        return fun i => bcrView k M (Fin.cases (xI ⟨0, h0⟩) (fun _ => xI ⟨1, h1⟩)) r i.1
      else do
        let r ← ProbComp.uniform (Fin k → M)
        return fun i =>
          have hi : i.1 = 0 := by
            rcases i with ⟨⟨val, hlt⟩, hi⟩
            interval_cases val
            · rfl
            · exact absurd hi h1
          hi ▸ bcrSenderView k M (xI ⟨0, h0⟩) r
    else
      if h1 : (1 : Fin 2) ∈ I then do
        let z ← ProbComp.uniform (Fin k → M)
        return fun i =>
          have hi : i.1 = 1 := by
            rcases i with ⟨⟨val, hlt⟩, hi⟩
            interval_cases val
            · exact absurd hi h0
            · rfl
          hi ▸ bcrReceiverSimView k M (xI ⟨1, h1⟩) (yI ⟨1, h1⟩) z
      else
        pure fun i =>
          False.elim (by
            rcases i with ⟨⟨val, hlt⟩, hi⟩
            interval_cases val
            · exact h0 hi
            · exact h1 hi)

/-- **Brassard–Crépeau–Robert (1986) perfect semi-honest privacy**: `bcrOT1NProtocol k M`
perfectly realizes `ot1NFunctionality (k + 2) M` in the `otWorld M` hybrid model against every
static coalition `I : Finset (Fin 2)` with zero statistical error. -/
theorem perfectSemiHonestPrivate_bcrOT1N (k : ℕ) (M : Type) [AddCommGroup M] [Fintype M] :
    PerfectSemiHonestPrivate (bcrOT1NProtocol k M) (otWorld M)
      (ot1NFunctionality (k + 2) M) (bcrOT1NSim k M) := by
  refine perfectSemiHonestPrivate_of_deterministic _ _ _ _ ?_ ?_
  · intro I x
    rw [evalWith_bcrOT1NProtocol, PMF.map_comp]
    unfold bcrOT1NSim
    by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
    · simp only [h0, h1, ↓reduceDIte]
      simp only [pmf_norm, ProbComp.eval_uniform]
      rw [PMF.map]
      congr 1
    · simp only [h0, h1, ↓reduceDIte]
      simp only [pmf_norm, ProbComp.eval_uniform]
      rw [PMF.map]
      congr 1
      funext r
      simp only [Function.comp_def]
      congr 1
      funext i
      have hi := fin2_eq_zero_of_not_mem_one h1 i
      cases i with
      | mk val mem =>
        dsimp only at hi ⊢
        subst hi
        rfl
    · simp only [h0, h1, ↓reduceDIte]
      simp only [pmf_norm, ProbComp.eval_uniform]
      rw [PMF.map, ← PMF.uniformOfFintype_bind_equiv (bcrMaskEquiv (x 0) (x 1))]
      congr 1
      funext r
      simp only [Function.comp_def]
      congr 1
      funext i
      have hi := fin2_eq_one_of_not_mem_zero h0 i
      cases i with
      | mk val mem =>
        dsimp only at hi ⊢
        subst hi
        exact congrArg
          (fun ans => (⟨x 1, (), seqOTReceived (k + 1) 1 ans⟩ :
            PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M)
              (seqBatchOTSchedule (k + 1) M) 1))
          (bcrReceiverSimAns_bcrMaskForward (x 0) (x 1) r)
    · simp only [h0, h1, ↓reduceDIte, ProbComp.eval_pure]
      have hconst : Function.const (Fin k → M) (fun i : I =>
          (False.elim (fin2_false_of_not_mem_both h0 h1 i) :
            PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M)
              (seqBatchOTSchedule (k + 1) M) i.1)) =
          (Function.comp (fun r : ((i : Fin 2) → PartyView _ _ _ i) × _ => I.restrict r.1)
            fun r : Fin k → M => (bcrView k M x r, ot1NAnswer x)) := by
        funext r
        funext i
        exact False.elim (fin2_false_of_not_mem_both h0 h1 i)
      rw [← hconst, PMF.map_const]
  · intro x r hr
    rw [evalWith_bcrOT1NProtocol] at hr
    rcases (PMF.mem_support_map_iff _ _ _).mp hr with ⟨_, _, hEq⟩
    exact (congrArg Prod.snd hEq).symm

/-- Zero semi-honest distinguishing advantage for `bcrOT1NProtocol k M` against every distinguisher
and every coalition `I : Finset (Fin 2)`. -/
theorem semiHonestAdvantage_bcrOT1N_eq_zero (k : ℕ) (M : Type) [AddCommGroup M] [Fintype M]
    (I : Finset (Fin 2)) (x : (i : Fin 2) → (ot1NSpec (k + 2) M).Query () i)
    (D : ((i : I) → PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M)
      (seqBatchOTSchedule (k + 1) M) i) ×
        ((i : Fin 2) → (ot1NSpec (k + 2) M).Answer () i) → ProbComp Bool) :
    semiHonestAdvantage (bcrOT1NProtocol k M) (otWorld M)
      (ot1NFunctionality (k + 2) M) I (bcrOT1NSim k M I) x D = 0 :=
  (perfectSemiHonestPrivate_bcrOT1N k M).semiHonestAdvantage_eq_zero I x D

/-! ### Zero-Cast Specialization to $\mathrm{OT}_1^4$ Over `Bool` -/

/-- Zero-cast BCR protocol realizing `ot14Spec` / `ot14World ()` using 3 sequential calls to
`otSpec Bool` and 2 uniform sender mask bits. -/
@[expose] noncomputable def bcrOT14Protocol :
    Protocol 2 (otSpec Bool) (seqBatchOTSchedule 3 Bool)
      (ot14Spec.Query ()) (BCRCoins 2 Bool) (ot14Spec.Answer ()) :=
  bcrOT1NProtocol 2 Bool

/-- All-coalition simulator for `bcrOT14Protocol`. -/
@[expose] noncomputable def bcrOT14Sim (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule 3 Bool)
      (ot14Spec.Query ()) (BCRCoins 2 Bool) (ot14Spec.Answer ()) I :=
  bcrOT1NSim 2 Bool I

/-- `bcrOT14Protocol` makes exactly 3 calls to `otSpec Bool`. -/
theorem oracleRounds_bcrOT14 :
    (seqBatchOTSchedule 3 Bool).oracleRounds = 3 :=
  oracleRounds_bcrOT1N 2 Bool

/-- Zero-cast perfect semi-honest privacy of `bcrOT14Protocol` for `ot14World ()` in the
`otWorld Bool` hybrid model. -/
theorem perfectSemiHonestPrivate_bcrOT14 :
    PerfectSemiHonestPrivate bcrOT14Protocol (otWorld Bool) (ot14World ()) bcrOT14Sim :=
  perfectSemiHonestPrivate_bcrOT1N 2 Bool

/-! ### Power-of-Two Specialization $\mathrm{OT}_1^{2^{d+1}}$ -/

private theorem two_le_pow_succ (d : ℕ) : 2 ≤ 2 ^ (d + 1) := by
  have h : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
  omega

/-- Arithmetic identity `(2 ^ (d + 1) - 2) + 2 = 2 ^ (d + 1)` used to reindex
$\mathrm{OT}_1^{2^{d+1}}$. -/
theorem pow2_sub_two_add_two (d : ℕ) : (2 ^ (d + 1) - 2) + 2 = 2 ^ (d + 1) :=
  Nat.sub_add_cancel (two_le_pow_succ d)

/-- Input reindexing between `Fin (2 ^ (d + 1))` and `Fin ((2 ^ (d + 1) - 2) + 2)`. -/
@[expose] def bcrPow2InputMap (d : ℕ) (M : Type) (i : Fin 2) :
    (ot1NSpec (2 ^ (d + 1)) M).Query () i →
      (ot1NSpec ((2 ^ (d + 1) - 2) + 2) M).Query () i :=
  Fin.cases
    (motive := fun i => (ot1NSpec (2 ^ (d + 1)) M).Query () i →
      (ot1NSpec ((2 ^ (d + 1) - 2) + 2) M).Query () i)
    (fun m idx => m (idx.cast (pow2_sub_two_add_two d)))
    (fun _ idx => idx.cast (pow2_sub_two_add_two d).symm) i

/-- BCR protocol realizing $\mathrm{OT}_1^{2^{d+1}}$ over any `[AddCommGroup M] [Fintype M]`
using `2 ^ (d + 1) - 1` sequential calls to `otSpec M`. -/
@[expose] noncomputable def bcrOT1Pow2Protocol (d : ℕ) (M : Type) [AddCommGroup M] [Fintype M] :
    Protocol 2 (otSpec M) (seqBatchOTSchedule ((2 ^ (d + 1) - 2) + 1) M)
      ((ot1NSpec (2 ^ (d + 1)) M).Query ()) (BCRCoins (2 ^ (d + 1) - 2) M)
      ((ot1NSpec (2 ^ (d + 1)) M).Answer ()) :=
  (bcrOT1NProtocol (2 ^ (d + 1) - 2) M).mapInput (bcrPow2InputMap d M)

/-- All-coalition simulator for `bcrOT1Pow2Protocol d M`. -/
@[expose] noncomputable def bcrOT1Pow2Sim (d : ℕ) (M : Type) [AddCommGroup M] [Fintype M] :
    (I : Finset (Fin 2)) →
      CoalitionSimulator (seqBatchOTSchedule ((2 ^ (d + 1) - 2) + 1) M)
        ((ot1NSpec (2 ^ (d + 1)) M).Query ()) (BCRCoins (2 ^ (d + 1) - 2) M)
        ((ot1NSpec (2 ^ (d + 1)) M).Answer ()) I :=
  mapInputSim (bcrPow2InputMap d M) (bcrOT1NSim (2 ^ (d + 1) - 2) M)

/-- `bcrOT1Pow2Protocol d M` makes exactly `2 ^ (d + 1) - 1` calls to `otSpec M`. -/
theorem oracleRounds_bcrOT1Pow2 (d : ℕ) (M : Type) :
    (seqBatchOTSchedule ((2 ^ (d + 1) - 2) + 1) M).oracleRounds = 2 ^ (d + 1) - 1 := by
  rw [oracleRounds_seqBatchOTSchedule]
  have h := two_le_pow_succ d
  omega

/-- Perfect semi-honest privacy of `bcrOT1Pow2Protocol d M` for `ot1NFunctionality (2 ^ (d + 1)) M`
in the `otWorld M` hybrid model against every static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_bcrOT1Pow2 (d : ℕ) (M : Type) [AddCommGroup M] [Fintype M] :
    PerfectSemiHonestPrivate (bcrOT1Pow2Protocol d M) (otWorld M)
      (ot1NFunctionality (2 ^ (d + 1)) M) (bcrOT1Pow2Sim d M) := by
  have h := (perfectSemiHonestPrivate_bcrOT1N (2 ^ (d + 1) - 2) M).mapInput
    (enc := bcrPow2InputMap d M)
  have hf : (fun x => ot1NFunctionality ((2 ^ (d + 1) - 2) + 2) M
      (fun i => bcrPow2InputMap d M i (x i))) =
      ot1NFunctionality (2 ^ (d + 1)) M := by
    funext x
    unfold ot1NFunctionality Functionality.ofDeterministic
    congr 1
  simpa [bcrOT1Pow2Protocol, bcrOT1Pow2Sim, hf] using h

/-! ### Unconditional Non-Vacuity Witnesses -/

/-- Non-vacuity witness 1: $\mathrm{OT}_1^4$ over `Bool` (`k = 2`, 3 OT calls). -/
example :
    PerfectSemiHonestPrivate bcrOT14Protocol (otWorld Bool) (ot14World ()) bcrOT14Sim ∧
      (seqBatchOTSchedule 3 Bool).oracleRounds = 3 :=
  ⟨perfectSemiHonestPrivate_bcrOT14, oracleRounds_bcrOT14⟩

/-- Non-vacuity witness 2: $\mathrm{OT}_1^5$ over `ZMod 5` (`k = 3`, 4 OT calls). -/
example :
    PerfectSemiHonestPrivate (bcrOT1NProtocol 3 (ZMod 5)) (otWorld (ZMod 5))
      (ot1NFunctionality 5 (ZMod 5)) (bcrOT1NSim 3 (ZMod 5)) ∧
      (seqBatchOTSchedule 4 (ZMod 5)).oracleRounds = 4 :=
  ⟨perfectSemiHonestPrivate_bcrOT1N 3 (ZMod 5), oracleRounds_bcrOT1N 3 (ZMod 5)⟩

/-- Non-vacuity witness 3: $\mathrm{OT}_1^3$ over `Cslib.BitString 4` (`k = 1`, 2 OT calls). -/
example :
    PerfectSemiHonestPrivate (bcrOT1NProtocol 1 (BitString 4))
      (otWorld (BitString 4)) (ot1NFunctionality 3 (BitString 4))
      (bcrOT1NSim 1 (BitString 4)) ∧
      (seqBatchOTSchedule 2 (BitString 4)).oracleRounds = 2 :=
  ⟨perfectSemiHonestPrivate_bcrOT1N 1 (BitString 4),
    oracleRounds_bcrOT1N 1 (BitString 4)⟩

end PaperLib.InformationTheory.Cryptography.ObliviousTransfer
