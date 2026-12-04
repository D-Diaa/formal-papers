/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.StreamingInteractiveProof
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space-Bounded Streaming Commitment Protocols

This module formalizes space-bounded streaming commitment protocols over finite domains, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Streaming commitment protocols**: commitment maps `commit : Alph → K → List Tok`, stream
   encodings `encode : List Tok → Alph → X`, $(k_1, k_2)$-round streaming interactive proof
   decommitment protocols `(prover, verifier)`, and the valid decommitment stream language
   `decommitLanguage`.
2. **Space-bounded hiding**: single-pass randomized streaming distinguishers processing commitment
   streams token-by-token (`StreamingAlgorithmDistinguisher`), distinguishing bias `hidingBias`
   between distinct messages, coin-fixing derandomization, reduction to deterministic `Fin n`
   distinguishers, and perfect hiding from key bijections.
3. **Binding and streaming interactive proof bridge**: completeness and statistical binding against
   deterministic and randomized cheating provers (`IsBindingCommitment`), and reduction to
   `IsSIPWith` on `decommitLanguage`.
4. **Combined security predicates and bounded-storage commitments**: finite-parameter security
   `IsStreamingCommitmentWith` and `IsStreamingCommitment`, asymptotic security
   `IsStreamingCommitmentFamily`, the Boolean one-time-pad hiding theorem, and the explicit
   bounded-storage bit-probing commitment family achieving simultaneous $(s, \sqrt{2^s / (m + 1)})$
   space-bounded hiding and exact $(0, 0)$-binding.

## Main definitions

* `PaperLib.Computability.StreamingCommitment`: $(k_1, k_2)$-round streaming commitment protocol
  over commitment token streams `List Tok`.
* `PaperLib.Computability.StreamingCommitment.decommitLanguage`: valid decommitment stream
  language of a streaming commitment protocol.
* `PaperLib.Computability.StreamingAlgorithmDistinguisher`: single-pass token-by-token randomized
  streaming distinguisher over commitment token streams.
* `PaperLib.Computability.hidingBias`: distinguishing bias of a streaming distinguisher between
  commitments to two messages under uniform nonempty key and distinguisher randomness.
* `PaperLib.Computability.IsHidingCommitment`: $(s, \varepsilon)$-hiding security predicate.
* `PaperLib.Computability.IsBindingCommitment`: $(\varepsilon_c, \varepsilon_s)$-binding
  security predicate.
* `PaperLib.Computability.IsStreamingCommitmentWith`,
  `PaperLib.Computability.IsStreamingCommitment`,
  `PaperLib.Computability.IsStreamingCommitmentFamily`: combined finite-parameter and asymptotic
  security predicates for streaming commitment protocols.
* `PaperLib.Computability.boundedStorageCommit`,
  `PaperLib.Computability.boundedStorageCommitment`: bounded-storage bit-probing commitment map
  and $(1, 1)$-round streaming commitment protocol.

## Main results

* `PaperLib.Computability.hidingBias_triangle`,
  `PaperLib.Computability.hidingBias_eq_zero_of_map_eq`,
  `PaperLib.Computability.hidingBias_eq_zero_of_equiv`: triangle inequality and zero-bias
  invariance under identical pushforward distributions or key bijections.
* `PaperLib.Computability.exists_coin_fixing_ge_hidingBias`: coin-fixing derandomization for
  hiding bias.
* `PaperLib.Computability.isHidingCommitment_of_deterministic`,
  `PaperLib.Computability.isHidingCommitment_of_fin`,
  `PaperLib.Computability.isHidingCommitment_of_equiv`: reductions of $(s, \varepsilon)$-hiding
  to deterministic distinguishers, canonical `Fin n` state spaces ($n \le 2^s$), and key
  bijections.
* `PaperLib.Computability.IsBindingCommitment.sound_rand`,
  `PaperLib.Computability.IsBindingCommitment.of_sameCoins`,
  `PaperLib.Computability.IsBindingCommitment.isSIPWith_decommitLanguage`: randomized cheating
  prover soundness and bridge to `IsSIPWith` on `decommitLanguage`.
* `PaperLib.Computability.exists_nontrivial_hiding_commit`: Boolean one-time-pad hiding theorem.
* `PaperLib.Computability.boundedStorageCommit_isHiding`,
  `PaperLib.Computability.boundedStorageCommitment_isBinding`,
  `PaperLib.Computability.boundedStorageCommitment_isStreamingCommitment`,
  `PaperLib.Computability.exists_boundedStorage_streamingCommitmentFamily`: bounded-storage
  streaming commitments satisfying space-bounded hiding and exact statistical binding for any
  distinguisher space-bound sequence `s : ℕ → ℕ`.

## References

* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN 978-0-521-42426-4, Zbl 1193.68112.
* C. Cachin and U. Maurer, *Unconditional Security Against Memory-Bounded Adversaries*, in
  *Advances in Cryptology — CRYPTO '97*, Lecture Notes in Computer Science **1294**, Springer,
  1997, pp. 292–306, `doi:10.1007/BFb0052243`.
* G. Cormode, J. Thaler, and K. Yi, *Verifying Computations with Streaming Interactive Proofs*,
  arXiv:1109.6882 (2011), DOI `10.48550/arxiv.1109.6882`.

## Tags

streaming commitment, bounded-storage model, streaming interactive proof, space-bounded hiding,
binding, derandomization
-/

universe u_d u_rd

open Computability CommunicationComplexity

namespace PaperLib.Computability

/-! ### Streaming Commitment Protocols -/

section Protocol

/-- A $(k_1, k_2)$-round streaming commitment protocol with message alphabet $\mathrm{Alph}$,
key space $K$, commitment token alphabet $\mathrm{Tok}$, decommitment stream space $X$, prover
randomness $R_P$, verifier randomness $R_V$, prover message alphabet $\mathrm{Msg}$, verifier
challenge alphabet $\mathrm{VMsg}$, and verifier state space $S$. -/
@[ext] public structure StreamingCommitment
    (Alph K Tok X R_P R_V Msg VMsg S : Type*) (k₁ k₂ : ℕ) where
  /-- Commitment algorithm mapping a message $\alpha \in \mathrm{Alph}$ and key $k \in K$ to a
  commitment token stream `c : List Tok`. -/
  commit : Alph → K → List Tok
  /-- Stream encoding of a commitment stream and message `(c, α)` into a decommitment stream
  `x : X`. -/
  encode : List Tok → Alph → X
  /-- Honest decommitment prover in the $(k_1, k_2)$-round streaming interactive proof. -/
  prover : StreamingProver X R_P Msg VMsg k₁ k₂
  /-- Decommitment verifier in the $(k_1, k_2)$-round streaming interactive proof. -/
  verifier : StreamingVerifier X R_V Msg VMsg S Bool k₁ k₂

variable {Alph K Tok X R_P R_V Msg VMsg S : Type*} {k₁ k₂ : ℕ}

/-- The valid decommitment stream language $\{x \in X \mid \exists \alpha, k,\
\mathrm{encode}(\mathrm{commit}(\alpha, k), \alpha) = x\}$ of a streaming commitment protocol. -/
@[expose] public def StreamingCommitment.decommitLanguage
    (sc : StreamingCommitment Alph K Tok X R_P R_V Msg VMsg S k₁ k₂) : Set X :=
  {x | ∃ (α : Alph) (k : K), sc.encode (sc.commit α k) α = x}

/-- Membership characterization for `StreamingCommitment.decommitLanguage`. -/
@[grind =] public lemma StreamingCommitment.mem_decommitLanguage_iff
    (sc : StreamingCommitment Alph K Tok X R_P R_V Msg VMsg S k₁ k₂) {x : X} :
    x ∈ sc.decommitLanguage ↔ ∃ (α : Alph) (k : K), sc.encode (sc.commit α k) α = x :=
  Iff.rfl

/-- Every honestly committed and encoded pair belongs to `sc.decommitLanguage`. -/
@[simp] public lemma StreamingCommitment.encode_commit_mem_decommitLanguage
    (sc : StreamingCommitment Alph K Tok X R_P R_V Msg VMsg S k₁ k₂) (α : Alph) (k : K) :
    sc.encode (sc.commit α k) α ∈ sc.decommitLanguage :=
  ⟨α, k, rfl⟩

end Protocol

/-! ### Space-Bounded Hiding -/

section Hiding

/-- A single-pass randomized streaming distinguisher over commitment token streams `List Tok` with
memory state space $S_D$ and private randomness $R_D$. Starting from `init r_D`, it updates its
memory state token-by-token via `step : S_D → Tok → S_D` and outputs `output : S_D → Bool`. -/
@[ext] public structure StreamingAlgorithmDistinguisher (Tok S_D R_D : Type*) where
  /-- Initial memory state determined by private randomness $r_D \in R_D$. -/
  init : R_D → S_D
  /-- Single-token state transition upon reading one commitment token $t \in \mathrm{Tok}$. -/
  step : S_D → Tok → S_D
  /-- Terminal Boolean decision bit on the final memory state. -/
  output : S_D → Bool

variable {Alph K Tok S_D S_D' R_D R_D' : Type*}

/-- Memory state reached by `D` from starting state `s` after reading commitment stream `cs`. -/
@[expose] public def StreamingAlgorithmDistinguisher.runStateFrom
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) (s : S_D) (cs : List Tok) : S_D :=
  cs.foldl D.step s

/-- Reading the empty token stream leaves the memory state unchanged. -/
@[simp] public lemma StreamingAlgorithmDistinguisher.runStateFrom_nil
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) (s : S_D) :
    D.runStateFrom s [] = s := rfl

/-- Reading a cons stream `t :: cs` transitions through `D.step s t` and continues on `cs`. -/
@[simp] public lemma StreamingAlgorithmDistinguisher.runStateFrom_cons
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) (s : S_D) (t : Tok) (cs : List Tok) :
    D.runStateFrom s (t :: cs) = D.runStateFrom (D.step s t) cs := rfl

/-- Reading a concatenated stream `cs₁ ++ cs₂` composes the state transitions. -/
@[simp] public lemma StreamingAlgorithmDistinguisher.runStateFrom_append
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) (s : S_D) (cs₁ cs₂ : List Tok) :
    D.runStateFrom s (cs₁ ++ cs₂) = D.runStateFrom (D.runStateFrom s cs₁) cs₂ :=
  List.foldl_append

/-- Final memory state of `D` on private coins $r_D \in R_D$ after reading commitment stream
`cs : List Tok`. -/
@[expose] public def StreamingAlgorithmDistinguisher.runState
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) (r_D : R_D) (cs : List Tok) : S_D :=
  D.runStateFrom (D.init r_D) cs

/-- Final state on the empty stream is `D.init r_D`. -/
@[simp] public lemma StreamingAlgorithmDistinguisher.runState_nil
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) (r_D : R_D) :
    D.runState r_D [] = D.init r_D := rfl

/-- Final state after reading `cs₁ ++ cs₂` continues from `D.runState r_D cs₁`. -/
@[simp] public lemma StreamingAlgorithmDistinguisher.runState_append
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) (r_D : R_D) (cs₁ cs₂ : List Tok) :
    D.runState r_D (cs₁ ++ cs₂) = D.runStateFrom (D.runState r_D cs₁) cs₂ :=
  List.foldl_append

/-- Boolean acceptance output of a streaming algorithm distinguisher $D$ on private coins
$r_D \in R_D$ and commitment stream `cs : List Tok`. -/
@[expose] public def StreamingAlgorithmDistinguisher.accepts
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) (r_D : R_D) (cs : List Tok) : Bool :=
  D.output (D.runState r_D cs)

/-- Direct state-transition evaluation formula for `StreamingAlgorithmDistinguisher.accepts`. -/
@[simp, grind =] public lemma StreamingAlgorithmDistinguisher.accepts_apply
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) (r_D : R_D) (cs : List Tok) :
    D.accepts r_D cs = D.output (cs.foldl D.step (D.init r_D)) := rfl

/-- Fix the distinguisher's randomness to $r_D \in R_D$, yielding a deterministic distinguisher over
`Unit` with the exact same state space $S_D$. -/
@[expose] public def StreamingAlgorithmDistinguisher.fixCoins
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) (r_D : R_D) :
    StreamingAlgorithmDistinguisher Tok S_D Unit where
  init _ := D.init r_D
  step := D.step
  output := D.output

/-- Coin fixing preserves `StreamingAlgorithmDistinguisher.accepts`. -/
@[grind =] public lemma StreamingAlgorithmDistinguisher.fixCoins_accepts
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) (r_D : R_D) (u : Unit) (cs : List Tok) :
    (D.fixCoins r_D).accepts u cs = D.accepts r_D cs := rfl

/-- Transport a streaming distinguisher along state equivalence $e_S : S_D \simeq S_D'$ and coin
equivalence $e_R : R_D \simeq R_D'$. -/
@[expose] public def StreamingAlgorithmDistinguisher.mapState
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) (eS : S_D ≃ S_D') (eR : R_D ≃ R_D') :
    StreamingAlgorithmDistinguisher Tok S_D' R_D' where
  init r' := eS (D.init (eR.symm r'))
  step s' t := eS (D.step (eS.symm s') t)
  output s' := D.output (eS.symm s')

/-- State equivalence transport commutes with token-stream execution. -/
public lemma StreamingAlgorithmDistinguisher.mapState_runStateFrom
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) (eS : S_D ≃ S_D') (eR : R_D ≃ R_D')
    (s : S_D) (cs : List Tok) :
    (D.mapState eS eR).runStateFrom (eS s) cs = eS (D.runStateFrom s cs) := by
  induction cs generalizing s with
  | nil => rfl
  | cons t cs ih =>
    rw [runStateFrom_cons, runStateFrom_cons]
    have hstep : (D.mapState eS eR).step (eS s) t = eS (D.step s t) := by
      simp [mapState]
    rw [hstep]
    exact ih (D.step s t)

/-- State and coin equivalence transport for `StreamingAlgorithmDistinguisher.accepts`. -/
public lemma StreamingAlgorithmDistinguisher.mapState_accepts
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) (eS : S_D ≃ S_D') (eR : R_D ≃ R_D')
    (r' : R_D') (cs : List Tok) :
    (D.mapState eS eR).accepts r' cs = D.accepts (eR.symm r') cs := by
  change D.output (eS.symm ((D.mapState eS eR).runStateFrom (eS (D.init (eR.symm r'))) cs)) =
    D.output (D.runStateFrom (D.init (eR.symm r')) cs)
  rw [mapState_runStateFrom, Equiv.symm_apply_apply]

private lemma uniformProb_congr_equiv {α β : Type*} [Fintype α] [Fintype β]
    {P : α → Prop} {Q : β → Prop} [DecidablePred P] [DecidablePred Q]
    (e : α ≃ β) (he : ∀ a, Q (e a) ↔ P a) : uniformProb P = uniformProb Q := by
  rw [uniformProb_def, uniformProb_def, Fintype.card_congr e]
  congr 1
  norm_cast
  refine Finset.card_bij (fun a _ ↦ e a) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (he a).mpr ha
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact ⟨e.symm b, (he (e.symm b)).mp (by simpa using hb), by simp⟩

private lemma uniformExpect_swap_commit {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    uniformExpect (fun a ↦ uniformExpect (fun b ↦ f a b)) =
      uniformExpect (fun b ↦ uniformExpect (fun a ↦ f a b)) := by
  rw [uniformExpect_def, uniformExpect_def]
  simp_rw [uniformExpect_def]
  rw [← Finset.sum_div, ← Finset.sum_div, div_div, div_div, Finset.sum_comm, mul_comm]

private lemma uniformProb_swap_last_commit {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    uniformProb (fun p : α × β ↦ P p.fst p.snd) =
      uniformExpect (fun b : β ↦ uniformProb (fun a : α ↦ P a b)) := by
  rw [uniformProb_eq_uniformExpect_indicator, uniformExpect_prod, uniformExpect_swap_commit]
  congr 1
  ext b
  exact (uniformProb_eq_uniformExpect_indicator _).symm

private lemma toReal_map_uniformFintype_true {α : Type*} [Fintype α] [Nonempty α]
    (f : α → Bool) :
    (((PMF.uniformFintype α).map f) true).toReal = uniformProb (fun a ↦ f a = true) := by
  rw [uniformProb_def, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [PMF.uniformFintype_apply]
    trans (∑ a : α, if f a = true then (Fintype.card α : ℝ)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      cases f a <;> simp
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · intro a _; split_ifs
    · exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    · exact ENNReal.zero_ne_top

/-- Distinguishing bias of a randomized streaming algorithm $D$ between commitments to $\alpha_1$
and $\alpha_2$ under uniform nonempty key $k \in K$ and distinguisher randomness
$r_D \in R_D$. -/
@[expose] public noncomputable def hidingBias [Fintype K] [Nonempty K]
    [Fintype R_D] [Nonempty R_D]
    (commit : Alph → K → List Tok) (α₁ α₂ : Alph)
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) : ℝ :=
  |(((PMF.uniformFintype (K × R_D)).map fun p ↦ D.accepts p.snd (commit α₁ p.fst)) true).toReal -
   (((PMF.uniformFintype (K × R_D)).map fun p ↦ D.accepts p.snd (commit α₂ p.fst)) true).toReal|

/-- Characterization of `hidingBias` via finite uniform probabilities over `K × R_D`. -/
public lemma hidingBias_eq_uniformProb [Fintype K] [Nonempty K] [Fintype R_D] [Nonempty R_D]
    (commit : Alph → K → List Tok) (α₁ α₂ : Alph)
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) :
    hidingBias commit α₁ α₂ D =
      |uniformProb (fun p : K × R_D ↦ D.accepts p.snd (commit α₁ p.fst) = true) -
       uniformProb (fun p : K × R_D ↦ D.accepts p.snd (commit α₂ p.fst) = true)| := by
  simp only [hidingBias, toReal_map_uniformFintype_true]

/-- `hidingBias` is always nonnegative. -/
public lemma hidingBias_nonneg [Fintype K] [Nonempty K] [Fintype R_D] [Nonempty R_D]
    (commit : Alph → K → List Tok) (α₁ α₂ : Alph)
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) :
    0 ≤ hidingBias commit α₁ α₂ D := abs_nonneg _

/-- `hidingBias` is always at most $1$. -/
public lemma hidingBias_le_one [Fintype K] [Nonempty K] [Fintype R_D] [Nonempty R_D]
    (commit : Alph → K → List Tok) (α₁ α₂ : Alph)
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) :
    hidingBias commit α₁ α₂ D ≤ 1 := by
  rw [hidingBias_eq_uniformProb, abs_le]
  have h1_nonneg := uniformProb_nonneg
    (fun p : K × R_D ↦ D.accepts p.snd (commit α₁ p.fst) = true)
  have h1_le := uniformProb_le_one
    (fun p : K × R_D ↦ D.accepts p.snd (commit α₁ p.fst) = true)
  have h2_nonneg := uniformProb_nonneg
    (fun p : K × R_D ↦ D.accepts p.snd (commit α₂ p.fst) = true)
  have h2_le := uniformProb_le_one
    (fun p : K × R_D ↦ D.accepts p.snd (commit α₂ p.fst) = true)
  constructor <;> linarith

/-- `hidingBias` between identical messages vanishes. -/
@[simp] public lemma hidingBias_self [Fintype K] [Nonempty K] [Fintype R_D] [Nonempty R_D]
    (commit : Alph → K → List Tok) (α : Alph)
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) :
    hidingBias commit α α D = 0 := by
  simp [hidingBias]

/-- `hidingBias` is symmetric in its two message arguments. -/
public lemma hidingBias_comm [Fintype K] [Nonempty K] [Fintype R_D] [Nonempty R_D]
    (commit : Alph → K → List Tok) (α₁ α₂ : Alph)
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) :
    hidingBias commit α₁ α₂ D = hidingBias commit α₂ α₁ D :=
  abs_sub_comm _ _

/-- Triangle inequality for `hidingBias` across three messages. -/
public theorem hidingBias_triangle [Fintype K] [Nonempty K] [Fintype R_D] [Nonempty R_D]
    (commit : Alph → K → List Tok) (α₁ α₂ α₃ : Alph)
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) :
    hidingBias commit α₁ α₃ D ≤ hidingBias commit α₁ α₂ D + hidingBias commit α₂ α₃ D :=
  abs_sub_le _ _ _

/-- Identically distributed commitments (equal `PMF` pushforwards of `PMF.uniformFintype K`) have
zero distinguishing bias for every streaming distinguisher. -/
public theorem hidingBias_eq_zero_of_map_eq [Fintype K] [Nonempty K]
    [Fintype R_D] [Nonempty R_D]
    (commit : Alph → K → List Tok) (α₁ α₂ : Alph)
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D)
    (hpmf : (PMF.uniformFintype K).map (commit α₁) = (PMF.uniformFintype K).map (commit α₂)) :
    hidingBias commit α₁ α₂ D = 0 := by
  rw [hidingBias_eq_uniformProb]
  have hcoin : ∀ r_D : R_D,
      uniformProb (fun k : K ↦ D.accepts r_D (commit α₁ k) = true) =
        uniformProb (fun k : K ↦ D.accepts r_D (commit α₂ k) = true) := fun r_D ↦ by
    have hmap := congrArg (fun μ ↦ (μ.map (D.accepts r_D) true).toReal) hpmf
    simpa only [PMF.map_comp, Function.comp_def, toReal_map_uniformFintype_true] using hmap
  have hprod :
      uniformProb (fun p : K × R_D ↦ D.accepts p.snd (commit α₁ p.fst) = true) =
        uniformProb (fun p : K × R_D ↦ D.accepts p.snd (commit α₂ p.fst) = true) := by
    rw [uniformProb_swap_last_commit (fun k r_D ↦ D.accepts r_D (commit α₁ k) = true),
      uniformProb_swap_last_commit (fun k r_D ↦ D.accepts r_D (commit α₂ k) = true)]
    congr 1
    ext r_D
    exact hcoin r_D
  rw [hprod, sub_self, abs_zero]

/-- A key-space bijection matching `commit α₂ (e k) = commit α₁ k` implies zero distinguishing
bias for every streaming distinguisher. -/
public theorem hidingBias_eq_zero_of_equiv [Fintype K] [Nonempty K]
    [Fintype R_D] [Nonempty R_D]
    (commit : Alph → K → List Tok) (α₁ α₂ : Alph)
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D)
    (e : K ≃ K) (he : ∀ k, commit α₂ (e k) = commit α₁ k) :
    hidingBias commit α₁ α₂ D = 0 := by
  rw [hidingBias_eq_uniformProb]
  have hcongr :
      uniformProb (fun p : K × R_D ↦ D.accepts p.snd (commit α₁ p.fst) = true) =
        uniformProb (fun p : K × R_D ↦ D.accepts p.snd (commit α₂ p.fst) = true) :=
    uniformProb_congr_equiv (Equiv.prodCongr e (Equiv.refl R_D)) fun p ↦ by simp [he]
  rw [hcongr, sub_self, abs_zero]

/-- `hidingBias` is invariant under state and coin equivalence transport on $D$. -/
@[simp] public lemma hidingBias_mapState [Fintype K] [Nonempty K]
    [Fintype R_D] [Nonempty R_D] [Fintype R_D'] [Nonempty R_D']
    (commit : Alph → K → List Tok) (α₁ α₂ : Alph)
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D)
    (eS : S_D ≃ S_D') (eR : R_D ≃ R_D') :
    hidingBias commit α₁ α₂ (D.mapState eS eR) = hidingBias commit α₁ α₂ D := by
  rw [hidingBias_eq_uniformProb, hidingBias_eq_uniformProb]
  have hcongr : ∀ α : Alph,
      uniformProb (fun p : K × R_D' ↦
        (D.mapState eS eR).accepts p.snd (commit α p.fst) = true) =
        uniformProb (fun p : K × R_D ↦ D.accepts p.snd (commit α p.fst) = true) := fun α ↦
    uniformProb_congr_equiv (Equiv.prodCongr (Equiv.refl K) eR.symm) fun p ↦ by
      rw [StreamingAlgorithmDistinguisher.mapState_accepts]
      rfl
  rw [hcongr α₁, hcongr α₂]

/-- **Coin-fixing derandomization for hiding**: every randomized streaming distinguisher over a
nonempty finite coin space $R_D$ has a fixed coin assignment $r_D \in R_D$ achieving at least the
same hiding bias with the exact same state space $S_D$. -/
public theorem exists_coin_fixing_ge_hidingBias [Fintype K] [Nonempty K]
    [Fintype R_D] [Nonempty R_D]
    (commit : Alph → K → List Tok) (α₁ α₂ : Alph)
    (D : StreamingAlgorithmDistinguisher Tok S_D R_D) :
    ∃ r_D : R_D, hidingBias commit α₁ α₂ D ≤ hidingBias commit α₁ α₂ (D.fixCoins r_D) := by
  -- Step 1: Decompose joint acceptance probabilities as coin-wise expectations over `R_D`.
  let p₁ : R_D → ℝ := fun r_D ↦ uniformProb (fun k : K ↦ D.accepts r_D (commit α₁ k) = true)
  let p₂ : R_D → ℝ := fun r_D ↦ uniformProb (fun k : K ↦ D.accepts r_D (commit α₂ k) = true)
  have h1 := uniformProb_swap_last_commit (fun k r_D ↦ D.accepts r_D (commit α₁ k) = true)
  have h2 := uniformProb_swap_last_commit (fun k r_D ↦ D.accepts r_D (commit α₂ k) = true)
  -- Step 2: Apply the triangle inequality over `R_D` and pick an averaging coin `r_D`.
  have htri : |uniformExpect p₁ - uniformExpect p₂| ≤
      uniformExpect (fun r_D : R_D ↦ |p₁ r_D - p₂ r_D|) := by
    rw [← uniformExpect_sub, uniformExpect_def, uniformExpect_def, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  obtain ⟨r_D, hr_D⟩ := exists_ge_uniformExpect (fun r_D : R_D ↦ |p₁ r_D - p₂ r_D|)
  refine ⟨r_D, ?_⟩
  -- Step 3: Identify `p₁ r_D`, `p₂ r_D` with the hiding bias of `D.fixCoins r_D`.
  rw [hidingBias_eq_uniformProb, h1, h2]
  refine htri.trans (hr_D.trans_eq ?_)
  rw [hidingBias_eq_uniformProb]
  have hu : ∀ α : Alph,
      uniformProb (fun q : K × Unit ↦ (D.fixCoins r_D).accepts q.snd (commit α q.fst) = true) =
        uniformProb (fun k : K ↦ D.accepts r_D (commit α k) = true) := fun α ↦
    uniformProb_congr_equiv (Equiv.prodPUnit K) fun _ ↦ Iff.rfl
  rw [hu α₁, hu α₂]

/-- A commitment map `commit : Alph → K → List Tok` over a nonempty finite key space $K$ is
$(s, \varepsilon)$-hiding if for all distinct messages $\alpha_1 \ne \alpha_2$, every streaming
distinguisher with state space $S_D$ satisfying `HasSpaceBound S_D s` and nonempty finite
randomness $R_D$ distinguishes commitment streams for $\alpha_1$ and $\alpha_2$ with bias at most
$\varepsilon$. -/
@[expose] public def IsHidingCommitment [Fintype K] [Nonempty K]
    (commit : Alph → K → List Tok) (s : ℕ) (ε : ℝ) : Prop :=
  ∀ (α₁ α₂ : Alph), α₁ ≠ α₂ →
    ∀ {S_D : Type u_d} [Fintype S_D], HasSpaceBound S_D s →
      ∀ {R_D : Type u_rd} [Fintype R_D] [Nonempty R_D]
        (D : StreamingAlgorithmDistinguisher Tok S_D R_D),
        hidingBias commit α₁ α₂ D ≤ ε

/-- Characterization of `IsHidingCommitment`. -/
@[grind =] public lemma isHidingCommitment_iff [Fintype K] [Nonempty K]
    {commit : Alph → K → List Tok} {s : ℕ} {ε : ℝ} :
    IsHidingCommitment.{u_d, u_rd} commit s ε ↔
      ∀ (α₁ α₂ : Alph), α₁ ≠ α₂ →
        ∀ {S_D : Type u_d} [Fintype S_D], HasSpaceBound S_D s →
          ∀ {R_D : Type u_rd} [Fintype R_D] [Nonempty R_D]
            (D : StreamingAlgorithmDistinguisher Tok S_D R_D),
            hidingBias commit α₁ α₂ D ≤ ε := Iff.rfl

/-- Monotonicity of `IsHidingCommitment` under smaller distinguisher space and larger bias
bound. -/
public lemma IsHidingCommitment.mono [Fintype K] [Nonempty K]
    {commit : Alph → K → List Tok} {s₁ s₂ : ℕ} {ε₁ ε₂ : ℝ}
    (h : IsHidingCommitment.{u_d, u_rd} commit s₁ ε₁) (hs : s₂ ≤ s₁) (hε : ε₁ ≤ ε₂) :
    IsHidingCommitment.{u_d, u_rd} commit s₂ ε₂ :=
  fun α₁ α₂ hne _ _ hSD _ _ _ D ↦ (h α₁ α₂ hne (hSD.mono hs) D).trans hε

/-- Whenever the message alphabet has at least two distinct elements, any hiding error bound
satisfies $0 \le \varepsilon$. -/
public lemma IsHidingCommitment.nonneg [Fintype K] [Nonempty K]
    {commit : Alph → K → List Tok} {s : ℕ} {ε : ℝ}
    (h : IsHidingCommitment.{u_d, u_rd} commit s ε) (hAlph : ∃ α₁ α₂ : Alph, α₁ ≠ α₂) :
    0 ≤ ε := by
  obtain ⟨α₁, α₂, hne⟩ := hAlph
  let D₀ : StreamingAlgorithmDistinguisher Tok (PUnit.{u_d + 1}) (PUnit.{u_rd + 1}) :=
    { init := fun _ ↦ PUnit.unit, step := fun _ _ ↦ PUnit.unit, output := fun _ ↦ false }
  have hSD : HasSpaceBound (PUnit.{u_d + 1}) s := by
    rw [hasSpaceBound_iff, Fintype.card_punit]
    exact Nat.one_le_two_pow
  exact (hidingBias_nonneg commit α₁ α₂ D₀).trans (h α₁ α₂ hne hSD D₀)

/-- Universe-polymorphic application of `IsHidingCommitment` to distinguishers in arbitrary
universe levels. -/
public theorem IsHidingCommitment.apply [Fintype K] [Nonempty K]
    {commit : Alph → K → List Tok} {s : ℕ} {ε : ℝ}
    (h : IsHidingCommitment.{u_d, u_rd} commit s ε)
    {α₁ α₂ : Alph} (hne : α₁ ≠ α₂)
    {S_D' : Type*} [Fintype S_D'] (hSD : HasSpaceBound S_D' s)
    {R_D' : Type*} [Fintype R_D'] [Nonempty R_D']
    (D : StreamingAlgorithmDistinguisher Tok S_D' R_D') :
    hidingBias commit α₁ α₂ D ≤ ε := by
  let eSD : S_D' ≃ ULift.{u_d} (Fin (Fintype.card S_D')) :=
    (Fintype.equivFin S_D').trans Equiv.ulift.symm
  let eRD : R_D' ≃ ULift.{u_rd} (Fin (Fintype.card R_D')) :=
    (Fintype.equivFin R_D').trans Equiv.ulift.symm
  have hle := h α₁ α₂ hne (hasSpaceBound_of_equiv eSD hSD) (D.mapState eSD eRD)
  rwa [hidingBias_mapState] at hle

/-- To prove `IsHidingCommitment`, it suffices to bound deterministic distinguishers (`Unit`). -/
public theorem isHidingCommitment_of_deterministic [Fintype K] [Nonempty K]
    {commit : Alph → K → List Tok} {s : ℕ} {ε : ℝ}
    (h : ∀ (α₁ α₂ : Alph), α₁ ≠ α₂ →
      ∀ {S_D : Type u_d} [Fintype S_D], HasSpaceBound S_D s →
        ∀ D : StreamingAlgorithmDistinguisher Tok S_D Unit, hidingBias commit α₁ α₂ D ≤ ε) :
    IsHidingCommitment.{u_d, u_rd} commit s ε := by
  intro α₁ α₂ hne S_D _ hSD R_D _ _ D
  obtain ⟨r_D, hr_D⟩ := exists_coin_fixing_ge_hidingBias commit α₁ α₂ D
  exact hr_D.trans (h α₁ α₂ hne hSD (D.fixCoins r_D))

/-- Construct `IsHidingCommitment` by checking only canonical `Fin n` state spaces ($n \le 2^s$)
and deterministic distinguishers (`Unit`). -/
public theorem isHidingCommitment_of_fin [Fintype K] [Nonempty K]
    {commit : Alph → K → List Tok} {s : ℕ} {ε : ℝ}
    (h : ∀ (α₁ α₂ : Alph), α₁ ≠ α₂ →
      ∀ {n : ℕ}, n ≤ 2 ^ s →
        ∀ D : StreamingAlgorithmDistinguisher Tok (Fin n) Unit, hidingBias commit α₁ α₂ D ≤ ε) :
    IsHidingCommitment.{u_d, u_rd} commit s ε := by
  refine isHidingCommitment_of_deterministic fun α₁ α₂ hne {S_D} _ hSD D ↦ ?_
  let eD : S_D ≃ Fin (Fintype.card S_D) := Fintype.equivFin S_D
  have hle := h α₁ α₂ hne (hasSpaceBound_iff.mp hSD) (D.mapState eD (Equiv.refl Unit))
  rwa [hidingBias_mapState] at hle

/-- Any commitment scheme whose nonempty key space admits a bijection $e : K \simeq K$ matching
`commit α₂ (e k) = commit α₁ k` for all $\alpha_1 \ne \alpha_2$ achieves perfect ($0$-bias)
hiding for every space bound $s \in \mathbb{N}$. -/
public theorem isHidingCommitment_of_equiv [Fintype K] [Nonempty K]
    {commit : Alph → K → List Tok} (s : ℕ)
    (h : ∀ (α₁ α₂ : Alph), α₁ ≠ α₂ → ∃ e : K ≃ K, ∀ k, commit α₂ (e k) = commit α₁ k) :
    IsHidingCommitment.{u_d, u_rd} commit s 0 := by
  intro α₁ α₂ hne _ _ _ _ _ _ D
  obtain ⟨e, he⟩ := h α₁ α₂ hne
  exact (hidingBias_eq_zero_of_equiv commit α₁ α₂ D e he).le

end Hiding

/-! ### Binding and Streaming Interactive Proof Bridge -/

section Binding

variable {Alph K Tok X R_P R_P' R_V Msg VMsg S : Type*} {k₁ k₂ : ℕ}

/-- A streaming commitment protocol `sc` over nonempty finite randomness spaces $R_P, R_V$ is
$(\varepsilon_c, \varepsilon_s)$-binding if:
1. (Completeness) For every message $\alpha \in \mathrm{Alph}$ and key $k \in K$, the honest
   decommitment prover convinces the verifier on `sc.encode (sc.commit α k) α` with probability at
   least $1 - \varepsilon_c$.
2. (Soundness / binding) For every key $k \in K$, distinct messages $\alpha \ne \beta$, and every
   deterministic cheating prover $P'$, the verifier accepts `sc.encode (sc.commit α k) β` with
   probability at most $\varepsilon_s$. -/
@[expose] public def IsBindingCommitment [Fintype R_P] [Nonempty R_P] [Fintype R_V] [Nonempty R_V]
    (sc : StreamingCommitment Alph K Tok X R_P R_V Msg VMsg S k₁ k₂) (ε_c ε_s : ℝ) : Prop :=
  (∀ (k : K) (α : Alph),
    1 - ε_c ≤ (((PMF.uniformFintype (R_P × R_V)).map fun p ↦
      runProtocol sc.prover sc.verifier (sc.encode (sc.commit α k) α) p.fst p.snd) true).toReal) ∧
  (∀ (k : K) (α β : Alph), α ≠ β → ∀ P' : StreamingProver X Unit Msg VMsg k₁ k₂,
    (((PMF.uniformFintype R_V).map fun r_V ↦
      runProtocol P' sc.verifier (sc.encode (sc.commit α k) β) () r_V) true).toReal ≤ ε_s)

/-- Characterization of `IsBindingCommitment` via finite uniform probabilities. -/
@[grind =] public lemma isBindingCommitment_iff
    [Fintype R_P] [Nonempty R_P] [Fintype R_V] [Nonempty R_V]
    {sc : StreamingCommitment Alph K Tok X R_P R_V Msg VMsg S k₁ k₂} {ε_c ε_s : ℝ} :
    IsBindingCommitment sc ε_c ε_s ↔
      (∀ (k : K) (α : Alph),
        1 - ε_c ≤ uniformProb (fun p : R_P × R_V ↦
          runProtocol sc.prover sc.verifier (sc.encode (sc.commit α k) α) p.fst p.snd = true)) ∧
      (∀ (k : K) (α β : Alph), α ≠ β → ∀ P' : StreamingProver X Unit Msg VMsg k₁ k₂,
        uniformProb (fun r_V : R_V ↦
          runProtocol P' sc.verifier (sc.encode (sc.commit α k) β) () r_V = true) ≤ ε_s) := by
  simp only [IsBindingCommitment, toReal_map_uniformFintype_true]

/-- Monotonicity of `IsBindingCommitment` under larger completeness and soundness errors. -/
public lemma IsBindingCommitment.mono
    [Fintype R_P] [Nonempty R_P] [Fintype R_V] [Nonempty R_V]
    {sc : StreamingCommitment Alph K Tok X R_P R_V Msg VMsg S k₁ k₂} {ε_c₁ ε_c₂ ε_s₁ ε_s₂ : ℝ}
    (h : IsBindingCommitment sc ε_c₁ ε_s₁) (hc : ε_c₁ ≤ ε_c₂) (hs : ε_s₁ ≤ ε_s₂) :
    IsBindingCommitment sc ε_c₂ ε_s₂ :=
  ⟨fun k α ↦ (sub_le_sub_left hc 1).trans (h.left k α),
    fun k α β hne P' ↦ (h.right k α β hne P').trans hs⟩

/-- Binding soundness against all randomized cheating provers over any nonempty finite coin
space `R_P'`. -/
public theorem IsBindingCommitment.sound_rand
    [Fintype R_P] [Nonempty R_P] [Fintype R_V] [Nonempty R_V] [Fintype R_P'] [Nonempty R_P']
    {sc : StreamingCommitment Alph K Tok X R_P R_V Msg VMsg S k₁ k₂} {ε_c ε_s : ℝ}
    (h : IsBindingCommitment sc ε_c ε_s) (k : K) {α β : Alph} (hne : α ≠ β)
    (P' : StreamingProver X R_P' Msg VMsg k₁ k₂) :
    uniformProb (fun p : R_P' × R_V ↦
      runProtocol P' sc.verifier (sc.encode (sc.commit α k) β) p.fst p.snd = true) ≤ ε_s := by
  have h' := isBindingCommitment_iff.mp h
  rw [uniformProb_eq_uniformExpect_indicator, uniformExpect_prod]
  refine (uniformExpect_mono fun r' ↦ ?_).trans (le_of_eq (uniformExpect_const ε_s))
  rw [← uniformProb_eq_uniformExpect_indicator]
  simpa only [runProtocol_fixCoins] using h'.right k α β hne (P'.fixCoins r')

/-- Construct `IsBindingCommitment` from soundness against cheating provers sharing the nonempty
coin space `R_P`. -/
public theorem IsBindingCommitment.of_sameCoins
    [Fintype R_P] [Nonempty R_P] [Fintype R_V] [Nonempty R_V]
    {sc : StreamingCommitment Alph K Tok X R_P R_V Msg VMsg S k₁ k₂} {ε_c ε_s : ℝ}
    (hcomp : ∀ (k : K) (α : Alph),
      1 - ε_c ≤ uniformProb (fun p : R_P × R_V ↦
        runProtocol sc.prover sc.verifier (sc.encode (sc.commit α k) α) p.fst p.snd = true))
    (hsound : ∀ (k : K) (α β : Alph), α ≠ β → ∀ P' : StreamingProver X R_P Msg VMsg k₁ k₂,
      uniformProb (fun p : R_P × R_V ↦
        runProtocol P' sc.verifier (sc.encode (sc.commit α k) β) p.fst p.snd = true) ≤ ε_s) :
    IsBindingCommitment sc ε_c ε_s := by
  rw [isBindingCommitment_iff]
  refine ⟨hcomp, fun k α β hne P' ↦ ?_⟩
  have hle := hsound k α β hne (P'.ignoreCoins R_P)
  rw [uniformProb_eq_uniformExpect_indicator, uniformExpect_prod] at hle
  simpa only [runProtocol_ignoreCoins, ← uniformProb_eq_uniformExpect_indicator,
    uniformExpect_const] using hle

/-- Whenever every invalid decommitment stream $x \notin \mathrm{decommitLanguage}$ arises as
$\mathrm{encode}(\mathrm{commit}(\alpha, k), \beta)$ for some $(k, \alpha, \beta)$, any
$(\varepsilon_c, \varepsilon_s)$-binding streaming commitment protocol induces a streaming
interactive proof for `sc.decommitLanguage` with completeness $1 - \varepsilon_c$ and soundness
error $\varepsilon_s$. -/
public theorem IsBindingCommitment.isSIPWith_decommitLanguage
    [Fintype R_P] [Nonempty R_P] [Fintype R_V] [Nonempty R_V]
    {sc : StreamingCommitment Alph K Tok X R_P R_V Msg VMsg S k₁ k₂} {ε_c ε_s : ℝ}
    (h : IsBindingCommitment sc ε_c ε_s)
    (hcover : ∀ x ∉ sc.decommitLanguage,
      ∃ (k : K) (α β : Alph), sc.encode (sc.commit α k) β = x) :
    IsSIPWith sc.decommitLanguage sc.prover sc.verifier (1 - ε_c) ε_s := by
  have h' := isBindingCommitment_iff.mp h
  rw [isSIPWith_iff]
  refine ⟨?_, ?_⟩
  · rintro x ⟨α, k, rfl⟩
    exact h'.left k α
  · intro x hx P'
    obtain ⟨k, α, β, rfl⟩ := hcover x hx
    have hne : α ≠ β := fun hαβ ↦ hx ⟨α, k, by rw [← hαβ]⟩
    exact h'.right k α β hne P'

end Binding

/-! ### Combined Streaming Commitment Predicates and Asymptotic Families -/

section Combined

variable {Alph K Tok X R_P R_V Msg VMsg S : Type*} {k₁ k₂ : ℕ}

/-- A streaming commitment protocol `sc` is
$(s, \varepsilon_h, \varepsilon_c, \varepsilon_s)$-secure in the bounded-storage model if its
commitment stream map is $(s, \varepsilon_h)$-hiding against token-by-token space-$s$
distinguishers and its decommitment protocol is $(\varepsilon_c, \varepsilon_s)$-binding. -/
@[expose] public def IsStreamingCommitmentWith
    [Fintype K] [Nonempty K] [Fintype R_P] [Nonempty R_P] [Fintype R_V] [Nonempty R_V]
    (sc : StreamingCommitment Alph K Tok X R_P R_V Msg VMsg S k₁ k₂)
    (s : ℕ) (ε_h ε_c ε_s : ℝ) : Prop :=
  IsHidingCommitment.{u_d, u_rd} sc.commit s ε_h ∧ IsBindingCommitment sc ε_c ε_s

/-- Characterization of `IsStreamingCommitmentWith`. -/
@[grind =] public lemma isStreamingCommitmentWith_iff
    [Fintype K] [Nonempty K] [Fintype R_P] [Nonempty R_P] [Fintype R_V] [Nonempty R_V]
    {sc : StreamingCommitment Alph K Tok X R_P R_V Msg VMsg S k₁ k₂}
    {s : ℕ} {ε_h ε_c ε_s : ℝ} :
    IsStreamingCommitmentWith.{u_d, u_rd} sc s ε_h ε_c ε_s ↔
      IsHidingCommitment.{u_d, u_rd} sc.commit s ε_h ∧ IsBindingCommitment sc ε_c ε_s :=
  Iff.rfl

/-- Monotonicity of `IsStreamingCommitmentWith` under smaller distinguisher space and larger
error bounds. -/
public lemma IsStreamingCommitmentWith.mono
    [Fintype K] [Nonempty K] [Fintype R_P] [Nonempty R_P] [Fintype R_V] [Nonempty R_V]
    {sc : StreamingCommitment Alph K Tok X R_P R_V Msg VMsg S k₁ k₂}
    {s₁ s₂ : ℕ} {ε_h₁ ε_h₂ ε_c₁ ε_c₂ ε_s₁ ε_s₂ : ℝ}
    (h : IsStreamingCommitmentWith.{u_d, u_rd} sc s₁ ε_h₁ ε_c₁ ε_s₁)
    (hs : s₂ ≤ s₁) (hh : ε_h₁ ≤ ε_h₂) (hc : ε_c₁ ≤ ε_c₂) (hsnd : ε_s₁ ≤ ε_s₂) :
    IsStreamingCommitmentWith.{u_d, u_rd} sc s₂ ε_h₂ ε_c₂ ε_s₂ :=
  ⟨h.left.mono hs hh, h.right.mono hc hsnd⟩

/-- A streaming commitment protocol `sc` is $(s, \varepsilon_h, \varepsilon_s)$-secure (with exact
completeness $\varepsilon_c = 0$) if it satisfies `IsStreamingCommitmentWith sc s ε_h 0 ε_s`. -/
@[expose] public def IsStreamingCommitment
    [Fintype K] [Nonempty K] [Fintype R_P] [Nonempty R_P] [Fintype R_V] [Nonempty R_V]
    (sc : StreamingCommitment Alph K Tok X R_P R_V Msg VMsg S k₁ k₂)
    (s : ℕ) (ε_h ε_s : ℝ) : Prop :=
  IsStreamingCommitmentWith.{u_d, u_rd} sc s ε_h 0 ε_s

/-- Characterization of `IsStreamingCommitment`. -/
@[grind =] public lemma isStreamingCommitment_iff
    [Fintype K] [Nonempty K] [Fintype R_P] [Nonempty R_P] [Fintype R_V] [Nonempty R_V]
    {sc : StreamingCommitment Alph K Tok X R_P R_V Msg VMsg S k₁ k₂}
    {s : ℕ} {ε_h ε_s : ℝ} :
    IsStreamingCommitment.{u_d, u_rd} sc s ε_h ε_s ↔
      IsHidingCommitment.{u_d, u_rd} sc.commit s ε_h ∧ IsBindingCommitment sc 0 ε_s :=
  Iff.rfl

/-- Monotonicity of `IsStreamingCommitment` under smaller distinguisher space and larger hiding
and soundness error bounds. -/
public lemma IsStreamingCommitment.mono
    [Fintype K] [Nonempty K] [Fintype R_P] [Nonempty R_P] [Fintype R_V] [Nonempty R_V]
    {sc : StreamingCommitment Alph K Tok X R_P R_V Msg VMsg S k₁ k₂}
    {s₁ s₂ : ℕ} {ε_h₁ ε_h₂ ε_s₁ ε_s₂ : ℝ}
    (h : IsStreamingCommitment.{u_d, u_rd} sc s₁ ε_h₁ ε_s₁)
    (hs : s₂ ≤ s₁) (hh : ε_h₁ ≤ ε_h₂) (hsnd : ε_s₁ ≤ ε_s₂) :
    IsStreamingCommitment.{u_d, u_rd} sc s₂ ε_h₂ ε_s₂ :=
  IsStreamingCommitmentWith.mono h hs hh le_rfl hsnd

end Combined

section CombinedFamily

variable {Alph K Tok X R_P R_V Msg VMsg S : ℕ → Type*} {k₁ k₂ : ℕ → ℕ}
  [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
  [∀ p, Fintype (R_P p)] [∀ p, Nonempty (R_P p)]
  [∀ p, Fintype (R_V p)] [∀ p, Nonempty (R_V p)]

/-- Asymptotic security for a family of streaming commitment protocols indexed by security
parameter $p \in \mathbb{N}$: there exist vanishing hiding and soundness error sequences
$\varepsilon_h(p) \to 0$ and $\varepsilon_s(p) \to 0$ such that each `sc p` is
`(s p, ε_h p, ε_s p)`-secure. -/
@[expose] public def IsStreamingCommitmentFamily
    (sc : (p : ℕ) → StreamingCommitment (Alph p) (K p) (Tok p) (X p)
      (R_P p) (R_V p) (Msg p) (VMsg p) (S p) (k₁ p) (k₂ p))
    (s : ℕ → ℕ) : Prop :=
  ∃ ε_h ε_s : ℕ → ℝ,
    Filter.Tendsto ε_h Filter.atTop (nhds 0) ∧
    Filter.Tendsto ε_s Filter.atTop (nhds 0) ∧
    ∀ p : ℕ, IsStreamingCommitment.{u_d, u_rd} (sc p) (s p) (ε_h p) (ε_s p)

/-- Characterization of `IsStreamingCommitmentFamily`. -/
@[grind =] public lemma isStreamingCommitmentFamily_iff
    {sc : (p : ℕ) → StreamingCommitment (Alph p) (K p) (Tok p) (X p)
      (R_P p) (R_V p) (Msg p) (VMsg p) (S p) (k₁ p) (k₂ p)}
    {s : ℕ → ℕ} :
    IsStreamingCommitmentFamily.{u_d, u_rd} sc s ↔
      ∃ ε_h ε_s : ℕ → ℝ,
        Filter.Tendsto ε_h Filter.atTop (nhds 0) ∧
        Filter.Tendsto ε_s Filter.atTop (nhds 0) ∧
        ∀ p : ℕ, IsStreamingCommitment.{u_d, u_rd} (sc p) (s p) (ε_h p) (ε_s p) :=
  Iff.rfl

/-- Any family of streaming commitments with error sequences $\varepsilon_h(p) \to 0$ and
$\varepsilon_s(p) \to 0$ satisfies `IsStreamingCommitmentFamily`. -/
public lemma IsStreamingCommitmentFamily.of_bounds
    {sc : (p : ℕ) → StreamingCommitment (Alph p) (K p) (Tok p) (X p)
      (R_P p) (R_V p) (Msg p) (VMsg p) (S p) (k₁ p) (k₂ p)}
    {s : ℕ → ℕ} {ε_h ε_s : ℕ → ℝ}
    (hh : Filter.Tendsto ε_h Filter.atTop (nhds 0))
    (hsnd : Filter.Tendsto ε_s Filter.atTop (nhds 0))
    (hsc : ∀ p : ℕ, IsStreamingCommitment.{u_d, u_rd} (sc p) (s p) (ε_h p) (ε_s p)) :
    IsStreamingCommitmentFamily.{u_d, u_rd} sc s :=
  ⟨ε_h, ε_s, hh, hsnd, hsc⟩

/-- Every family of perfectly hiding and perfectly binding ($0$-error) streaming commitments
satisfies `IsStreamingCommitmentFamily`. -/
public lemma IsStreamingCommitmentFamily.of_zero
    {sc : (p : ℕ) → StreamingCommitment (Alph p) (K p) (Tok p) (X p)
      (R_P p) (R_V p) (Msg p) (VMsg p) (S p) (k₁ p) (k₂ p)}
    {s : ℕ → ℕ}
    (hsc : ∀ p : ℕ, IsStreamingCommitment.{u_d, u_rd} (sc p) (s p) 0 0) :
    IsStreamingCommitmentFamily.{u_d, u_rd} sc s :=
  IsStreamingCommitmentFamily.of_bounds tendsto_const_nhds tendsto_const_nhds hsc

/-- Monotonicity of `IsStreamingCommitmentFamily` under pointwise smaller distinguisher space
bounds. -/
public lemma IsStreamingCommitmentFamily.mono
    {sc : (p : ℕ) → StreamingCommitment (Alph p) (K p) (Tok p) (X p)
      (R_P p) (R_V p) (Msg p) (VMsg p) (S p) (k₁ p) (k₂ p)}
    {s₁ s₂ : ℕ → ℕ}
    (h : IsStreamingCommitmentFamily.{u_d, u_rd} sc s₁)
    (hs : ∀ p, s₂ p ≤ s₁ p) :
    IsStreamingCommitmentFamily.{u_d, u_rd} sc s₂ :=
  let ⟨ε_h, ε_s, hh, hsnd, hsc⟩ := h
  ⟨ε_h, ε_s, hh, hsnd, fun p ↦ (hsc p).mono (hs p) le_rfl le_rfl⟩

end CombinedFamily

/-! ### Boolean One-Time-Pad Hiding and Bounded-Storage Commitments -/

section BoundedStorage

/-- The Boolean one-time-pad commitment map `commit α k := [Bool.xor α k]` satisfies
`IsHidingCommitment` with bias $0$ against distinguishers of every space bound $s \in \mathbb{N}$,
and distinguishes `true` from `false` for every key. -/
public theorem exists_nontrivial_hiding_commit :
    ∃ commit : Bool → Bool → List Bool,
      (∀ s : ℕ, IsHidingCommitment.{u_d, u_rd} commit s 0) ∧
      (∀ k : Bool, commit true k ≠ commit false k) := by
  let commit : Bool → Bool → List Bool := fun α k ↦ [Bool.xor α k]
  refine ⟨commit, fun s ↦ isHidingCommitment_of_equiv s fun α₁ α₂ _ ↦ ?_,
    fun k ↦ by cases k <;> decide⟩
  refine ⟨⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩, fun k ↦ ?_⟩
  cases α₁ <;> cases α₂ <;> cases k <;> simp_all [commit]

/-- Bounded-storage bit-probing commitment stream for message `α : Bool` and key
`(bits, idx) : (Fin (m + 1) → Bool) × Fin (m + 1)`: streams the `m + 1` random key bits
`(none, bits j)` followed by `(some idx, Bool.xor α (bits idx))`. -/
@[expose] public def boundedStorageCommit (m : ℕ) (α : Bool)
    (k : (Fin (m + 1) → Bool) × Fin (m + 1)) : List (Option (Fin (m + 1)) × Bool) :=
  (List.ofFn fun j : Fin (m + 1) ↦ (none, k.fst j)) ++
    [(some k.snd, Bool.xor α (k.fst k.snd))]

/-- Distinct messages have completely disjoint commitment ranges under `boundedStorageCommit`. -/
public lemma boundedStorageCommit_disjoint (m : ℕ) {α₁ α₂ : Bool} (hne : α₁ ≠ α₂)
    (k₁ k₂ : (Fin (m + 1) → Bool) × Fin (m + 1)) :
    boundedStorageCommit m α₁ k₁ ≠ boundedStorageCommit m α₂ k₂ := by
  intro heq
  have hlen : (List.ofFn fun j : Fin (m + 1) ↦ ((none : Option (Fin (m + 1))), k₁.fst j)).length =
      (List.ofFn fun j : Fin (m + 1) ↦ ((none : Option (Fin (m + 1))), k₂.fst j)).length := by
    simp
  obtain ⟨hpref, hsuff⟩ := List.append_inj heq hlen
  have hbits : k₁.fst = k₂.fst := by
    ext j
    have hj := congrFun (List.ofFn_inj.mp hpref) j
    exact (Prod.mk.inj hj).right
  simp only [List.cons.injEq, Prod.mk.injEq, Option.some.injEq, and_true] at hsuff
  obtain ⟨hidx, hbit⟩ := hsuff
  rw [hbits, hidx] at hbit
  cases α₁ <;> cases α₂ <;> simp_all

private def bitSign (m : ℕ) (j : Fin (m + 1)) (bits : Fin (m + 1) → Bool) : ℝ :=
  if bits j then 1 else -1

private lemma bitSign_sq (m : ℕ) (j : Fin (m + 1)) (bits : Fin (m + 1) → Bool) :
    bitSign m j bits * bitSign m j bits = 1 := by
  cases h : bits j <;> simp [bitSign, h]

private lemma sum_bitSign_mul_eq (m : ℕ) (i j : Fin (m + 1)) :
    (∑ bits : Fin (m + 1) → Bool, bitSign m i bits * bitSign m j bits) =
      if i = j then (2 ^ (m + 1) : ℝ) else 0 := by
  split_ifs with hij
  · subst hij
    simp only [bitSign_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · let swap : (Fin (m + 1) → Bool) → (Fin (m + 1) → Bool) :=
      fun bits ↦ Function.update bits i (!(bits i))
    have hinv : Function.Involutive swap := fun bits ↦ by
      ext k
      by_cases hk : k = i
      · subst hk; simp [swap]
      · simp [swap, hk]
    have hsum : (∑ bits : Fin (m + 1) → Bool, bitSign m i (swap bits) * bitSign m j (swap bits)) =
        ∑ bits : Fin (m + 1) → Bool, bitSign m i bits * bitSign m j bits :=
      Fintype.sum_bijective swap hinv.bijective _ _ fun _ ↦ rfl
    have hneg : (∑ bits : Fin (m + 1) → Bool, bitSign m i (swap bits) * bitSign m j (swap bits)) =
        -(∑ bits : Fin (m + 1) → Bool, bitSign m i bits * bitSign m j bits) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun bits _ ↦ ?_
      have hi : bitSign m i (swap bits) = -bitSign m i bits := by
        cases hbi : bits i <;> simp [bitSign, swap, hbi]
      have hj : bitSign m j (swap bits) = bitSign m j bits := by
        simp [bitSign, swap, Ne.symm hij]
      rw [hi, hj, neg_mul]
    linarith

private lemma sum_sq_bitSign_subset_le (m : ℕ) (A : Finset (Fin (m + 1) → Bool)) :
    (∑ j : Fin (m + 1), (∑ bits ∈ A, bitSign m j bits) ^ 2) ≤
      (2 ^ (m + 1) : ℝ) * (A.card : ℝ) := by
  let N : ℝ := (2 ^ (m + 1) : ℝ)
  have hNpos : 0 < N := by positivity
  have hNne : N ≠ 0 := ne_of_gt hNpos
  let c : Fin (m + 1) → ℝ := fun j ↦ ∑ bits ∈ A, bitSign m j bits
  let f : (Fin (m + 1) → Bool) → ℝ := fun bits ↦ if bits ∈ A then 1 else 0
  let g : (Fin (m + 1) → Bool) → ℝ := fun bits ↦ ∑ j : Fin (m + 1), (c j / N) * bitSign m j bits
  have hnonneg : 0 ≤ ∑ bits : Fin (m + 1) → Bool, (f bits - g bits) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hff : (∑ bits : Fin (m + 1) → Bool, f bits ^ 2) = (A.card : ℝ) := by
    have hsqf : ∀ bits : Fin (m + 1) → Bool,
        f bits ^ 2 = if bits ∈ A then (1 : ℝ) else 0 := fun bits ↦ by
      by_cases hb : bits ∈ A <;> simp [f, hb]
    simp_rw [hsqf, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfg : (∑ bits : Fin (m + 1) → Bool, f bits * g bits) = (∑ j : Fin (m + 1), c j ^ 2) / N := by
    calc
      ∑ bits : Fin (m + 1) → Bool, f bits * g bits
          = ∑ bits ∈ A, ∑ j : Fin (m + 1), (c j / N) * bitSign m j bits := by
              have hfg_ite : ∀ bits : Fin (m + 1) → Bool,
                  f bits * g bits = if bits ∈ A then g bits else 0 := fun bits ↦ by
                by_cases hb : bits ∈ A <;> simp [f, hb]
              simp_rw [hfg_ite, Finset.sum_ite_mem, Finset.univ_inter]
              rfl
      _ = ∑ j : Fin (m + 1), ∑ bits ∈ A, (c j / N) * bitSign m j bits := Finset.sum_comm
      _ = ∑ j : Fin (m + 1), (c j / N) * c j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum]
      _ = (∑ j : Fin (m + 1), c j ^ 2) / N := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hgg : (∑ bits : Fin (m + 1) → Bool, g bits ^ 2) = (∑ j : Fin (m + 1), c j ^ 2) / N := by
    calc
      ∑ bits : Fin (m + 1) → Bool, g bits ^ 2
          = ∑ bits : Fin (m + 1) → Bool,
              ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                (c i / N) * (c j / N) * (bitSign m i bits * bitSign m j bits) := by
              refine Finset.sum_congr rfl fun bits _ ↦ ?_
              simp only [g, sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin (m + 1), ∑ bits : Fin (m + 1) → Bool, ∑ j : Fin (m + 1),
            (c i / N) * (c j / N) * (bitSign m i bits * bitSign m j bits) := Finset.sum_comm
      _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ bits : Fin (m + 1) → Bool,
            (c i / N) * (c j / N) * (bitSign m i bits * bitSign m j bits) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (c i / N) * (c j / N) * (if i = j then N else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum, sum_bitSign_mul_eq]
      _ = ∑ i : Fin (m + 1), (c i / N) * (c i / N) * N := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp
      _ = (∑ i : Fin (m + 1), c i ^ 2) / N := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ ↦ by field_simp
  have hexp : (∑ bits : Fin (m + 1) → Bool, (f bits - g bits) ^ 2) =
      (A.card : ℝ) - (∑ j : Fin (m + 1), c j ^ 2) / N := by
    have hsq : ∀ bits : Fin (m + 1) → Bool,
        (f bits - g bits) ^ 2 = f bits ^ 2 - 2 * (f bits * g bits) + g bits ^ 2 := fun _ ↦ by ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hff, hfg, hgg]
    ring
  rw [hexp, sub_nonneg, div_le_iff₀ hNpos] at hnonneg
  simpa [c, N, mul_comm] using hnonneg

/-- **Bounded-storage hiding theorem**: for any commitment stream length `m + 1` and any
distinguisher bit-space bound `s : ℕ`, `boundedStorageCommit m` is
$(s, \sqrt{2^s / (m + 1)})$-hiding against all randomized token-by-token streaming distinguishers
with at most $2^s$ memory states. -/
public theorem boundedStorageCommit_isHiding (m s : ℕ) :
    IsHidingCommitment.{u_d, u_rd} (boundedStorageCommit m) s
      (Real.sqrt ((2 ^ s : ℝ) / (m + 1))) := by
  refine isHidingCommitment_of_fin fun α₁ α₂ hne {n} hn D ↦ ?_
  let q : (Fin (m + 1) → Bool) → Fin n := fun bits ↦
    D.runState () (List.ofFn fun j : Fin (m + 1) ↦ (none, bits j))
  let ind : Bool → (Fin (m + 1) → Bool) × Fin (m + 1) → ℝ := fun α k ↦
    if D.accepts () (boundedStorageCommit m α k) = true then 1 else 0
  have hprob : ∀ α : Bool,
      uniformProb (fun p : ((Fin (m + 1) → Bool) × Fin (m + 1)) × Unit ↦
        D.accepts p.snd (boundedStorageCommit m α p.fst) = true) =
        (∑ k : (Fin (m + 1) → Bool) × Fin (m + 1), ind α k) /
          (((m + 1 : ℕ) : ℝ) * (2 ^ (m + 1) : ℝ)) := by
    intro α
    rw [uniformProb_eq_uniformExpect_indicator, uniformExpect_def]
    have hcard : (Fintype.card (((Fin (m + 1) → Bool) × Fin (m + 1)) × Unit) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (2 ^ (m + 1) : ℝ) := by
      simp [mul_comm]
    rw [hcard]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [ind]
  have hbias_eq : hidingBias (boundedStorageCommit m) α₁ α₂ D =
      |∑ k : (Fin (m + 1) → Bool) × Fin (m + 1), (ind α₁ k - ind α₂ k)| /
        (((m + 1 : ℕ) : ℝ) * (2 ^ (m + 1) : ℝ)) := by
    rw [hidingBias_eq_uniformProb, hprob α₁, hprob α₂, ← sub_div, ← Finset.sum_sub_distrib,
      abs_div]
    congr 1
    rw [abs_of_nonneg (by positivity)]
  -- Fiber the sum over intermediate distinguisher state `σ = q bits` and probed index `idx`.
  let A : Fin n → Finset (Fin (m + 1) → Bool) := fun σ ↦
    Finset.univ.filter (fun bits ↦ q bits = σ)
  have hfib : ∀ (σ : Fin n) (idx : Fin (m + 1)),
      |∑ bits ∈ A σ, (ind α₁ (bits, idx) - ind α₂ (bits, idx))| ≤
        |∑ bits ∈ A σ, bitSign m idx bits| := by
    intro σ idx
    have hind : ∀ bits ∈ A σ, ind α₁ (bits, idx) - ind α₂ (bits, idx) =
        let dT := D.output (D.step σ (some idx, true))
        let dF := D.output (D.step σ (some idx, false))
        if dT = dF then 0 else
          (if (dT == α₁) then (-1 : ℝ) else 1) * bitSign m idx bits := by
      intro bits hbits
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hbits
      have hacc : ∀ α : Bool, D.accepts () (boundedStorageCommit m α (bits, idx)) =
          D.output (D.step σ (some idx, Bool.xor α (bits idx))) := fun α ↦ by
        simp only [StreamingAlgorithmDistinguisher.accepts,
          StreamingAlgorithmDistinguisher.runState, boundedStorageCommit,
          StreamingAlgorithmDistinguisher.runStateFrom_append,
          StreamingAlgorithmDistinguisher.runStateFrom_cons,
          StreamingAlgorithmDistinguisher.runStateFrom_nil]
        change D.output (D.step (q bits) (some idx, Bool.xor α (bits idx))) = _
        rw [hbits]
      simp only [ind, hacc α₁, hacc α₂]
      cases hα₁ : α₁ <;> cases hα₂ : α₂ <;> cases hbit : bits idx <;>
        cases hdT : D.output (D.step σ (some idx, true)) <;>
        cases hdF : D.output (D.step σ (some idx, false)) <;>
        simp_all [bitSign]
    let dT := D.output (D.step σ (some idx, true))
    let dF := D.output (D.step σ (some idx, false))
    calc
      |∑ bits ∈ A σ, (ind α₁ (bits, idx) - ind α₂ (bits, idx))|
          = |∑ bits ∈ A σ,
              if dT = dF then (0 : ℝ) else
                (if dT == α₁ then (-1 : ℝ) else 1) * bitSign m idx bits| := by
              congr 1
              exact Finset.sum_congr rfl hind
      _ ≤ |∑ bits ∈ A σ, bitSign m idx bits| := by
            by_cases hdeq : dT = dF
            · simp [hdeq, abs_nonneg]
            · simp only [hdeq, ↓reduceIte, ← Finset.mul_sum, abs_mul]
              by_cases hdt : (dT == α₁) = true <;> simp [hdt]
  have hsum_abs : |∑ k : (Fin (m + 1) → Bool) × Fin (m + 1), (ind α₁ k - ind α₂ k)| ≤
      ∑ σ : Fin n, ∑ idx : Fin (m + 1), |∑ bits ∈ A σ, bitSign m idx bits| := by
    have hsplit : (∑ k : (Fin (m + 1) → Bool) × Fin (m + 1), (ind α₁ k - ind α₂ k)) =
        ∑ σ : Fin n, ∑ idx : Fin (m + 1),
          ∑ bits ∈ A σ, (ind α₁ (bits, idx) - ind α₂ (bits, idx)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := q)
        (f := fun bits ↦ ind α₁ (bits, idx) - ind α₂ (bits, idx))
        (fun _ _ ↦ Finset.mem_univ _)
    rw [hsplit]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun idx _ ↦ hfib σ idx)
  -- Apply Cauchy–Schwarz over `(σ, idx) : Fin n × Fin (m + 1)` and the orthogonality bound.
  let T : ℝ := ∑ σ : Fin n, ∑ idx : Fin (m + 1), |∑ bits ∈ A σ, bitSign m idx bits|
  have hcs : T ^ 2 ≤ ((n : ℝ) * ((m + 1 : ℕ) : ℝ)) *
      ∑ σ : Fin n, ∑ idx : Fin (m + 1), (∑ bits ∈ A σ, bitSign m idx bits) ^ 2 := by
    have hpair := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin n × Fin (m + 1)))
      (fun _ ↦ (1 : ℝ))
      (fun p ↦ |∑ bits ∈ A p.fst, bitSign m p.snd bits|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, sq_abs] at hpair
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hpair
    exact hpair
  have hsum_card : (∑ σ : Fin n, (A σ).card : ℝ) = (2 ^ (m + 1) : ℝ) := by
    have hnat : ∑ σ : Fin n, (A σ).card = (Finset.univ : Finset (Fin (m + 1) → Bool)).card := by
      simpa [A] using
        Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ) (g := q)
    have hcast : (∑ σ : Fin n, ((A σ).card : ℝ)) =
        ((Finset.univ : Finset (Fin (m + 1) → Bool)).card : ℝ) := by
      exact_mod_cast hnat
    simpa [Fintype.card_fun] using hcast
  have hortho : (∑ σ : Fin n, ∑ idx : Fin (m + 1), (∑ bits ∈ A σ, bitSign m idx bits) ^ 2) ≤
      (2 ^ (m + 1) : ℝ) ^ 2 := by
    calc
      ∑ σ : Fin n, ∑ idx : Fin (m + 1), (∑ bits ∈ A σ, bitSign m idx bits) ^ 2
          ≤ ∑ σ : Fin n, (2 ^ (m + 1) : ℝ) * ((A σ).card : ℝ) :=
              Finset.sum_le_sum fun σ _ ↦ sum_sq_bitSign_subset_le m (A σ)
      _ = (2 ^ (m + 1) : ℝ) * ∑ σ : Fin n, ((A σ).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (2 ^ (m + 1) : ℝ) ^ 2 := by rw [hsum_card, sq]
  have hTsq : T ^ 2 ≤ ((n : ℝ) * ((m + 1 : ℕ) : ℝ)) * (2 ^ (m + 1) : ℝ) ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_left hortho (by positivity))
  have hden_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * (2 ^ (m + 1) : ℝ) := by positivity
  have hbias_sq : (hidingBias (boundedStorageCommit m) α₁ α₂ D) ^ 2 ≤ (2 ^ s : ℝ) / (m + 1) := by
    have hnum_le : hidingBias (boundedStorageCommit m) α₁ α₂ D ≤
        T / (((m + 1 : ℕ) : ℝ) * (2 ^ (m + 1) : ℝ)) := by
      rw [hbias_eq]
      exact div_le_div_of_nonneg_right hsum_abs hden_pos.le
    have hsq1 : (hidingBias (boundedStorageCommit m) α₁ α₂ D) ^ 2 ≤
        (T / (((m + 1 : ℕ) : ℝ) * (2 ^ (m + 1) : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (hidingBias_nonneg _ _ _ _) hnum_le 2
    have hn_cast : (n : ℝ) ≤ (2 ^ s : ℝ) := by exact_mod_cast hn
    have hsq2 : (T / (((m + 1 : ℕ) : ℝ) * (2 ^ (m + 1) : ℝ))) ^ 2 ≤ (2 ^ s : ℝ) / (m + 1) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        T ^ 2 * ((m : ℝ) + 1)
            ≤ ((n : ℝ) * ((m + 1 : ℕ) : ℝ) * (2 ^ (m + 1) : ℝ) ^ 2) * ((m : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right hTsq (by positivity)
        _ ≤ ((2 ^ s : ℝ) * ((m : ℝ) + 1) * (2 ^ (m + 1) : ℝ) ^ 2) * ((m : ℝ) + 1) := by
                have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
                rw [hm1]
                gcongr
        _ = (2 ^ s : ℝ) * (((m + 1 : ℕ) : ℝ) * (2 ^ (m + 1) : ℝ)) ^ 2 := by
                push_cast; ring
    exact hsq1.trans hsq2
  exact Real.le_sqrt_of_sq_le hbias_sq

/-- Explicit $(1, 1)$-round streaming commitment protocol built from `boundedStorageCommit m`,
combining nontrivial prover randomness, $(s, \sqrt{2^s / (m + 1)})$-hiding against space-$s$
distinguishers, and exact $(0, 0)$-binding against unbounded cheating provers. -/
@[expose] public def boundedStorageCommitment (m : ℕ) :
    StreamingCommitment Bool ((Fin (m + 1) → Bool) × Fin (m + 1))
      (Option (Fin (m + 1)) × Bool)
      (List (Option (Fin (m + 1)) × Bool) × Bool)
      Bool Bool Bool Bool (Bool × Bool × Bool) 1 1 where
  commit := boundedStorageCommit m
  encode c β := (c, β)
  prover :=
    { preMsg := fun _ r_P _ ↦ r_P
      postMsg := fun _ x r_P preChals _ ↦
        if ∃ k, boundedStorageCommit m x.snd k = x.fst
        then Bool.xor r_P (preChals 0) else false }
  verifier :=
    { init := fun r_V ↦ (r_V, false, false)
      preChallenge := fun _ s ↦ let (r, _, _) := s; r
      preUpdate := fun _ s m_P ↦ let (r, _, ok) := s; (r, m_P, ok)
      streamUpdate := fun s x ↦
        let (r, pmsg, _) := s
        (r, pmsg, decide (∃ k, boundedStorageCommit m x.snd k = x.fst))
      postChallenge := fun _ s ↦ let (r, _, _) := s; r
      postUpdate := fun _ s m_P ↦
        let (r, pmsg, ok) := s
        (r, pmsg, ok && decide (m_P = Bool.xor pmsg r))
      decide := fun s ↦ let (_, _, ok) := s; ok }

/-- `boundedStorageCommitment m` satisfies exact $(0, 0)$-binding against all cheating
provers. -/
public theorem boundedStorageCommitment_isBinding (m : ℕ) :
    IsBindingCommitment (boundedStorageCommitment m) 0 0 := by
  rw [isBindingCommitment_iff]
  refine ⟨fun k α ↦ ?_, fun k α β hne P' ↦ ?_⟩
  · have hall : ∀ p : Bool × Bool,
        runProtocol (boundedStorageCommitment m).prover (boundedStorageCommitment m).verifier
          ((boundedStorageCommitment m).encode ((boundedStorageCommitment m).commit α k) α)
          p.fst p.snd = true := by
      intro ⟨r_P, r_V⟩
      rw [runProtocol_apply, runPostState_one, runPreState_one, runPrePrefix_one_chals]
      simp [boundedStorageCommitment]
    rw [uniformProb_def]
    have hfilt : Finset.univ.filter (fun p : Bool × Bool ↦
        runProtocol (boundedStorageCommitment m).prover (boundedStorageCommitment m).verifier
          ((boundedStorageCommitment m).encode ((boundedStorageCommitment m).commit α k) α)
          p.fst p.snd = true) = Finset.univ :=
      Finset.filter_eq_self.mpr fun p _ ↦ hall p
    rw [hfilt, Finset.card_univ, div_self (by norm_num)]
    norm_num
  · have hnone : ∀ r_V : Bool,
        runProtocol P' (boundedStorageCommitment m).verifier
          ((boundedStorageCommitment m).encode ((boundedStorageCommitment m).commit α k) β)
          () r_V ≠ true := by
      intro r_V
      rw [runProtocol_apply, runPostState_one, runPreState_one]
      have hnex : ¬ ∃ k', boundedStorageCommit m β k' = boundedStorageCommit m α k := by
        rintro ⟨k', hk'⟩
        exact boundedStorageCommit_disjoint m hne k k' hk'.symm
      intro hacc
      simp only [boundedStorageCommitment, Bool.and_eq_true, decide_eq_true_eq] at hacc
      exact hnex hacc.left
    rw [uniformProb_def]
    have hfilt : Finset.univ.filter (fun r_V : Bool ↦
        runProtocol P' (boundedStorageCommitment m).verifier
          ((boundedStorageCommitment m).encode ((boundedStorageCommitment m).commit α k) β)
          () r_V = true) = ∅ := by
      ext r_V
      simp [hnone r_V]
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]

/-- `boundedStorageCommitment m` satisfies `IsStreamingCommitment` at space bound `s` with
hiding error $\sqrt{2^s / (m + 1)}$ and soundness error $0$. -/
public theorem boundedStorageCommitment_isStreamingCommitment (m s : ℕ) :
    IsStreamingCommitment.{u_d, u_rd} (boundedStorageCommitment m) s
      (Real.sqrt ((2 ^ s : ℝ) / (m + 1))) 0 :=
  ⟨boundedStorageCommit_isHiding m s, boundedStorageCommitment_isBinding m⟩

/-- For every distinguisher space-bound sequence `s : ℕ → ℕ`, the bounded-storage family
`p ↦ boundedStorageCommitment ((p + 1) ^ 2 * 2 ^ s p)` satisfies `IsStreamingCommitmentFamily`
with vanishing hiding bias $\le 1 / (p + 1) \to 0$ and exact $0$-soundness, while retaining
nonempty decommitment language and nonempty complement at every parameter $p$. -/
public theorem exists_boundedStorage_streamingCommitmentFamily (s : ℕ → ℕ) :
    let m : ℕ → ℕ := fun p ↦ (p + 1) ^ 2 * 2 ^ (s p)
    let sc : (p : ℕ) → StreamingCommitment Bool ((Fin (m p + 1) → Bool) × Fin (m p + 1))
        (Option (Fin (m p + 1)) × Bool) (List (Option (Fin (m p + 1)) × Bool) × Bool)
        Bool Bool Bool Bool (Bool × Bool × Bool) 1 1 :=
      fun p ↦ boundedStorageCommitment (m p)
    (∀ p : ℕ, (sc p).decommitLanguage.Nonempty) ∧
    (∀ p : ℕ, (sc p).decommitLanguageᶜ.Nonempty) ∧
    IsStreamingCommitmentFamily.{u_d, u_rd} sc s := by
  intro m sc
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, ?_⟩
  · exact ⟨((sc p).commit true (fun _ ↦ false, 0), true),
      (sc p).encode_commit_mem_decommitLanguage true (fun _ ↦ false, 0)⟩
  · refine ⟨([], true), ?_⟩
    rw [Set.mem_compl_iff, StreamingCommitment.mem_decommitLanguage_iff]
    rintro ⟨α, k, h⟩
    have hlen : ((sc p).commit α k).length = 0 := by
      have := congrArg (fun x : List (Option (Fin (m p + 1)) × Bool) × Bool ↦ x.fst.length) h
      simpa [sc, boundedStorageCommitment] using this
    simp [sc, boundedStorageCommitment, boundedStorageCommit] at hlen
  · refine IsStreamingCommitmentFamily.of_bounds
      (ε_h := fun p ↦ 1 / ((p : ℝ) + 1)) (ε_s := fun _ ↦ 0)
      tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds fun p ↦ ?_
    refine (boundedStorageCommitment_isStreamingCommitment (m p) (s p)).mono le_rfl ?_ le_rfl
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, one_pow]
    have hm_le : ((p : ℝ) + 1) ^ 2 * (2 ^ (s p) : ℝ) ≤ (m p : ℝ) + 1 := by
      have : (p + 1) ^ 2 * 2 ^ (s p) ≤ m p + 1 := Nat.le_succ _
      exact_mod_cast this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      (2 ^ (s p) : ℝ) * ((p : ℝ) + 1) ^ 2
          = ((p : ℝ) + 1) ^ 2 * (2 ^ (s p) : ℝ) := by ring
      _ ≤ (m p : ℝ) + 1 := hm_le
      _ = 1 * ((m p : ℝ) + 1) := by ring

private theorem exists_nontrivial_streamingCommitment_witness :
    ∃ sc : StreamingCommitment Bool ((Fin 8 → Bool) × Fin 8)
        (Option (Fin 8) × Bool) (List (Option (Fin 8) × Bool) × Bool)
        Bool Bool Bool Bool (Bool × Bool × Bool) 1 1,
      HasSpaceBound (Bool × Bool × Bool) 3 ∧
      sc.decommitLanguage.Nonempty ∧
      sc.decommitLanguageᶜ.Nonempty ∧
      (∃ r₁ r₂, runPreMsgs sc.prover sc.verifier r₁ false ≠
        runPreMsgs sc.prover sc.verifier r₂ false) ∧
      IsStreamingCommitment.{u_d, u_rd} sc 1 (1 / 2) 0 ∧
      IsSIPWith sc.decommitLanguage sc.prover sc.verifier 1 0 := by
  let sc := boundedStorageCommitment 7
  have hSV : HasSpaceBound (Bool × Bool × Bool) 3 := by
    rw [hasSpaceBound_iff]
    decide
  have hne_lang : sc.decommitLanguage.Nonempty :=
    ⟨(sc.commit true (fun _ ↦ false, 0), true),
      sc.encode_commit_mem_decommitLanguage true (fun _ ↦ false, 0)⟩
  have hne_compl : sc.decommitLanguageᶜ.Nonempty := by
    refine ⟨([], true), ?_⟩
    rw [Set.mem_compl_iff, StreamingCommitment.mem_decommitLanguage_iff]
    rintro ⟨α, k, h⟩
    have hlen : (sc.commit α k).length = 0 := by
      have := congrArg (fun x : List (Option (Fin 8) × Bool) × Bool ↦ x.fst.length) h
      simpa [sc, boundedStorageCommitment] using this
    simp [sc, boundedStorageCommitment, boundedStorageCommit] at hlen
  have hpre_ne : ∃ r₁ r₂, runPreMsgs sc.prover sc.verifier r₁ false ≠
      runPreMsgs sc.prover sc.verifier r₂ false := by
    refine ⟨true, false, fun h ↦ ?_⟩
    have h0 := congrFun h 0
    simp only [runPrePrefix_one_msgs, sc, boundedStorageCommitment] at h0
    cases h0
  have hsc : IsStreamingCommitment.{u_d, u_rd} sc 1 (1 / 2) 0 := by
    have h0 := boundedStorageCommitment_isStreamingCommitment.{u_d, u_rd} 7 1
    have hsqrt : Real.sqrt ((2 ^ 1 : ℝ) / ((7 : ℕ) + 1)) = 1 / 2 := by
      rw [show (2 ^ 1 : ℝ) / ((7 : ℕ) + 1) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rwa [hsqrt] at h0
  have hsip : IsSIPWith sc.decommitLanguage sc.prover sc.verifier 1 0 := by
    rw [isSIPWith_iff]
    refine ⟨?_, ?_⟩
    · rintro x ⟨α, k, rfl⟩
      simpa only [sub_zero] using
        (isBindingCommitment_iff.mp (boundedStorageCommitment_isBinding 7)).left k α
    · intro x hx P'
      have hnex : ¬ ∃ k, boundedStorageCommit 7 x.snd k = x.fst := by
        rintro ⟨k, hk⟩
        exact hx ⟨x.snd, k, by simp [sc, boundedStorageCommitment, hk]⟩
      have hnone : ∀ r_V : Bool,
          runProtocol P' sc.verifier x () r_V ≠ true := by
        intro r_V
        rw [runProtocol_apply, runPostState_one, runPreState_one]
        intro hacc
        simp only [sc, boundedStorageCommitment, Bool.and_eq_true, decide_eq_true_eq] at hacc
        exact hnex hacc.left
      rw [uniformProb_def]
      have hfilt : Finset.univ.filter (fun r_V : Bool ↦
          runProtocol P' sc.verifier x () r_V = true) = ∅ := by
        ext r_V
        simp [hnone r_V]
      rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
  exact ⟨sc, hSV, hne_lang, hne_compl, hpre_ne, hsc, hsip⟩

private theorem exists_nontrivial_streamingCommitmentFamily_witness :
    ∃ (m : ℕ → ℕ)
      (sc : (p : ℕ) → StreamingCommitment Bool ((Fin (m p + 1) → Bool) × Fin (m p + 1))
        (Option (Fin (m p + 1)) × Bool) (List (Option (Fin (m p + 1)) × Bool) × Bool)
        Bool Bool Bool Bool (Bool × Bool × Bool) 1 1),
      (∀ p : ℕ, (sc p).decommitLanguage.Nonempty) ∧
      (∀ p : ℕ, (sc p).decommitLanguageᶜ.Nonempty) ∧
      IsStreamingCommitmentFamily.{u_d, u_rd} sc (fun p ↦ p) := by
  obtain ⟨hne_lang, hne_compl, hfam⟩ :=
    exists_boundedStorage_streamingCommitmentFamily.{u_d, u_rd} (fun p ↦ p)
  exact ⟨fun p ↦ (p + 1) ^ 2 * 2 ^ p,
    fun p ↦ boundedStorageCommitment ((p + 1) ^ 2 * 2 ^ p),
    hne_lang, hne_compl, hfam⟩

end BoundedStorage

end PaperLib.Computability
