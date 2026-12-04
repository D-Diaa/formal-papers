module

public import PaperLib.Computability.CommunicationComplexity.RandomizedOneWay
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Space-Bounded Streaming Interactive Proofs

This module formalizes space-bounded streaming interactive proofs (SIPs) over finite domains
under standard Lean axioms:

1. **Streaming interactive protocols (`StreamingProver`, `StreamingVerifier`, `StreamingView`,
   `HasSpaceBound`)**: pre-stream prover rounds structurally independent of the stream input $x$,
   post-stream rounds depending on $x$, memory state bit bounds $|S| \le 2^s$, and chronological
   transcript views $(r, y_1, \dots, y_{k_1}, x, y_{k_1+1}, \dots, y_{k_1+k_2})$.
2. **Execution semantics and transport**: prefix and full execution maps (`runPrePrefix`,
   `runPreState`, `runPreChals`, `runPreMsgs`, `runPostPrefix`, `runPostState`, `runPostChals`,
   `runPostMsgs`, `runProtocol`, `realView`), coin-fixing/lifting, state-equivalence transport,
   output replacement, and single-round evaluation identities.
3. **Completeness and soundness (`IsSIPWith`, `IsSIP`, `exists_nontrivial_sip_witness`)**:
   parameterized completeness and soundness error over uniform randomness, monotonicity,
   randomized cheating provers, and an explicit $(1, 1)$-round witness.

## Main declarations

- `Computability.StreamingProver`, `Computability.StreamingVerifier`,
  `Computability.HasSpaceBound`, `Computability.StreamingView`,
  `Computability.StreamingProver.fixCoins`, `Computability.StreamingProver.ignoreCoins`,
  `Computability.StreamingVerifier.mapState`, `Computability.StreamingVerifier.withDecide`.
- `Computability.runPrePrefix`, `Computability.runPreState`, `Computability.runPreChals`,
  `Computability.runPreMsgs`, `Computability.runPostPrefix`, `Computability.runPostState`,
  `Computability.runPostChals`, `Computability.runPostMsgs`, `Computability.runProtocol`,
  `Computability.realView`.
- `Computability.IsSIPWith`, `Computability.IsSIP`, `Computability.IsSIPWith.mono`,
  `Computability.IsSIPWith.sound_rand`, `Computability.IsSIPWith.of_sameCoins`,
  `Computability.exists_nontrivial_sip_witness`.
-/

public section

namespace Computability

open CommunicationComplexity

/-! ### Space-Bounded Streaming Interactive Protocols -/

section Protocols

/-- A $(k_1, k_2)$-round streaming prover with input type $X$, private randomness $R_P$, prover
message alphabet $\mathrm{Msg}$, and verifier challenge alphabet $\mathrm{VMsg}$. Pre-stream
messages depend only on private randomness and prior pre-stream verifier challenges, making them
structurally independent of the stream input $x \in X$. -/
@[ext] structure StreamingProver (X R_P Msg VMsg : Type*) (k₁ k₂ : ℕ) where
  /-- Pre-stream prover message at round $i \in \mathrm{Fin}\,k_1$, independent of $X$. -/
  preMsg : (i : Fin k₁) → R_P → (Fin i.1 → VMsg) → Msg
  /-- Post-stream prover message at round $j \in \mathrm{Fin}\,k_2$. -/
  postMsg : (j : Fin k₂) → X → R_P → (Fin k₁ → VMsg) → (Fin j.1 → VMsg) → Msg

/-- A $(k_1, k_2)$-round streaming verifier with input type $X$, verifier randomness $R_V$, prover
message alphabet $\mathrm{Msg}$, challenge alphabet $\mathrm{VMsg}$, memory state space $S$, and
output type $Z$. -/
@[ext] structure StreamingVerifier (X R_V Msg VMsg S Z : Type*) (k₁ k₂ : ℕ) where
  /-- Initial state computed from the verifier's randomness $r_V \in R_V$. -/
  init : R_V → S
  /-- Challenge sent in pre-stream round $i \in \mathrm{Fin}\,k_1$ from current state. -/
  preChallenge : (i : Fin k₁) → S → VMsg
  /-- State transition upon receiving pre-stream prover message in round $i$. -/
  preUpdate : (i : Fin k₁) → S → Msg → S
  /-- Single-pass state transition upon reading the stream input $x \in X$. -/
  streamUpdate : S → X → S
  /-- Challenge sent in post-stream round $j \in \mathrm{Fin}\,k_2$ from current state. -/
  postChallenge : (j : Fin k₂) → S → VMsg
  /-- State transition upon receiving post-stream prover message in round $j$. -/
  postUpdate : (j : Fin k₂) → S → Msg → S
  /-- Terminal decision / output map on the final verifier state. -/
  decide : S → Z

/-- A finite memory state space $S$ satisfies bit-space bound $s$ if $|S| \le 2^s$. -/
def HasSpaceBound (S : Type*) [Fintype S] (s : ℕ) : Prop :=
  Fintype.card S ≤ 2 ^ s

/-- Definitional equality unfolding `HasSpaceBound`. -/
lemma hasSpaceBound_def (S : Type*) [Fintype S] (s : ℕ) :
    HasSpaceBound S s = (Fintype.card S ≤ 2 ^ s) := by rfl

/-- Characterization of `HasSpaceBound` as cardinality at most $2^s$. -/
@[simp, grind =] lemma hasSpaceBound_iff {S : Type*} [Fintype S] {s : ℕ} :
    HasSpaceBound S s ↔ Fintype.card S ≤ 2 ^ s := by rfl

/-- Space bounds are monotone in the bit bound $s$. -/
lemma HasSpaceBound.mono {S : Type*} [Fintype S] {s₁ s₂ : ℕ}
    (h : HasSpaceBound S s₁) (hle : s₁ ≤ s₂) : HasSpaceBound S s₂ :=
  h.trans (Nat.pow_le_pow_right (by decide) hle)

/-- Equivalences preserve space bounds. -/
lemma hasSpaceBound_of_equiv {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂] {s : ℕ}
    (e : S₁ ≃ S₂) (h : HasSpaceBound S₁ s) : HasSpaceBound S₂ s := by
  rw [hasSpaceBound_iff, ← Fintype.card_congr e]; exact h

/-- A singleton state space satisfies every space bound $s \in \mathbb{N}$. -/
lemma hasSpaceBound_unit (s : ℕ) : HasSpaceBound Unit s := by
  rw [hasSpaceBound_iff, Fintype.card_unit]; exact Nat.one_le_two_pow

/-- A Boolean state space satisfies any space bound $s \ge 1$. -/
lemma hasSpaceBound_bool {s : ℕ} (hs : 1 ≤ s) : HasSpaceBound Bool s := by
  rw [hasSpaceBound_iff, Fintype.card_bool]
  exact (show 2 = 2 ^ 1 by decide).le.trans (Nat.pow_le_pow_right (by decide) hs)

/-- `Fin (2 ^ s)` satisfies space bound $s$. -/
lemma hasSpaceBound_fin_two_pow (s : ℕ) : HasSpaceBound (Fin (2 ^ s)) s := by
  rw [hasSpaceBound_iff, Fintype.card_fin]

/-- An $s$-bit register `Fin s → Bool` satisfies space bound $s$. -/
lemma hasSpaceBound_fun_bool (s : ℕ) : HasSpaceBound (Fin s → Bool) s := by
  rw [hasSpaceBound_iff, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Chronological view of a $(k_1, k_2)$-round streaming interaction: verifier coins $r$,
pre-stream prover messages $y_1, \dots, y_{k_1}$, stream input $x$, and post-stream prover
messages $y_{k_1+1}, \dots, y_{k_1+k_2}$. -/
@[ext] structure StreamingView (X R_V Msg : Type*) (k₁ k₂ : ℕ) where
  /-- Verifier random coins $r \in R_V$. -/
  coins : R_V
  /-- Prover messages in the $k_1$ pre-stream rounds. -/
  preMsgs : Fin k₁ → Msg
  /-- Stream input $x \in X$. -/
  input : X
  /-- Prover messages in the $k_2$ post-stream rounds. -/
  postMsgs : Fin k₂ → Msg

variable {X R_P R_P' R_V Msg VMsg S S' Z Z' : Type*} {k₁ k₂ : ℕ}

namespace StreamingProver

/-- Fix the private randomness of a streaming prover to $r_P \in R_P$, yielding a deterministic
streaming prover over `Unit`. -/
def fixCoins (P : StreamingProver X R_P Msg VMsg k₁ k₂) (r_P : R_P) :
    StreamingProver X Unit Msg VMsg k₁ k₂ where
  preMsg i _ cs := P.preMsg i r_P cs
  postMsg j x _ cs₁ cs₂ := P.postMsg j x r_P cs₁ cs₂

/-- Definitional equality unfolding `StreamingProver.fixCoins`. -/
lemma fixCoins_def (P : StreamingProver X R_P Msg VMsg k₁ k₂) (r_P : R_P) : P.fixCoins r_P =
    ⟨fun i _ cs ↦ P.preMsg i r_P cs, fun j x _ cs₁ cs₂ ↦ P.postMsg j x r_P cs₁ cs₂⟩ := by rfl

/-- Pre-stream message map of `StreamingProver.fixCoins`. -/
@[simp, grind =] lemma fixCoins_preMsg (P : StreamingProver X R_P Msg VMsg k₁ k₂) (r_P : R_P)
    (i : Fin k₁) (u : Unit) (cs : Fin i.1 → VMsg) :
    (P.fixCoins r_P).preMsg i u cs = P.preMsg i r_P cs := by rfl

/-- Post-stream message map of `StreamingProver.fixCoins`. -/
@[simp, grind =] lemma fixCoins_postMsg (P : StreamingProver X R_P Msg VMsg k₁ k₂) (r_P : R_P)
    (j : Fin k₂) (x : X) (u : Unit) (cs₁ : Fin k₁ → VMsg) (cs₂ : Fin j.1 → VMsg) :
    (P.fixCoins r_P).postMsg j x u cs₁ cs₂ = P.postMsg j x r_P cs₁ cs₂ := by rfl

/-- Lift a deterministic prover over `Unit` to ignore an arbitrary private coin space $R_P$. -/
def ignoreCoins (P : StreamingProver X Unit Msg VMsg k₁ k₂) (R_P : Type*) :
    StreamingProver X R_P Msg VMsg k₁ k₂ where
  preMsg i (_ : R_P) cs := P.preMsg i () cs
  postMsg j x (_ : R_P) cs₁ cs₂ := P.postMsg j x () cs₁ cs₂

/-- Definitional equality unfolding `StreamingProver.ignoreCoins`. -/
lemma ignoreCoins_def (P : StreamingProver X Unit Msg VMsg k₁ k₂) (R_P : Type*) :
    P.ignoreCoins R_P =
      ⟨fun i (_ : R_P) cs ↦ P.preMsg i () cs,
       fun j x (_ : R_P) cs₁ cs₂ ↦ P.postMsg j x () cs₁ cs₂⟩ := by rfl

/-- Pre-stream message map of `StreamingProver.ignoreCoins`. -/
@[simp, grind =] lemma ignoreCoins_preMsg (P : StreamingProver X Unit Msg VMsg k₁ k₂)
    (R_P : Type*) (i : Fin k₁) (r_P : R_P) (cs : Fin i.1 → VMsg) :
    (P.ignoreCoins R_P).preMsg i r_P cs = P.preMsg i () cs := by rfl

/-- Post-stream message map of `StreamingProver.ignoreCoins`. -/
@[simp, grind =] lemma ignoreCoins_postMsg (P : StreamingProver X Unit Msg VMsg k₁ k₂)
    (R_P : Type*) (j : Fin k₂) (x : X) (r_P : R_P) (cs₁ : Fin k₁ → VMsg)
    (cs₂ : Fin j.1 → VMsg) :
    (P.ignoreCoins R_P).postMsg j x r_P cs₁ cs₂ = P.postMsg j x () cs₁ cs₂ := by rfl

end StreamingProver

namespace StreamingVerifier

variable (V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂)

/-- Transport a streaming verifier's state space along an equivalence $e : S \simeq S'$. -/
def mapState (e : S ≃ S') : StreamingVerifier X R_V Msg VMsg S' Z k₁ k₂ where
  init r := e (V.init r)
  preChallenge i s' := V.preChallenge i (e.symm s')
  preUpdate i s' m := e (V.preUpdate i (e.symm s') m)
  streamUpdate s' x := e (V.streamUpdate (e.symm s') x)
  postChallenge j s' := V.postChallenge j (e.symm s')
  postUpdate j s' m := e (V.postUpdate j (e.symm s') m)
  decide s' := V.decide (e.symm s')

/-- Definitional equality unfolding `StreamingVerifier.mapState`. -/
lemma mapState_def (e : S ≃ S') : V.mapState e =
    ⟨fun r ↦ e (V.init r), fun i s' ↦ V.preChallenge i (e.symm s'),
     fun i s' m ↦ e (V.preUpdate i (e.symm s') m),
     fun s' x ↦ e (V.streamUpdate (e.symm s') x),
     fun j s' ↦ V.postChallenge j (e.symm s'),
     fun j s' m ↦ e (V.postUpdate j (e.symm s') m),
     fun s' ↦ V.decide (e.symm s')⟩ := by rfl

/-- Initial state map of `StreamingVerifier.mapState`. -/
@[simp] lemma mapState_init (e : S ≃ S') (r : R_V) :
    (V.mapState e).init r = e (V.init r) := by rfl

/-- Pre-stream challenge map of `StreamingVerifier.mapState`. -/
@[simp] lemma mapState_preChallenge (e : S ≃ S') (i : Fin k₁) (s' : S') :
    (V.mapState e).preChallenge i s' = V.preChallenge i (e.symm s') := by rfl

/-- Pre-stream update map of `StreamingVerifier.mapState`. -/
@[simp] lemma mapState_preUpdate (e : S ≃ S') (i : Fin k₁) (s' : S') (m : Msg) :
    (V.mapState e).preUpdate i s' m = e (V.preUpdate i (e.symm s') m) := by rfl

/-- Stream update map of `StreamingVerifier.mapState`. -/
@[simp] lemma mapState_streamUpdate (e : S ≃ S') (s' : S') (x : X) :
    (V.mapState e).streamUpdate s' x = e (V.streamUpdate (e.symm s') x) := by rfl

/-- Post-stream challenge map of `StreamingVerifier.mapState`. -/
@[simp] lemma mapState_postChallenge (e : S ≃ S') (j : Fin k₂) (s' : S') :
    (V.mapState e).postChallenge j s' = V.postChallenge j (e.symm s') := by rfl

/-- Post-stream update map of `StreamingVerifier.mapState`. -/
@[simp] lemma mapState_postUpdate (e : S ≃ S') (j : Fin k₂) (s' : S') (m : Msg) :
    (V.mapState e).postUpdate j s' m = e (V.postUpdate j (e.symm s') m) := by rfl

/-- Decision map of `StreamingVerifier.mapState`. -/
@[simp] lemma mapState_decide (e : S ≃ S') (s' : S') :
    (V.mapState e).decide s' = V.decide (e.symm s') := by rfl

/-- Replace the terminal output map of a streaming verifier without changing its interactive
execution. -/
def withDecide (d : S → Z') : StreamingVerifier X R_V Msg VMsg S Z' k₁ k₂ where
  init := V.init
  preChallenge := V.preChallenge
  preUpdate := V.preUpdate
  streamUpdate := V.streamUpdate
  postChallenge := V.postChallenge
  postUpdate := V.postUpdate
  decide := d

/-- Definitional equality unfolding `StreamingVerifier.withDecide`. -/
lemma withDecide_def (d : S → Z') : V.withDecide d =
    ⟨V.init, V.preChallenge, V.preUpdate, V.streamUpdate,
     V.postChallenge, V.postUpdate, d⟩ := by rfl

/-- Initial state map of `StreamingVerifier.withDecide`. -/
@[simp] lemma withDecide_init (d : S → Z') : (V.withDecide d).init = V.init := by rfl

/-- Pre-stream challenge map of `StreamingVerifier.withDecide`. -/
@[simp] lemma withDecide_preChallenge (d : S → Z') :
    (V.withDecide d).preChallenge = V.preChallenge := by rfl

/-- Pre-stream update map of `StreamingVerifier.withDecide`. -/
@[simp] lemma withDecide_preUpdate (d : S → Z') :
    (V.withDecide d).preUpdate = V.preUpdate := by rfl

/-- Stream update map of `StreamingVerifier.withDecide`. -/
@[simp] lemma withDecide_streamUpdate (d : S → Z') :
    (V.withDecide d).streamUpdate = V.streamUpdate := by rfl

/-- Post-stream challenge map of `StreamingVerifier.withDecide`. -/
@[simp] lemma withDecide_postChallenge (d : S → Z') :
    (V.withDecide d).postChallenge = V.postChallenge := by rfl

/-- Post-stream update map of `StreamingVerifier.withDecide`. -/
@[simp] lemma withDecide_postUpdate (d : S → Z') :
    (V.withDecide d).postUpdate = V.postUpdate := by rfl

/-- Decision map of `StreamingVerifier.withDecide`. -/
@[simp] lemma withDecide_decide (d : S → Z') : (V.withDecide d).decide = d := by rfl

end StreamingVerifier

section Execution

variable (P : StreamingProver X R_P Msg VMsg k₁ k₂)
  (V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂)

/-- Indexed pre-stream execution prefix returning `(state, challenges, proverMessages)` after
`n ≤ k₁` pre-stream rounds. -/
def runPrePrefix (r_P : R_P) (r_V : R_V) :
    (n : ℕ) → n ≤ k₁ → S × (Fin n → VMsg) × (Fin n → Msg)
  | 0, _ => (V.init r_V, Fin.elim0, Fin.elim0)
  | n + 1, hn =>
    let prev := runPrePrefix r_P r_V n (Nat.le_of_succ_le hn)
    let idx : Fin k₁ := ⟨n, hn⟩
    let c := V.preChallenge idx prev.1
    let m := P.preMsg idx r_P prev.2.1
    (V.preUpdate idx prev.1 m, Fin.snoc prev.2.1 c, Fin.snoc prev.2.2 m)

/-- Base case of `runPrePrefix` at round $0$. -/
@[simp] lemma runPrePrefix_zero (r_P : R_P) (r_V : R_V) (h0 : 0 ≤ k₁) :
    runPrePrefix P V r_P r_V 0 h0 = (V.init r_V, Fin.elim0, Fin.elim0) := by rfl

/-- Recursive step of `runPrePrefix` at round $n + 1 \le k_1$. -/
@[simp] lemma runPrePrefix_succ (r_P : R_P) (r_V : R_V) (n : ℕ) (hn : n + 1 ≤ k₁) :
    runPrePrefix P V r_P r_V (n + 1) hn =
      (V.preUpdate ⟨n, hn⟩ (runPrePrefix P V r_P r_V n (Nat.le_of_succ_le hn)).1
        (P.preMsg ⟨n, hn⟩ r_P (runPrePrefix P V r_P r_V n (Nat.le_of_succ_le hn)).2.1),
       Fin.snoc (runPrePrefix P V r_P r_V n (Nat.le_of_succ_le hn)).2.1
        (V.preChallenge ⟨n, hn⟩ (runPrePrefix P V r_P r_V n (Nat.le_of_succ_le hn)).1),
       Fin.snoc (runPrePrefix P V r_P r_V n (Nat.le_of_succ_le hn)).2.2
        (P.preMsg ⟨n, hn⟩ r_P (runPrePrefix P V r_P r_V n (Nat.le_of_succ_le hn)).2.1)) := by
  rfl

/-- Verifier memory state after all $k_1$ pre-stream rounds. -/
def runPreState (r_P : R_P) (r_V : R_V) : S := (runPrePrefix P V r_P r_V k₁ le_rfl).1

/-- Definitional equality unfolding `runPreState`. -/
lemma runPreState_def :
    runPreState P V = fun r_P r_V ↦ (runPrePrefix P V r_P r_V k₁ le_rfl).1 := by rfl

/-- Evaluation formula for `runPreState`. -/
@[grind =] lemma runPreState_apply (r_P : R_P) (r_V : R_V) :
    runPreState P V r_P r_V = (runPrePrefix P V r_P r_V k₁ le_rfl).1 := by rfl

/-- Verifier challenges produced during the $k_1$ pre-stream rounds. -/
def runPreChals (r_P : R_P) (r_V : R_V) : Fin k₁ → VMsg :=
  (runPrePrefix P V r_P r_V k₁ le_rfl).2.1

/-- Definitional equality unfolding `runPreChals`. -/
lemma runPreChals_def :
    runPreChals P V = fun r_P r_V ↦ (runPrePrefix P V r_P r_V k₁ le_rfl).2.1 := by rfl

/-- Evaluation formula for `runPreChals`. -/
@[grind =] lemma runPreChals_apply (r_P : R_P) (r_V : R_V) :
    runPreChals P V r_P r_V = (runPrePrefix P V r_P r_V k₁ le_rfl).2.1 := by rfl

/-- Prover messages sent during the $k_1$ pre-stream rounds. -/
def runPreMsgs (r_P : R_P) (r_V : R_V) : Fin k₁ → Msg :=
  (runPrePrefix P V r_P r_V k₁ le_rfl).2.2

/-- Definitional equality unfolding `runPreMsgs`. -/
lemma runPreMsgs_def :
    runPreMsgs P V = fun r_P r_V ↦ (runPrePrefix P V r_P r_V k₁ le_rfl).2.2 := by rfl

/-- Evaluation formula for `runPreMsgs`. -/
@[grind =] lemma runPreMsgs_apply (r_P : R_P) (r_V : R_V) :
    runPreMsgs P V r_P r_V = (runPrePrefix P V r_P r_V k₁ le_rfl).2.2 := by rfl

/-- Indexed post-stream execution prefix returning `(state, challenges, proverMessages)` after
streaming $x \in X$ and running `n ≤ k₂` post-stream rounds. -/
def runPostPrefix (x : X) (r_P : R_P) (r_V : R_V) :
    (n : ℕ) → n ≤ k₂ → S × (Fin n → VMsg) × (Fin n → Msg)
  | 0, _ => (V.streamUpdate (runPreState P V r_P r_V) x, Fin.elim0, Fin.elim0)
  | n + 1, hn =>
    let prev := runPostPrefix x r_P r_V n (Nat.le_of_succ_le hn)
    let idx : Fin k₂ := ⟨n, hn⟩
    let c := V.postChallenge idx prev.1
    let m := P.postMsg idx x r_P (runPreChals P V r_P r_V) prev.2.1
    (V.postUpdate idx prev.1 m, Fin.snoc prev.2.1 c, Fin.snoc prev.2.2 m)

/-- Base case of `runPostPrefix` immediately after reading the stream input $x$. -/
@[simp] lemma runPostPrefix_zero (x : X) (r_P : R_P) (r_V : R_V) (h0 : 0 ≤ k₂) :
    runPostPrefix P V x r_P r_V 0 h0 =
      (V.streamUpdate (runPreState P V r_P r_V) x, Fin.elim0, Fin.elim0) := by rfl

/-- Recursive step of `runPostPrefix` at post-stream round $n + 1 \le k_2$. -/
@[simp] lemma runPostPrefix_succ (x : X) (r_P : R_P) (r_V : R_V) (n : ℕ) (hn : n + 1 ≤ k₂) :
    runPostPrefix P V x r_P r_V (n + 1) hn =
      (V.postUpdate ⟨n, hn⟩ (runPostPrefix P V x r_P r_V n (Nat.le_of_succ_le hn)).1
        (P.postMsg ⟨n, hn⟩ x r_P (runPreChals P V r_P r_V)
          (runPostPrefix P V x r_P r_V n (Nat.le_of_succ_le hn)).2.1),
       Fin.snoc (runPostPrefix P V x r_P r_V n (Nat.le_of_succ_le hn)).2.1
        (V.postChallenge ⟨n, hn⟩ (runPostPrefix P V x r_P r_V n (Nat.le_of_succ_le hn)).1),
       Fin.snoc (runPostPrefix P V x r_P r_V n (Nat.le_of_succ_le hn)).2.2
        (P.postMsg ⟨n, hn⟩ x r_P (runPreChals P V r_P r_V)
          (runPostPrefix P V x r_P r_V n (Nat.le_of_succ_le hn)).2.1)) := by rfl

/-- Verifier memory state after streaming $x$ and running all $k_2$ post-stream rounds. -/
def runPostState (x : X) (r_P : R_P) (r_V : R_V) : S :=
  (runPostPrefix P V x r_P r_V k₂ le_rfl).1

/-- Definitional equality unfolding `runPostState`. -/
lemma runPostState_def :
    runPostState P V = fun x r_P r_V ↦ (runPostPrefix P V x r_P r_V k₂ le_rfl).1 := by rfl

/-- Evaluation formula for `runPostState`. -/
@[grind =] lemma runPostState_apply (x : X) (r_P : R_P) (r_V : R_V) :
    runPostState P V x r_P r_V = (runPostPrefix P V x r_P r_V k₂ le_rfl).1 := by rfl

/-- Verifier challenges sent during the $k_2$ post-stream rounds. -/
def runPostChals (x : X) (r_P : R_P) (r_V : R_V) : Fin k₂ → VMsg :=
  (runPostPrefix P V x r_P r_V k₂ le_rfl).2.1

/-- Definitional equality unfolding `runPostChals`. -/
lemma runPostChals_def :
    runPostChals P V = fun x r_P r_V ↦ (runPostPrefix P V x r_P r_V k₂ le_rfl).2.1 := by rfl

/-- Evaluation formula for `runPostChals`. -/
@[grind =] lemma runPostChals_apply (x : X) (r_P : R_P) (r_V : R_V) :
    runPostChals P V x r_P r_V = (runPostPrefix P V x r_P r_V k₂ le_rfl).2.1 := by rfl

/-- Prover messages sent during the $k_2$ post-stream rounds. -/
def runPostMsgs (x : X) (r_P : R_P) (r_V : R_V) : Fin k₂ → Msg :=
  (runPostPrefix P V x r_P r_V k₂ le_rfl).2.2

/-- Definitional equality unfolding `runPostMsgs`. -/
lemma runPostMsgs_def :
    runPostMsgs P V = fun x r_P r_V ↦ (runPostPrefix P V x r_P r_V k₂ le_rfl).2.2 := by rfl

/-- Evaluation formula for `runPostMsgs`. -/
@[grind =] lemma runPostMsgs_apply (x : X) (r_P : R_P) (r_V : R_V) :
    runPostMsgs P V x r_P r_V = (runPostPrefix P V x r_P r_V k₂ le_rfl).2.2 := by rfl

/-- Terminal output of executing the streaming interactive protocol `(P, V)` on input $x$ and
coins `(r_P, r_V)`. -/
def runProtocol (x : X) (r_P : R_P) (r_V : R_V) : Z := V.decide (runPostState P V x r_P r_V)

/-- Definitional equality unfolding `runProtocol`. -/
lemma runProtocol_def :
    runProtocol P V = fun x r_P r_V ↦ V.decide (runPostState P V x r_P r_V) := by rfl

/-- Evaluation formula for `runProtocol`. -/
@[grind =] lemma runProtocol_apply (x : X) (r_P : R_P) (r_V : R_V) :
    runProtocol P V x r_P r_V = V.decide (runPostState P V x r_P r_V) := by rfl

/-- Real interaction view of `(P, V)` on input $x$ and coins `(r_P, r_V)`, recorded in
chronological order `(r_V, preMsgs, x, postMsgs)`. -/
def realView (x : X) (r_P : R_P) (r_V : R_V) : StreamingView X R_V Msg k₁ k₂ where
  coins := r_V
  preMsgs := runPreMsgs P V r_P r_V
  input := x
  postMsgs := runPostMsgs P V x r_P r_V

/-- Definitional equality unfolding `realView`. -/
lemma realView_def : realView P V = fun x r_P r_V ↦
    ⟨r_V, runPreMsgs P V r_P r_V, x, runPostMsgs P V x r_P r_V⟩ := by rfl

/-- Verifier coins recorded in `realView`. -/
@[simp, grind =] lemma realView_coins (x : X) (r_P : R_P) (r_V : R_V) :
    (realView P V x r_P r_V).coins = r_V := by rfl

/-- Pre-stream messages recorded in `realView`. -/
@[simp, grind =] lemma realView_preMsgs (x : X) (r_P : R_P) (r_V : R_V) :
    (realView P V x r_P r_V).preMsgs = runPreMsgs P V r_P r_V := by rfl

/-- Stream input recorded in `realView`. -/
@[simp, grind =] lemma realView_input (x : X) (r_P : R_P) (r_V : R_V) :
    (realView P V x r_P r_V).input = x := by rfl

/-- Post-stream messages recorded in `realView`. -/
@[simp, grind =] lemma realView_postMsgs (x : X) (r_P : R_P) (r_V : R_V) :
    (realView P V x r_P r_V).postMsgs = runPostMsgs P V x r_P r_V := by rfl

end Execution

/-! #### Simplification and Transport Lemmas for Execution -/

/-- Pre-stream prefix execution is preserved under `StreamingProver.fixCoins`. -/
lemma runPrePrefix_fixCoins (P : StreamingProver X R_P Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂) (r_P : R_P) (r_V : R_V) (n : ℕ)
    (hn : n ≤ k₁) :
    runPrePrefix (P.fixCoins r_P) V () r_V n hn = runPrePrefix P V r_P r_V n hn := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [runPrePrefix_succ, ih _, StreamingProver.fixCoins_preMsg]

/-- Pre-stream prefix execution is preserved under `StreamingProver.ignoreCoins`. -/
lemma runPrePrefix_ignoreCoins (P : StreamingProver X Unit Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂) (R_P' : Type*) (r_P : R_P') (r_V : R_V)
    (n : ℕ) (hn : n ≤ k₁) :
    runPrePrefix (P.ignoreCoins R_P') V r_P r_V n hn = runPrePrefix P V () r_V n hn := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [runPrePrefix_succ, ih _, StreamingProver.ignoreCoins_preMsg]

/-- Post-stream prefix execution is preserved under `StreamingProver.fixCoins`. -/
lemma runPostPrefix_fixCoins (P : StreamingProver X R_P Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂) (x : X) (r_P : R_P) (r_V : R_V) (n : ℕ)
    (hn : n ≤ k₂) :
    runPostPrefix (P.fixCoins r_P) V x () r_V n hn = runPostPrefix P V x r_P r_V n hn := by
  induction n with
  | zero => simp only [runPostPrefix_zero, runPreState_apply, runPrePrefix_fixCoins]
  | succ n ih =>
    simp only [runPostPrefix_succ, ih _, StreamingProver.fixCoins_postMsg, runPreChals_apply,
      runPrePrefix_fixCoins]

/-- Post-stream prefix execution is preserved under `StreamingProver.ignoreCoins`. -/
lemma runPostPrefix_ignoreCoins (P : StreamingProver X Unit Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂) (R_P' : Type*) (x : X) (r_P : R_P')
    (r_V : R_V) (n : ℕ) (hn : n ≤ k₂) :
    runPostPrefix (P.ignoreCoins R_P') V x r_P r_V n hn = runPostPrefix P V x () r_V n hn := by
  induction n with
  | zero => simp only [runPostPrefix_zero, runPreState_apply, runPrePrefix_ignoreCoins]
  | succ n ih =>
    simp only [runPostPrefix_succ, ih _, StreamingProver.ignoreCoins_postMsg, runPreChals_apply,
      runPrePrefix_ignoreCoins]

/-- Protocol output is preserved under `StreamingProver.fixCoins`. -/
@[simp] lemma runProtocol_fixCoins (P : StreamingProver X R_P Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂) (x : X) (r_P : R_P) (r_V : R_V) :
    runProtocol (P.fixCoins r_P) V x () r_V = runProtocol P V x r_P r_V := by
  simp only [runProtocol_apply, runPostState_apply, runPostPrefix_fixCoins]

/-- Protocol output is preserved under `StreamingProver.ignoreCoins`. -/
@[simp] lemma runProtocol_ignoreCoins (P : StreamingProver X Unit Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂) (R_P' : Type*) (x : X) (r_P : R_P')
    (r_V : R_V) : runProtocol (P.ignoreCoins R_P') V x r_P r_V = runProtocol P V x () r_V := by
  simp only [runProtocol_apply, runPostState_apply, runPostPrefix_ignoreCoins]

private lemma runPrePrefix_mapState (P : StreamingProver X R_P Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂) (e : S ≃ S') (r_P : R_P) (r_V : R_V)
    (n : ℕ) (hn : n ≤ k₁) : runPrePrefix P (V.mapState e) r_P r_V n hn =
      (e (runPrePrefix P V r_P r_V n hn).1, (runPrePrefix P V r_P r_V n hn).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runPrePrefix_succ, ih _, StreamingVerifier.mapState_preChallenge,
      StreamingVerifier.mapState_preUpdate, Equiv.symm_apply_apply]

private lemma runPostPrefix_mapState (P : StreamingProver X R_P Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂) (e : S ≃ S') (x : X) (r_P : R_P)
    (r_V : R_V) (n : ℕ) (hn : n ≤ k₂) : runPostPrefix P (V.mapState e) x r_P r_V n hn =
      (e (runPostPrefix P V x r_P r_V n hn).1, (runPostPrefix P V x r_P r_V n hn).2) := by
  induction n with
  | zero =>
    simp only [runPostPrefix_zero, runPreState_apply, runPrePrefix_mapState,
      StreamingVerifier.mapState_streamUpdate, Equiv.symm_apply_apply]
  | succ n ih =>
    simp only [runPostPrefix_succ, ih _, StreamingVerifier.mapState_postChallenge,
      StreamingVerifier.mapState_postUpdate, Equiv.symm_apply_apply, runPreChals_apply,
      runPrePrefix_mapState]

/-- Real interaction view is invariant under `StreamingVerifier.mapState`. -/
@[simp] lemma realView_mapState (P : StreamingProver X R_P Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂) (e : S ≃ S') (x : X) (r_P : R_P)
    (r_V : R_V) : realView P (V.mapState e) x r_P r_V = realView P V x r_P r_V := by
  ext <;> simp [runPreMsgs_apply, runPostMsgs_apply, runPrePrefix_mapState, runPostPrefix_mapState]

/-- Protocol output is invariant under `StreamingVerifier.mapState`. -/
@[simp] lemma runProtocol_mapState (P : StreamingProver X R_P Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂) (e : S ≃ S') (x : X) (r_P : R_P)
    (r_V : R_V) : runProtocol P (V.mapState e) x r_P r_V = runProtocol P V x r_P r_V := by
  simp [runProtocol_apply, runPostState_apply, runPostPrefix_mapState]

private lemma runPrePrefix_withDecide (P : StreamingProver X R_P Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂) (d : S → Z') (r_P : R_P) (r_V : R_V)
    (n : ℕ) (hn : n ≤ k₁) :
    runPrePrefix P (V.withDecide d) r_P r_V n hn = runPrePrefix P V r_P r_V n hn := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [runPrePrefix_succ, ih _, StreamingVerifier.withDecide_preChallenge,
      StreamingVerifier.withDecide_preUpdate]

private lemma runPostPrefix_withDecide (P : StreamingProver X R_P Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂) (d : S → Z') (x : X) (r_P : R_P)
    (r_V : R_V) (n : ℕ) (hn : n ≤ k₂) :
    runPostPrefix P (V.withDecide d) x r_P r_V n hn = runPostPrefix P V x r_P r_V n hn := by
  induction n with
  | zero =>
    simp only [runPostPrefix_zero, runPreState_apply, runPrePrefix_withDecide,
      StreamingVerifier.withDecide_streamUpdate]
  | succ n ih =>
    simp only [runPostPrefix_succ, ih _, StreamingVerifier.withDecide_postChallenge,
      StreamingVerifier.withDecide_postUpdate, runPreChals_apply, runPrePrefix_withDecide]

/-- Real interaction view is invariant under `StreamingVerifier.withDecide`. -/
@[simp] lemma realView_withDecide (P : StreamingProver X R_P Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂) (d : S → Z') (x : X) (r_P : R_P)
    (r_V : R_V) : realView P (V.withDecide d) x r_P r_V = realView P V x r_P r_V := by
  ext <;> simp [runPreMsgs_apply, runPostMsgs_apply, runPrePrefix_withDecide,
    runPostPrefix_withDecide]

/-- Single-round evaluation of `runPreMsgs` when $k_1 = 1$. -/
@[simp] lemma runPrePrefix_one_msgs (P : StreamingProver X R_P Msg VMsg 1 k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Z 1 k₂) (r_P : R_P) (r_V : R_V) :
    runPreMsgs P V r_P r_V = fun _ ↦ P.preMsg 0 r_P Fin.elim0 := by
  rw [runPreMsgs_apply]; ext ⟨i, hi⟩; cases i with | zero => simp [Fin.snoc] | succ _ => omega

/-- Single-round evaluation of `runPreChals` when $k_1 = 1$. -/
@[simp] lemma runPrePrefix_one_chals (P : StreamingProver X R_P Msg VMsg 1 k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Z 1 k₂) (r_P : R_P) (r_V : R_V) :
    runPreChals P V r_P r_V = fun _ ↦ V.preChallenge 0 (V.init r_V) := by
  rw [runPreChals_apply]; ext ⟨i, hi⟩; cases i with | zero => simp [Fin.snoc] | succ _ => omega

/-- Single-round evaluation of `runPreState` when $k_1 = 1$. -/
@[simp] lemma runPreState_one (P : StreamingProver X R_P Msg VMsg 1 k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Z 1 k₂) (r_P : R_P) (r_V : R_V) :
    runPreState P V r_P r_V = V.preUpdate 0 (V.init r_V) (P.preMsg 0 r_P Fin.elim0) := by rfl

/-- Single-round evaluation of `runPostMsgs` when $k_2 = 1$. -/
@[simp] lemma runPostMsgs_one (P : StreamingProver X R_P Msg VMsg k₁ 1)
    (V : StreamingVerifier X R_V Msg VMsg S Z k₁ 1) (x : X) (r_P : R_P) (r_V : R_V) :
    runPostMsgs P V x r_P r_V =
      fun _ ↦ P.postMsg 0 x r_P (runPreChals P V r_P r_V) Fin.elim0 := by
  rw [runPostMsgs_apply]; ext ⟨i, hi⟩; cases i with | zero => simp [Fin.snoc] | succ _ => omega

/-- Single-round evaluation of `runPostChals` when $k_2 = 1$. -/
@[simp] lemma runPostChals_one (P : StreamingProver X R_P Msg VMsg k₁ 1)
    (V : StreamingVerifier X R_V Msg VMsg S Z k₁ 1) (x : X) (r_P : R_P) (r_V : R_V) :
    runPostChals P V x r_P r_V =
      fun _ ↦ V.postChallenge 0 (V.streamUpdate (runPreState P V r_P r_V) x) := by
  rw [runPostChals_apply]; ext ⟨i, hi⟩; cases i with | zero => simp [Fin.snoc] | succ _ => omega

/-- Single-round evaluation of `runPostState` when $k_2 = 1$. -/
@[simp] lemma runPostState_one (P : StreamingProver X R_P Msg VMsg k₁ 1)
    (V : StreamingVerifier X R_V Msg VMsg S Z k₁ 1) (x : X) (r_P : R_P) (r_V : R_V) :
    runPostState P V x r_P r_V = V.postUpdate 0 (V.streamUpdate (runPreState P V r_P r_V) x)
      (P.postMsg 0 x r_P (runPreChals P V r_P r_V) Fin.elim0) := by rfl

end Protocols

/-! ### Completeness, Soundness, and Streaming Interactive Proofs -/

section StreamingInteractiveProofs

variable {X R_P R_P' R_V Msg VMsg S : Type*} {k₁ k₂ : ℕ}

/-- A streaming interactive protocol `(P, V)` decides a language `L : Set X` with completeness
`c` and soundness error `sErr` if honest acceptance on `x ∈ L` has probability at least `c`, and
every deterministic (equivalently, randomized) cheating prover convinces `V` on `x ∉ L` with
probability at most `sErr`. -/
def IsSIPWith [Fintype R_P] [Fintype R_V] (L : Set X)
    (P : StreamingProver X R_P Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Bool k₁ k₂) (c sErr : ℝ) : Prop :=
  (∀ x ∈ L, c ≤ uniformProb (fun p : R_P × R_V ↦ runProtocol P V x p.1 p.2 = true)) ∧
  (∀ x ∉ L, ∀ P' : StreamingProver X Unit Msg VMsg k₁ k₂,
    uniformProb (fun r_V : R_V ↦ runProtocol P' V x () r_V = true) ≤ sErr)

/-- Definitional equality unfolding `IsSIPWith`. -/
lemma isSIPWith_def [Fintype R_P] [Fintype R_V] (L : Set X)
    (P : StreamingProver X R_P Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Bool k₁ k₂) (c sErr : ℝ) : IsSIPWith L P V c sErr =
      ((∀ x ∈ L, c ≤ uniformProb (fun p : R_P × R_V ↦ runProtocol P V x p.1 p.2 = true)) ∧
       (∀ x ∉ L, ∀ P' : StreamingProver X Unit Msg VMsg k₁ k₂,
         uniformProb (fun r_V : R_V ↦ runProtocol P' V x () r_V = true) ≤ sErr)) := by rfl

/-- Characterization of `IsSIPWith`. -/
@[simp, grind =] lemma isSIPWith_iff [Fintype R_P] [Fintype R_V] {L : Set X}
    {P : StreamingProver X R_P Msg VMsg k₁ k₂}
    {V : StreamingVerifier X R_V Msg VMsg S Bool k₁ k₂} {c sErr : ℝ} : IsSIPWith L P V c sErr ↔
      (∀ x ∈ L, c ≤ uniformProb (fun p : R_P × R_V ↦ runProtocol P V x p.1 p.2 = true)) ∧
      (∀ x ∉ L, ∀ P' : StreamingProver X Unit Msg VMsg k₁ k₂,
        uniformProb (fun r_V : R_V ↦ runProtocol P' V x () r_V = true) ≤ sErr) := by rfl

/-- Standard $(2/3, 1/3)$-error streaming interactive proof predicate. -/
def IsSIP [Fintype R_P] [Fintype R_V] (L : Set X)
    (P : StreamingProver X R_P Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Bool k₁ k₂) : Prop :=
  IsSIPWith L P V (2 / 3 : ℝ) (1 / 3 : ℝ)

/-- Definitional equality unfolding `IsSIP`. -/
lemma isSIP_def [Fintype R_P] [Fintype R_V] (L : Set X)
    (P : StreamingProver X R_P Msg VMsg k₁ k₂)
    (V : StreamingVerifier X R_V Msg VMsg S Bool k₁ k₂) :
    IsSIP L P V = IsSIPWith L P V (2 / 3 : ℝ) (1 / 3 : ℝ) := by rfl

/-- Characterization of `IsSIP`. -/
@[simp, grind =] lemma isSIP_iff [Fintype R_P] [Fintype R_V] {L : Set X}
    {P : StreamingProver X R_P Msg VMsg k₁ k₂}
    {V : StreamingVerifier X R_V Msg VMsg S Bool k₁ k₂} :
    IsSIP L P V ↔ IsSIPWith L P V (2 / 3 : ℝ) (1 / 3 : ℝ) := by rfl

/-- Monotonicity of `IsSIPWith` under weakening completeness and soundness error bounds. -/
lemma IsSIPWith.mono [Fintype R_P] [Fintype R_V] {L : Set X}
    {P : StreamingProver X R_P Msg VMsg k₁ k₂}
    {V : StreamingVerifier X R_V Msg VMsg S Bool k₁ k₂}
    {c₁ c₂ s₁ s₂ : ℝ} (h : IsSIPWith L P V c₁ s₁) (hc : c₂ ≤ c₁) (hs : s₁ ≤ s₂) :
    IsSIPWith L P V c₂ s₂ :=
  ⟨fun x hx ↦ hc.trans (h.1 x hx), fun x hx P' ↦ (h.2 x hx P').trans hs⟩

/-- Soundness against all randomized cheating provers over any nonempty finite coin space
`R_P'`. -/
theorem IsSIPWith.sound_rand [Fintype R_P] [Fintype R_V] [Fintype R_P'] [Nonempty R_P']
    {L : Set X} {P : StreamingProver X R_P Msg VMsg k₁ k₂}
    {V : StreamingVerifier X R_V Msg VMsg S Bool k₁ k₂} {c sErr : ℝ}
    (h : IsSIPWith L P V c sErr) {x : X} (hx : x ∉ L)
    (P' : StreamingProver X R_P' Msg VMsg k₁ k₂) :
    uniformProb (fun p : R_P' × R_V ↦ runProtocol P' V x p.1 p.2 = true) ≤ sErr := by
  rw [uniformProb_eq_uniformExpect_indicator, uniformExpect_prod]
  refine (uniformExpect_mono fun r' ↦ ?_).trans (le_of_eq (uniformExpect_const sErr))
  rw [← uniformProb_eq_uniformExpect_indicator]
  simpa only [runProtocol_fixCoins] using h.2 x hx (P'.fixCoins r')

/-- Construct `IsSIPWith` from soundness against all provers sharing the nonempty coin space
`R_P`. -/
theorem IsSIPWith.of_sameCoins [Fintype R_P] [Nonempty R_P] [Fintype R_V]
    {L : Set X} {P : StreamingProver X R_P Msg VMsg k₁ k₂}
    {V : StreamingVerifier X R_V Msg VMsg S Bool k₁ k₂} {c sErr : ℝ}
    (hcomp : ∀ x ∈ L, c ≤ uniformProb (fun p : R_P × R_V ↦ runProtocol P V x p.1 p.2 = true))
    (hsound : ∀ x ∉ L, ∀ P' : StreamingProver X R_P Msg VMsg k₁ k₂,
      uniformProb (fun p : R_P × R_V ↦ runProtocol P' V x p.1 p.2 = true) ≤ sErr) :
    IsSIPWith L P V c sErr := by
  refine ⟨hcomp, fun x hx P' ↦ ?_⟩
  have hle := hsound x hx (P'.ignoreCoins R_P)
  rw [uniformProb_eq_uniformExpect_indicator, uniformExpect_prod] at hle
  simpa only [runProtocol_ignoreCoins, ← uniformProb_eq_uniformExpect_indicator,
    uniformExpect_const] using hle

/-- Non-vacuity witness: there exists a nontrivial $(1, 1)$-round streaming interactive protocol
over $L = \{x : \mathrm{Fin}\,2 \to \mathrm{Bool} \mid x_0 = x_1\}$ using genuine private
randomness and verifier challenges, satisfying `IsSIP` with $3$-bit verifier state space. -/
theorem exists_nontrivial_sip_witness :
    ∃ (L : Set (Fin 2 → Bool)) (P : StreamingProver (Fin 2 → Bool) Bool Bool Bool 1 1)
      (V : StreamingVerifier (Fin 2 → Bool) Bool Bool Bool (Bool × Bool × Bool)
        Bool 1 1),
      L.Nonempty ∧ Lᶜ.Nonempty ∧ HasSpaceBound (Bool × Bool × Bool) 3 ∧
      (∃ r₁ r₂, runPreMsgs P V r₁ false ≠ runPreMsgs P V r₂ false) ∧ IsSIP L P V := by
  let L : Set (Fin 2 → Bool) := {x | x 0 = x 1}
  let P : StreamingProver (Fin 2 → Bool) Bool Bool Bool 1 1 :=
    { preMsg := fun _ r_P _ ↦ r_P
      postMsg := fun _ x r_P preChals _ ↦
        if x 0 = x 1 then Bool.xor r_P (preChals 0) else false }
  let V : StreamingVerifier (Fin 2 → Bool) Bool Bool Bool (Bool × Bool × Bool)
      Bool 1 1 :=
    { init := fun r_V ↦ (r_V, false, false), preChallenge := fun _ s ↦ s.1
      preUpdate := fun _ s m ↦ (s.1, m, s.2.2)
      streamUpdate := fun s x ↦ (s.1, s.2.1, decide (x 0 = x 1))
      postChallenge := fun _ s ↦ s.1
      postUpdate := fun _ s m ↦ (s.1, s.2.1, s.2.2 && decide (m = Bool.xor s.2.1 s.1))
      decide := fun s ↦ s.2.2 }
  have hSV : HasSpaceBound (Bool × Bool × Bool) 3 := by rw [hasSpaceBound_iff]; decide
  have hpre_ne : ∃ r₁ r₂, runPreMsgs P V r₁ false ≠ runPreMsgs P V r₂ false := by
    refine ⟨true, false, fun h ↦ ?_⟩
    have h0 := congrFun h 0; simp only [runPrePrefix_one_msgs, P] at h0; cases h0
  have hSIP : IsSIP L P V := by
    rw [isSIP_iff, isSIPWith_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx P' ↦ ?_⟩
    · have hall : ∀ p : Bool × Bool, runProtocol P V x p.1 p.2 = true := by
        intro ⟨r_P, r_V⟩
        rw [runProtocol_apply, runPostState_one, runPreState_one, runPrePrefix_one_chals]
        have hx' : x 0 = x 1 := hx; simp [V, P, hx']
      rw [uniformProb_def]
      have hfilt : Finset.univ.filter (fun p : Bool × Bool ↦
          runProtocol P V x p.1 p.2 = true) = Finset.univ :=
        Finset.filter_eq_self.mpr fun p _ ↦ hall p
      rw [hfilt, Finset.card_univ, div_self (by norm_num)]; norm_num
    · have hnone : ∀ r_V : Bool, runProtocol P' V x () r_V ≠ true := by
        intro r_V
        rw [runProtocol_apply, runPostState_one, runPreState_one]
        have hfalse : decide (x 0 = x 1) = false := decide_eq_false hx; simp [V, hfalse]
      rw [uniformProb_def]
      have hfilt : Finset.univ.filter (fun r_V : Bool ↦
          runProtocol P' V x () r_V = true) = ∅ := by ext r_V; simp [hnone r_V]
      rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]; norm_num
  exact ⟨L, P, V, ⟨fun _ ↦ true, rfl⟩, ⟨![true, false], by decide⟩, hSV, hpre_ne, hSIP⟩

end StreamingInteractiveProofs

end Computability
