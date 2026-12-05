/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Cslib.Computability.Distributed.FLP.Impossibility
public import CslibFrontier.Computability.Distributed.FailureDetectors.Consensus

import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Set.Card

/-!
# Perfect Failure Detector Consensus and Partial-Oracle FLP Impossibility

Two complementary distributed-consensus results bridging Chandra–Toueg failure detectors
(`Cslib.Distributed.FailureDetectors`) and the Fischer–Lynch–Paterson asynchronous message-passing
model (`Cslib.FLP`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Unbounded-fault consensus under Perfect (`P`) and termination under Quasi-Perfect (`Q`)**:
   In the asynchronous-round failure-detector model `FDAsyncRoundProtocol`, a single-round
   broadcast protocol `perfectFDProtocol` solves `t`-resilient consensus under `StrongAccuracy`
   (and hence under `IsPerfect`) for **arbitrary** fault budgets `t : ℕ` (non-vacuously tolerating
   up to `|P| - 1` crashes, beating the `2t < |P|` resilience barrier of `◇P`), and terminates at
   subround `1` for every correct process over suspect-forwarding gossip (`gossipHistory`) under
   `IsQuasiPerfect`. The exact crash-status oracle `exactCrashDetector F` constructively witnesses
   `IsPerfect F` on every finite process set.
2. **Partial-oracle generalized FLP impossibility**:
   Given a finite process set `P` and a monitored subset `monitored : Finset P` with at least two
   unmonitored processes (`monitored.card + 2 ≤ Fintype.card P`), no deterministic `Cslib.FLP`
   algorithm on `P` can satisfy `SafeConsensus` and guarantee `ProcTermination` for all unmonitored
   processes (`p ∉ monitored`) on all `(monitored.card + 1)`-fault admissible runs.

## Main definitions

- `PaperLib.Distributed.exactCrashDetector`: oracle detector history `fun _ t ↦ F t` reporting the
  exact crashed set at each global clock tick.
- `PaperLib.Distributed.perfectFDProtocol`: 1-subround deterministic `FDAsyncRoundProtocol`
  deciding the first delivered initial value in a process-enumeration list `procs`.
- `PaperLib.Distributed.restrictFLPAlgorithm`: restriction of a `Cslib.FLP.Algorithm P M S` to the
  unmonitored process subtype `{p : P // p ∉ monitored}`.

## Main results

- `PaperLib.Distributed.isPerfect_exactCrashDetector`: `exactCrashDetector F` satisfies
  `IsPerfect F` on every finite process type `P`.
- `PaperLib.Distributed.solvesFDAsyncRoundConsensus_perfectFDProtocol_strongAccuracy`,
  `PaperLib.Distributed.solvesFDAsyncRoundConsensus_perfectFDProtocol`,
  `PaperLib.Distributed.exists_solvesFDAsyncRoundConsensus_perfect`: `perfectFDProtocol` solves
  `SolvesFDAsyncRoundConsensus t` under `StrongAccuracy` and `IsPerfect` for every `t : ℕ`
  (contrasting with `not_solvesFDAsyncRoundConsensus_eventuallyPerfect` when `2 ≤ |P| ≤ 2t`).
- `PaperLib.Distributed.perfectFDProtocol_terminates_of_isQuasiPerfect_gossip`: `perfectFDProtocol`
  terminates at subround `1` for all correct processes over gossip-boosted `IsQuasiPerfect`
  histories.
- `PaperLib.Distributed.not_exists_consensus_with_monitored_crashes`,
  `PaperLib.Distributed.not_exists_flp_consensus_succ_monitored`: generalized FLP impossibility for
  `SafeConsensus` with termination on all `(monitored.card + 1)`-fault admissible runs whenever
  `monitored.card + 2 ≤ Fintype.card P`.

## References

- M. J. Fischer, N. A. Lynch, and M. S. Paterson, *Impossibility of distributed consensus with one
  faulty process*, J. ACM **32** (1985), no. 2, 374–382, doi:10.1145/3149.214121.
- T. D. Chandra and S. Toueg, *Unreliable failure detectors for reliable distributed systems*,
  J. ACM **43** (1996), no. 2, 225–267, doi:10.1145/226643.226647.

## Tags

distributed consensus, failure detectors, FLP impossibility, crash faults, fault-detection oracles
-/

public section

namespace PaperLib.Distributed

open Finset
open Cslib.Distributed.FailureDetectors

/-! ### 1. Exact Crash Oracles and Perfect Failure Detector Consensus -/

/-- Exact crash-detection oracle history reporting `F t` to every process at tick `t`. -/
def exactCrashDetector {P : Type*} (F : FailurePattern P) : DetectorHistory P :=
  fun _ t ↦ F t

/-- Process `q` is suspected by `p` at tick `t` under `exactCrashDetector F` iff `q ∈ F t`. -/
@[simp]
theorem mem_exactCrashDetector {P : Type*} (F : FailurePattern P) (p q : P) (t : ℕ) :
    q ∈ exactCrashDetector F p t ↔ q ∈ F t := by
  simp [exactCrashDetector]

/-- On any finite process set `P`, `exactCrashDetector F` is a Perfect (`P`) failure detector
history (`StrongCompleteness F ∧ StrongAccuracy F`). -/
theorem isPerfect_exactCrashDetector {P : Type*} [Finite P] (F : FailurePattern P) :
    IsPerfect F (exactCrashDetector F) := by
  obtain ⟨t₀, ht₀⟩ := F.exists_stabilize
  exact ⟨⟨t₀, fun p hp _ _ t' ht' ↦ ((ht₀ t' ht').1 p).mpr hp⟩,
    fun _ _ hp _ _ ↦ hp⟩

/-- Deterministic 1-subround consensus protocol for `StrongAccuracy` / `IsPerfect` failure
detectors (after Chandra and Toueg 1996, §6.1): in subround `0`, every alive process broadcasts
its initial value, and each process latches the first delivered value in `procs.dedup` order. -/
def perfectFDProtocol (P V : Type*) [DecidableEq P] (procs : List P) :
    FDAsyncRoundProtocol P V (V × Option V) V where
  init _ v := (v, none)
  send _ _ s _ := s.1
  update k _ s _ m := (s.1, if k = 0 then procs.dedup.findSome? m else s.2)
  output _ s := s.2

private theorem exists_of_findSome?_eq_some {α β : Type*} {f : α → Option β} :
    ∀ {l : List α} {b : β}, l.findSome? f = some b → ∃ a ∈ l, f a = some b
  | [], _, h => by nomatch h
  | a :: rest, b, h => by
      simp only [List.findSome?] at h
      cases hfa : f a with
      | some b' =>
          simp only [hfa] at h
          obtain rfl : b' = b := Option.some.inj h
          exact ⟨a, List.mem_cons_self, hfa⟩
      | none =>
          simp only [hfa] at h
          obtain ⟨a', ha', hfa'⟩ := exists_of_findSome?_eq_some h
          exact ⟨a', List.mem_cons_of_mem a ha', hfa'⟩

/-- At initial subround `0`, no process has decided yet under `perfectFDProtocol`. -/
@[simp]
theorem perfectFDProtocol_decision_zero {P V : Type*} [DecidableEq P] (procs : List P)
    (F : FailurePattern P) (H : DetectorHistory P)
    (tick : ℕ → ℕ) (deliver : ℕ → P → P → Bool) (x : P → V) (p : P) :
    (perfectFDProtocol P V procs).decision F H tick deliver x 0 p = none := by
  simp [FDAsyncRoundProtocol.decision, FDAsyncRoundProtocol.state, perfectFDProtocol]

private theorem perfectFDProtocol_decision_pos {P V : Type*} [DecidableEq P] (procs : List P)
    (F : FailurePattern P) (H : DetectorHistory P)
    (tick : ℕ → ℕ) (deliver : ℕ → P → P → Bool) (x : P → V)
    {k : ℕ} (hk : 1 ≤ k) {p : P} (hp : p ∈ F.Correct) :
    (perfectFDProtocol P V procs).decision F H tick deliver x k p =
      procs.dedup.findSome?
        ((perfectFDProtocol P V procs).incoming F tick deliver
          ((perfectFDProtocol P V procs).state F H tick deliver x 0) 0 p) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero =>
      change ((perfectFDProtocol P V procs).state F H tick deliver x 1 p).2 = _
      simp [FDAsyncRoundProtocol.state, hp (tick 0), perfectFDProtocol]
  | succ m ihm =>
      change ((perfectFDProtocol P V procs).state F H tick deliver x (m + 2) p).2 = _
      simp only [FDAsyncRoundProtocol.state, hp (tick (m + 1)), ↓reduceIte,
        perfectFDProtocol, Nat.succ_ne_zero]
      exact ihm (by omega)

section PerfectFDCorrectness

variable {P V : Type*} [Fintype P] [DecidableEq P]

private theorem perfectFDProtocol_incoming_zero_eq (procs : List P)
    {F : FailurePattern P} {H : DetectorHistory P} {t : ℕ}
    {tick : ℕ → ℕ} {deliver : ℕ → P → P → Bool}
    (hadm : AdmissibleFDNetwork F H t tick deliver)
    (hSA : StrongAccuracy F H) (x : P → V) {p : P} (hp : p ∈ F.Correct) :
    (perfectFDProtocol P V procs).incoming F tick deliver
        ((perfectFDProtocol P V procs).state F H tick deliver x 0) 0 p =
      fun q ↦ if q ∉ F (tick 0) then some (x q) else none := by
  funext q
  simp only [FDAsyncRoundProtocol.incoming, FDAsyncRoundProtocol.state, perfectFDProtocol]
  by_cases hq : q ∈ F (tick 0)
  · simp [hq]
  · have hns : q ∉ H p (tick 0) := hSA (tick 0) q hq p (hp (tick 0))
    have hdel : deliver 0 q p = true := hadm.deliver_of_notMem hp hns
    simp [hq, hdel]

/-- Whenever `procs` enumerates all processes in `P`, `perfectFDProtocol P V procs` solves
`t`-resilient consensus under `StrongAccuracy` for every fault budget `t : ℕ`. -/
theorem solvesFDAsyncRoundConsensus_perfectFDProtocol_strongAccuracy
    {procs : List P} (hprocs : ∀ p : P, p ∈ procs) (t : ℕ) :
    (perfectFDProtocol P V procs).SolvesFDAsyncRoundConsensus t StrongAccuracy where
  irrevocable F _ H tick deliver x _ _ k₁ k₂ hk p hp v hdec := by
    rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
    · rw [perfectFDProtocol_decision_zero] at hdec; nomatch hdec
    · rw [perfectFDProtocol_decision_pos procs F H tick deliver x hk₁ hp] at hdec
      rw [perfectFDProtocol_decision_pos procs F H tick deliver x (hk₁.trans_le hk) hp]
      exact hdec
  agreement F _ H tick deliver x hadm hSA k₁ k₂ p₁ hp₁ p₂ hp₂ v₁ v₂ h₁ h₂ := by
    rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
    · rw [perfectFDProtocol_decision_zero] at h₁; nomatch h₁
    · rcases Nat.eq_zero_or_pos k₂ with rfl | hk₂
      · rw [perfectFDProtocol_decision_zero] at h₂; nomatch h₂
      · rw [perfectFDProtocol_decision_pos procs F H tick deliver x hk₁ hp₁,
          perfectFDProtocol_incoming_zero_eq procs hadm hSA x hp₁] at h₁
        rw [perfectFDProtocol_decision_pos procs F H tick deliver x hk₂ hp₂,
          perfectFDProtocol_incoming_zero_eq procs hadm hSA x hp₂] at h₂
        exact Option.some.inj (h₁.symm.trans h₂)
  validity F _ H tick deliver x hadm hSA k p hp v hdec := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [perfectFDProtocol_decision_zero] at hdec; nomatch hdec
    · rw [perfectFDProtocol_decision_pos procs F H tick deliver x hk hp,
        perfectFDProtocol_incoming_zero_eq procs hadm hSA x hp] at hdec
      obtain ⟨q, _, hq⟩ := exists_of_findSome?_eq_some hdec
      split_ifs at hq
      exact ⟨q, Option.some.inj hq⟩
  termination F _ H tick deliver x hadm hSA p hp := by
    refine ⟨1, ?_⟩
    rw [perfectFDProtocol_decision_pos procs F H tick deliver x le_rfl hp,
      perfectFDProtocol_incoming_zero_eq procs hadm hSA x hp]
    exact List.findSome?_isSome_iff.mpr
      ⟨p, List.mem_dedup.mpr (hprocs p), by simp [hp (tick 0)]⟩

/-- Chandra and Toueg's Perfect (`P`) failure detector consensus theorem in
`FDAsyncRoundProtocol`: `perfectFDProtocol` solves `t`-resilient consensus under `IsPerfect` for
every fault budget `t : ℕ` (including `t = Fintype.card P - 1`). -/
theorem solvesFDAsyncRoundConsensus_perfectFDProtocol
    {procs : List P} (hprocs : ∀ p : P, p ∈ procs) (t : ℕ) :
    (perfectFDProtocol P V procs).SolvesFDAsyncRoundConsensus t IsPerfect :=
  (solvesFDAsyncRoundConsensus_perfectFDProtocol_strongAccuracy hprocs t).mono
    fun _ _ _ hP ↦ hP.2

/-- Non-vacuous `(Fintype.card P - 1)`-resilient execution witness with `exactCrashDetector`: for
any failure pattern `F` crashing at most `t < Fintype.card P` processes, there exists a correct
process, an `AdmissibleFDNetwork` over `exactCrashDetector F`, and a common initial value `v`
decided by every correct process at subround `1`. -/
theorem exists_nonvacuous_perfect_consensus_run
    {procs : List P} (hprocs : ∀ p : P, p ∈ procs)
    {t : ℕ} (hlt : t < Fintype.card P)
    (F : FailurePattern P) (hF : ∀ s, (F s).card ≤ t) (x : P → V) :
    F.Correct.Nonempty ∧
      ∃ tick deliver v,
        AdmissibleFDNetwork F (exactCrashDetector F) t tick deliver ∧
        (∃ q : P, x q = v) ∧
        ∀ p ∈ F.Correct,
          (perfectFDProtocol P V procs).decision F (exactCrashDetector F) tick deliver x 1 p =
            some v := by
  obtain ⟨p₀, hp₀⟩ : F.Correct.Nonempty := F.correct_nonempty_of_card_lt hF hlt
  have hP : IsPerfect F (exactCrashDetector F) := isPerfect_exactCrashDetector F
  obtain ⟨tick, deliver, hadm⟩ := exists_admissibleFDNetwork_of_strongCompleteness hF hP.1
  have hsol := solvesFDAsyncRoundConsensus_perfectFDProtocol (V := V) hprocs t
  obtain ⟨k₀, hk₀⟩ := hsol.termination F hF _ tick deliver x hadm hP p₀ hp₀
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk₀
  have hval := hsol.validity F hF _ tick deliver x hadm hP k₀ p₀ hp₀ v hv
  refine ⟨⟨p₀, hp₀⟩, tick, deliver, v, hadm, hval, fun p hp ↦ ?_⟩
  obtain ⟨k, hk⟩ := hsol.termination F hF _ tick deliver x hadm hP p hp
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hk
  have heq : w = v := hsol.agreement F hF _ tick deliver x hadm hP k k₀ p hp p₀ hp₀ w v hw hv
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [perfectFDProtocol_decision_zero] at hw; nomatch hw
  · rw [perfectFDProtocol_decision_pos procs F _ tick deliver x hk_pos hp] at hw
    rw [perfectFDProtocol_decision_pos procs F _ tick deliver x le_rfl hp, hw, heq]

/-- Combining `perfectFDProtocol` with `gossipHistory` guarantees termination at subround `1`
(`.isSome = true`) for every process in `F.Correct` under any `IsQuasiPerfect` (`Q`) detector
history and `AdmissibleGossipSchedule`. -/
theorem perfectFDProtocol_terminates_of_isQuasiPerfect_gossip
    {procs : List P} (hprocs : ∀ p : P, p ∈ procs) {t : ℕ}
    {F : FailurePattern P} {H : DetectorHistory P} (hQ : IsQuasiPerfect F H)
    {gSched : P → ℕ → List (GossipPacket P)} (hgossip : AdmissibleGossipSchedule F gSched)
    {tick : ℕ → ℕ} {deliver : ℕ → P → P → Bool}
    (hadm : AdmissibleFDNetwork F (gossipHistory H gSched) t tick deliver) (x : P → V) :
    ∀ p ∈ F.Correct,
      ((perfectFDProtocol P V procs).decision F (gossipHistory H gSched) tick deliver x
        1 p).isSome = true := by
  have hP : IsPerfect F (gossipHistory H gSched) :=
    gossipHistory_isPerfect_of_isQuasiPerfect hgossip hQ
  intro p hp
  rw [perfectFDProtocol_decision_pos procs F _ tick deliver x le_rfl hp,
    perfectFDProtocol_incoming_zero_eq procs hadm hP.2 x hp]
  exact List.findSome?_isSome_iff.mpr
    ⟨p, List.mem_dedup.mpr (hprocs p), by simp [hp (tick 0)]⟩

end PerfectFDCorrectness

/-- Unconditional solvability of `t`-resilient asynchronous-round consensus under `IsPerfect` (`P`)
for every `P`, `V`, and fault budget `t : ℕ`. -/
theorem exists_solvesFDAsyncRoundConsensus_perfect.{u, v} (P : Type u) (V : Type v)
    [Fintype P] [DecidableEq P] (t : ℕ) :
    ∃ (S M : Type v) (π : FDAsyncRoundProtocol P V S M),
      π.SolvesFDAsyncRoundConsensus t IsPerfect := by
  let e := Fintype.equivFin P
  let procs : List P := List.ofFn e.symm
  have hprocs : ∀ p : P, p ∈ procs := fun p ↦
    List.mem_ofFn.mpr ⟨e p, Equiv.symm_apply_apply e p⟩
  exact ⟨V × Option V, V, perfectFDProtocol P V procs,
    solvesFDAsyncRoundConsensus_perfectFDProtocol hprocs t⟩

/-! ### 2. Partial-Oracle Generalized FLP Impossibility in `Cslib.FLP` -/

section PartialOracleFLP

open Cslib.FLP

private abbrev Unmonitored {P : Type*} (monitored : Finset P) := {p : P // p ∉ monitored}

private def restrictMsg {P M : Type*} [DecidableEq P] (monitored : Finset P) (m : Message P M) :
    Option (Message (Unmonitored monitored) M) :=
  if h : m.dest ∉ monitored then some ⟨⟨m.dest, h⟩, m.msg⟩ else none

private def liftMsg {P M : Type*} {monitored : Finset P}
    (m : Message (Unmonitored monitored) M) : Message P M :=
  ⟨m.dest.1, m.msg⟩

private theorem restrictMsg_eq_some_iff {P M : Type*} [DecidableEq P] (monitored : Finset P)
    (m : Message P M) (y : Message (Unmonitored monitored) M) :
    restrictMsg monitored m = some y ↔ m = liftMsg y := by
  unfold restrictMsg liftMsg
  constructor
  · intro h
    split_ifs at h with hd
    obtain rfl := Option.some.inj h
    cases m
    rfl
  · rintro rfl
    simp [y.dest.2]

private theorem count_filterMap_of_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → Option β) (g : β → α) (hfg : ∀ x y, f x = some y ↔ x = g y)
    (ms : Multiset α) (y : β) :
    (ms.filterMap f).count y = ms.count (g y) := by
  induction ms using Multiset.induction_on with
  | empty => rfl
  | cons a ms ih =>
      cases hfa : f a with
      | none =>
          have hne : a ≠ g y := fun heq ↦ by
            rw [(hfg a y).mpr heq] at hfa; nomatch hfa
          rw [Multiset.filterMap_cons_none a ms hfa, ih, Multiset.count_cons_of_ne hne.symm]
      | some z =>
          rw [Multiset.filterMap_cons_some f a ms hfa]
          by_cases hzy : z = y
          · subst hzy
            have heq : a = g z := (hfg a z).mp hfa
            subst heq
            simp [ih]
          · have hne : g y ≠ a := fun heq ↦
              hzy (Option.some.inj (hfa.symm.trans ((hfg a y).mpr heq.symm)))
            rw [Multiset.count_cons_of_ne (Ne.symm hzy), ih, Multiset.count_cons_of_ne hne]

private theorem mem_filterMap_restrictMsg_iff {P M : Type*} [DecidableEq P]
    (monitored : Finset P) (ms : Multiset (Message P M))
    (y : Message (Unmonitored monitored) M) :
    y ∈ ms.filterMap (restrictMsg monitored) ↔ liftMsg y ∈ ms := by
  classical
  rw [← Multiset.one_le_count_iff_mem, ← Multiset.one_le_count_iff_mem,
    count_filterMap_of_iff _ _ (restrictMsg_eq_some_iff monitored)]

/-- Restriction of a `Cslib.FLP.Algorithm P M S` to the unmonitored processes
`{p : P // p ∉ monitored}`, discarding messages sent to processes in `monitored` that have crashed
at step `0`. -/
def restrictFLPAlgorithm {P M S : Type*} [DecidableEq P]
    (monitored : Finset P) (a : Algorithm P M S) :
    Algorithm {p : P // p ∉ monitored} M S where
  init q := a.init q.1
  next m ps := a.next (liftMsg m) ps
  send m ps := (a.send (liftMsg m) ps).filterMap (restrictMsg monitored)
  out m ps := a.out (liftMsg m) ps

private def projState {P M S : Type*} [DecidableEq P]
    (monitored : Finset P) (s : State P M S) :
    State (Unmonitored monitored) M S where
  msgs := s.msgs.filterMap (restrictMsg monitored)
  proc q := s.proc q.1

private theorem projState_start {P M S : Type*} [DecidableEq P] [Fintype P]
    (monitored : Finset P) (a : Algorithm P M S)
    (inp_Q : Unmonitored monitored → Bool) (inp_P : P → Bool)
    (hinp : ∀ q : Unmonitored monitored, inp_P q.1 = inp_Q q) :
    projState monitored (a.start inp_P) =
      (restrictFLPAlgorithm monitored a).start inp_Q := by
  classical
  unfold projState Algorithm.start restrictFLPAlgorithm
  congr 1
  ext y
  rw [count_filterMap_of_iff _ _ (restrictMsg_eq_some_iff monitored)]
  have hnodup_P : (Multiset.map (fun p : P ↦ (⟨p, Sum.inl (inp_P p)⟩ : Message P M))
      Finset.univ.val).Nodup :=
    Finset.univ.nodup.map fun p₁ p₂ h ↦ congrArg Message.dest h
  have hnodup_Q : (Multiset.map (fun q : Unmonitored monitored ↦
      (⟨q, Sum.inl (inp_Q q)⟩ : Message (Unmonitored monitored) M))
      Finset.univ.val).Nodup :=
    Finset.univ.nodup.map fun q₁ q₂ h ↦ congrArg Message.dest h
  have hmem_P : liftMsg y ∈ Multiset.map (fun p : P ↦ (⟨p, Sum.inl (inp_P p)⟩ : Message P M))
      Finset.univ.val ↔ y.msg = Sum.inl (inp_Q y.dest) := by
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, liftMsg,
      Message.ext_iff]
    constructor
    · rintro ⟨p, rfl, hmsg⟩
      exact hmsg.symm.trans (congrArg Sum.inl (hinp y.dest))
    · intro hmsg
      exact ⟨y.dest.1, rfl, (congrArg Sum.inl (hinp y.dest)).trans hmsg.symm⟩
  have hmem_Q : y ∈ Multiset.map (fun q : Unmonitored monitored ↦
      (⟨q, Sum.inl (inp_Q q)⟩ : Message (Unmonitored monitored) M))
      Finset.univ.val ↔ y.msg = Sum.inl (inp_Q y.dest) := by
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Message.ext_iff]
    exact ⟨fun ⟨q, hq, hmsg⟩ ↦ by subst hq; exact hmsg.symm, fun hmsg ↦ ⟨y.dest, rfl, hmsg.symm⟩⟩
  by_cases hy : y.msg = Sum.inl (inp_Q y.dest)
  · rw [Multiset.count_eq_one_of_mem hnodup_P (hmem_P.mpr hy),
      Multiset.count_eq_one_of_mem hnodup_Q (hmem_Q.mpr hy)]
  · rw [Multiset.count_eq_zero.mpr (mt hmem_P.mp hy),
      Multiset.count_eq_zero.mpr (mt hmem_Q.mp hy)]

variable {P M S : Type*} [DecidableEq P] [DecidableEq M]

private theorem filterMap_restrictMsg_erase (monitored : Finset P)
    (ms : Multiset (Message P M)) (y : Message (Unmonitored monitored) M) :
    (ms.erase (liftMsg y)).filterMap (restrictMsg monitored) =
      (ms.filterMap (restrictMsg monitored)).erase y := by
  ext z
  rw [count_filterMap_of_iff _ _ (restrictMsg_eq_some_iff monitored)]
  by_cases hzy : z = y
  · subst hzy
    rw [Multiset.count_erase_self, Multiset.count_erase_self,
      count_filterMap_of_iff _ _ (restrictMsg_eq_some_iff monitored)]
  · have hne : liftMsg z ≠ liftMsg y := fun h ↦ hzy <| by
      cases z with | mk dz mz =>
      cases y with | mk dy my =>
      dsimp only [liftMsg] at h
      injection h with hd hm
      cases Subtype.ext hd
      cases hm
      rfl
    rw [Multiset.count_erase_of_ne hne, Multiset.count_erase_of_ne hzy,
      count_filterMap_of_iff _ _ (restrictMsg_eq_some_iff monitored)]

private theorem projState_recvMsg (monitored : Finset P) (a : Algorithm P M S)
    (m : Message (Unmonitored monitored) M) (s : State P M S) :
    projState monitored (a.recvMsg (liftMsg m) s) =
      (restrictFLPAlgorithm monitored a).recvMsg m (projState monitored s) := by
  unfold projState Algorithm.recvMsg restrictFLPAlgorithm
  congr 1
  · rw [Multiset.filterMap_add, filterMap_restrictMsg_erase]
    rfl
  · funext q
    have heq : (q.1 = (liftMsg m).dest) ↔ (q = m.dest) := Subtype.ext_iff.symm
    by_cases hq : q = m.dest
    · subst hq
      simp [liftMsg]
    · have hq1 : q.1 ≠ (liftMsg m).dest := mt heq.mp hq
      simp [hq, hq1]

private theorem lift_mtr (monitored : Finset P) (a : Algorithm P M S) :
    ∀ {xl : List (Action (Unmonitored monitored) M)} {s_Q t_Q : State (Unmonitored monitored) M S}
      {s_P : State P M S},
      (restrictFLPAlgorithm monitored a).lts.MTr s_Q xl t_Q →
      projState monitored s_P = s_Q →
      (∀ u ∈ monitored, (s_P.proc u).out = none) →
      ∃ t_P : State P M S,
        a.lts.MTr s_P (xl.map (Option.map liftMsg)) t_P ∧
        projState monitored t_P = t_Q ∧
        ∀ u ∈ monitored, (t_P.proc u).out = none
  | _, _, _, s_P, .refl, hproj, hout =>
      ⟨s_P, .refl, hproj, hout⟩
  | _, _, _, s_P, @Cslib.LTS.MTr.stepL _ _ _ s_Q x s₁_Q xl t_Q htr hmtr, hproj, hout => by
      cases x with
      | none =>
          have hs_eq : s₁_Q = s_Q := htr
          obtain ⟨t_P, hm, hp, ho⟩ :=
            lift_mtr monitored a hmtr (hproj.trans hs_eq.symm) hout
          have htr_none : a.lts.Tr s_P none s_P := rfl
          exact ⟨t_P, .stepL htr_none hm, hp, ho⟩
      | some m =>
          obtain ⟨hm_mem, rfl⟩ := htr
          rw [← hproj] at hm_mem
          have hm_P : liftMsg m ∈ s_P.msgs :=
            (mem_filterMap_restrictMsg_iff monitored s_P.msgs m).mp hm_mem
          let s₁_P := a.recvMsg (liftMsg m) s_P
          have htr_P : a.lts.Tr s_P (some (liftMsg m)) s₁_P := ⟨hm_P, rfl⟩
          have hproj₁ : projState monitored s₁_P =
              (restrictFLPAlgorithm monitored a).recvMsg m s_Q := by
            rw [← hproj]
            exact projState_recvMsg monitored a m s_P
          have hout₁ : ∀ u ∈ monitored, (s₁_P.proc u).out = none := by
            intro u hu
            have hne : u ≠ (liftMsg m).dest := fun heq ↦ by
              dsimp only [liftMsg] at heq
              exact m.dest.2 (heq ▸ hu)
            simp [s₁_P, Algorithm.recvMsg, hne, hout u hu]
          obtain ⟨t_P, hm_rest, hp_rest, ho_rest⟩ :=
            lift_mtr monitored a hmtr hproj₁ hout₁
          exact ⟨t_P, .stepL htr_P hm_rest, hp_rest, ho_rest⟩

/-- Generalized FLP impossibility with an unmonitored subset: whenever at least two processes lie
outside `monitored` (`monitored.card + 2 ≤ Fintype.card P`), no `Cslib.FLP.Algorithm` on `P` can
satisfy `SafeConsensus` and guarantee `ProcTermination` for all processes `p ∉ monitored` on all
`(monitored.card + 1)`-fault admissible runs. -/
theorem not_exists_consensus_with_monitored_crashes [Fintype P] (monitored : Finset P)
    (hcard : monitored.card + 2 ≤ Fintype.card P) :
    ¬ ∃ a : Algorithm P M S,
      a.SafeConsensus ∧
      ∀ inp ss xs, a.AdmissibleRun inp (monitored.card + 1) ss xs →
        ∀ p ∉ monitored, ProcTermination p ss xs := by
  rintro ⟨a, hsafe, hterm⟩
  have hQ_card : 2 ≤ Fintype.card (Unmonitored monitored) := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun p : P ↦ p ∉ monitored) = monitoredᶜ := by
      ext p; simp
    rw [hfilt, Finset.card_compl]
    omega
  apply Consensus.one_not_exists (P := Unmonitored monitored) (M := M) (S := S) hQ_card
  refine ⟨restrictFLPAlgorithm monitored a, ?_, ?_⟩
  · -- Prove `(restrictFLPAlgorithm monitored a).SafeConsensus`
    intro inp_Q s_Q hr_Q
    obtain ⟨q₀⟩ : Nonempty (Unmonitored monitored) := Fintype.card_pos_iff.mp (by omega)
    let inp_P : P → Bool := fun p ↦ if hp : p ∉ monitored then inp_Q ⟨p, hp⟩ else inp_Q q₀
    have hinp : ∀ q : Unmonitored monitored, inp_P q.1 = inp_Q q := fun q ↦ by
      dsimp only [inp_P]
      split_ifs with h
      · exact absurd h q.2
      · rfl
    obtain ⟨xl, hmtr_Q⟩ := hr_Q
    obtain ⟨s_P, hmtr_P, hproj, _⟩ := lift_mtr monitored a hmtr_Q
      (projState_start monitored a inp_Q inp_P hinp) (fun _ _ ↦ rfl)
    have hr_P : a.Reachable inp_P s_P := ⟨_, hmtr_P⟩
    obtain ⟨hagr_P, hval_P⟩ := hsafe inp_P s_P hr_P
    have hdec_imp : ∀ b, s_Q.Decided b → s_P.Decided b := by
      rintro b ⟨q, hq⟩
      rw [← hproj] at hq
      exact ⟨q.1, hq⟩
    refine ⟨fun b b' ⟨hb, hb'⟩ ↦ hagr_P b b' ⟨hdec_imp b hb, hdec_imp b' hb'⟩,
      fun b hb ↦ ?_⟩
    obtain ⟨p, hp⟩ := hval_P b (hdec_imp b hb)
    dsimp only [inp_P] at hp
    split_ifs at hp with hpm
    · exact ⟨q₀, hp⟩
    · exact ⟨⟨p, hpm⟩, hp⟩
  · -- Prove `(restrictFLPAlgorithm monitored a).Termination 1`
    intro inp_Q ss_Q xs_Q hadm_Q q
    obtain ⟨h0_Q, homega_Q, hfair_Q, hfault_Q⟩ := hadm_Q
    let inp_P : P → Bool := fun p ↦ if hp : p ∉ monitored then inp_Q ⟨p, hp⟩ else inp_Q q
    have hinp : ∀ r : Unmonitored monitored, inp_P r.1 = inp_Q r := fun r ↦ by
      dsimp only [inp_P]
      split_ifs with h
      · exact absurd h r.2
      · rfl
    let ss_P : Cslib.ωSequence (State P M S) := fun (k : ℕ) ↦
      Nat.rec (motive := fun _ ↦ State P M S) (a.start inp_P)
        (fun j st ↦ match xs_Q j with
          | some m => a.recvMsg (liftMsg m) st
          | none => st) k
    let xs_P : Cslib.ωSequence (Action P M) := fun (k : ℕ) ↦ (xs_Q k).map liftMsg
    have hss_succ : ∀ k, ss_P (k + 1) =
        match xs_Q k with
        | some m => a.recvMsg (liftMsg m) (ss_P k)
        | none => ss_P k := fun _ ↦ rfl
    have hproj : ∀ k, projState monitored (ss_P k) = ss_Q k := by
      intro k
      induction k with
      | zero => exact (projState_start monitored a inp_Q inp_P hinp).trans h0_Q.symm
      | succ k ih =>
          have htr_k := homega_Q k
          rw [hss_succ k]
          cases hxk : xs_Q k with
          | none =>
              rw [hxk] at htr_k
              exact ih.trans htr_k.symm
          | some m =>
              rw [hxk] at htr_k
              rw [projState_recvMsg, ih, htr_k.2]
    have homega_P : a.lts.OmegaExecution ss_P xs_P := by
      intro k
      have htr_k := homega_Q k
      cases hxk : xs_Q k with
      | none =>
          change a.lts.Tr (ss_P k) (xs_P k) (ss_P (k + 1))
          rw [hss_succ k, hxk]
          simp [xs_P, hxk, Algorithm.lts]
      | some m =>
          rw [hxk] at htr_k
          have hm_mem : m ∈ (projState monitored (ss_P k)).msgs := by
            rw [hproj k]; exact htr_k.1
          have hm_P : liftMsg m ∈ (ss_P k).msgs :=
            (mem_filterMap_restrictMsg_iff monitored (ss_P k).msgs m).mp hm_mem
          change a.lts.Tr (ss_P k) (xs_P k) (ss_P (k + 1))
          rw [hss_succ k, hxk]
          simp [xs_P, hxk, Algorithm.lts, hm_P]
    have hfaulty_mon : ∀ u ∈ monitored, ProcFaulty u ss_P xs_P := by
      intro u hu
      refine ⟨0, ⟨⟨u, Sum.inl (inp_P u)⟩, ?_, rfl⟩, fun j _ m' hm' hdest ↦ ?_⟩
      · simp [ss_P, Algorithm.start]
      · change Option.map liftMsg (xs_Q j) = some m' at hm'
        cases hxj : xs_Q j with
        | none =>
            rw [hxj] at hm'
            nomatch hm'
        | some m_Q =>
            rw [hxj] at hm'
            obtain rfl : m' = liftMsg m_Q := Option.some.inj hm'.symm
            dsimp only [liftMsg] at hdest
            exact m_Q.dest.2 (hdest ▸ hu)
    have hfair_lift : ∀ r : Unmonitored monitored,
        ProcFair r ss_Q xs_Q → ProcFair r.1 ss_P xs_P := by
      intro r hr m hdest k hm
      let m_Q : Message (Unmonitored monitored) M := ⟨r, m.msg⟩
      have hm_eq : m = liftMsg m_Q := by cases m; cases hdest; rfl
      have hm_Q : m_Q ∈ (ss_Q k).msgs := by
        rw [← hproj k]
        exact (mem_filterMap_restrictMsg_iff monitored (ss_P k).msgs m_Q).mpr (hm_eq ▸ hm)
      obtain ⟨j, hkj, hxj⟩ := hr m_Q rfl k hm_Q
      exact ⟨j, hkj, by simp [xs_P, hxj, hm_eq]⟩
    have hfaulty_lift : ∀ r : Unmonitored monitored,
        ProcFaulty r ss_Q xs_Q → ProcFaulty r.1 ss_P xs_P := by
      rintro r ⟨k, ⟨m_Q, hm_Q, hdest_Q⟩, hno⟩
      rw [← hproj k] at hm_Q
      have hm : liftMsg m_Q ∈ (ss_P k).msgs :=
        (mem_filterMap_restrictMsg_iff monitored (ss_P k).msgs m_Q).mp hm_Q
      refine ⟨k, ⟨liftMsg m_Q, hm, by rw [liftMsg, hdest_Q]⟩, fun j hkj m' hm' hdest' ↦ ?_⟩
      change Option.map liftMsg (xs_Q j) = some m' at hm'
      cases hxj : xs_Q j with
      | none =>
          rw [hxj] at hm'
          nomatch hm'
      | some m'_Q =>
          rw [hxj] at hm'
          obtain rfl : m' = liftMsg m'_Q := Option.some.inj hm'.symm
          exact hno j hkj m'_Q hxj (Subtype.ext hdest')
    have hfairRun_P : FairRun ss_P xs_P := by
      intro p
      by_cases hp : p ∈ monitored
      · exact Or.inl (hfaulty_mon p hp)
      · rcases hfair_Q ⟨p, hp⟩ with hf | hfr
        · exact Or.inl (hfaulty_lift ⟨p, hp⟩ hf)
        · exact Or.inr (hfair_lift ⟨p, hp⟩ hfr)
    have hfault_sub : {p : P | ProcFaulty p ss_P xs_P} ⊆
        (monitored : Set P) ∪
          Subtype.val '' {r : Unmonitored monitored | ProcFaulty r ss_Q xs_Q} := by
      intro p hp_f
      by_cases hpm : p ∈ monitored
      · exact Or.inl hpm
      · right
        rcases hfair_Q ⟨p, hpm⟩ with hf | hfr
        · exact ⟨⟨p, hpm⟩, hf, rfl⟩
        · exact absurd ⟨hp_f, hfair_lift ⟨p, hpm⟩ hfr⟩
            (not_procFaulty_and_procFair p ss_P xs_P)
    have hnum_P : numProcFaulty ss_P xs_P ≤ monitored.card + 1 := by
      unfold numProcFaulty at hfault_Q ⊢
      calc {p : P | ProcFaulty p ss_P xs_P}.ncard
          ≤ ((monitored : Set P) ∪
              Subtype.val '' {r : Unmonitored monitored | ProcFaulty r ss_Q xs_Q}).ncard :=
            Set.ncard_le_ncard hfault_sub (Set.toFinite _)
        _ ≤ (monitored : Set P).ncard +
              (Subtype.val '' {r : Unmonitored monitored | ProcFaulty r ss_Q xs_Q}).ncard :=
            Set.ncard_union_le _ _
        _ ≤ monitored.card + {r : Unmonitored monitored | ProcFaulty r ss_Q xs_Q}.ncard := by
            rw [Set.ncard_coe_finset]
            exact Nat.add_le_add_left (Set.ncard_image_le (Set.toFinite _)) _
        _ ≤ monitored.card + 1 := Nat.add_le_add_left hfault_Q _
    have hadm_P : a.AdmissibleRun inp_P (monitored.card + 1) ss_P xs_P :=
      ⟨rfl, homega_P, hfairRun_P, hnum_P⟩
    rcases hfair_Q q with hfq | hfrq
    · exact Or.inl hfq
    · rcases hterm inp_P ss_P xs_P hadm_P q.1 q.2 with hfq_P | ⟨k, b, hdec⟩
      · exact absurd ⟨hfq_P, hfair_lift q hfrq⟩ (not_procFaulty_and_procFair q.1 ss_P xs_P)
      · right
        refine ⟨k, b, ?_⟩
        rw [← hproj k]
        exact hdec

/-- Immediate corollary of `not_exists_consensus_with_monitored_crashes`: when
`monitored.card + 2 ≤ Fintype.card P`, no `Cslib.FLP.Algorithm` solves `(monitored.card + 1)`-fault
consensus on `P`. -/
theorem not_exists_flp_consensus_succ_monitored [Fintype P] (monitored : Finset P)
    (hcard : monitored.card + 2 ≤ Fintype.card P) :
    ¬ ∃ a : Algorithm P M S, a.Consensus (monitored.card + 1) := by
  rintro ⟨a, hsafe, hterm⟩
  exact not_exists_consensus_with_monitored_crashes monitored hcard
    ⟨a, hsafe, fun inp ss xs hadm p _ ↦ hterm inp ss xs hadm p⟩

end PartialOracleFLP

end PaperLib.Distributed
