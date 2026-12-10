module

public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.BMFail

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Barak–Mahmoody Per-Turn and Total Failure Probability Bound

This module bounds the probability of the failure event `BMFail P δ` for any seminormal-form
key-agreement protocol `P` (`P.IsSeminormal`):

1. **One-Step Hitting Factorization**: `execPrefix_succ_hit_alice`, `execPrefix_succ_hit_bob`,
   `fiber_hit_alice_eq`, and `fiber_hit_bob_eq` use `roRunLog_hit_toReal_of_isQueryBounded_one`
   to factor turn-`r` hitting probabilities out of `realRunWithCacheProb`.
2. **Per-Turn Failure Bound (`bmHeavyQueryEve_failAt_le`)**: combining the bipartite graph
   conditioning bounds (`bmGraph_query_cond_left_le` / `_right_le`) with
   `roFirstQueryProb_sum_toReal_le` gives `Pr[BMFailAt P δ r] ≤ P.stepBound r * δ / (1 - 2 * η)^2`.
3. **Total Failure Bound (`bmHeavyQueryEve_fail_le`)**: summing over all turns yields
   `Pr[BMFail P δ] ≤ η / (1 - 2 * η) ^ 2` where `η = P.totalBudget * δ`.

## References

- B. Barak and M. Mahmoody, *Merkle Puzzles Are Optimal — An O(n²)-Query Attack on Any Key
  Exchange from a Random Oracle*, CRYPTO 2009, LNCS, pp. 374–390,
  doi:10.1007/978-3-642-03356-8_22, OpenAlex:W2100993438.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.KeyExchange

namespace ROMKeyAgreement

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal NNReal

variable {Query Digest Msg Key : Type}

/-! ### One-Step Hitting Probability Factorization -/

/-- Oracle-independent hitting probability for any program with query budget `b ≤ 1`. -/
private theorem roRunLog_hit_toReal_of_isQueryBounded_le_one {α : Type}
    [Finite Query] [DecidableEq Query] (H : Query → Digest)
    {prog : ProbOracleComp (ROSpec Query Digest) α} {b : ℕ}
    (hb : prog.IsQueryBounded b) (hb1 : b ≤ 1) (S : Finset Query) :
    ((roRunLog H prog).toOuterMeasure {p | ∃ q ∈ roLogQueries p.2, q ∈ S}).toReal =
      ∑ q ∈ S, (roFirstQueryProb prog q).toReal := by
  match b, hb1 with
  | 0, _ =>
    have hz : (roRunLog H prog).toOuterMeasure {p | ∃ q ∈ roLogQueries p.2, q ∈ S} = 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
      intro p
      by_cases hmem : p ∈ (roRunLog H prog).support
      · have hnil := roRunLog_eq_nil_of_isQueryBounded_zero H hb hmem
        simp [Set.mem_ofPred_eq, hnil, roLogQueries]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
    simp [hz, roFirstQueryProb_eq_zero_of_isQueryBounded_zero hb]
  | 1, _ => exact roRunLog_hit_toReal_of_isQueryBounded_one H hb S

/-- Splitting a sum over length-`(k + 1)` transcripts with fixed `Fin.init = T_k` by last message.
-/
private theorem sum_transcript_init_eq {k : ℕ} [Fintype Msg]
    (T_k : Fin k → Msg) (f : (Fin (k + 1) → Msg) → ℝ) :
    open scoped Classical in
    (∑ T1 : Fin (k + 1) → Msg, if Fin.init T1 = T_k then f T1 else 0) =
      ∑ m : Msg, f (Fin.snoc T_k m) := by
  classical
  have h1 : ∀ T1 : Fin (k + 1) → Msg,
      (if Fin.init T1 = T_k then f T1 else 0) =
        ∑ m : Msg, if T1 = Fin.snoc T_k m then f T1 else 0 := fun T1 => by
    rw [Finset.sum_eq_single (T1 (Fin.last k))]
    · have hiff : Fin.init T1 = T_k ↔ T1 = Fin.snoc T_k (T1 (Fin.last k)) :=
        ⟨fun h => h ▸ (Fin.snoc_init_self T1).symm, fun h => by rw [h, Fin.init_snoc]⟩
      simp [hiff]
    · intro m _ hne
      have hnot : T1 ≠ Fin.snoc T_k m := fun h =>
        hne (by simpa [Fin.snoc_last] using (congrFun h (Fin.last k)).symm)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single (Fin.snoc T_k m)]
  · simp
  · intro _ _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Split a sum over full transcripts extending `T_k` by the next message `m : Msg`. -/
private theorem sum_fullTranscript_split_msg (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Msg] {k : ℕ} (hk : k + 1 ≤ P.rounds) (T_k : Fin k → Msg)
    (f : (Fin P.rounds → Msg) → ℝ) :
    open scoped Classical in
    (∑ T : Fin P.rounds → Msg,
      if truncateTranscript (Nat.le_of_succ_le hk) T = T_k then f T else 0) =
    ∑ m : Msg, ∑ T : Fin P.rounds → Msg,
      if truncateTranscript hk T = Fin.snoc T_k m then f T else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_eq_single (T ⟨k, hk⟩)]
  · have hiff : truncateTranscript hk T = Fin.snoc T_k (T ⟨k, hk⟩) ↔
        truncateTranscript (Nat.le_of_succ_le hk) T = T_k := by
      constructor
      · intro h; ext i
        simpa [truncateTranscript, Fin.snoc_castSucc] using congrFun h i.castSucc
      · intro h; ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [truncateTranscript, Fin.snoc_last]
        · simpa [truncateTranscript, Fin.snoc_castSucc] using congrFun h j
    simp only [hiff]
  · intro m _ hne
    have hnot : truncateTranscript hk T ≠ Fin.snoc T_k m := fun h =>
      hne (by simpa [truncateTranscript, Fin.snoc_last] using (congrFun h (Fin.last k)).symm)
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Rewrite a turn-`k + 1` indicator sum over `(m, vA1, vB1)` via `toOuterMeasure`. -/
private theorem execPrefix_succ_event_toOuterMeasure (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [Fintype Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk1 : k + 1 ≤ P.rounds) (H : Query → Digest)
    (T_k : Fin k → Msg) (vA_k : AliceRun P k (Nat.le_of_succ_le hk1))
    (vB_k : BobRun P k (Nat.le_of_succ_le hk1))
    (Q : AliceRun P (k + 1) hk1 → BobRun P (k + 1) hk1 → Prop) :
    open scoped Classical in
    (∑ m : Msg, ∑ vA1 : AliceRun P (k + 1) hk1, ∑ vB1 : BobRun P (k + 1) hk1,
      if vA1.init = vA_k ∧ vB1.init = vB_k ∧ Q vA1 vB1 then
        (execPrefix P (k + 1) hk1 H (Fin.snoc T_k m, vA1, vB1)).toReal else 0) =
    ((execPrefix P (k + 1) hk1 H).toOuterMeasure
      {y | Fin.init y.1 = T_k ∧ y.2.1.init = vA_k ∧ y.2.2.init = vB_k ∧ Q y.2.1 y.2.2}).toReal :=
by
  classical
  have hsum := sum_transcript_init_eq T_k fun T1 => ∑ vA1, ∑ vB1,
    if vA1.init = vA_k ∧ vB1.init = vB_k ∧ Q vA1 vB1 then
      (execPrefix P (k + 1) hk1 H (T1, vA1, vB1)).toReal else 0
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by congr 1).trans (hsum.symm.trans
    (Finset.sum_congr rfl fun T1 _ => by
      rw [Fintype.sum_prod_type]
      by_cases hT : Fin.init T1 = T_k
      · simp only [hT, Set.mem_ofPred_eq, true_and, ↓reduceIte]
      · simp [hT]))

/-- Off-diagonal terms in the `execPrefix` bind vanish when `y ≠ (T_k, vA_k, vB_k)`. -/
private theorem execPrefix_succ_offdiag_zero (P : ROMKeyAgreement Query Digest Msg Key)
    {k : ℕ} {hk1 : k + 1 ≤ P.rounds}
    {T_k : Fin k → Msg} {vA_k : AliceRun P k (Nat.le_of_succ_le hk1)}
    {vB_k : BobRun P k (Nat.le_of_succ_le hk1)}
    {Q : AliceRun P (k + 1) hk1 → BobRun P (k + 1) hk1 → Prop}
    {y : (Fin k → Msg) × AliceRun P k (Nat.le_of_succ_le hk1) ×
      BobRun P k (Nat.le_of_succ_le hk1)}
    (hne : y ≠ (T_k, vA_k, vB_k)) {α : Type*} (μ : PMF α)
    (f : α → (Fin (k + 1) → Msg) × AliceRun P (k + 1) hk1 × BobRun P (k + 1) hk1)
    (hinit : ∀ p, Fin.init (f p).1 = y.1 ∧ (f p).2.1.init = y.2.1 ∧ (f p).2.2.init = y.2.2) :
    (μ.map f).toOuterMeasure
      {z | Fin.init z.1 = T_k ∧ z.2.1.init = vA_k ∧ z.2.2.init = vB_k ∧ Q z.2.1 z.2.2} = 0 := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
  intro p
  have hnot : ¬ (y.1 = T_k ∧ y.2.1 = vA_k ∧ y.2.2 = vB_k) := fun ⟨h1, h2, h3⟩ =>
    hne (Prod.ext h1 (Prod.ext h2 h3))
  rw [Set.indicator_apply_eq_zero]
  rintro ⟨h1, h2, h3, _⟩
  have ⟨i1, i2, i3⟩ := hinit p
  rw [i1] at h1; rw [i2] at h2; rw [i3] at h3
  exact absurd ⟨h1, h2, h3⟩ hnot

/-- One-step hitting probability for Alice on turn `r = ⟨k, hk1⟩` under `execPrefix P (k + 1)`. -/
private theorem execPrefix_succ_hit_alice (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk1 : k + 1 ≤ P.rounds) (hsp : P.speaker ⟨k, hk1⟩ = false)
    (hb1 : P.stepBound ⟨k, hk1⟩ ≤ 1) (H : Query → Digest)
    (T_k : Fin k → Msg) (vA_k : AliceRun P k (Nat.le_of_succ_le hk1))
    (vB_k : BobRun P k (Nat.le_of_succ_le hk1)) (S : Finset Query) :
    open scoped Classical in
    (∑ m : Msg, ∑ vA1 : AliceRun P (k + 1) hk1, ∑ vB1 : BobRun P (k + 1) hk1,
      if vA1.init = vA_k ∧ vB1.init = vB_k ∧
          (∃ q ∈ roLogQueries (vA1.log (Fin.last k)).entries, q ∈ S) then
        (execPrefix P (k + 1) hk1 H (Fin.snoc T_k m, vA1, vB1)).toReal else 0) =
    (execPrefix P k (Nat.le_of_succ_le hk1) H (T_k, vA_k, vB_k)).toReal *
      ∑ q ∈ S, (roFirstQueryProb (P.aliceStep ⟨k, hk1⟩ vA_k.lastState (List.ofFn T_k)) q).toReal :=
by
  classical
  have hLHS : (∑ m : Msg, ∑ vA1 : AliceRun P (k + 1) hk1, ∑ vB1 : BobRun P (k + 1) hk1,
      if vA1.init = vA_k ∧ vB1.init = vB_k ∧
          (∃ q ∈ roLogQueries (vA1.log (Fin.last k)).entries, q ∈ S) then
        (execPrefix P (k + 1) hk1 H (Fin.snoc T_k m, vA1, vB1)).toReal else 0) =
      ((execPrefix P (k + 1) hk1 H).toOuterMeasure
        {y | Fin.init y.1 = T_k ∧ y.2.1.init = vA_k ∧ y.2.2.init = vB_k ∧
          ∃ q ∈ roLogQueries (y.2.1.log (Fin.last k)).entries, q ∈ S}).toReal :=
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by congr 1).trans
      (execPrefix_succ_event_toOuterMeasure P k hk1 H T_k vA_k vB_k
        (fun vA1 _ => ∃ q ∈ roLogQueries (vA1.log (Fin.last k)).entries, q ∈ S))
  rw [hLHS, execPrefix, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    Finset.sum_eq_single (T_k, vA_k, vB_k)]
  · simp only [hsp, ↓reduceDIte, PMF.toOuterMeasure_map_apply, ENNReal.toReal_mul]; congr 1
    have hpre : (roRunLog H (P.aliceStep ⟨k, hk1⟩ vA_k.lastState (List.ofFn T_k))).toOuterMeasure
        ((fun p : (Msg × P.StateA) × List (Query × Digest) =>
          let L : BoundedLog Query Digest (P.aliceTurnBound ⟨k, hk1⟩) :=
            if hlen : p.2.length ≤ P.aliceTurnBound ⟨k, hk1⟩ then ⟨p.2, hlen⟩ else BoundedLog.nil
          (Fin.snoc T_k p.1.1, vA_k.snoc p.1.2 L, vB_k.snoc vB_k.lastState BoundedLog.nil)) ⁻¹'
          ({y : (Fin (k + 1) → Msg) × AliceRun P (k + 1) hk1 × BobRun P (k + 1) hk1 |
            Fin.init y.1 = T_k ∧ y.2.1.init = vA_k ∧ y.2.2.init = vB_k ∧
            ∃ q ∈ roLogQueries (y.2.1.log (Fin.last k)).entries, q ∈ S})) =
        (roRunLog H (P.aliceStep ⟨k, hk1⟩ vA_k.lastState (List.ofFn T_k))).toOuterMeasure
          {p | ∃ q ∈ roLogQueries p.2, q ∈ S} := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]; refine tsum_congr fun p => ?_
      by_cases hmem : p ∈ (roRunLog H (P.aliceStep ⟨k, hk1⟩ vA_k.lastState (List.ofFn T_k))).support
      · have hlen : p.2.length ≤ P.aliceTurnBound ⟨k, hk1⟩ := by
          simpa [aliceTurnBound, hsp] using
            roRunLog_length_le_of_isQueryBounded H (P.aliceStep_bounded ⟨k, hk1⟩ _ _ hsp) hmem
        have hlog : ∀ L : BoundedLog Query Digest (P.aliceTurnBound ⟨k, hk1⟩),
            (vA_k.snoc p.1.2 L).log (Fin.last k) = L := fun L => by simp [AliceRun.snoc]
        simp [Set.indicator_apply, Fin.init_snoc, AliceRun.init_snoc, BobRun.init_snoc, hlog, hlen]
      · simp [Set.indicator_apply, (PMF.apply_eq_zero_iff _ _).mpr hmem]
    rw [hpre]
    exact roRunLog_hit_toReal_of_isQueryBounded_le_one H
      (P.aliceStep_bounded ⟨k, hk1⟩ _ _ hsp) hb1 S
  · intro y _ hne; simp only [hsp, ↓reduceDIte]
    rw [execPrefix_succ_offdiag_zero P hne (Q := fun vA1 _ =>
      ∃ q ∈ roLogQueries (vA1.log (Fin.last k)).entries, q ∈ S)]
    · exact mul_zero _
    · intro _; exact ⟨Fin.init_snoc _ _, AliceRun.init_snoc _ _ _, BobRun.init_snoc _ _ _⟩
  · intro h; exact absurd (Finset.mem_univ _) h

/-- One-step hitting probability for Bob on turn `r = ⟨k, hk1⟩` under `execPrefix P (k + 1)`. -/
private theorem execPrefix_succ_hit_bob (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk1 : k + 1 ≤ P.rounds) (hsp : P.speaker ⟨k, hk1⟩ = true)
    (hb1 : P.stepBound ⟨k, hk1⟩ ≤ 1) (H : Query → Digest)
    (T_k : Fin k → Msg) (vA_k : AliceRun P k (Nat.le_of_succ_le hk1))
    (vB_k : BobRun P k (Nat.le_of_succ_le hk1)) (S : Finset Query) :
    open scoped Classical in
    (∑ m : Msg, ∑ vA1 : AliceRun P (k + 1) hk1, ∑ vB1 : BobRun P (k + 1) hk1,
      if vA1.init = vA_k ∧ vB1.init = vB_k ∧
          (∃ q ∈ roLogQueries (vB1.log (Fin.last k)).entries, q ∈ S) then
        (execPrefix P (k + 1) hk1 H (Fin.snoc T_k m, vA1, vB1)).toReal else 0) =
    (execPrefix P k (Nat.le_of_succ_le hk1) H (T_k, vA_k, vB_k)).toReal *
      ∑ q ∈ S, (roFirstQueryProb (P.bobStep ⟨k, hk1⟩ vB_k.lastState (List.ofFn T_k)) q).toReal :=
by
  classical
  have hLHS : (∑ m : Msg, ∑ vA1 : AliceRun P (k + 1) hk1, ∑ vB1 : BobRun P (k + 1) hk1,
      if vA1.init = vA_k ∧ vB1.init = vB_k ∧
          (∃ q ∈ roLogQueries (vB1.log (Fin.last k)).entries, q ∈ S) then
        (execPrefix P (k + 1) hk1 H (Fin.snoc T_k m, vA1, vB1)).toReal else 0) =
      ((execPrefix P (k + 1) hk1 H).toOuterMeasure
        {y | Fin.init y.1 = T_k ∧ y.2.1.init = vA_k ∧ y.2.2.init = vB_k ∧
          ∃ q ∈ roLogQueries (y.2.2.log (Fin.last k)).entries, q ∈ S}).toReal :=
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by congr 1).trans
      (execPrefix_succ_event_toOuterMeasure P k hk1 H T_k vA_k vB_k
        (fun _ vB1 => ∃ q ∈ roLogQueries (vB1.log (Fin.last k)).entries, q ∈ S))
  rw [hLHS, execPrefix, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    Finset.sum_eq_single (T_k, vA_k, vB_k)]
  · simp only [hsp, Bool.true_eq_false, ↓reduceDIte, PMF.toOuterMeasure_map_apply,
      ENNReal.toReal_mul]; congr 1
    have hpre : (roRunLog H (P.bobStep ⟨k, hk1⟩ vB_k.lastState (List.ofFn T_k))).toOuterMeasure
        ((fun p : (Msg × P.StateB) × List (Query × Digest) =>
          let L : BoundedLog Query Digest (P.bobTurnBound ⟨k, hk1⟩) :=
            if hlen : p.2.length ≤ P.bobTurnBound ⟨k, hk1⟩ then ⟨p.2, hlen⟩ else BoundedLog.nil
          (Fin.snoc T_k p.1.1, vA_k.snoc vA_k.lastState BoundedLog.nil, vB_k.snoc p.1.2 L)) ⁻¹'
          ({y : (Fin (k + 1) → Msg) × AliceRun P (k + 1) hk1 × BobRun P (k + 1) hk1 |
            Fin.init y.1 = T_k ∧ y.2.1.init = vA_k ∧ y.2.2.init = vB_k ∧
            ∃ q ∈ roLogQueries (y.2.2.log (Fin.last k)).entries, q ∈ S})) =
        (roRunLog H (P.bobStep ⟨k, hk1⟩ vB_k.lastState (List.ofFn T_k))).toOuterMeasure
          {p | ∃ q ∈ roLogQueries p.2, q ∈ S} := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]; refine tsum_congr fun p => ?_
      by_cases hmem : p ∈ (roRunLog H (P.bobStep ⟨k, hk1⟩ vB_k.lastState (List.ofFn T_k))).support
      · have hlen : p.2.length ≤ P.bobTurnBound ⟨k, hk1⟩ := by
          simpa [bobTurnBound, hsp] using
            roRunLog_length_le_of_isQueryBounded H (P.bobStep_bounded ⟨k, hk1⟩ _ _ hsp) hmem
        have hlog : ∀ L : BoundedLog Query Digest (P.bobTurnBound ⟨k, hk1⟩),
            (vB_k.snoc p.1.2 L).log (Fin.last k) = L := fun L => by simp [BobRun.snoc]
        simp [Set.indicator_apply, Fin.init_snoc, AliceRun.init_snoc, BobRun.init_snoc, hlog, hlen]
      · simp [Set.indicator_apply, (PMF.apply_eq_zero_iff _ _).mpr hmem]
    rw [hpre]
    exact roRunLog_hit_toReal_of_isQueryBounded_le_one H (P.bobStep_bounded ⟨k, hk1⟩ _ _ hsp) hb1 S
  · intro y _ hne; simp only [hsp, Bool.true_eq_false, ↓reduceDIte]
    rw [execPrefix_succ_offdiag_zero P hne (Q := fun _ vB1 =>
      ∃ q ∈ roLogQueries (vB1.log (Fin.last k)).entries, q ∈ S)]
    · exact mul_zero _
    · intro _; exact ⟨Fin.init_snoc _ _, AliceRun.init_snoc _ _ _, BobRun.init_snoc _ _ _⟩
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Reindex a 5-fold finite sum by moving the inner two indices to the outside. -/
private theorem sum5_swap_32 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] (f : α → β → γ → δ → ε → ℝ) :
    (∑ m, ∑ a, ∑ b, ∑ c, ∑ d, f m a b c d) = ∑ c, ∑ d, ∑ m, ∑ a, ∑ b, f m a b c d := by
  have h1 : ∀ m a, (∑ b, ∑ c, ∑ d, f m a b c d) = ∑ c, ∑ d, ∑ b, f m a b c d := fun _ _ => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h2 : ∀ m, (∑ a, ∑ c, ∑ d, ∑ b, f m a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f m a b c d :=
    fun _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [h1, h2]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Expand an indicator on `(vA1, vB1)` by grouping over `(vA1.init, vB1.init)`. -/
private theorem execPrefix_hit_indicator_group (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest]
    [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (E : ROCache Query Digest)
    (Q : AliceRun P (r.1 + 1) r.2 → BobRun P (r.1 + 1) r.2 → Prop)
    (w : ℝ) (vA1 : AliceRun P (r.1 + 1) r.2) (vB1 : BobRun P (r.1 + 1) r.2) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.2
    w * (if ¬ HasIntersection vA1.init.queries vB1.init.queries (roCacheDom E) ∧ Q vA1 vB1
        then (1 : ℝ) else 0) =
      ∑ vA : AliceRun P r.1 hk, ∑ vB : BobRun P r.1 hk,
        if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
          if vA1.init = vA ∧ vB1.init = vB ∧ Q vA1 vB1 then w else 0 else 0 := by
  classical
  intro hk
  rw [Finset.sum_eq_single vA1.init]
  · rw [Finset.sum_eq_single vB1.init]
    · by_cases hG : HasIntersection vA1.init.queries vB1.init.queries (roCacheDom E) <;>
        simp [hG]
    · intro vB _ hne
      by_cases hG : HasIntersection vA1.init.queries vB.queries (roCacheDom E) <;>
        simp [hG, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro vA _ hne
    refine Finset.sum_eq_zero fun vB _ => ?_
    by_cases hG : HasIntersection vA.queries vB.queries (roCacheDom E) <;>
      simp [hG, Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Marginalize a turn-`r` full-execution event onto pairs `(vA, vB)` at turn `r.1`. -/
private theorem execPrefix_hit_marginal_group (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (H : Query → Digest) (T_k : Fin r.1 → Msg) (E : ROCache Query Digest)
    (Q : AliceRun P (r.1 + 1) r.2 → BobRun P (r.1 + 1) r.2 → Prop) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.2
    (∑ T : Fin P.rounds → Msg, ∑ vA : AliceRun P P.rounds le_rfl,
      ∑ vB : BobRun P P.rounds le_rfl,
        if truncateTranscript hk T = T_k ∧
            ¬ HasIntersection (truncateAliceRun hk vA).queries
              (truncateBobRun hk vB).queries (roCacheDom E) ∧
            Q (truncateAliceRun r.2 vA) (truncateBobRun r.2 vB) then
          (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0) =
    ∑ vA : AliceRun P r.1 hk, ∑ vB : BobRun P r.1 hk,
      if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
        ∑ m : Msg, ∑ vA1 : AliceRun P (r.1 + 1) r.2, ∑ vB1 : BobRun P (r.1 + 1) r.2,
          if vA1.init = vA ∧ vB1.init = vB ∧ Q vA1 vB1 then
            (execPrefix P (r.1 + 1) r.2 H (Fin.snoc T_k m, vA1, vB1)).toReal else 0
      else 0 := by
  classical
  intro hk
  let g : AliceRun P (r.1 + 1) r.2 → BobRun P (r.1 + 1) r.2 → ℝ := fun vA1 vB1 =>
    if ¬ HasIntersection vA1.init.queries vB1.init.queries (roCacheDom E) ∧ Q vA1 vB1 then 1 else 0
  have h1 : (∑ T, ∑ vA, ∑ vB, if truncateTranscript hk T = T_k ∧
        ¬ HasIntersection (truncateAliceRun hk vA).queries
          (truncateBobRun hk vB).queries (roCacheDom E) ∧
        Q (truncateAliceRun r.2 vA) (truncateBobRun r.2 vB) then
        (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0) =
      ∑ m : Msg, ∑ vA1 : AliceRun P (r.1 + 1) r.2, ∑ vB1 : BobRun P (r.1 + 1) r.2,
        (execPrefix P (r.1 + 1) r.2 H (Fin.snoc T_k m, vA1, vB1)).toReal * g vA1 vB1 := by
    have hs := sum_fullTranscript_split_msg P r.2 T_k (fun T => ∑ vA, ∑ vB,
      (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal *
        g (truncateAliceRun r.2 vA) (truncateBobRun r.2 vB))
    refine (Finset.sum_congr rfl fun T _ => ?_).trans
      (hs.trans (Finset.sum_congr rfl fun m _ => ?_))
    · by_cases hT : truncateTranscript hk T = T_k
      · simp only [hT, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun vA _ => Finset.sum_congr rfl fun vB _ => ?_
        have hAeq : (truncateAliceRun r.2 vA).init = truncateAliceRun hk vA := rfl
        have hBeq : (truncateBobRun r.2 vB).init = truncateBobRun hk vB := rfl
        simp only [g, hAeq, hBeq]; split_ifs <;> ring
      · simp [hT]
    · rw [← execPrefix_marginal_sum P (r.1 + 1) r.2 H (Fin.snoc T_k m) g]
      exact Finset.sum_congr rfl fun T _ => by
        by_cases hT : truncateTranscript r.2 T = Fin.snoc T_k m <;> simp [hT]
  rw [h1]
  simp_rw [g, execPrefix_hit_indicator_group P r E Q]
  rw [sum5_swap_32]
  refine Finset.sum_congr rfl fun vA _ => Finset.sum_congr rfl fun vB _ => ?_
  by_cases hG : HasIntersection vA.queries vB.queries (roCacheDom E) <;> simp [hG]

/-- Fixed-oracle marginalization of a turn-`r` Alice hit onto `(vA_k, vB_k)`. -/
private theorem execPrefix_hit_alice_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (hsp : P.speaker r = false) (hb1 : P.stepBound r ≤ 1)
    (H : Query → Digest) (T_k : Fin r.1 → Msg) (E : ROCache Query Digest) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.2
    (∑ T : Fin P.rounds → Msg, ∑ vA : AliceRun P P.rounds le_rfl,
      ∑ vB : BobRun P P.rounds le_rfl,
        if truncateTranscript hk T = T_k ∧
            ¬ HasIntersection (truncateAliceRun hk vA).queries
              (truncateBobRun hk vB).queries (roCacheDom E) ∧
            (∃ q ∈ roLogQueries (vA.log r).entries,
              q ∈ (truncateBobRun hk vB).queries \ roCacheDom E) then
          (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0) =
    ∑ vA : AliceRun P r.1 hk, ∑ vB : BobRun P r.1 hk,
      if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
        (execPrefix P r.1 hk H (T_k, vA, vB)).toReal *
          ∑ q ∈ vB.queries \ roCacheDom E,
            (roFirstQueryProb (P.aliceStep r vA.lastState (List.ofFn T_k)) q).toReal
      else 0 := by
  classical
  intro hk
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by congr 1).trans
    ((execPrefix_hit_marginal_group P r H T_k E (fun vA1 vB1 =>
      ∃ q ∈ roLogQueries (vA1.log (Fin.last r.1)).entries,
        q ∈ vB1.init.queries \ roCacheDom E)).trans ?_)
  refine Finset.sum_congr rfl fun vA _ => Finset.sum_congr rfl fun vB _ => ?_
  by_cases hG : HasIntersection vA.queries vB.queries (roCacheDom E)
  · simp [hG]
  · simp only [hG, not_false_eq_true, ↓reduceIte]
    rw [← execPrefix_succ_hit_alice P r.1 r.2 hsp hb1 H T_k vA vB (vB.queries \ roCacheDom E)]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun vB1 _ => by by_cases hB : vB1.init = vB <;> simp [hB]

/-- Fixed-oracle marginalization of a turn-`r` Bob hit onto `(vA_k, vB_k)`. -/
private theorem execPrefix_hit_bob_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (hsp : P.speaker r = true) (hb1 : P.stepBound r ≤ 1)
    (H : Query → Digest) (T_k : Fin r.1 → Msg) (E : ROCache Query Digest) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.2
    (∑ T : Fin P.rounds → Msg, ∑ vA : AliceRun P P.rounds le_rfl,
      ∑ vB : BobRun P P.rounds le_rfl,
        if truncateTranscript hk T = T_k ∧
            ¬ HasIntersection (truncateAliceRun hk vA).queries
              (truncateBobRun hk vB).queries (roCacheDom E) ∧
            (∃ q ∈ roLogQueries (vB.log r).entries,
              q ∈ (truncateAliceRun hk vA).queries \ roCacheDom E) then
          (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0) =
    ∑ vA : AliceRun P r.1 hk, ∑ vB : BobRun P r.1 hk,
      if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
        (execPrefix P r.1 hk H (T_k, vA, vB)).toReal *
          ∑ q ∈ vA.queries \ roCacheDom E,
            (roFirstQueryProb (P.bobStep r vB.lastState (List.ofFn T_k)) q).toReal
      else 0 := by
  classical
  intro hk
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by congr 1).trans
    ((execPrefix_hit_marginal_group P r H T_k E (fun vA1 vB1 =>
      ∃ q ∈ roLogQueries (vB1.log (Fin.last r.1)).entries,
        q ∈ vA1.init.queries \ roCacheDom E)).trans ?_)
  refine Finset.sum_congr rfl fun vA _ => Finset.sum_congr rfl fun vB _ => ?_
  by_cases hG : HasIntersection vA.queries vB.queries (roCacheDom E)
  · simp [hG]
  · simp only [hG, not_false_eq_true, ↓reduceIte]
    rw [← execPrefix_succ_hit_bob P r.1 r.2 hsp hb1 H T_k vA vB (vA.queries \ roCacheDom E)]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun vA1 _ =>
      Finset.sum_congr rfl fun _ _ => by by_cases hA : vA1.init = vA <;> simp [hA]

/-- Express `realRunWithCacheProb` as a sum over oracles `H` agreeing with `E`. -/
private theorem realRunWithCacheProb_eq_sum_oracle (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Finite Msg] [Finite P.StateA] [Finite P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg)
    (vA : AliceRun P k hk) (vB : BobRun P k hk) :
    open scoped Classical in
    (∑ H : Query → Digest, if roAgreesCache H E then
        (roUniformOracle Query Digest H).toReal * (execPrefix P k hk H (T_k, vA, vB)).toReal
      else 0) =
    realRunWithCacheProb P k hk E T_k vA vB := by
  classical
  have := Fintype.ofFinite Msg
  have := Fintype.ofFinite P.StateA
  have := Fintype.ofFinite P.StateB
  unfold realRunWithCacheProb
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_eq_single (T_k, vA, vB)]
  · simp only [Set.mem_ofPred_eq, and_true, fullPrefixLaw,
      Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Pull `(roUniformOracle Query Digest H).toReal` out of a fixed-oracle indicator sum. -/
private theorem fullPrefixLaw_fixed_oracle_pull (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (H : Query → Digest)
    (Q : (Fin P.rounds → Msg) → AliceRun P P.rounds le_rfl → BobRun P P.rounds le_rfl → Prop)
    [∀ T vA vB, Decidable (Q T vA vB)] :
    (∑ T, ∑ vA, ∑ vB, if Q T vA vB then
        (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0) =
      (roUniformOracle Query Digest H).toReal *
        ∑ T, ∑ vA, ∑ vB, if Q T vA vB then
          (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0 := by
  simp_rw [Finset.mul_sum, fullPrefixLaw, Cslib.Probability.PMF.bind_map_prodMk_apply,
    ENNReal.toReal_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

open scoped Classical in
/-- Lift a fixed-oracle turn-`r` hitting identity to an expectation over `fullPrefixLaw`. -/
private theorem fiber_hit_of_execPrefix_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (T_k : Fin r.1 → Msg) (E : ROCache Query Digest)
    (Q : AliceRun P P.rounds le_rfl → BobRun P P.rounds le_rfl → Prop)
    (f : AliceRun P r.1 (Nat.le_of_lt r.2) → BobRun P r.1 (Nat.le_of_lt r.2) → ℝ)
    (hExec : ∀ H : Query → Digest,
      (∑ T : Fin P.rounds → Msg, ∑ vA : AliceRun P P.rounds le_rfl,
        ∑ vB : BobRun P P.rounds le_rfl,
          if truncateTranscript (Nat.le_of_lt r.2) T = T_k ∧
              ¬ HasIntersection (truncateAliceRun (Nat.le_of_lt r.2) vA).queries
                (truncateBobRun (Nat.le_of_lt r.2) vB).queries (roCacheDom E) ∧ Q vA vB then
            (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0) =
      ∑ vA : AliceRun P r.1 (Nat.le_of_lt r.2), ∑ vB : BobRun P r.1 (Nat.le_of_lt r.2),
        if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
          (execPrefix P r.1 (Nat.le_of_lt r.2) H (T_k, vA, vB)).toReal * f vA vB else 0) :
    let hk := Nat.le_of_lt r.2
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k ∧
        ¬ HasIntersection (truncateAliceRun hk x.2.2.1).queries
            (truncateBobRun hk x.2.2.2).queries (roCacheDom E) ∧ Q x.2.2.1 x.2.2.2 then
      (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) =
    ∑ vA : AliceRun P r.1 hk, ∑ vB : BobRun P r.1 hk,
      if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
        realRunWithCacheProb P r.1 hk E T_k vA vB * f vA vB else 0 := by
  intro hk
  simp only [Fintype.sum_prod_type]
  have hH (H : Query → Digest) :
      (∑ T, ∑ vA, ∑ vB, if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧
          ¬ HasIntersection (truncateAliceRun hk vA).queries
            (truncateBobRun hk vB).queries (roCacheDom E) ∧ Q vA vB then
        (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0) =
      ∑ vA : AliceRun P r.1 hk, ∑ vB : BobRun P r.1 hk,
        if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
          (if roAgreesCache H E then (roUniformOracle Query Digest H).toReal *
            (execPrefix P r.1 hk H (T_k, vA, vB)).toReal else 0) * f vA vB else 0 := by
    by_cases hAg : roAgreesCache H E
    · simp only [hAg, true_and, ↓reduceIte]
      rw [fullPrefixLaw_fixed_oracle_pull P H, hExec H, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).trans
        (Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring)
    · simp [hAg]
  rw [Finset.sum_congr rfl fun H _ => (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1).trans (hH H),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun vA _ =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun vB _ => ?_)
  by_cases hG : HasIntersection vA.queries vB.queries (roCacheDom E)
  · simp [hG]
  · simp only [hG, not_false_eq_true, ↓reduceIte, ← Finset.sum_mul,
      realRunWithCacheProb_eq_sum_oracle]

/-! ### Per-Fiber and Per-Turn Failure Bounds -/

/-- Rewriting a sum over `q ∈ Q \ S` as a full sum over `Query` with indicators. -/
private theorem sum_sdiff_eq_univ_ite [Fintype Query] [DecidableEq Query]
    (Q S : Finset Query) (f : Query → ℝ) :
    (∑ q ∈ Q \ S, f q) = ∑ q : Query, if q ∉ S then if q ∈ Q then f q else 0 else 0 := by
  rw [← Finset.sum_filter]
  have h1 : (∑ q ∈ Q \ S, f q) = ∑ q ∈ Q \ S, if q ∈ Q then f q else 0 :=
    Finset.sum_congr rfl fun q hq => by simp [(mem_sdiff.mp hq).1]
  rw [h1]
  refine Finset.sum_subset (fun q hq => mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp hq).2⟩) ?_
  intro q hq hnot
  have hqQ : q ∉ Q := fun h => hnot (mem_sdiff.mpr ⟨h, (mem_filter.mp hq).2⟩)
  simp [hqQ]

/-- Algebraic reindexing for the Alice-speaking turn-`r` fiber bound. -/
private theorem bmFailAt_alice_rew (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (T_k : Fin r.1 → Msg) (E : ROCache Query Digest) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.2
    let pE := ((roUniformOracle Query Digest).toOuterMeasure {H | roAgreesCache H E}).toReal
    let w := aliceIndepWeight P r.1 hk E T_k
    let u := bobIndepWeight P r.1 hk E T_k
    let Eadj := fun (vA : AliceRun P r.1 hk) (vB : BobRun P r.1 hk) =>
      ¬ HasIntersection vA.queries vB.queries (roCacheDom E)
    (∑ vA : AliceRun P r.1 hk, ∑ vB : BobRun P r.1 hk,
      if Eadj vA vB then realRunWithCacheProb P r.1 hk E T_k vA vB *
        ∑ q ∈ vB.queries \ roCacheDom E,
          (roFirstQueryProb (P.aliceStep r vA.lastState (List.ofFn T_k)) q).toReal else 0) =
    pE * ∑ vA : AliceRun P r.1 hk, w vA * ∑ q : Query, if q ∉ roCacheDom E then
      (roFirstQueryProb (P.aliceStep r vA.lastState (List.ofFn T_k)) q).toReal *
        (∑ vB : BobRun P r.1 hk, if q ∈ vB.queries ∧ Eadj vA vB then u vB else 0) else 0 := by
  classical
  intro hk pE w u Eadj
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun vA _ => ?_
  have hinner : (∑ vB : BobRun P r.1 hk, if Eadj vA vB then
      realRunWithCacheProb P r.1 hk E T_k vA vB *
        ∑ q ∈ vB.queries \ roCacheDom E,
          (roFirstQueryProb (P.aliceStep r vA.lastState (List.ofFn T_k)) q).toReal else 0) =
      ∑ vB : BobRun P r.1 hk, ∑ q : Query, if q ∉ roCacheDom E then
        pE * w vA * (roFirstQueryProb (P.aliceStep r vA.lastState (List.ofFn T_k)) q).toReal *
          (if q ∈ vB.queries ∧ Eadj vA vB then u vB else 0) else 0 :=
    Finset.sum_congr rfl fun vB _ => by
      by_cases hG : Eadj vA vB
      · simp only [hG, ↓reduceIte, posterior_eq_prod_on_disjoint P r.1 hk E T_k vA vB hG,
          Finset.mul_sum, sum_sdiff_eq_univ_ite]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hqE : q ∈ roCacheDom E
        · simp [hqE]
        · by_cases hqB : q ∈ vB.queries
          · simp [hqE, hqB, pE, w, u]; ring
          · simp [hqE, hqB]
      · simp [hG]
  rw [hinner, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q ∈ roCacheDom E
  · simp [hq]
  · simp only [hq, not_false_eq_true, ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Algebraic reindexing for the Bob-speaking turn-`r` fiber bound. -/
private theorem bmFailAt_bob_rew (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (T_k : Fin r.1 → Msg) (E : ROCache Query Digest) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.2
    let pE := ((roUniformOracle Query Digest).toOuterMeasure {H | roAgreesCache H E}).toReal
    let w := aliceIndepWeight P r.1 hk E T_k
    let u := bobIndepWeight P r.1 hk E T_k
    let Eadj := fun (vA : AliceRun P r.1 hk) (vB : BobRun P r.1 hk) =>
      ¬ HasIntersection vA.queries vB.queries (roCacheDom E)
    (∑ vA : AliceRun P r.1 hk, ∑ vB : BobRun P r.1 hk,
      if Eadj vA vB then realRunWithCacheProb P r.1 hk E T_k vA vB *
        ∑ q ∈ vA.queries \ roCacheDom E,
          (roFirstQueryProb (P.bobStep r vB.lastState (List.ofFn T_k)) q).toReal else 0) =
    pE * ∑ vB : BobRun P r.1 hk, u vB * ∑ q : Query, if q ∉ roCacheDom E then
      (roFirstQueryProb (P.bobStep r vB.lastState (List.ofFn T_k)) q).toReal *
        (∑ vA : AliceRun P r.1 hk, if q ∈ vA.queries ∧ Eadj vA vB then w vA else 0) else 0 := by
  classical
  intro hk pE w u Eadj
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun vB _ => ?_
  have hinner : (∑ vA : AliceRun P r.1 hk, if Eadj vA vB then
      realRunWithCacheProb P r.1 hk E T_k vA vB *
        ∑ q ∈ vA.queries \ roCacheDom E,
          (roFirstQueryProb (P.bobStep r vB.lastState (List.ofFn T_k)) q).toReal else 0) =
      ∑ vA : AliceRun P r.1 hk, ∑ q : Query, if q ∉ roCacheDom E then
        pE * u vB * (roFirstQueryProb (P.bobStep r vB.lastState (List.ofFn T_k)) q).toReal *
          (if q ∈ vA.queries ∧ Eadj vA vB then w vA else 0) else 0 :=
    Finset.sum_congr rfl fun vA _ => by
      by_cases hG : Eadj vA vB
      · simp only [hG, ↓reduceIte, posterior_eq_prod_on_disjoint P r.1 hk E T_k vA vB hG,
          Finset.mul_sum, sum_sdiff_eq_univ_ite]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hqE : q ∈ roCacheDom E
        · simp [hqE]
        · by_cases hqA : q ∈ vA.queries
          · simp [hqE, hqA, pE, w, u]; ring
          · simp [hqE, hqA]
      · simp [hG]
  rw [hinner, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q ∈ roCacheDom E
  · simp [hq]
  · simp only [hq, not_false_eq_true, ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Inner query-sum bound for a fixed Alice prefix run `vA` on turn `r`. -/
private theorem bmFailAt_alice_query_sum_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (hsp : P.speaker r = false) (T_k : Fin r.1 → Msg) (E : ROCache Query Digest)
    (δ : ℝ) (hδ : 0 ≤ δ) (hη : 2 * ((P.totalBudget : ℝ) * δ) < 1)
    (hpos : 0 < bmPrefixGoodProb P r.1 (Nat.le_of_lt r.2) E T_k)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P r.1 (Nat.le_of_lt r.2) E T_k q ≤
        δ * bmPrefixGoodProb P r.1 (Nat.le_of_lt r.2) E T_k)
    (vA : AliceRun P r.1 (Nat.le_of_lt r.2)) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.2
    let u := bobIndepWeight P r.1 hk E T_k
    let Eadj := fun (vA : AliceRun P r.1 hk) (vB : BobRun P r.1 hk) =>
      ¬ HasIntersection vA.queries vB.queries (roCacheDom E)
    let c := δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2
    (∑ q : Query, if q ∉ roCacheDom E then
      (roFirstQueryProb (P.aliceStep r vA.lastState (List.ofFn T_k)) q).toReal *
        (∑ vB, if q ∈ vB.queries ∧ Eadj vA vB then u vB else 0) else 0) ≤
    (P.stepBound r : ℝ) * (c * ∑ vB, if Eadj vA vB then u vB else 0) := by
  classical
  intro hk u Eadj c
  let w := aliceIndepWeight P r.1 hk E T_k
  have hpE := roAgreesCache_prob_toReal_pos E
  have hWE_pos : 0 < ∑ vA', ∑ vB, if Eadj vA' vB then w vA' * u vB else 0 := by
    rw [bmPrefixGoodProb_eq_graph P r.1 hk E T_k] at hpos
    exact pos_of_mul_pos_right hpos hpE.le
  have hfac_nn : 0 ≤ c * ∑ vB, if Eadj vA vB then u vB else 0 :=
    mul_nonneg (div_nonneg hδ (sq_nonneg _)) (Finset.sum_nonneg fun vB _ => by
      split_ifs <;> [exact bobIndepWeight_nonneg _ _ _ _ _ vB; exact le_rfl])
  calc _ ≤ ∑ q : Query, (roFirstQueryProb (P.aliceStep r vA.lastState (List.ofFn T_k)) q).toReal *
          (c * ∑ vB, if Eadj vA vB then u vB else 0) := Finset.sum_le_sum fun q _ => by
        by_cases hq : q ∈ roCacheDom E
        · simp [hq, mul_nonneg ENNReal.toReal_nonneg hfac_nn]
        · simp only [hq, not_false_eq_true, ↓reduceIte]
          have hS : (∑ vB, if q ∈ vB.queries then u vB * (∑ vA', if Eadj vA' vB then w vA' else 0)
              else 0) ≤ δ * (∑ vA', ∑ vB, if Eadj vA' vB then w vA' * u vB else 0) := by
            have hB := (bmGood_side_query_sums_le P r.1 hk E T_k q).2
            have h1 := hnoHeavy q hq; rw [bmPrefixGoodProb_eq_graph P r.1 hk E T_k] at h1
            exact le_of_mul_le_mul_left (by linarith) hpE
          exact mul_le_mul_of_nonneg_left (bmGraph_query_cond_right_le w u Eadj
            (aliceIndepWeight_nonneg _ _ _ _ _) (bobIndepWeight_nonneg _ _ _ _ _)
            ((P.totalBudget : ℝ) * δ) δ (mul_nonneg (Nat.cast_nonneg _) hδ) hη hδ hWE_pos
            (bmGood_nonAdj_alice_le P r.1 hk E T_k δ hδ hnoHeavy)
            (bmGood_nonAdj_bob_le P r.1 hk E T_k δ hδ hnoHeavy)
            (fun vB => q ∈ vB.queries) hS vA) ENNReal.toReal_nonneg
    _ = (∑ q : Query, (roFirstQueryProb (P.aliceStep r vA.lastState (List.ofFn T_k)) q).toReal) *
          (c * ∑ vB, if Eadj vA vB then u vB else 0) := (Finset.sum_mul _ _ _).symm
    _ ≤ (P.stepBound r : ℝ) * (c * ∑ vB, if Eadj vA vB then u vB else 0) :=
        mul_le_mul_of_nonneg_right
          (roFirstQueryProb_sum_toReal_le (P.aliceStep_bounded r _ _ hsp)) hfac_nn

/-- Per-fiber failure bound on a turn where Alice speaks (`P.speaker r = false`). -/
private theorem bmFailAt_fiber_alice_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (hsp : P.speaker r = false) (hb1 : P.stepBound r ≤ 1)
    (T_k : Fin r.1 → Msg) (E : ROCache Query Digest)
    (δ : ℝ) (hδ : 0 ≤ δ) (hη : 2 * ((P.totalBudget : ℝ) * δ) < 1)
    (hpos : 0 < bmPrefixGoodProb P r.1 (Nat.le_of_lt r.2) E T_k)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P r.1 (Nat.le_of_lt r.2) E T_k q ≤
        δ * bmPrefixGoodProb P r.1 (Nat.le_of_lt r.2) E T_k) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.2
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k ∧
        ¬ HasIntersection (truncateAliceRun hk x.2.2.1).queries
            (truncateBobRun hk x.2.2.2).queries (roCacheDom E) ∧
        (∃ q ∈ roLogQueries (x.2.2.1.log r).entries,
          q ∈ (truncateBobRun hk x.2.2.2).queries \ roCacheDom E) then
      (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) ≤
    (P.stepBound r : ℝ) * (δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2) *
      bmPrefixGoodProb P r.1 hk E T_k := by
  classical
  intro hk
  have hfib := fiber_hit_of_execPrefix_eq P r T_k E
    (fun vA vB => ∃ q ∈ roLogQueries (vA.log r).entries,
      q ∈ (truncateBobRun hk vB).queries \ roCacheDom E)
    (fun vA vB => ∑ q ∈ vB.queries \ roCacheDom E,
      (roFirstQueryProb (P.aliceStep r vA.lastState (List.ofFn T_k)) q).toReal)
    (fun H => (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by congr 1).trans
      (execPrefix_hit_alice_eq P r hsp hb1 H T_k E))
  have hrew := bmFailAt_alice_rew P r T_k E
  dsimp only at hfib hrew
  refine (le_of_eq ((Finset.sum_congr rfl fun _ _ => by congr 1).trans hfib)).trans ?_
  rw [bmPrefixGoodProb_eq_graph P r.1 hk E T_k, hrew]
  let pE := ((roUniformOracle Query Digest).toOuterMeasure {H | roAgreesCache H E}).toReal
  let w := aliceIndepWeight P r.1 hk E T_k
  let u := bobIndepWeight P r.1 hk E T_k
  let Eadj := fun (vA : AliceRun P r.1 hk) (vB : BobRun P r.1 hk) =>
    ¬ HasIntersection vA.queries vB.queries (roCacheDom E)
  let c := δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2
  rw [show (P.stepBound r : ℝ) * c * (pE * ∑ vA, ∑ vB, if Eadj vA vB then w vA * u vB else 0) =
      pE * ∑ vA, w vA * ((P.stepBound r : ℝ) * (c * ∑ vB, if Eadj vA vB then u vB else 0)) by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          split_ifs <;> ring]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun vA _ =>
    mul_le_mul_of_nonneg_left
      (bmFailAt_alice_query_sum_le P r hsp T_k E δ hδ hη hpos hnoHeavy vA)
      (aliceIndepWeight_nonneg _ _ _ _ _ vA)) (roAgreesCache_prob_toReal_pos E).le

/-- Inner query-sum bound for a fixed Bob prefix run `vB` on turn `r`. -/
private theorem bmFailAt_bob_query_sum_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (hsp : P.speaker r = true) (T_k : Fin r.1 → Msg) (E : ROCache Query Digest)
    (δ : ℝ) (hδ : 0 ≤ δ) (hη : 2 * ((P.totalBudget : ℝ) * δ) < 1)
    (hpos : 0 < bmPrefixGoodProb P r.1 (Nat.le_of_lt r.2) E T_k)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P r.1 (Nat.le_of_lt r.2) E T_k q ≤
        δ * bmPrefixGoodProb P r.1 (Nat.le_of_lt r.2) E T_k)
    (vB : BobRun P r.1 (Nat.le_of_lt r.2)) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.2
    let w := aliceIndepWeight P r.1 hk E T_k
    let Eadj := fun (vA : AliceRun P r.1 hk) (vB : BobRun P r.1 hk) =>
      ¬ HasIntersection vA.queries vB.queries (roCacheDom E)
    let c := δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2
    (∑ q : Query, if q ∉ roCacheDom E then
      (roFirstQueryProb (P.bobStep r vB.lastState (List.ofFn T_k)) q).toReal *
        (∑ vA, if q ∈ vA.queries ∧ Eadj vA vB then w vA else 0) else 0) ≤
    (P.stepBound r : ℝ) * (c * ∑ vA, if Eadj vA vB then w vA else 0) := by
  classical
  intro hk w Eadj c
  let u := bobIndepWeight P r.1 hk E T_k
  have hpE := roAgreesCache_prob_toReal_pos E
  have hWE_pos : 0 < ∑ vA, ∑ vB', if Eadj vA vB' then w vA * u vB' else 0 := by
    rw [bmPrefixGoodProb_eq_graph P r.1 hk E T_k] at hpos
    exact pos_of_mul_pos_right hpos hpE.le
  have hfac_nn : 0 ≤ c * ∑ vA, if Eadj vA vB then w vA else 0 :=
    mul_nonneg (div_nonneg hδ (sq_nonneg _)) (Finset.sum_nonneg fun vA _ => by
      split_ifs <;> [exact aliceIndepWeight_nonneg _ _ _ _ _ vA; exact le_rfl])
  calc _ ≤ ∑ q : Query, (roFirstQueryProb (P.bobStep r vB.lastState (List.ofFn T_k)) q).toReal *
          (c * ∑ vA, if Eadj vA vB then w vA else 0) := Finset.sum_le_sum fun q _ => by
        by_cases hq : q ∈ roCacheDom E
        · simp [hq, mul_nonneg ENNReal.toReal_nonneg hfac_nn]
        · simp only [hq, not_false_eq_true, ↓reduceIte]
          have hS : (∑ vA, if q ∈ vA.queries then w vA * (∑ vB', if Eadj vA vB' then u vB' else 0)
              else 0) ≤ δ * (∑ vA, ∑ vB', if Eadj vA vB' then w vA * u vB' else 0) := by
            have hA := (bmGood_side_query_sums_le P r.1 hk E T_k q).1
            have h1 := hnoHeavy q hq; rw [bmPrefixGoodProb_eq_graph P r.1 hk E T_k] at h1
            exact le_of_mul_le_mul_left (by linarith) hpE
          exact mul_le_mul_of_nonneg_left (bmGraph_query_cond_left_le w u Eadj
            (aliceIndepWeight_nonneg _ _ _ _ _) (bobIndepWeight_nonneg _ _ _ _ _)
            ((P.totalBudget : ℝ) * δ) δ (mul_nonneg (Nat.cast_nonneg _) hδ) hη hδ hWE_pos
            (bmGood_nonAdj_alice_le P r.1 hk E T_k δ hδ hnoHeavy)
            (bmGood_nonAdj_bob_le P r.1 hk E T_k δ hδ hnoHeavy)
            (fun vA => q ∈ vA.queries) hS vB) ENNReal.toReal_nonneg
    _ = (∑ q : Query, (roFirstQueryProb (P.bobStep r vB.lastState (List.ofFn T_k)) q).toReal) *
          (c * ∑ vA, if Eadj vA vB then w vA else 0) := (Finset.sum_mul _ _ _).symm
    _ ≤ (P.stepBound r : ℝ) * (c * ∑ vA, if Eadj vA vB then w vA else 0) :=
        mul_le_mul_of_nonneg_right
          (roFirstQueryProb_sum_toReal_le (P.bobStep_bounded r _ _ hsp)) hfac_nn

/-- Per-fiber failure bound on a turn where Bob speaks (`P.speaker r = true`). -/
private theorem bmFailAt_fiber_bob_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (hsp : P.speaker r = true) (hb1 : P.stepBound r ≤ 1)
    (T_k : Fin r.1 → Msg) (E : ROCache Query Digest)
    (δ : ℝ) (hδ : 0 ≤ δ) (hη : 2 * ((P.totalBudget : ℝ) * δ) < 1)
    (hpos : 0 < bmPrefixGoodProb P r.1 (Nat.le_of_lt r.2) E T_k)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P r.1 (Nat.le_of_lt r.2) E T_k q ≤
        δ * bmPrefixGoodProb P r.1 (Nat.le_of_lt r.2) E T_k) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.2
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k ∧
        ¬ HasIntersection (truncateAliceRun hk x.2.2.1).queries
            (truncateBobRun hk x.2.2.2).queries (roCacheDom E) ∧
        (∃ q ∈ roLogQueries (x.2.2.2.log r).entries,
          q ∈ (truncateAliceRun hk x.2.2.1).queries \ roCacheDom E) then
      (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) ≤
    (P.stepBound r : ℝ) * (δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2) *
      bmPrefixGoodProb P r.1 hk E T_k := by
  classical
  intro hk
  have hfib := fiber_hit_of_execPrefix_eq P r T_k E
    (fun vA vB => ∃ q ∈ roLogQueries (vB.log r).entries,
      q ∈ (truncateAliceRun hk vA).queries \ roCacheDom E)
    (fun vA vB => ∑ q ∈ vA.queries \ roCacheDom E,
      (roFirstQueryProb (P.bobStep r vB.lastState (List.ofFn T_k)) q).toReal)
    (fun H => (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by congr 1).trans
      (execPrefix_hit_bob_eq P r hsp hb1 H T_k E))
  have hrew := bmFailAt_bob_rew P r T_k E
  dsimp only at hfib hrew
  refine (le_of_eq ((Finset.sum_congr rfl fun _ _ => by congr 1).trans hfib)).trans ?_
  rw [bmPrefixGoodProb_eq_graph P r.1 hk E T_k, hrew]
  let pE := ((roUniformOracle Query Digest).toOuterMeasure {H | roAgreesCache H E}).toReal
  let w := aliceIndepWeight P r.1 hk E T_k
  let u := bobIndepWeight P r.1 hk E T_k
  let Eadj := fun (vA : AliceRun P r.1 hk) (vB : BobRun P r.1 hk) =>
    ¬ HasIntersection vA.queries vB.queries (roCacheDom E)
  let c := δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2
  rw [show (P.stepBound r : ℝ) * c * (pE * ∑ vA, ∑ vB, if Eadj vA vB then w vA * u vB else 0) =
      pE * ∑ vB, u vB * ((P.stepBound r : ℝ) * (c * ∑ vA, if Eadj vA vB then w vA else 0)) by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          split_ifs <;> ring]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun vB _ =>
    mul_le_mul_of_nonneg_left
      (bmFailAt_bob_query_sum_le P r hsp T_k E δ hδ hη hpos hnoHeavy vB)
      (bobIndepWeight_nonneg _ _ _ _ _ vB)) (roAgreesCache_prob_toReal_pos E).le

/-- Any turn-`r` failure indicator on fiber `(T_k, E)` is bounded above by `bmPrefixGoodProb`. -/
private theorem bmFailAt_fiber_le_goodProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (T_k : Fin r.1 → Msg) (E : ROCache Query Digest) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.2
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
      (fullPrefixLaw P P.rounds le_rfl x).toReal *
        (if ¬ HasIntersection (truncateAliceRun hk x.2.2.1).queries
            (truncateBobRun hk x.2.2.2).queries (roCacheDom E) ∧
          (if P.speaker r = false then
            ∃ q ∈ roLogQueries (x.2.2.1.log r).entries,
              q ∈ (truncateBobRun hk x.2.2.2).queries \ roCacheDom E
          else ∃ q ∈ roLogQueries (x.2.2.2.log r).entries,
              q ∈ (truncateAliceRun hk x.2.2.1).queries \ roCacheDom E) then 1 else 0) else 0) ≤
    bmPrefixGoodProb P r.1 hk E T_k := by
  classical
  intro hk
  unfold bmPrefixGoodProb
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hA : roAgreesCache x.1 E
  · by_cases hT : truncateTranscript hk x.2.1 = T_k
    · by_cases h3 : HasIntersection (truncateAliceRun hk x.2.2.1).queries
        (truncateBobRun hk x.2.2.2).queries (roCacheDom E)
      · simp [hA, hT, h3]
      · simp only [hA, hT, h3, not_false_eq_true, true_and, ↓reduceIte]
        have hle1 : ∀ (q : Prop) [Decidable q], (if q then (1 : ℝ) else 0) ≤ 1 := fun q _ => by
          by_cases h : q <;> simp [h]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hle1 _)
    · simp [hA, hT]
  · simp [hA]

/-- Valid-fiber bound for `bmHeavyQueryEve_failAt_le` on a nonempty prefix (`0 < r.1`). -/
private theorem bmFailAt_valid_fiber_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hsemi : P.IsSeminormal) (δ : ℝ) (hδ : 0 ≤ δ) (hη : 2 * ((P.totalBudget : ℝ) * δ) < 1)
    (r : Fin P.rounds) (hk0 : 0 < r.1) (T_k : Fin r.1 → Msg) (E : ROCache Query Digest)
    (hex : ∃ T, truncateTranscript (Nat.le_of_lt r.2) T = T_k ∧
      bmValid P δ T r.1 (Nat.le_of_lt r.2) E false) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.2
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
      (fullPrefixLaw P P.rounds le_rfl x).toReal *
        (if ¬ HasIntersection (truncateAliceRun hk x.2.2.1).queries
            (truncateBobRun hk x.2.2.2).queries (roCacheDom E) ∧
          (if P.speaker r = false then
            ∃ q ∈ roLogQueries (x.2.2.1.log r).entries,
              q ∈ (truncateBobRun hk x.2.2.2).queries \ roCacheDom E
          else ∃ q ∈ roLogQueries (x.2.2.2.log r).entries,
              q ∈ (truncateAliceRun hk x.2.2.1).queries \ roCacheDom E) then 1 else 0) else 0) ≤
    (P.stepBound r : ℝ) * (δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2) *
      realPrefixCacheProb P r.1 hk E T_k := by
  classical
  intro hk
  let c := (P.stepBound r : ℝ) * (δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2)
  have hc_nn : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hδ (sq_nonneg _))
  rcases hex with ⟨T, hT, hv⟩
  let H0 : Query → Digest := fun q => (E q).getD (Classical.choice inferInstance)
  have hst0 : bmPrefixState P δ H0 T r.1 hk = (E, false) :=
    (bmPrefixState_eq_iff P δ H0 T r.1 hk E false).mpr ⟨hv, fun q d hq => by simp [H0, hq]⟩
  have hnoHeavy : ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P r.1 hk E T_k q ≤ δ * bmPrefixGoodProb P r.1 hk E T_k := by
    have h := (bmPrefixState_not_ab_no_heavy P δ H0 T r.1 hk0 hk (by rw [hst0])).2
    simpa [hst0, hT] using h
  refine (?_ : _ ≤ c * bmPrefixGoodProb P r.1 hk E T_k).trans
    (mul_le_mul_of_nonneg_left (bmPrefixGoodProb_bounds P r.1 hk E T_k).2 hc_nn)
  by_cases hpos : 0 < bmPrefixGoodProb P r.1 hk E T_k
  · cases hsp : P.speaker r with
    | false =>
      refine (Finset.sum_congr rfl fun x _ => by
        by_cases hA : roAgreesCache x.1 E
        · by_cases hT : truncateTranscript hk x.2.1 = T_k
          · by_cases h3 : HasIntersection (truncateAliceRun hk x.2.2.1).queries
              (truncateBobRun hk x.2.2.2).queries (roCacheDom E) <;> simp [hA, hT, h3]
          · simp [hA, hT]
        · simp [hA]).le.trans
        (bmFailAt_fiber_alice_le P r hsp (hsemi r) T_k E δ hδ hη hpos hnoHeavy)
    | true =>
      refine (Finset.sum_congr rfl fun x _ => by
        by_cases hA : roAgreesCache x.1 E
        · by_cases hT : truncateTranscript hk x.2.1 = T_k
          · by_cases h3 : HasIntersection (truncateAliceRun hk x.2.2.1).queries
              (truncateBobRun hk x.2.2.2).queries (roCacheDom E) <;> simp [hA, hT, h3]
          · simp [hA, hT]
        · simp [hA]).le.trans
        (bmFailAt_fiber_bob_le P r hsp (hsemi r) T_k E δ hδ hη hpos hnoHeavy)
  · have hG0 : bmPrefixGoodProb P r.1 hk E T_k = 0 :=
      le_antisymm (not_lt.mp hpos) (bmPrefixGoodProb_bounds P r.1 hk E T_k).1
    rw [hG0, mul_zero]; exact (bmFailAt_fiber_le_goodProb P r T_k E).trans hG0.le

/-- Valid prefix-`k` fiber probabilities `realPrefixCacheProb` sum to `1`. -/
private theorem bmValid_prefix_prob_sum_eq_one (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ) (hk : k ≤ P.rounds) :
    open scoped Classical in
    (∑ T_k : Fin k → Msg, ∑ E : ROCache Query Digest, ∑ ab : Bool,
      if ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T k hk E ab then
        realPrefixCacheProb P k hk E T_k else 0) = 1 := by
  classical
  let μ := fullPrefixLaw P P.rounds le_rfl
  have hp := bmPrefix_fiber_partition P δ k hk (fun _ _ _ _ _ _ => (1 : ℝ))
  dsimp only at hp
  have h1 : (∑ x, (μ x).toReal * (1 : ℝ)) = 1 := by
    simp only [mul_one, ← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
      show (∑ x, μ x) = 1 from by simpa [tsum_fintype] using μ.tsum_coe, ENNReal.toReal_one]
  rw [← h1, hp]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by
      split_ifs
      · unfold realPrefixCacheProb; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      · rfl

/-- Weighted sum of valid prefix-`k` fiber probabilities equals the scalar factor `c`. -/
private theorem bmValid_prefix_const_prob_sum (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ c : ℝ) (k : ℕ) (hk : k ≤ P.rounds) :
    open scoped Classical in
    (∑ T_k : Fin k → Msg, ∑ E : ROCache Query Digest, ∑ ab : Bool,
      if ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T k hk E ab then
        c * realPrefixCacheProb P k hk E T_k else 0) = c := by
  classical
  have hpull : ∀ T_k E ab,
      (if ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T k hk E ab then
        c * realPrefixCacheProb P k hk E T_k else 0) =
      c * (if ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T k hk E ab then
        realPrefixCacheProb P k hk E T_k else 0) := fun _ _ _ => by split_ifs <;> ring
  simp_rw [hpull, ← Finset.mul_sum]
  rw [bmValid_prefix_prob_sum_eq_one P δ k hk, mul_one]

/-- Failure cannot occur on turn `0` because prior query sets are empty. -/
private theorem not_bmFailAt_of_turn_zero (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (r : Fin P.rounds) (hr0 : r.1 = 0)
    (x : (Query → Digest) × (Fin P.rounds → Msg) ×
      AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl) :
    ¬ BMFailAt P δ r x := by
  intro hf
  have hA0 : (truncateAliceRun (Nat.le_of_lt r.2) x.2.2.1).queries = ∅ := by
    cases r with | mk rv hr =>
      dsimp only at hr0; subst hr0; exact truncateAliceRun_queries_zero _ _
  have hB0 : (truncateBobRun (Nat.le_of_lt r.2) x.2.2.2).queries = ∅ := by
    cases r with | mk rv hr =>
      dsimp only at hr0; subst hr0; exact truncateBobRun_queries_zero _ _
  rcases hf with ⟨_, _, hhit⟩
  cases hsp : P.speaker r <;> simp [hsp, hA0, hB0] at hhit

/-- **Per-Turn Failure Bound**: on any turn `r` of a seminormal protocol,
`Pr[BMFailAt P δ r] ≤ P.stepBound r * (δ / (1 - 2 * η) ^ 2)`. -/
theorem bmHeavyQueryEve_failAt_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hsemi : P.IsSeminormal) (δ : ℝ) (hδ : 0 ≤ δ) (hη : 2 * ((P.totalBudget : ℝ) * δ) < 1)
    (r : Fin P.rounds) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, if BMFailAt P δ r x then (μ x).toReal else 0) ≤
      (P.stepBound r : ℝ) * (δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2) := by
  classical
  intro μ
  let c := (P.stepBound r : ℝ) * (δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2)
  have hc_nn : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hδ (sq_nonneg _))
  by_cases hr0 : r.1 = 0
  · simp only [not_bmFailAt_of_turn_zero P δ r hr0, ↓reduceIte, Finset.sum_const_zero]; exact hc_nn
  · have hk0 : 0 < r.1 := Nat.pos_of_ne_zero hr0
    let hk := Nat.le_of_lt r.2
    have hL : (∑ x, if BMFailAt P δ r x then (μ x).toReal else 0) =
        ∑ x, (fullPrefixLaw P P.rounds le_rfl x).toReal *
          if (bmPrefixState P δ x.1 x.2.1 r.1 hk).2 = false ∧
            ¬ HasIntersection (truncateAliceRun hk x.2.2.1).queries
                (truncateBobRun hk x.2.2.2).queries
                (roCacheDom (bmPrefixState P δ x.1 x.2.1 r.1 hk).1) ∧
            (if P.speaker r = false then
              ∃ q ∈ roLogQueries (x.2.2.1.log r).entries,
                q ∈ (truncateBobRun hk x.2.2.2).queries \
                  roCacheDom (bmPrefixState P δ x.1 x.2.1 r.1 hk).1
            else ∃ q ∈ roLogQueries (x.2.2.2.log r).entries,
                q ∈ (truncateAliceRun hk x.2.2.1).queries \
                  roCacheDom (bmPrefixState P δ x.1 x.2.1 r.1 hk).1)
          then 1 else 0 := Finset.sum_congr rfl fun x _ => by unfold BMFailAt; split_ifs <;> ring
    have hpL := bmPrefix_fiber_partition P δ r.1 hk (fun _ _ E ab vA vB =>
      if ab = false ∧ ¬ HasIntersection (truncateAliceRun hk vA).queries
          (truncateBobRun hk vB).queries (roCacheDom E) ∧
        (if P.speaker r = false then
          ∃ q ∈ roLogQueries (vA.log r).entries, q ∈ (truncateBobRun hk vB).queries \ roCacheDom E
        else ∃ q ∈ roLogQueries (vB.log r).entries,
          q ∈ (truncateAliceRun hk vA).queries \ roCacheDom E) then 1 else 0)
    dsimp only at hpL
    rw [hL, hpL]
    refine (Finset.sum_le_sum fun T_k _ => Finset.sum_le_sum fun E _ =>
      Finset.sum_le_sum fun ab _ => ?_).trans_eq (bmValid_prefix_const_prob_sum P δ c r.1 hk)
    by_cases hex : ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T r.1 hk E ab
    · simp only [hex, ↓reduceIte]
      cases ab with
      | true =>
        simp only [Bool.true_eq_false, false_and, ↓reduceIte, mul_zero, ite_self,
          Finset.sum_const_zero]
        exact mul_nonneg hc_nn ((bmPrefixGoodProb_bounds P r.1 hk E T_k).1.trans
          (bmPrefixGoodProb_bounds P r.1 hk E T_k).2)
      | false =>
        exact (le_of_eq (Finset.sum_congr rfl fun _ _ => by simp)).trans
          (bmFailAt_valid_fiber_le P hsemi δ hδ hη r hk0 T_k E hex)
    · simp [hex]

/-- **Total Failure Bound**: for any seminormal protocol `P`,
`Pr[BMFail P δ] ≤ (P.totalBudget * δ) / (1 - 2 * P.totalBudget * δ) ^ 2`. -/
theorem bmHeavyQueryEve_fail_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hsemi : P.IsSeminormal) (δ : ℝ) (hδ : 0 ≤ δ) (hη : 2 * ((P.totalBudget : ℝ) * δ) < 1) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, if BMFail P δ x then (μ x).toReal else 0) ≤
      ((P.totalBudget : ℝ) * δ) / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2 := by
  classical
  intro μ
  have hunion : (∑ x, if BMFail P δ x then (μ x).toReal else 0) ≤
      ∑ r : Fin P.rounds, ∑ x, if BMFailAt P δ r x then (μ x).toReal else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hf : BMFail P δ x
    · simp only [hf, ↓reduceIte]
      rcases hf with ⟨r, _, hfr⟩
      simpa [hfr] using Finset.single_le_sum
        (f := fun r : Fin P.rounds => if BMFailAt P δ r x then (μ x).toReal else 0)
        (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) (mem_univ r)
    · simp only [hf, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  calc _ ≤ ∑ r : Fin P.rounds,
            (P.stepBound r : ℝ) * (δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2) :=
          hunion.trans (Finset.sum_le_sum fun r _ => bmHeavyQueryEve_failAt_le P hsemi δ hδ hη r)
    _ = (∑ r : Fin P.rounds, (P.stepBound r : ℝ)) *
          (δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2) := (Finset.sum_mul _ _ _).symm
    _ = ((P.totalBudget : ℝ) * δ) / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2 := by
          rw [show (∑ r : Fin P.rounds, (P.stepBound r : ℝ)) = (P.totalBudget : ℝ) from by
            rw [totalBudget]; exact_mod_cast rfl, mul_div_assoc]

end ROMKeyAgreement

end PaperLib.InformationTheory.Cryptography.KeyExchange
