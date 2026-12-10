module

public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.BMTruncated

import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith

/-!
# Barak–Mahmoody Failure Events and Stopping-Time Abort Bound

This module defines the turn-by-turn failure events `BMFailAt`, `BMFailPrefix`, and `BMFail` for
`bmHeavyQueryEve` and proves the two structural lemmas of Barak–Mahmoody '09:

1. **Miracle Lemma 1 (`not_good_imp_bmFailPrefix`)**: if Eve has not aborted before turn `k` and an
   intersection outside a cache `E` containing all prior Eve caches exists by turn `k`, then
   `BMFailPrefix P δ k` holds.
2. **Miracle Lemma 2 (`bmHeavyQueryEve_abort_le`)**: at every prefix `k ≤ P.rounds`,
   `(1 / 2) * Pr[ab_k = true] ≤ Pr[BMFailPrefix P δ k ∧ ab_k = true]`.

## References

- R. Impagliazzo and S. Rudich, *Limits on the provable consequences of one-way permutations*,
  STOC 1989, pp. 44–61, doi:10.1145/73007.73012, OpenAlex:W2004881597.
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

/-! ### Prefix Query Decomposition and Failure Events -/

/-- Zero-turn truncated Alice queries are empty. -/
theorem truncateAliceRun_queries_zero {P : ROMKeyAgreement Query Digest Msg Key}
    [DecidableEq Query] (hk : 0 ≤ P.rounds) (vA : AliceRun P P.rounds le_rfl) :
    (truncateAliceRun hk vA).queries = ∅ := by
  simp [truncateAliceRun, AliceRun.queries, AliceRun.allLog, roLogQueries]

/-- Zero-turn truncated Bob queries are empty. -/
theorem truncateBobRun_queries_zero {P : ROMKeyAgreement Query Digest Msg Key}
    [DecidableEq Query] (hk : 0 ≤ P.rounds) (vB : BobRun P P.rounds le_rfl) :
    (truncateBobRun hk vB).queries = ∅ := by
  simp [truncateBobRun, BobRun.queries, BobRun.allLog, roLogQueries]

/-- One-turn step decomposition of truncated Alice queries. -/
theorem truncateAliceRun_queries_succ {P : ROMKeyAgreement Query Digest Msg Key}
    [DecidableEq Query] {k : ℕ} (hk : k + 1 ≤ P.rounds) (vA : AliceRun P P.rounds le_rfl) :
    (truncateAliceRun hk vA).queries =
      (truncateAliceRun (Nat.le_of_succ_le hk) vA).queries ∪
        roLogQueries (vA.log ⟨k, hk⟩).entries := by
  ext q
  simp only [AliceRun.queries, AliceRun.allLog, truncateAliceRun, roLogQueries, mem_union,
    List.mem_toFinset, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨e, ⟨r, he⟩, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) r he
    · intro he'; exact Or.inr ⟨e, he', rfl⟩
    · intro he'; exact Or.inl ⟨e, ⟨j, he'⟩, rfl⟩
  · rintro (⟨e, ⟨j, he⟩, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨e, ⟨j.castSucc, he⟩, rfl⟩
    · exact ⟨e, ⟨Fin.last k, he⟩, rfl⟩

/-- One-turn step decomposition of truncated Bob queries. -/
theorem truncateBobRun_queries_succ {P : ROMKeyAgreement Query Digest Msg Key}
    [DecidableEq Query] {k : ℕ} (hk : k + 1 ≤ P.rounds) (vB : BobRun P P.rounds le_rfl) :
    (truncateBobRun hk vB).queries =
      (truncateBobRun (Nat.le_of_succ_le hk) vB).queries ∪
        roLogQueries (vB.log ⟨k, hk⟩).entries := by
  ext q
  simp only [BobRun.queries, BobRun.allLog, truncateBobRun, roLogQueries, mem_union,
    List.mem_toFinset, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨e, ⟨r, he⟩, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) r he
    · intro he'; exact Or.inr ⟨e, he', rfl⟩
    · intro he'; exact Or.inl ⟨e, ⟨j, he'⟩, rfl⟩
  · rintro (⟨e, ⟨j, he⟩, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨e, ⟨j.castSucc, he⟩, rfl⟩
    · exact ⟨e, ⟨Fin.last k, he⟩, rfl⟩

/-- On Alice's turn, Bob's query log is empty. -/
private theorem idle_log_empty_bob {P : ROMKeyAgreement Query Digest Msg Key}
    [DecidableEq Query] (r : Fin P.rounds) (hsp : P.speaker r = false)
    (vB : BobRun P P.rounds le_rfl) : roLogQueries (vB.log r).entries = ∅ := by
  have hlen : (vB.log r).entries.length ≤ 0 := by
    simpa [bobTurnBound, hsp] using (vB.log r).length_le
  simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen), roLogQueries]

/-- On Bob's turn, Alice's query log is empty. -/
private theorem idle_log_empty_alice {P : ROMKeyAgreement Query Digest Msg Key}
    [DecidableEq Query] (r : Fin P.rounds) (hsp : P.speaker r = true)
    (vA : AliceRun P P.rounds le_rfl) : roLogQueries (vA.log r).entries = ∅ := by
  have hlen : (vA.log r).entries.length ≤ 0 := by
    simpa [aliceTurnBound, hsp] using (vA.log r).length_le
  simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen), roLogQueries]

/-- Turn-`r` failure event for `bmHeavyQueryEve`: before turn `r`, Eve has not aborted and no
intersection exists outside `E_r`, yet the turn-`r` speaker queries some `q` previously queried
by the other party outside `E_r`. -/
@[expose] def BMFailAt (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (r : Fin P.rounds)
    (x : (Query → Digest) × (Fin P.rounds → Msg) ×
      AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl) : Prop :=
  let st := bmPrefixState P δ x.1 x.2.1 r.1 (Nat.le_of_lt r.2)
  let vA := truncateAliceRun (Nat.le_of_lt r.2) x.2.2.1
  let vB := truncateBobRun (Nat.le_of_lt r.2) x.2.2.2
  st.2 = false ∧ ¬ HasIntersection vA.queries vB.queries (roCacheDom st.1) ∧
    if P.speaker r = false then
      ∃ q ∈ roLogQueries (x.2.2.1.log r).entries, q ∈ vB.queries \ roCacheDom st.1
    else
      ∃ q ∈ roLogQueries (x.2.2.2.log r).entries, q ∈ vA.queries \ roCacheDom st.1

/-- Failure occurs at some turn strictly before `k`. -/
@[expose] def BMFailPrefix (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ)
    (x : (Query → Digest) × (Fin P.rounds → Msg) ×
      AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl) : Prop :=
  ∃ r : Fin P.rounds, r.1 < k ∧ BMFailAt P δ r x

/-- Overall failure event: some turn `r` triggers `BMFailAt`. -/
@[expose] def BMFail (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ)
    (x : (Query → Digest) × (Fin P.rounds → Msg) ×
      AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl) : Prop :=
  BMFailPrefix P δ P.rounds x

/-- **Miracle Lemma 1**: if Eve has not aborted before turn `k`, all earlier caches are contained
in `E`, and an intersection outside `E` exists by turn `k`, then `BMFailPrefix P δ k x` holds. -/
theorem not_good_imp_bmFailPrefix (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (x : (Query → Digest) × (Fin P.rounds → Msg) ×
      AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl)
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest)
    (hnotAb : ∀ j (hj : j < k),
      (bmPrefixState P δ x.1 x.2.1 j (le_trans (Nat.le_of_lt hj) hk)).2 = false)
    (hdom : ∀ j (hj : j < k),
      roCacheDom (bmPrefixState P δ x.1 x.2.1 j (le_trans (Nat.le_of_lt hj) hk)).1 ⊆
        roCacheDom E)
    (hinter : HasIntersection (truncateAliceRun hk x.2.2.1).queries
      (truncateBobRun hk x.2.2.2).queries (roCacheDom E)) :
    BMFailPrefix P δ k x := by
  induction k generalizing E with
  | zero =>
    rcases hinter with ⟨q, hqA, _, _⟩
    rw [truncateAliceRun_queries_zero] at hqA; exact absurd hqA (notMem_empty q)
  | succ m ih =>
    let r : Fin P.rounds := ⟨m, hk⟩
    let st := bmPrefixState P δ x.1 x.2.1 m (Nat.le_of_succ_le hk)
    by_cases hprev : HasIntersection (truncateAliceRun (Nat.le_of_succ_le hk) x.2.2.1).queries
        (truncateBobRun (Nat.le_of_succ_le hk) x.2.2.2).queries (roCacheDom st.1)
    · rcases ih (Nat.le_of_succ_le hk) st.1 (fun j hj => hnotAb j (Nat.lt_succ_of_lt hj))
        (fun j hj => bmPrefixState_dom_mono P δ x.1 x.2.1 (Nat.le_of_lt hj) (Nat.le_of_succ_le hk))
        hprev with ⟨r', hr', hf⟩
      exact ⟨r', Nat.lt_succ_of_lt hr', hf⟩
    · refine ⟨r, Nat.lt_succ_self m, hnotAb m (Nat.lt_succ_self m), hprev, ?_⟩
      rcases hinter with ⟨q, hqA, hqB, hqE⟩
      have hqSt : q ∉ roCacheDom st.1 := fun h => hqE (hdom m (Nat.lt_succ_self m) h)
      rw [truncateAliceRun_queries_succ hk] at hqA
      rw [truncateBobRun_queries_succ hk] at hqB
      cases hsp : P.speaker r with
      | false =>
        simp only [↓reduceIte]
        rw [idle_log_empty_bob r hsp, union_empty] at hqB
        rcases mem_union.mp hqA with hAold | hAnew
        · exact absurd ⟨q, hAold, hqB, hqSt⟩ hprev
        · exact ⟨q, hAnew, mem_sdiff.mpr ⟨hqB, hqSt⟩⟩
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte]
        rw [idle_log_empty_alice r hsp, union_empty] at hqA
        rcases mem_union.mp hqB with hBold | hBnew
        · exact absurd ⟨q, hqA, hBold, hqSt⟩ hprev
        · exact ⟨q, hBnew, mem_sdiff.mpr ⟨hqA, hqSt⟩⟩

/-! ### Stopping-Time Bound on Abort Probability (`bmHeavyQueryEve_abort_le`) -/

/-- Extension-restricted single-phase IR stopping-time lemma. -/
private theorem eveStopPhaseLoop_stopping_and_le_of_ext (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (Bad : (Query → Digest) × (Fin P.rounds → Msg) ×
      AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl → Prop)
    (stop : ROCache Query Digest → Bool)
    (pick : ROCache Query Digest → Option Query) (lam : ℝ)
    (fuel : ℕ) (E0 : ROCache Query Digest)
    (hstop : ∀ E, (∀ q d, E0 q = some d → E q = some d) → stop E = true →
      lam * realPrefixCacheProb P k hk E T_k ≤
        open scoped Classical in
        ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k ∧ Bad x then
          (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    lam * (∑ x, if roAgreesCache x.1 E0 ∧ truncateTranscript hk x.2.1 = T_k ∧
        (eveStopPhaseLoop stop pick x.1 fuel E0).2 = true then (μ x).toReal else 0) ≤
      ∑ x, if roAgreesCache x.1 E0 ∧ truncateTranscript hk x.2.1 = T_k ∧
        (Bad x ∧ (eveStopPhaseLoop stop pick x.1 fuel E0).2 = true) then
        (μ x).toReal else 0 := by
  classical
  intro μ
  induction fuel generalizing E0 with
  | zero =>
    simp only [eveStopPhaseLoop]
    by_cases hs : stop E0 = true
    · simpa [hs, realPrefixCacheProb] using hstop E0 (fun _ _ h => h) hs
    · simp [hs]
  | succ fuel ih =>
    simp only [eveStopPhaseLoop]
    by_cases hs : stop E0 = true
    · simpa [hs, realPrefixCacheProb] using hstop E0 (fun _ _ h => h) hs
    · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte]
      cases pick E0 with
      | none => simp
      | some q =>
        by_cases hq : E0 q = none
        · simp only [hq, ↓reduceIte]
          have hL1 := fullPrefix_fiber_split_query_and P k hk T_k E0 q hq
            (fun E x => (eveStopPhaseLoop stop pick x.1 fuel E).2 = true) (fun x => (μ x).toReal)
          have hR1 := fullPrefix_fiber_split_query_and P k hk T_k E0 q hq
            (fun E x => Bad x ∧ (eveStopPhaseLoop stop pick x.1 fuel E).2 = true)
            (fun x => (μ x).toReal)
          rw [(Finset.sum_congr rfl fun _ _ => by congr 1).trans hL1,
            (Finset.sum_congr rfl fun _ _ => by congr 1).trans hR1, Finset.mul_sum]
          refine Finset.sum_le_sum fun d _ => ?_
          have hstop1 : ∀ E, (∀ y d', Function.update E0 q (some d) y = some d' → E y = some d') →
              stop E = true → lam * realPrefixCacheProb P k hk E T_k ≤
                ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k ∧ Bad x then
                  (μ x).toReal else 0 := fun E hE hsE => hstop E (fun y d' hy => by
            have hne : y ≠ q := fun heq => by rw [heq, hq] at hy; cases hy
            exact hE y d' (by simp [Function.update_of_ne hne, hy])) hsE
          exact (le_of_eq (congrArg (lam * ·) (Finset.sum_congr rfl fun _ _ => by congr 1))).trans
            ((ih (Function.update E0 q (some d)) hstop1).trans
              (le_of_eq (Finset.sum_congr rfl fun _ _ => by congr 1)))
        · simp [hq]

/-- Stopping condition (`bmStop = true`) on an extension `E` of a valid non-aborted `(T_k, E_k)`
fiber implies `BMFailPrefix (k + 1)` has conditional probability at least `1 / 2`. -/
private theorem bmStop_true_imp_fail_ge_half (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ) (hk : k + 1 ≤ P.rounds) (T_k : Fin k → Msg) (E_k : ROCache Query Digest)
    (hex : ∃ T, truncateTranscript (Nat.le_of_succ_le hk) T = T_k ∧
      bmValid P δ T k (Nat.le_of_succ_le hk) E_k false)
    (m : Msg) (E : ROCache Query Digest) (hExt : ∀ q d, E_k q = some d → E q = some d)
    (hs : bmStop P ⟨k, hk⟩ (Fin.snoc T_k m) E = true) :
    open scoped Classical in
    (1 / 2 : ℝ) * realPrefixCacheProb P (k + 1) hk E (Fin.snoc T_k m) ≤
      ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = Fin.snoc T_k m ∧
          BMFailPrefix P δ (k + 1) x then (fullPrefixLaw P P.rounds le_rfl x).toReal else 0 := by
  classical
  have hlt : bmPrefixGoodProb P (k + 1) hk E (Fin.snoc T_k m) <
      (1 / 2 : ℝ) * realPrefixCacheProb P (k + 1) hk E (Fin.snoc T_k m) := by
    unfold bmStop at hs; simpa [decide_eq_true_eq] using hs
  have hsplit : realPrefixCacheProb P (k + 1) hk E (Fin.snoc T_k m) =
      bmPrefixGoodProb P (k + 1) hk E (Fin.snoc T_k m) +
      ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = Fin.snoc T_k m ∧
          HasIntersection (truncateAliceRun hk x.2.2.1).queries
            (truncateBobRun hk x.2.2.2).queries (roCacheDom E) then
        (fullPrefixLaw P P.rounds le_rfl x).toReal else 0 := by
    unfold realPrefixCacheProb bmPrefixGoodProb
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by
      by_cases h1 : roAgreesCache x.1 E <;>
        by_cases h2 : truncateTranscript hk x.2.1 = Fin.snoc T_k m <;>
        by_cases h3 : HasIntersection (truncateAliceRun hk x.2.2.1).queries
          (truncateBobRun hk x.2.2.2).queries (roCacheDom E) <;> simp [h1, h2, h3]
  have hbad : (1 / 2 : ℝ) * realPrefixCacheProb P (k + 1) hk E (Fin.snoc T_k m) ≤
      ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = Fin.snoc T_k m ∧
          HasIntersection (truncateAliceRun hk x.2.2.1).queries
            (truncateBobRun hk x.2.2.2).queries (roCacheDom E) then
        (fullPrefixLaw P P.rounds le_rfl x).toReal else 0 := by linarith
  refine hbad.trans (Finset.sum_le_sum fun x _ => ?_)
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2; refine ⟨h1.1, h1.2.1, ?_⟩
    have hTxk : truncateTranscript (Nat.le_of_succ_le hk) x.2.1 = T_k := funext fun i => by
      simpa [truncateTranscript, Fin.snoc_castSucc] using congrFun h1.2.1 i.castSucc
    rcases hex with ⟨T, hT, hv⟩
    have hst : bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk) = (E_k, false) :=
      (bmPrefixState_eq_iff P δ x.1 x.2.1 k (Nat.le_of_succ_le hk) E_k false).mpr
        ⟨(bmValid_congr_prefix P δ T x.2.1 k (Nat.le_of_succ_le hk) E_k false
          (hT.trans hTxk.symm)).mp hv, fun q d hq => h1.1 q d (hExt q d hq)⟩
    refine not_good_imp_bmFailPrefix P δ x (k + 1) hk E (fun j hj => ?_) (fun j hj => ?_) h1.2.2
    · by_contra hne
      have htr := bmPrefixState_ab_mono P δ x.1 x.2.1 (Nat.le_of_lt_succ hj) (Nat.le_of_succ_le hk)
        (Bool.eq_true_of_not_eq_false hne)
      rw [hst] at htr; cases htr
    · refine (bmPrefixState_dom_mono P δ x.1 x.2.1 (Nat.le_of_lt_succ hj)
        (Nat.le_of_succ_le hk)).trans ?_
      rw [hst]; intro q hq
      simp only [roCacheDom, mem_filter, mem_univ, true_and, Option.isSome_iff_exists] at hq ⊢
      rcases hq with ⟨d, hd⟩; exact ⟨d, hExt q d hd⟩
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Per-fiber fresh-abort inequality for `bmHeavyQueryEve_abort_fresh_step`. -/
private theorem bmHeavyQueryEve_abort_fiber (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ) (hk : k + 1 ≤ P.rounds) (T_k : Fin k → Msg) (E_k : ROCache Query Digest)
    (hex : ∃ T, truncateTranscript (Nat.le_of_succ_le hk) T = T_k ∧
      bmValid P δ T k (Nat.le_of_succ_le hk) E_k false) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (1 / 2 : ℝ) * (∑ x, if roAgreesCache x.1 E_k ∧
        truncateTranscript (Nat.le_of_succ_le hk) x.2.1 = T_k then
        (μ x).toReal * (if (eveStopPhaseLoop (bmStop P ⟨k, hk⟩ (truncateTranscript hk x.2.1))
          (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk x.2.1)) x.1 (Fintype.card Query) E_k).2 = true
          then 1 else 0) else 0) ≤
      ∑ x, if roAgreesCache x.1 E_k ∧ truncateTranscript (Nat.le_of_succ_le hk) x.2.1 = T_k then
        (μ x).toReal * (if BMFailPrefix P δ (k + 1) x ∧
          (eveStopPhaseLoop (bmStop P ⟨k, hk⟩ (truncateTranscript hk x.2.1))
            (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk x.2.1)) x.1 (Fintype.card Query) E_k).2 =
            true then 1 else 0) else 0 := by
  classical
  intro μ
  rw [bmPrefix_split_next_msg P k hk E_k T_k, bmPrefix_split_next_msg P k hk E_k T_k,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have hst := eveStopPhaseLoop_stopping_and_le_of_ext P (k + 1) hk (Fin.snoc T_k m)
    (BMFailPrefix P δ (k + 1)) (bmStop P ⟨k, hk⟩ (Fin.snoc T_k m))
    (bmPick P δ ⟨k, hk⟩ (Fin.snoc T_k m)) (1 / 2) (Fintype.card Query) E_k
    (fun E hExt hs => bmStop_true_imp_fail_ge_half P δ k hk T_k E_k hex m E hExt hs)
  dsimp only at hst
  refine (le_of_eq (congrArg _ (Finset.sum_congr rfl fun x _ => ?_))).trans
    (hst.trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)))
  · by_cases h1 : roAgreesCache x.1 E_k ∧ truncateTranscript hk x.2.1 = Fin.snoc T_k m
    · simp [h1, μ]
    · have h1' : ¬ (roAgreesCache x.1 E_k ∧ truncateTranscript hk x.2.1 = Fin.snoc T_k m ∧
          (eveStopPhaseLoop (bmStop P ⟨k, hk⟩ (Fin.snoc T_k m))
            (bmPick P δ ⟨k, hk⟩ (Fin.snoc T_k m)) x.1 (Fintype.card Query) E_k).2 = true) :=
        fun h => h1 ⟨h.1, h.2.1⟩
      simp [h1, h1']
  · by_cases h1 : roAgreesCache x.1 E_k ∧ truncateTranscript hk x.2.1 = Fin.snoc T_k m
    · simp [h1, μ]
    · have h1' : ¬ (roAgreesCache x.1 E_k ∧ truncateTranscript hk x.2.1 = Fin.snoc T_k m ∧
          BMFailPrefix P δ (k + 1) x ∧ (eveStopPhaseLoop (bmStop P ⟨k, hk⟩ (Fin.snoc T_k m))
            (bmPick P δ ⟨k, hk⟩ (Fin.snoc T_k m)) x.1 (Fintype.card Query) E_k).2 = true) :=
        fun h => h1 ⟨h.1, h.2.1⟩
      simp [h1, h1']

/-- Fresh-abort step `(ab_k = false ∧ ab_{k+1} = true)` for `bmHeavyQueryEve_abort_le`. -/
private theorem bmHeavyQueryEve_abort_fresh_step (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ) (hk : k + 1 ≤ P.rounds) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (1 / 2 : ℝ) * (∑ x, if (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).2 = false ∧
        (bmPrefixState P δ x.1 x.2.1 (k + 1) hk).2 = true then (μ x).toReal else 0) ≤
      ∑ x, if BMFailPrefix P δ (k + 1) x ∧
          (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).2 = false ∧
          (bmPrefixState P δ x.1 x.2.1 (k + 1) hk).2 = true then (μ x).toReal else 0 := by
  classical
  intro μ
  have hL : (∑ x, if (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).2 = false ∧
        (bmPrefixState P δ x.1 x.2.1 (k + 1) hk).2 = true then (μ x).toReal else 0) =
      ∑ x, (fullPrefixLaw P P.rounds le_rfl x).toReal *
        if (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).2 = false ∧
          (eveStopPhaseLoop (bmStop P ⟨k, hk⟩ (truncateTranscript hk x.2.1))
            (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk x.2.1)) x.1 (Fintype.card Query)
            (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).1).2 = true then 1 else 0 :=
    Finset.sum_congr rfl fun x _ => by
      cases hab : (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).2 <;>
        simp [bmPrefixState, hab, μ]
  have hR : (∑ x, if BMFailPrefix P δ (k + 1) x ∧
          (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).2 = false ∧
          (bmPrefixState P δ x.1 x.2.1 (k + 1) hk).2 = true then (μ x).toReal else 0) =
      ∑ x, (fullPrefixLaw P P.rounds le_rfl x).toReal * if BMFailPrefix P δ (k + 1) x ∧
          (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).2 = false ∧
          (eveStopPhaseLoop (bmStop P ⟨k, hk⟩ (truncateTranscript hk x.2.1))
            (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk x.2.1)) x.1 (Fintype.card Query)
            (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).1).2 = true then 1 else 0 :=
    Finset.sum_congr rfl fun x _ => by
      cases hab : (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).2 <;>
        simp [bmPrefixState, hab, μ]
  have hpL := bmPrefix_fiber_partition P δ k (Nat.le_of_succ_le hk)
    (fun H T E ab _ _ => if ab = false ∧
      (eveStopPhaseLoop (bmStop P ⟨k, hk⟩ (truncateTranscript hk T))
        (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk T)) H (Fintype.card Query) E).2 = true
      then 1 else 0)
  have hpR := bmPrefix_fiber_partition P δ k (Nat.le_of_succ_le hk)
    (fun H T E ab vA vB => if BMFailPrefix P δ (k + 1) (H, T, vA, vB) ∧ ab = false ∧
      (eveStopPhaseLoop (bmStop P ⟨k, hk⟩ (truncateTranscript hk T))
        (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk T)) H (Fintype.card Query) E).2 = true
      then 1 else 0)
  dsimp only at hpL hpR
  rw [hL, hR, hpL, hpR, Finset.mul_sum]
  refine Finset.sum_le_sum fun T_k _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun E_k _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ab _ => ?_
  by_cases hex : ∃ T, truncateTranscript (Nat.le_of_succ_le hk) T = T_k ∧
      bmValid P δ T k (Nat.le_of_succ_le hk) E_k ab
  · simp only [hex, ↓reduceIte]
    cases ab with
    | true => simp
    | false =>
      have hf := bmHeavyQueryEve_abort_fiber P δ k hk T_k E_k hex
      dsimp only at hf
      exact (le_of_eq (congrArg _ (Finset.sum_congr rfl fun _ _ => by simp))).trans
        (hf.trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by simp)))
  · simp [hex]

/-- **Miracle Lemma 2**: at every prefix `k ≤ P.rounds`,
`(1 / 2) * Pr[ab_k = true] ≤ Pr[BMFailPrefix k ∧ ab_k = true]`. -/
theorem bmHeavyQueryEve_abort_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ) (hk : k ≤ P.rounds) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (1 / 2 : ℝ) * (∑ x, if (bmPrefixState P δ x.1 x.2.1 k hk).2 = true then (μ x).toReal else 0) ≤
      ∑ x, if BMFailPrefix P δ k x ∧ (bmPrefixState P δ x.1 x.2.1 k hk).2 = true then
        (μ x).toReal else 0 := by
  classical
  intro μ
  induction k with
  | zero => simp [bmPrefixState]
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    have hfresh := bmHeavyQueryEve_abort_fresh_step P δ k hk
    dsimp only at hfresh
    have hLsplit : (∑ x, if (bmPrefixState P δ x.1 x.2.1 (k + 1) hk).2 = true then
          (μ x).toReal else 0) =
        (∑ x, if (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).2 = true then
          (μ x).toReal else 0) +
        (∑ x, if (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).2 = false ∧
          (bmPrefixState P δ x.1 x.2.1 (k + 1) hk).2 = true then (μ x).toReal else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases hab : (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).2 <;>
        simp [bmPrefixState, hab]
    have hRsplit : (∑ x, if BMFailPrefix P δ k x ∧
          (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).2 = true then (μ x).toReal
          else 0) +
        (∑ x, if BMFailPrefix P δ (k + 1) x ∧
          (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).2 = false ∧
          (bmPrefixState P δ x.1 x.2.1 (k + 1) hk).2 = true then (μ x).toReal else 0) ≤
        ∑ x, if BMFailPrefix P δ (k + 1) x ∧
          (bmPrefixState P δ x.1 x.2.1 (k + 1) hk).2 = true then (μ x).toReal else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      cases hab : (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).2 with
      | false => simp
      | true =>
        have hmono : BMFailPrefix P δ k x → BMFailPrefix P δ (k + 1) x :=
          fun ⟨r, hr, hf⟩ => ⟨r, Nat.lt_succ_of_lt hr, hf⟩
        by_cases h1 : BMFailPrefix P δ k x
        · simp [bmPrefixState, hab, h1, hmono h1]
        · by_cases h2 : BMFailPrefix P δ (k + 1) x <;>
            simp [bmPrefixState, hab, h1, h2, ENNReal.toReal_nonneg]
    linarith

end ROMKeyAgreement

end PaperLib.InformationTheory.Cryptography.KeyExchange
