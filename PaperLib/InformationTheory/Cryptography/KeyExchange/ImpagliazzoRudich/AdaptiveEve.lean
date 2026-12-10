module

public import CslibFrontier.Probability.PMF.Markov
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.Model

import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Adaptive Eavesdropper Framework, Potential Bound, and IR Stopping-Time Lemma

This module provides the shared infrastructure for deterministic multi-round adaptive eavesdroppers
in the random-oracle key-agreement model (`ROMKeyAgreement`):

- Prefix truncation and marginalization (`map_truncate_execPrefix`).
- Generic finite-fuel adaptive phase loop (`evePhaseLoop`) and multi-round cache
  (`eveMultiRoundCache`), with exact oracle-consistency characterization
  (`eveMultiRoundCache_eq_iff`).
- Strict `ProbOracleComp.IsQueryBounded` budget-capped execution (`eveTruncatedOracleComp`,
  `eveTruncatedOracleComp_isQueryBounded`, `eveTruncatedOracleComp_eq_of_card_le`).
- Generic potential-function expected-query bound (`adaptiveEve_expected_queries_le`).
- Impagliazzo–Rudich '89 Lemma 6.4 stopping-time bound (`eveStopPhaseLoop_stopping_le`).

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

/-- Empty partial random-oracle cache. -/
abbrev roEmptyCache (Query Digest : Type) : ROCache Query Digest :=
  fun _ => none

/-! ### Prefix Truncation and Marginalization -/

/-- Truncate a length-`n` transcript to its length-`k` prefix. -/
@[expose] def truncateTranscript {k n : ℕ} (hk : k ≤ n) (T : Fin n → Msg) : Fin k → Msg :=
  fun r => T ⟨r.1, lt_of_lt_of_le r.2 hk⟩

/-- Truncate a full `AliceRun` to its length-`k` prefix. -/
@[expose] def truncateAliceRun {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} (hk : k ≤ P.rounds) (vA : AliceRun P P.rounds le_rfl) : AliceRun P k hk where
  state i := vA.state ⟨i.1, by omega⟩
  log r := vA.log ⟨r.1, lt_of_lt_of_le r.2 hk⟩

/-- Truncate a full `BobRun` to its length-`k` prefix. -/
@[expose] def truncateBobRun {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} (hk : k ≤ P.rounds) (vB : BobRun P P.rounds le_rfl) : BobRun P k hk where
  state i := vB.state ⟨i.1, by omega⟩
  log r := vB.log ⟨r.1, lt_of_lt_of_le r.2 hk⟩

/-- One-step projection of `execPrefix (k + 1)` recovers `execPrefix k`. -/
theorem map_init_execPrefix (P : ROMKeyAgreement Query Digest Msg Key)
    {k : ℕ} (hk : k + 1 ≤ P.rounds) (H : Query → Digest) :
    (execPrefix P (k + 1) hk H).map (fun (T, vA, vB) => (Fin.init T, vA.init, vB.init)) =
      execPrefix P k (Nat.le_of_succ_le hk) H := by
  rw [execPrefix, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (execPrefix P k (Nat.le_of_succ_le hk) H)]
  refine congrArg (PMF.bind _) (funext fun ⟨T, vA, vB⟩ => ?_)
  dsimp only
  cases hsp : P.speaker ⟨k, hk⟩ with
  | false =>
    simp only [↓reduceDIte, PMF.map_comp]
    have hfun : ((fun p : (Fin (k + 1) → Msg) × AliceRun P (k + 1) hk × BobRun P (k + 1) hk =>
        (Fin.init p.1, p.2.1.init, p.2.2.init)) ∘
        fun p : (Msg × P.StateA) × List (Query × Digest) =>
          let L : BoundedLog Query Digest (P.aliceTurnBound ⟨k, hk⟩) :=
            if hlen : p.2.length ≤ P.aliceTurnBound ⟨k, hk⟩ then ⟨p.2, hlen⟩ else BoundedLog.nil
          (Fin.snoc T p.1.1, vA.snoc p.1.2 L, vB.snoc vB.lastState BoundedLog.nil)) =
        Function.const _ (T, vA, vB) :=
      funext fun _ => by simp [Fin.init_snoc, AliceRun.init_snoc, BobRun.init_snoc]
    rw [hfun, PMF.map_const]
  | true =>
    simp only [Bool.true_eq_false, ↓reduceDIte, PMF.map_comp]
    have hfun : ((fun p : (Fin (k + 1) → Msg) × AliceRun P (k + 1) hk × BobRun P (k + 1) hk =>
        (Fin.init p.1, p.2.1.init, p.2.2.init)) ∘
        fun p : (Msg × P.StateB) × List (Query × Digest) =>
          let L : BoundedLog Query Digest (P.bobTurnBound ⟨k, hk⟩) :=
            if hlen : p.2.length ≤ P.bobTurnBound ⟨k, hk⟩ then ⟨p.2, hlen⟩ else BoundedLog.nil
          (Fin.snoc T p.1.1, vA.snoc vA.lastState BoundedLog.nil, vB.snoc p.1.2 L)) =
        Function.const _ (T, vA, vB) :=
      funext fun _ => by simp [Fin.init_snoc, AliceRun.init_snoc, BobRun.init_snoc]
    rw [hfun, PMF.map_const]

/-- Truncating `execPrefix m` down to length `k ≤ m` equals `execPrefix k`. -/
theorem map_truncate_execPrefix (P : ROMKeyAgreement Query Digest Msg Key)
    {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ P.rounds) (H : Query → Digest) :
    (execPrefix P m hm H).map
      (fun (T, vA, vB) =>
        (truncateTranscript hkm T,
          (⟨fun i => vA.state ⟨i.1, by omega⟩,
            fun r => vA.log ⟨r.1, lt_of_lt_of_le r.2 hkm⟩⟩ : AliceRun P k (hkm.trans hm)),
          (⟨fun i => vB.state ⟨i.1, by omega⟩,
            fun r => vB.log ⟨r.1, lt_of_lt_of_le r.2 hkm⟩⟩ : BobRun P k (hkm.trans hm)))) =
      execPrefix P k (hkm.trans hm) H := by
  induction m with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hkm
    subst hk0
    have hid : (fun p : (Fin 0 → Msg) × AliceRun P 0 hm × BobRun P 0 hm =>
        (truncateTranscript (le_refl 0) p.1,
          (⟨fun i => p.2.1.state ⟨i.1, by omega⟩,
            fun r => p.2.1.log ⟨r.1, r.2⟩⟩ : AliceRun P 0 hm),
          (⟨fun i => p.2.2.state ⟨i.1, by omega⟩,
            fun r => p.2.2.log ⟨r.1, r.2⟩⟩ : BobRun P 0 hm))) = id := by
      funext ⟨T, vA, vB⟩; rfl
    rw [hid, PMF.map_id]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · have hid : (fun p : (Fin (m + 1) → Msg) × AliceRun P (m + 1) hm × BobRun P (m + 1) hm =>
          (truncateTranscript le_rfl p.1,
            (⟨fun i => p.2.1.state ⟨i.1, by omega⟩,
              fun r => p.2.1.log ⟨r.1, r.2⟩⟩ : AliceRun P (m + 1) hm),
            (⟨fun i => p.2.2.state ⟨i.1, by omega⟩,
              fun r => p.2.2.log ⟨r.1, r.2⟩⟩ : BobRun P (m + 1) hm))) = id := by
        funext ⟨T, vA, vB⟩; rfl
      rw [hid, PMF.map_id]
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hcomp :
          (fun p : (Fin (m + 1) → Msg) × AliceRun P (m + 1) hm × BobRun P (m + 1) hm =>
            (truncateTranscript hkm p.1,
              (⟨fun i => p.2.1.state ⟨i.1, by omega⟩,
                fun r => p.2.1.log ⟨r.1, lt_of_lt_of_le r.2 hkm⟩⟩ : AliceRun P k (hkm.trans hm)),
              (⟨fun i => p.2.2.state ⟨i.1, by omega⟩,
                fun r => p.2.2.log ⟨r.1, lt_of_lt_of_le r.2 hkm⟩⟩ : BobRun P k (hkm.trans hm)))) =
          (fun p : (Fin m → Msg) × AliceRun P m (Nat.le_of_succ_le hm) ×
              BobRun P m (Nat.le_of_succ_le hm) =>
            (truncateTranscript hkm' p.1,
              (⟨fun i => p.2.1.state ⟨i.1, by omega⟩,
                fun r => p.2.1.log ⟨r.1, lt_of_lt_of_le r.2 hkm'⟩⟩ : AliceRun P k (hkm.trans hm)),
              (⟨fun i => p.2.2.state ⟨i.1, by omega⟩,
                fun r => p.2.2.log ⟨r.1, lt_of_lt_of_le r.2 hkm'⟩⟩ : BobRun P k (hkm.trans hm)))) ∘
            (fun (T, vA, vB) => (Fin.init T, vA.init, vB.init)) := by
        funext ⟨T, vA, vB⟩; rfl
      rw [hcomp, ← PMF.map_comp, map_init_execPrefix, ih hkm' (Nat.le_of_succ_le hm)]

/-- Prefix queries of Alice are a subset of her full-execution queries. -/
theorem truncateAliceRun_queries_subset {P : ROMKeyAgreement Query Digest Msg Key}
    [DecidableEq Query] {k : ℕ} (hk : k ≤ P.rounds) (vA : AliceRun P P.rounds le_rfl) :
    (truncateAliceRun hk vA).queries ⊆ vA.queries := by
  intro x hx
  simp only [AliceRun.queries, roLogQueries, AliceRun.allLog, List.mem_toFinset, List.mem_map,
    List.mem_flatMap, List.mem_finRange, true_and] at hx ⊢
  rcases hx with ⟨e, ⟨r, he⟩, rfl⟩
  exact ⟨e, ⟨⟨r.1, lt_of_lt_of_le r.2 hk⟩, he⟩, rfl⟩

/-- Prefix queries of Bob are a subset of his full-execution queries. -/
theorem truncateBobRun_queries_subset {P : ROMKeyAgreement Query Digest Msg Key}
    [DecidableEq Query] {k : ℕ} (hk : k ≤ P.rounds) (vB : BobRun P P.rounds le_rfl) :
    (truncateBobRun hk vB).queries ⊆ vB.queries := by
  intro x hx
  simp only [BobRun.queries, roLogQueries, BobRun.allLog, List.mem_toFinset, List.mem_map,
    List.mem_flatMap, List.mem_finRange, true_and] at hx ⊢
  rcases hx with ⟨e, ⟨r, he⟩, rfl⟩
  exact ⟨e, ⟨⟨r.1, lt_of_lt_of_le r.2 hk⟩, he⟩, rfl⟩

/-! ### Logged-Execution Helpers for `roRunLog` -/

/-- `roRunLog` on `pure` produces an empty query log. -/
theorem roRunLog_pure {α : Type} (H : Query → Digest) (a : α) :
    roRunLog H (pure a : ProbOracleComp (ROSpec Query Digest) α) = PMF.pure (a, []) := by
  simp [roRunLog, ProbOracleComp.runWith_pure]

/-- `roRunLog` on a single query logs `(q, H q)`. -/
theorem roRunLog_query (H : Query → Digest) (q : Query) :
    roRunLog H (ProbOracleComp.query q : ProbOracleComp (ROSpec Query Digest) Digest) =
      PMF.pure (H q, [(q, H q)]) := by
  simp [roRunLog, ProbOracleComp.runWith_query, roLogHandler]

/-- `roRunLog` on a bind concatenates the query logs. -/
theorem roRunLog_bind {α β : Type} (H : Query → Digest)
    (p : ProbOracleComp (ROSpec Query Digest) α)
    (f : α → ProbOracleComp (ROSpec Query Digest) β) :
    roRunLog H (p >>= f) =
      (roRunLog H p).bind fun (a, l1) => (roRunLog H (f a)).map fun (b, l2) => (b, l1 ++ l2) := by
  simp only [roRunLog, ProbOracleComp.runWith_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨a, l1⟩ => ?_)
  have h := ProbOracleComp.runWith_map_state (roLogHandler H) (roLogHandler H) (l1 ++ ·)
    (fun q s => by simp [roLogHandler, List.append_assoc]) (f a) []
  simpa only [List.append_nil] using h.symm

/-! ### Generic Deterministic Adaptive Eavesdropper Framework -/

/-- Run a deterministic query-picker `pick` for at most `fuel` oracle queries against `H`. -/
@[expose] def evePhaseLoop [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) (H : Query → Digest) :
    ℕ → ROCache Query Digest → ROCache Query Digest
  | 0, E => E
  | fuel + 1, E =>
      match pick E with
      | none => E
      | some x =>
          if E x = none then
            evePhaseLoop pick H fuel (Function.update E x (some (H x)))
          else E

/-- Predicate certifying that `E` is a reachable terminal cache of `evePhaseLoop pick _ fuel E0`. -/
@[expose] def evePhaseValid [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) :
    ℕ → ROCache Query Digest → ROCache Query Digest → Prop
  | 0, E0, E => E = E0
  | fuel + 1, E0, E =>
      match pick E0 with
      | none => E = E0
      | some x =>
          if E0 x = none then
            ∃ d : Digest, E x = some d ∧ evePhaseValid pick fuel (Function.update E0 x (some d)) E
          else E = E0

/-- Updating a cache at `x` with `some d` inserts `x` into `roCacheDom`. -/
theorem roCacheDom_update_some [Fintype Query] [DecidableEq Query]
    (E : ROCache Query Digest) (x : Query) (d : Digest) :
    roCacheDom (Function.update E x (some d)) = insert x (roCacheDom E) := by
  ext z
  simp only [roCacheDom, mem_filter, mem_univ, true_and, mem_insert]
  rcases eq_or_ne z x with rfl | hne
  · simp
  · simp [hne]

/-- Updating an `H`-consistent cache with `H x` preserves oracle agreement. -/
theorem roAgreesCache_update [DecidableEq Query]
    (H : Query → Digest) (E : ROCache Query Digest) (x : Query) (hE : roAgreesCache H E) :
    roAgreesCache H (Function.update E x (some (H x))) := by
  intro y d hy
  rcases eq_or_ne y x with rfl | hne
  · simp only [Function.update_self, Option.some.injEq] at hy; exact hy
  · rw [Function.update_of_ne hne] at hy; exact hE y d hy

/-- `evePhaseLoop` only grows the domain of the cache. -/
theorem evePhaseLoop_dom_subset [Fintype Query] [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) (H : Query → Digest)
    (fuel : ℕ) (E0 : ROCache Query Digest) :
    roCacheDom E0 ⊆ roCacheDom (evePhaseLoop pick H fuel E0) := by
  induction fuel generalizing E0 with
  | zero => exact Subset.rfl
  | succ fuel ih =>
    simp only [evePhaseLoop]
    cases pick E0 with
    | none => exact Subset.rfl
    | some x =>
      by_cases hx : E0 x = none
      · simp only [hx, ↓reduceIte]
        exact (Finset.subset_insert x _).trans
          (by rw [← roCacheDom_update_some]; exact ih _)
      · simp only [hx, ↓reduceIte]; exact Subset.rfl

/-- `evePhaseValid` preserves every entry already fixed in `E0`. -/
private theorem evePhaseValid_preserves [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) (fuel : ℕ) (E0 E : ROCache Query Digest)
    (hv : evePhaseValid pick fuel E0 E) :
    ∀ x d, E0 x = some d → E x = some d := by
  induction fuel generalizing E0 with
  | zero => intro x d h; rw [hv]; exact h
  | succ fuel ih =>
    simp only [evePhaseValid] at hv
    cases hp : pick E0 with
    | none => rw [hp] at hv; intro x d h; rw [hv]; exact h
    | some y =>
      rw [hp] at hv
      by_cases hy : E0 y = none
      · simp only [hy, ↓reduceIte] at hv
        rcases hv with ⟨dy, _, hv'⟩
        intro x d hx
        have hne : x ≠ y := fun hxy => by rw [hxy] at hx; simp [hy] at hx
        exact ih _ hv' x d (by simpa [Function.update_of_ne hne] using hx)
      · simp only [hy, ↓reduceIte] at hv
        intro x d h; rw [hv]; exact h

/-- Exact characterization of `evePhaseLoop` outputs via `evePhaseValid` and oracle agreement. -/
theorem evePhaseLoop_eq_iff [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) (H : Query → Digest)
    (fuel : ℕ) (E0 E : ROCache Query Digest) (h0 : roAgreesCache H E0) :
    evePhaseLoop pick H fuel E0 = E ↔ evePhaseValid pick fuel E0 E ∧ roAgreesCache H E := by
  induction fuel generalizing E0 with
  | zero =>
    simp only [evePhaseLoop, evePhaseValid]
    exact ⟨fun h => ⟨h.symm, h ▸ h0⟩, fun ⟨h, _⟩ => h.symm⟩
  | succ fuel ih =>
    simp only [evePhaseLoop, evePhaseValid]
    cases pick E0 with
    | none => exact ⟨fun h => ⟨h.symm, h ▸ h0⟩, fun ⟨h, _⟩ => h.symm⟩
    | some x =>
      by_cases hx : E0 x = none
      · simp only [hx, ↓reduceIte]
        have hupd := roAgreesCache_update H E0 x h0
        constructor
        · intro heq
          have ⟨hv, hag⟩ := (ih _ hupd).mp heq
          exact ⟨⟨H x, evePhaseValid_preserves pick fuel _ E hv x (H x) (by simp), hv⟩, hag⟩
        · rintro ⟨⟨d, hEx, hv⟩, hag⟩
          have hd : H x = d := hag x d hEx
          subst hd
          exact (ih _ hupd).mpr ⟨hv, hag⟩
      · simp only [hx, ↓reduceIte]
        exact ⟨fun h => ⟨h.symm, h ▸ h0⟩, fun ⟨h, _⟩ => h.symm⟩

/-- With `fuel ≥ Fintype.card Query - (roCacheDom E0).card`, `evePhaseLoop` halts only at a fixed
point where `pick` returns `none` or an already-cached query. -/
theorem evePhaseLoop_halted [Fintype Query] [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) (H : Query → Digest)
    (fuel : ℕ) (E0 : ROCache Query Digest)
    (hfuel : Fintype.card Query - (roCacheDom E0).card ≤ fuel) :
    let E := evePhaseLoop pick H fuel E0
    ∀ x, pick E = some x → E x ≠ none := by
  induction fuel generalizing E0 with
  | zero =>
    intro E x _
    have hcard : (roCacheDom E0).card = Fintype.card Query :=
      le_antisymm (Finset.card_le_univ _) (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hfuel))
    have hx : x ∈ roCacheDom E0 := (Finset.eq_univ_of_card _ hcard) ▸ Finset.mem_univ x
    simpa [E, evePhaseLoop, roCacheDom, Option.isSome_iff_ne_none] using hx
  | succ fuel ih =>
    simp only [evePhaseLoop]
    cases hp : pick E0 with
    | none => intro x hx; simp [hp] at hx
    | some y =>
      by_cases hy : E0 y = none
      · simp only [hy, ↓reduceIte]
        have hnotmem : y ∉ roCacheDom E0 := by simp [roCacheDom, hy]
        have hcard' : (roCacheDom (Function.update E0 y (some (H y)))).card =
            (roCacheDom E0).card + 1 := by
          rw [roCacheDom_update_some, Finset.card_insert_of_notMem hnotmem]
        exact ih _ (by omega)
      · simp only [hy, ↓reduceIte]
        intro x hx; rw [hp] at hx; injection hx with hxy; subst hxy; exact hy

/-- Multi-round adaptive Eve cache after the first `k` turns, running `pick` after each turn. -/
@[expose] def evePrefixCache (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.1 + 1) → Msg) → ROCache Query Digest → Option Query)
    (H : Query → Digest) (T : Fin P.rounds → Msg) :
    (k : ℕ) → k ≤ P.rounds → ROCache Query Digest
  | 0, _ => roEmptyCache Query Digest
  | k + 1, hk =>
      let E_prev := evePrefixCache P pick H T k (Nat.le_of_succ_le hk)
      evePhaseLoop (pick ⟨k, hk⟩ (truncateTranscript hk T)) H (Fintype.card Query) E_prev

/-- Validity predicate for `evePrefixCache`. -/
@[expose] def evePrefixValid (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.1 + 1) → Msg) → ROCache Query Digest → Option Query)
    (T : Fin P.rounds → Msg) :
    (k : ℕ) → k ≤ P.rounds → ROCache Query Digest → Prop
  | 0, _, E => E = roEmptyCache Query Digest
  | k + 1, hk, E =>
      ∃ E_prev, evePrefixValid P pick T k (Nat.le_of_succ_le hk) E_prev ∧
        evePhaseValid (pick ⟨k, hk⟩ (truncateTranscript hk T)) (Fintype.card Query) E_prev E

/-- Exact characterization of `evePrefixCache` outputs. -/
theorem evePrefixCache_eq_iff (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.1 + 1) → Msg) → ROCache Query Digest → Option Query)
    (H : Query → Digest) (T : Fin P.rounds → Msg) (k : ℕ) (hk : k ≤ P.rounds)
    (E : ROCache Query Digest) :
    evePrefixCache P pick H T k hk = E ↔ evePrefixValid P pick T k hk E ∧ roAgreesCache H E := by
  induction k generalizing E with
  | zero =>
    simp only [evePrefixCache, evePrefixValid]
    exact ⟨fun h => ⟨h.symm, h ▸ fun _ _ hc => by simp [roEmptyCache] at hc⟩, fun ⟨h, _⟩ => h.symm⟩
  | succ k ih =>
    simp only [evePrefixCache, evePrefixValid]
    have hprev := (ih (Nat.le_of_succ_le hk)
      (evePrefixCache P pick H T k (Nat.le_of_succ_le hk))).mp rfl
    constructor
    · intro heq
      have ⟨hv, hag⟩ := (evePhaseLoop_eq_iff _ H _ _ _ hprev.2).mp heq
      exact ⟨⟨_, hprev.1, hv⟩, hag⟩
    · rintro ⟨⟨E_prev, hv_prev, hv⟩, hag⟩
      have hag_prev : roAgreesCache H E_prev := fun x d hx =>
        hag x d (evePhaseValid_preserves _ _ E_prev E hv x d hx)
      have hprev_eq : evePrefixCache P pick H T k (Nat.le_of_succ_le hk) = E_prev :=
        (ih (Nat.le_of_succ_le hk) E_prev).mpr ⟨hv_prev, hag_prev⟩
      rw [hprev_eq]
      exact (evePhaseLoop_eq_iff _ H _ _ _ hag_prev).mpr ⟨hv, hag⟩

/-- Full multi-round adaptive Eve cache after all `P.rounds` turns. -/
@[expose] def eveMultiRoundCache (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.1 + 1) → Msg) → ROCache Query Digest → Option Query)
    (H : Query → Digest) (T : Fin P.rounds → Msg) : ROCache Query Digest :=
  evePrefixCache P pick H T P.rounds le_rfl

/-- Validity predicate for `eveMultiRoundCache`. -/
@[expose] def eveMultiRoundValid (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.1 + 1) → Msg) → ROCache Query Digest → Option Query)
    (T : Fin P.rounds → Msg) (E : ROCache Query Digest) : Prop :=
  evePrefixValid P pick T P.rounds le_rfl E

/-- Exact characterization of `eveMultiRoundCache` outputs. -/
theorem eveMultiRoundCache_eq_iff (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.1 + 1) → Msg) → ROCache Query Digest → Option Query)
    (H : Query → Digest) (T : Fin P.rounds → Msg) (E : ROCache Query Digest) :
    eveMultiRoundCache P pick H T = E ↔ eveMultiRoundValid P pick T E ∧ roAgreesCache H E :=
  evePrefixCache_eq_iff P pick H T P.rounds le_rfl E

/-- `evePrefixValid` depends only on the length-`k` prefix of `T`. -/
theorem evePrefixValid_depends_on_prefix (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.1 + 1) → Msg) → ROCache Query Digest → Option Query)
    (T₁ T₂ : Fin P.rounds → Msg) (k : ℕ) (hk : k ≤ P.rounds)
    (heq : truncateTranscript hk T₁ = truncateTranscript hk T₂) (E : ROCache Query Digest) :
    evePrefixValid P pick T₁ k hk E ↔ evePrefixValid P pick T₂ k hk E := by
  induction k generalizing E with
  | zero => rfl
  | succ k ih =>
    simp only [evePrefixValid, heq]
    have hprev : truncateTranscript (Nat.le_of_succ_le hk) T₁ =
        truncateTranscript (Nat.le_of_succ_le hk) T₂ := by
      funext r; exact congrFun heq ⟨r.1, Nat.lt_succ_of_lt r.2⟩
    constructor
    · rintro ⟨Ep, h1, h2⟩; exact ⟨Ep, (ih (Nat.le_of_succ_le hk) hprev Ep).mp h1, h2⟩
    · rintro ⟨Ep, h1, h2⟩; exact ⟨Ep, (ih (Nat.le_of_succ_le hk) hprev Ep).mpr h1, h2⟩

/-! ### Budget-Capped `ProbOracleComp` Execution of Adaptive Eve -/

/-- Execute one phase of `pick` as a `ProbOracleComp` making at most `budget` oracle queries. -/
@[expose] def evePhaseOracleComp [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) :
    ℕ → ROCache Query Digest → ProbOracleComp (ROSpec Query Digest) (ROCache Query Digest × ℕ)
  | 0, E => pure (E, 0)
  | budget + 1, E =>
      match pick E with
      | none => pure (E, budget + 1)
      | some x =>
          if E x = none then
            ProbOracleComp.query x >>= fun d =>
              evePhaseOracleComp pick budget (Function.update E x (some d))
          else pure (E, budget + 1)

/-- Helper executing rounds `0, ..., k - 1` of `pick` with remaining query budget. -/
@[expose] def evePrefixOracleComp (P : ROMKeyAgreement Query Digest Msg Key) [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.1 + 1) → Msg) → ROCache Query Digest → Option Query)
    (T : Fin P.rounds → Msg) :
    (k : ℕ) → k ≤ P.rounds → ℕ → ROCache Query Digest →
      ProbOracleComp (ROSpec Query Digest) (ROCache Query Digest × ℕ)
  | 0, _, budget, E => pure (E, budget)
  | k + 1, hk, budget, E =>
      evePrefixOracleComp P pick T k (Nat.le_of_succ_le hk) budget E >>= fun (E', rem) =>
        evePhaseOracleComp (pick ⟨k, hk⟩ (truncateTranscript hk T)) rem E'

/-- Budget-capped multi-round Eve as an explicit `ProbOracleComp` making at most `Q_max` queries. -/
@[expose] def eveTruncatedOracleComp (P : ROMKeyAgreement Query Digest Msg Key) [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.1 + 1) → Msg) → ROCache Query Digest → Option Query)
    (T : Fin P.rounds → Msg) (Q_max : ℕ) :
    ProbOracleComp (ROSpec Query Digest) (ROCache Query Digest) :=
  evePrefixOracleComp P pick T P.rounds le_rfl Q_max (roEmptyCache Query Digest) >>= fun p =>
    pure p.1

/-- `evePhaseOracleComp` composed with a remaining-budget-bounded continuation is
`budget`-bounded. -/
private theorem evePhaseOracleComp_bind_bounded [DecidableEq Query]
    {α : Type} (pick : ROCache Query Digest → Option Query) (budget : ℕ)
    (E : ROCache Query Digest)
    (cont : ROCache Query Digest × ℕ → ProbOracleComp (ROSpec Query Digest) α)
    (hcont : ∀ E' rem, (cont (E', rem)).IsQueryBounded rem) :
    (evePhaseOracleComp pick budget E >>= cont).IsQueryBounded budget := by
  induction budget generalizing E with
  | zero =>
    simp only [evePhaseOracleComp, pure_bind]
    exact hcont E 0
  | succ budget ih =>
    simp only [evePhaseOracleComp]
    cases pick E with
    | none => simp only [pure_bind]; exact hcont E (budget + 1)
    | some x =>
      by_cases hx : E x = none
      · simp only [hx, ↓reduceIte, bind_assoc]
        have hq := (ProbOracleComp.IsQueryBounded.query (spec := ROSpec Query Digest) x).bind
          fun d => ih (Function.update E x (some d))
        simpa [Nat.add_comm] using hq
      · simp only [hx, ↓reduceIte, pure_bind]; exact hcont E (budget + 1)

/-- `evePrefixOracleComp` composed with a remaining-budget-bounded continuation is
`budget`-bounded. -/
private theorem evePrefixOracleComp_bind_bounded (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq Query] {α : Type}
    (pick : (r : Fin P.rounds) → (Fin (r.1 + 1) → Msg) → ROCache Query Digest → Option Query)
    (T : Fin P.rounds → Msg) (k : ℕ) (hk : k ≤ P.rounds) (budget : ℕ)
    (E : ROCache Query Digest)
    (cont : ROCache Query Digest × ℕ → ProbOracleComp (ROSpec Query Digest) α)
    (hcont : ∀ E' rem, (cont (E', rem)).IsQueryBounded rem) :
    (evePrefixOracleComp P pick T k hk budget E >>= cont).IsQueryBounded budget := by
  induction k generalizing budget E cont with
  | zero => simp only [evePrefixOracleComp, pure_bind]; exact hcont E budget
  | succ k ih =>
    simp only [evePrefixOracleComp, bind_assoc]
    exact ih (Nat.le_of_succ_le hk) budget E _ fun E' rem =>
      evePhaseOracleComp_bind_bounded _ rem E' cont hcont

/-- Strict `ProbOracleComp.IsQueryBounded` certification for `eveTruncatedOracleComp`. -/
theorem eveTruncatedOracleComp_isQueryBounded (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.1 + 1) → Msg) → ROCache Query Digest → Option Query)
    (T : Fin P.rounds → Msg) (Q_max : ℕ) :
    (eveTruncatedOracleComp P pick T Q_max).IsQueryBounded Q_max :=
  evePrefixOracleComp_bind_bounded P pick T P.rounds le_rfl Q_max
    (roEmptyCache Query Digest) _ fun _ _ => OracleComp.IsCostBounded.pure _ _

/-- Zero-budget case of `evePhaseOracleComp_eval_eq`. -/
private theorem evePhaseLoop_eq_self_of_card_le [Fintype Query] [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) (H : Query → Digest)
    (fuel : ℕ) (E0 : ROCache Query Digest)
    (hle : (roCacheDom (evePhaseLoop pick H fuel E0)).card ≤ (roCacheDom E0).card) :
    evePhaseLoop pick H fuel E0 = E0 := by
  have hdom_eq : roCacheDom E0 = roCacheDom (evePhaseLoop pick H fuel E0) :=
    Finset.eq_of_subset_of_card_le (evePhaseLoop_dom_subset pick H fuel E0) hle
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp only [evePhaseLoop] at hdom_eq ⊢
    cases hp : pick E0 with
    | none => rfl
    | some x =>
      rw [hp] at hdom_eq
      by_cases hx : E0 x = none
      · exfalso
        simp only [hx, ↓reduceIte] at hdom_eq
        have hx_in : x ∈
            roCacheDom (evePhaseLoop pick H fuel (Function.update E0 x (some (H x)))) :=
          evePhaseLoop_dom_subset pick H fuel _ (by simp [roCacheDom])
        rw [← hdom_eq] at hx_in
        simp [roCacheDom, hx] at hx_in
      · simp [hx]

/-- Running `evePhaseOracleComp` against `H` matches `evePhaseLoop` when the budget suffices. -/
private theorem evePhaseOracleComp_eval_eq [Fintype Query] [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) (H : Query → Digest)
    (fuel budget : ℕ) (E0 : ROCache Query Digest)
    (hfit : (roCacheDom (evePhaseLoop pick H fuel E0)).card - (roCacheDom E0).card ≤ budget)
    (hfuel : Fintype.card Query - (roCacheDom E0).card ≤ fuel) :
    (roRunLog H (evePhaseOracleComp pick budget E0)).map Prod.fst =
      PMF.pure (evePhaseLoop pick H fuel E0,
        budget - ((roCacheDom (evePhaseLoop pick H fuel E0)).card - (roCacheDom E0).card)) := by
  induction budget generalizing fuel E0 with
  | zero =>
    have hEq := evePhaseLoop_eq_self_of_card_le pick H fuel E0
      (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hfit))
    simp [evePhaseOracleComp, hEq, roRunLog_pure]
  | succ budget ih =>
    cases fuel with
    | zero =>
      have hcard : (roCacheDom E0).card = Fintype.card Query :=
        le_antisymm (Finset.card_le_univ _) (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hfuel))
      have hall : ∀ x, E0 x ≠ none := fun x => by
        have hx : x ∈ roCacheDom E0 := (Finset.eq_univ_of_card _ hcard) ▸ Finset.mem_univ x
        simpa [roCacheDom, Option.isSome_iff_ne_none] using hx
      simp only [evePhaseOracleComp, evePhaseLoop]
      cases pick E0 with
      | none => simp [roRunLog_pure]
      | some x => simp [hall x, roRunLog_pure]
    | succ fuel =>
      simp only [evePhaseOracleComp, evePhaseLoop]
      cases hp : pick E0 with
      | none => simp [roRunLog_pure]
      | some x =>
        by_cases hx : E0 x = none
        · simp only [hx, ↓reduceIte]
          let E1 := Function.update E0 x (some (H x))
          have hloop : evePhaseLoop pick H (fuel + 1) E0 = evePhaseLoop pick H fuel E1 := by
            simp [evePhaseLoop, hp, hx, E1]
          rw [hloop] at hfit
          have hcard1 : (roCacheDom E1).card = (roCacheDom E0).card + 1 := by
            rw [roCacheDom_update_some, Finset.card_insert_of_notMem (by simp [roCacheDom, hx])]
          have hsub : (roCacheDom E1).card ≤ (roCacheDom (evePhaseLoop pick H fuel E1)).card :=
            Finset.card_le_card (evePhaseLoop_dom_subset pick H fuel E1)
          have hrun : (roRunLog H (ProbOracleComp.query x >>= fun d =>
              evePhaseOracleComp pick budget (Function.update E0 x (some d)))).map Prod.fst =
              (roRunLog H (evePhaseOracleComp pick budget E1)).map Prod.fst := by
            rw [roRunLog_bind, roRunLog_query, PMF.map_bind, PMF.pure_bind]
            simp [PMF.map_comp, Function.comp_def, E1]
          rw [hrun, ih fuel E1 (by omega) (by omega)]
          congr 1; refine Prod.ext rfl ?_; dsimp only [E1] at hcard1 hsub ⊢; omega
        · simp [hx, roRunLog_pure]

/-- Prefix induction step for `eveTruncatedOracleComp_eq_of_card_le`. -/
private theorem evePrefixOracleComp_eval_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.1 + 1) → Msg) → ROCache Query Digest → Option Query)
    (H : Query → Digest) (T : Fin P.rounds → Msg) (Q_max : ℕ) (k : ℕ) (hk : k ≤ P.rounds)
    (hfit : (roCacheDom (evePrefixCache P pick H T k hk)).card ≤ Q_max) :
    (roRunLog H (evePrefixOracleComp P pick T k hk Q_max
        (roEmptyCache Query Digest))).map Prod.fst =
      PMF.pure (evePrefixCache P pick H T k hk,
        Q_max - (roCacheDom (evePrefixCache P pick H T k hk)).card) := by
  induction k with
  | zero =>
    simp [evePrefixOracleComp, evePrefixCache, roRunLog_pure, roCacheDom, roEmptyCache]
  | succ k ih =>
    have hdom_sub : roCacheDom (evePrefixCache P pick H T k (Nat.le_of_succ_le hk)) ⊆
        roCacheDom (evePrefixCache P pick H T (k + 1) hk) :=
      evePhaseLoop_dom_subset _ H _ _
    have hcard_prev := Finset.card_le_card hdom_sub
    have hdef : evePrefixCache P pick H T (k + 1) hk =
        evePhaseLoop (pick ⟨k, hk⟩ (truncateTranscript hk T)) H (Fintype.card Query)
          (evePrefixCache P pick H T k (Nat.le_of_succ_le hk)) := rfl
    simp only [evePrefixOracleComp]
    rw [roRunLog_bind, PMF.map_bind]
    have hstep : ((roRunLog H (evePrefixOracleComp P pick T k (Nat.le_of_succ_le hk) Q_max
        (roEmptyCache Query Digest))).bind fun p =>
          ((roRunLog H (evePhaseOracleComp (pick ⟨k, hk⟩ (truncateTranscript hk T))
            p.1.2 p.1.1)).map fun q => (q.1, p.2 ++ q.2)).map Prod.fst) =
        ((roRunLog H (evePrefixOracleComp P pick T k (Nat.le_of_succ_le hk) Q_max
          (roEmptyCache Query Digest))).map Prod.fst).bind fun p =>
            (roRunLog H (evePhaseOracleComp (pick ⟨k, hk⟩ (truncateTranscript hk T)) p.2 p.1)).map
              Prod.fst := by
      rw [PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun _ => by simp [PMF.map_comp, Function.comp_def])
    rw [hstep, ih (Nat.le_of_succ_le hk) (hcard_prev.trans hfit), PMF.pure_bind]
    dsimp only
    rw [hdef] at hfit hcard_prev ⊢
    rw [evePhaseOracleComp_eval_eq _ H (Fintype.card Query) _ _ (by omega) (Nat.sub_le _ _)]
    congr 1; refine Prod.ext rfl ?_; omega

/-- When the total cache size fits within `Q_max`, `eveTruncatedOracleComp` outputs the exact
untruncated cache `eveMultiRoundCache` with probability `1`. -/
theorem eveTruncatedOracleComp_eq_of_card_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.1 + 1) → Msg) → ROCache Query Digest → Option Query)
    (H : Query → Digest) (T : Fin P.rounds → Msg) (Q_max : ℕ)
    (hfit : (roCacheDom (eveMultiRoundCache P pick H T)).card ≤ Q_max) :
    (roRunLog H (eveTruncatedOracleComp P pick T Q_max)).map Prod.fst =
      PMF.pure (eveMultiRoundCache P pick H T) := by
  unfold eveTruncatedOracleComp
  unfold eveMultiRoundCache at hfit ⊢
  rw [roRunLog_bind, PMF.map_bind]
  have hmap : ((roRunLog H (evePrefixOracleComp P pick T P.rounds le_rfl Q_max
      (roEmptyCache Query Digest))).bind fun p =>
        ((roRunLog H (pure p.1.1)).map fun q => (q.1, p.2 ++ q.2)).map Prod.fst) =
      ((roRunLog H (evePrefixOracleComp P pick T P.rounds le_rfl Q_max
        (roEmptyCache Query Digest))).map Prod.fst).map Prod.fst := by
    rw [PMF.map_comp, PMF.map]
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    simp [roRunLog_pure, PMF.pure_map, Function.comp_def]
  rw [hmap, evePrefixOracleComp_eval_eq P pick H T Q_max P.rounds le_rfl hfit, PMF.pure_map]

/-! ### Prefix-Fiber Probabilities, Potential Submartingale, and IR Stopping-Time Lemma -/

/-- Full-execution fiber probability that `H` agrees with `E` and `T` extends `T_k`. -/
@[expose] noncomputable def realPrefixCacheProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) : ℝ :=
  open scoped Classical in
  ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
    (fullPrefixLaw P P.rounds le_rfl x).toReal else 0

/-- Full-execution fiber probability that `H` agrees with `E`, `T` extends `T_k`, and
`q ∈ Q_A ∪ Q_B`. -/
@[expose] noncomputable def realPrefixQueryProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) (q : Query) : ℝ :=
  open scoped Classical in
  ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
      AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl,
    if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k ∧
        q ∈ x.2.2.1.queries ∪ x.2.2.2.queries then
      (fullPrefixLaw P P.rounds le_rfl x).toReal else 0

/-- Partitioning a fiber sum over `(H, a)` agreeing with `E` by the value `H q = d`. -/
theorem fiber_sum_split_query {α : Type*} [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Fintype α]
    (E : ROCache Query Digest) (q : Query) (hq : E q = none)
    (f : (Query → Digest) → α → ℝ) :
    open scoped Classical in
    (∑ H : Query → Digest, ∑ a : α, if roAgreesCache H E then f H a else 0) =
      ∑ d : Digest, ∑ H : Query → Digest, ∑ a : α,
        if roAgreesCache H (Function.update E q (some d)) then f H a else 0 := by
  classical
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hE : roAgreesCache H E
  · simp only [hE, ↓reduceIte]
    rw [Finset.sum_eq_single (H q)]
    · simp [roAgreesCache_update H E q hE]
    · intro d _ hne
      have hnot : ¬ roAgreesCache H (Function.update E q (some d)) := fun h =>
        hne (h q d (by simp)).symm
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hE, ↓reduceIte]; symm
    refine Finset.sum_eq_zero fun d _ => ?_
    have hnot : ¬ roAgreesCache H (Function.update E q (some d)) := by
      intro h; apply hE; intro y dy hy
      have hne : y ≠ q := fun hq' => by rw [hq'] at hy; simp [hq] at hy
      exact h y dy (by simpa [Function.update_of_ne hne] using hy)
    simp [hnot]

/-- Split a full-execution prefix-fiber sum on `E0` by the answer `H q = d`. -/
theorem fullPrefix_fiber_split_query (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Fintype Msg]
    [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (E0 : ROCache Query Digest) (q : Query) (hq : E0 q = none)
    (f : ROCache Query Digest → (Query → Digest) × (Fin P.rounds → Msg) ×
      AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl → ℝ) :
    open scoped Classical in
    (∑ x, if roAgreesCache x.1 E0 ∧ truncateTranscript hk x.2.1 = T_k then
      f (Function.update E0 q (some (x.1 q))) x else 0) =
    ∑ d : Digest, ∑ x, if roAgreesCache x.1 (Function.update E0 q (some d)) ∧
      truncateTranscript hk x.2.1 = T_k then f (Function.update E0 q (some d)) x else 0 := by
  classical
  simp only [Fintype.sum_prod_type]
  have hL : (∑ H, ∑ T, ∑ vA, ∑ vB,
      if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k then
        f (Function.update E0 q (some (H q))) (H, T, vA, vB) else 0) =
      ∑ H, ∑ p : (Fin P.rounds → Msg) × AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl,
        if roAgreesCache H E0 then
          (if truncateTranscript hk p.1 = T_k then
            f (Function.update E0 q (some (H q))) (H, p) else 0) else 0 := by
    refine Finset.sum_congr rfl fun H _ => ?_
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by by_cases h1 : roAgreesCache H E0 <;> simp [h1]
  rw [hL, fiber_sum_split_query E0 q hq]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun H _ => ?_
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  by_cases h1 : roAgreesCache H (Function.update E0 q (some d))
  · have hHq : H q = d := h1 q d (by simp)
    simp [h1, hHq]
  · simp [h1]

/-- One-step change in the potential `|(Q_A ∪ Q_B) ∩ E| - δ * |E|` when querying uncached `q`. -/
private theorem potential_step_diff [Fintype Query] [DecidableEq Query]
    (E0 : ROCache Query Digest) (q : Query) (hq : E0 q = none) (d : Digest)
    (Q : Finset Query) (δ : ℝ) :
    (((Q ∩ roCacheDom (Function.update E0 q (some d))).card : ℝ) -
        δ * ((roCacheDom (Function.update E0 q (some d))).card : ℝ)) -
      (((Q ∩ roCacheDom E0).card : ℝ) - δ * ((roCacheDom E0).card : ℝ)) =
      (if q ∈ Q then (1 : ℝ) else 0) - δ := by
  have hnm : q ∉ roCacheDom E0 := by simp [roCacheDom, hq]
  have hc1 : (roCacheDom (Function.update E0 q (some d))).card = (roCacheDom E0).card + 1 := by
    rw [roCacheDom_update_some, Finset.card_insert_of_notMem hnm]
  have hc2 : ((Q ∩ roCacheDom (Function.update E0 q (some d))).card : ℝ) =
      ((Q ∩ roCacheDom E0).card : ℝ) + if q ∈ Q then 1 else 0 := by
    rw [roCacheDom_update_some]
    by_cases hmem : q ∈ Q
    · have hins : Q ∩ insert q (roCacheDom E0) = insert q (Q ∩ roCacheDom E0) := by
        ext z; simp only [mem_inter, mem_insert]; constructor
        · rintro ⟨hz, rfl | hz'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hz, hz'⟩
        · rintro (rfl | ⟨hz, hz'⟩)
          · exact ⟨hmem, Or.inl rfl⟩
          · exact ⟨hz, Or.inr hz'⟩
      rw [hins, Finset.card_insert_of_notMem (fun h => hnm (mem_inter.mp h).2)]
      simp [hmem]
    · have heq : Q ∩ insert q (roCacheDom E0) = Q ∩ roCacheDom E0 := by
        ext z; simp only [mem_inter, mem_insert]; constructor
        · rintro ⟨hz, rfl | hz'⟩
          · exact absurd hz hmem
          · exact ⟨hz, hz'⟩
        · rintro ⟨hz, hz'⟩; exact ⟨hz, Or.inr hz'⟩
      simp [heq, hmem]
  rw [hc1, hc2, Nat.cast_add, Nat.cast_one]; ring

/-- Single-phase potential submartingale: if every query made by `pick` has conditional probability
at least `δ` of lying in `Q_A ∪ Q_B`, then `E[|(Q_A ∪ Q_B) ∩ E| - δ * |E|]` never decreases. -/
theorem evePhaseLoop_potential_submartingale (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (pick : ROCache Query Digest → Option Query) (δ : ℝ)
    (hheavy : ∀ E q, pick E = some q → E q = none →
      δ * realPrefixCacheProb P k hk E T_k ≤ realPrefixQueryProb P k hk E T_k q)
    (fuel : ℕ) (E0 : ROCache Query Digest) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    let pot := fun E (vA : AliceRun P P.rounds le_rfl) (vB : BobRun P P.rounds le_rfl) =>
      (((vA.queries ∪ vB.queries) ∩ roCacheDom E).card : ℝ) - δ * ((roCacheDom E).card : ℝ)
    (∑ x, if roAgreesCache x.1 E0 ∧ truncateTranscript hk x.2.1 = T_k then
      (μ x).toReal * pot E0 x.2.2.1 x.2.2.2 else 0) ≤
    (∑ x, if roAgreesCache x.1 E0 ∧ truncateTranscript hk x.2.1 = T_k then
      (μ x).toReal * pot (evePhaseLoop pick x.1 fuel E0) x.2.2.1 x.2.2.2 else 0) := by
  classical
  intro μ pot
  induction fuel generalizing E0 with
  | zero => exact le_rfl
  | succ fuel ih =>
    simp only [evePhaseLoop]
    cases hp : pick E0 with
    | none => exact le_rfl
    | some q =>
      by_cases hq : E0 q = none
      · simp only [hq, ↓reduceIte]
        have hdiff : (∑ x, if roAgreesCache x.1 E0 ∧ truncateTranscript hk x.2.1 = T_k then
              (μ x).toReal * pot (Function.update E0 q (some (x.1 q))) x.2.2.1 x.2.2.2 else 0) -
            (∑ x, if roAgreesCache x.1 E0 ∧ truncateTranscript hk x.2.1 = T_k then
              (μ x).toReal * pot E0 x.2.2.1 x.2.2.2 else 0) =
            realPrefixQueryProb P k hk E0 T_k q - δ * realPrefixCacheProb P k hk E0 T_k := by
          rw [realPrefixQueryProb, realPrefixCacheProb, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hc : roAgreesCache x.1 E0 ∧ truncateTranscript hk x.2.1 = T_k
          · simp only [hc, ↓reduceIte, true_and, pot]
            rw [← mul_sub,
              potential_step_diff E0 q hq (x.1 q) (x.2.2.1.queries ∪ x.2.2.2.queries) δ]
            by_cases hmem : q ∈ x.2.2.1.queries ∪ x.2.2.2.queries <;> simp [hmem] <;> ring
          · have hc' : ¬ (roAgreesCache x.1 E0 ∧ truncateTranscript hk x.2.1 = T_k ∧
                q ∈ x.2.2.1.queries ∪ x.2.2.2.queries) := fun h => hc ⟨h.1, h.2.1⟩
            simp only [hc, hc', ↓reduceIte, sub_self, mul_zero]
        have hstep : (∑ x, if roAgreesCache x.1 E0 ∧ truncateTranscript hk x.2.1 = T_k then
              (μ x).toReal * pot E0 x.2.2.1 x.2.2.2 else 0) ≤
            (∑ x, if roAgreesCache x.1 E0 ∧ truncateTranscript hk x.2.1 = T_k then
              (μ x).toReal * pot (Function.update E0 q (some (x.1 q))) x.2.2.1 x.2.2.2 else 0) := by
          linarith [hheavy E0 q hp hq]
        refine hstep.trans ?_
        rw [fullPrefix_fiber_split_query P k hk T_k E0 q hq (fun E x => (μ x).toReal *
            pot E x.2.2.1 x.2.2.2),
          fullPrefix_fiber_split_query P k hk T_k E0 q hq (fun E x => (μ x).toReal *
            pot (evePhaseLoop pick x.1 fuel E) x.2.2.1 x.2.2.2)]
        exact Finset.sum_le_sum fun d _ => ih (Function.update E0 q (some d))
      · simp only [hq, ↓reduceIte]; exact le_rfl

/-- Partition a full-execution expectation by the `(T_k, E_k)` fiber of `evePrefixCache`. -/
theorem evePrefix_fiber_partition (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (pick : (r : Fin P.rounds) → (Fin (r.1 + 1) → Msg) → ROCache Query Digest → Option Query)
    (k : ℕ) (hk : k ≤ P.rounds)
    (g : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest →
      AliceRun P P.rounds le_rfl → BobRun P P.rounds le_rfl → ℝ) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, (μ x).toReal * g x.1 x.2.1 (evePrefixCache P pick x.1 x.2.1 k hk) x.2.2.1 x.2.2.2) =
      ∑ T_k : Fin k → Msg, ∑ E : ROCache Query Digest,
        if ∃ T, truncateTranscript hk T = T_k ∧ evePrefixValid P pick T k hk E then
          ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
            (μ x).toReal * g x.1 x.2.1 E x.2.2.1 x.2.2.2 else 0
        else 0 := by
  classical
  intro μ
  have h1 (T_k : Fin k → Msg) : (∑ E : ROCache Query Digest,
      if ∃ T, truncateTranscript hk T = T_k ∧ evePrefixValid P pick T k hk E then
        ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
          (μ x).toReal * g x.1 x.2.1 E x.2.2.1 x.2.2.2 else 0 else 0) =
      ∑ x, ∑ E : ROCache Query Digest,
        if (∃ T, truncateTranscript hk T = T_k ∧ evePrefixValid P pick T k hk E) ∧
            roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
          (μ x).toReal * g x.1 x.2.1 E x.2.2.1 x.2.2.2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E _ => ?_
    by_cases hv : ∃ T, truncateTranscript hk T = T_k ∧ evePrefixValid P pick T k hk E <;> simp [hv]
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (truncateTranscript hk x.2.1)]
  · rw [Finset.sum_eq_single (evePrefixCache P pick x.1 x.2.1 k hk)]
    · have ⟨hv, hag⟩ := (evePrefixCache_eq_iff P pick x.1 x.2.1 k hk _).mp rfl
      have hex : ∃ T, truncateTranscript hk T = truncateTranscript hk x.2.1 ∧
          evePrefixValid P pick T k hk (evePrefixCache P pick x.1 x.2.1 k hk) := ⟨x.2.1, rfl, hv⟩
      simp [hex, hag]
    · intro E _ hne
      have hnot : ¬ ((∃ T, truncateTranscript hk T = truncateTranscript hk x.2.1 ∧
          evePrefixValid P pick T k hk E) ∧ roAgreesCache x.1 E) := by
        rintro ⟨⟨T, hT, hvT⟩, hag⟩
        have hvx := (evePrefixValid_depends_on_prefix P pick T x.2.1 k hk hT E).mp hvT
        exact hne ((evePrefixCache_eq_iff P pick x.1 x.2.1 k hk E).mpr ⟨hvx, hag⟩).symm
      simp only [and_true]; simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro T_k _ hne
    exact Finset.sum_eq_zero fun E _ => by simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Split a length-`k` transcript-prefix fiber sum by the next message `T k = m`. -/
theorem fullPrefix_fiber_split_msg (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Fintype Msg]
    [Fintype P.StateA] [Fintype P.StateB]
    {k : ℕ} (hk : k + 1 ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg)
    (f : (Query → Digest) × (Fin P.rounds → Msg) ×
      AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl → ℝ) :
    open scoped Classical in
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript (Nat.le_of_succ_le hk) x.2.1 = T_k
      then f x else 0) =
    ∑ m : Msg, ∑ x, if roAgreesCache x.1 E ∧
      truncateTranscript hk x.2.1 = Fin.snoc T_k m then f x else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : roAgreesCache x.1 E ∧ truncateTranscript (Nat.le_of_succ_le hk) x.2.1 = T_k
  · simp only [h1]
    rw [Finset.sum_eq_single (x.2.1 ⟨k, hk⟩)]
    · have hsnoc : truncateTranscript hk x.2.1 = Fin.snoc T_k (x.2.1 ⟨k, hk⟩) := by
        funext r
        refine Fin.lastCases ?_ ?_ r
        · simp [truncateTranscript, Fin.snoc_last]
        · intro j; simpa [truncateTranscript, Fin.snoc_castSucc] using congrFun h1.2 j
      simp [hsnoc]
    · intro m _ hne
      have hnot : truncateTranscript hk x.2.1 ≠ Fin.snoc T_k m := fun h => by
        have hm : x.2.1 ⟨k, hk⟩ = m := by
          simpa [truncateTranscript, Fin.snoc_last] using congrFun h (Fin.last k)
        exact hne hm.symm
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [h1, ↓reduceIte]; symm
    refine Finset.sum_eq_zero fun m _ => ?_
    have hnot : ¬ (roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = Fin.snoc T_k m) := by
      rintro ⟨hE, hT⟩; apply h1; refine ⟨hE, funext fun j => ?_⟩
      simpa [truncateTranscript, Fin.snoc_castSucc] using congrFun hT j.castSucc
    simp [hnot]

/-- Inductive round-by-round potential nonnegativity for `adaptiveEve_expected_queries_le`. -/
private theorem adaptiveEve_potential_nonneg (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (pick : (r : Fin P.rounds) → (Fin (r.1 + 1) → Msg) → ROCache Query Digest → Option Query)
    (δ : ℝ)
    (hheavy : ∀ (r : Fin P.rounds) (T_r : Fin (r.1 + 1) → Msg) (E : ROCache Query Digest)
      (q : Query), pick r T_r E = some q → E q = none →
      δ * realPrefixCacheProb P (r.1 + 1) r.2 E T_r ≤
        realPrefixQueryProb P (r.1 + 1) r.2 E T_r q)
    (k : ℕ) (hk : k ≤ P.rounds) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    let pot := fun E (vA : AliceRun P P.rounds le_rfl) (vB : BobRun P P.rounds le_rfl) =>
      (((vA.queries ∪ vB.queries) ∩ roCacheDom E).card : ℝ) - δ * ((roCacheDom E).card : ℝ)
    0 ≤ ∑ x, (μ x).toReal * pot (evePrefixCache P pick x.1 x.2.1 k hk) x.2.2.1 x.2.2.2 := by
  classical
  intro μ pot
  induction k with
  | zero =>
    have hz : ∀ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl,
        pot (evePrefixCache P pick x.1 x.2.1 0 hk) x.2.2.1 x.2.2.2 = 0 := fun _ => by
      simp [pot, evePrefixCache, roCacheDom, roEmptyCache]
    simp [hz]
  | succ k ih =>
    refine (ih (Nat.le_of_succ_le hk)).trans ?_
    have hpart1 := evePrefix_fiber_partition P pick k (Nat.le_of_succ_le hk)
      (fun _ _ E vA vB => pot E vA vB)
    have hpart2 := evePrefix_fiber_partition P pick k (Nat.le_of_succ_le hk)
      (fun H T E vA vB => pot (evePhaseLoop (pick ⟨k, hk⟩ (truncateTranscript hk T)) H
        (Fintype.card Query) E) vA vB)
    have hgoal2 : (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl, (μ x).toReal *
        pot (evePrefixCache P pick x.1 x.2.1 (k + 1) hk) x.2.2.1 x.2.2.2) = _ := hpart2
    rw [hpart1, hgoal2]
    refine Finset.sum_le_sum fun T_k _ => Finset.sum_le_sum fun E _ => ?_
    split_ifs
    · rw [fullPrefix_fiber_split_msg P hk E T_k, fullPrefix_fiber_split_msg P hk E T_k]
      refine Finset.sum_le_sum fun m _ => ?_
      have hcongr : (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
            AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl,
            if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = Fin.snoc T_k m
            then (μ x).toReal * pot (evePhaseLoop (pick ⟨k, hk⟩ (truncateTranscript hk x.2.1))
              x.1 (Fintype.card Query) E) x.2.2.1 x.2.2.2 else 0) =
          (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
            AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl,
            if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = Fin.snoc T_k m
            then (μ x).toReal * pot (evePhaseLoop (pick ⟨k, hk⟩ (Fin.snoc T_k m))
              x.1 (Fintype.card Query) E) x.2.2.1 x.2.2.2 else 0) :=
        Finset.sum_congr rfl fun x _ => by split_ifs with h <;> [rw [h.2]; rfl]
      rw [hcongr]
      exact evePhaseLoop_potential_submartingale P (k + 1) hk (Fin.snoc T_k m)
        (pick ⟨k, hk⟩ (Fin.snoc T_k m)) δ (hheavy ⟨k, hk⟩ (Fin.snoc T_k m))
        (Fintype.card Query) E
    · exact le_rfl

/-- **Generic Potential-Function Expected Query Bound**: if every query made by `pick` at round `r`
has conditional probability at least `δ > 0` of appearing in `Q_A ∪ Q_B`, then the expected number
of queries made by `eveMultiRoundCache P pick` is at most `P.totalBudget / δ`. -/
theorem adaptiveEve_expected_queries_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (pick : (r : Fin P.rounds) → (Fin (r.1 + 1) → Msg) → ROCache Query Digest → Option Query)
    (δ : ℝ) (hδ : 0 < δ)
    (hheavy : ∀ (r : Fin P.rounds) (T_r : Fin (r.1 + 1) → Msg) (E : ROCache Query Digest)
      (q : Query), pick r T_r E = some q → E q = none →
      δ * realPrefixCacheProb P (r.1 + 1) r.2 E T_r ≤
        realPrefixQueryProb P (r.1 + 1) r.2 E T_r q) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, (μ x).toReal * ((roCacheDom (eveMultiRoundCache P pick x.1 x.2.1)).card : ℝ)) ≤
      (P.totalBudget : ℝ) / δ := by
  classical
  intro μ
  have hfinal := adaptiveEve_potential_nonneg P pick δ hheavy P.rounds le_rfl
  dsimp only at hfinal
  have hsum1 : ∑ x, (μ x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
      show (∑ x, μ x) = 1 from by simpa [tsum_fintype] using μ.tsum_coe, ENNReal.toReal_one]
  have hupper : (∑ x, (μ x).toReal *
      (((x.2.2.1.queries ∪ x.2.2.2.queries) ∩
        roCacheDom (eveMultiRoundCache P pick x.1 x.2.1)).card : ℝ)) ≤ (P.totalBudget : ℝ) := calc
    _ ≤ ∑ x, (μ x).toReal * (P.totalBudget : ℝ) := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (by
          exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans
            (card_union_queries_le x.2.2.1 x.2.2.2)) ENNReal.toReal_nonneg
    _ = (∑ x, (μ x).toReal) * (P.totalBudget : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (P.totalBudget : ℝ) := by rw [hsum1, one_mul]
  have hrew : (∑ x, (μ x).toReal *
      ((((x.2.2.1.queries ∪ x.2.2.2.queries) ∩
        roCacheDom (eveMultiRoundCache P pick x.1 x.2.1)).card : ℝ) -
        δ * ((roCacheDom (eveMultiRoundCache P pick x.1 x.2.1)).card : ℝ))) =
      (∑ x, (μ x).toReal * (((x.2.2.1.queries ∪ x.2.2.2.queries) ∩
        roCacheDom (eveMultiRoundCache P pick x.1 x.2.1)).card : ℝ)) -
      δ * (∑ x, (μ x).toReal * ((roCacheDom (eveMultiRoundCache P pick x.1 x.2.1)).card : ℝ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  change 0 ≤ ∑ x, (μ x).toReal *
      ((((x.2.2.1.queries ∪ x.2.2.2.queries) ∩
        roCacheDom (eveMultiRoundCache P pick x.1 x.2.1)).card : ℝ) -
        δ * ((roCacheDom (eveMultiRoundCache P pick x.1 x.2.1)).card : ℝ)) at hfinal
  rw [hrew] at hfinal
  rw [le_div_iff₀ hδ]; linarith

/-! ### Impagliazzo–Rudich Stopping-Time Lemma (Lemma 6.4 of IR89) -/

/-- Run `pick` for at most `fuel` steps, stopping early if `stop E` holds. -/
@[expose] def eveStopPhaseLoop [DecidableEq Query]
    (stop : ROCache Query Digest → Bool)
    (pick : ROCache Query Digest → Option Query) (H : Query → Digest) :
    ℕ → ROCache Query Digest → ROCache Query Digest × Bool
  | 0, E => (E, stop E)
  | fuel + 1, E =>
      if stop E then (E, true)
      else match pick E with
        | none => (E, false)
        | some q =>
            if E q = none then
              eveStopPhaseLoop stop pick H fuel (Function.update E q (some (H q)))
            else (E, false)

/-- Split a ternary conjunctive indicator `p ∧ q ∧ r` into nested `if`s. -/
private theorem ite_and3_eq_nested (p q r : Prop) [Decidable (p ∧ q ∧ r)]
    [Decidable (p ∧ q)] [Decidable r] (a : ℝ) :
    (if p ∧ q ∧ r then a else 0) = if p ∧ q then (if r then a else 0) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]

/-- Split a conjunctive prefix-fiber sum on `E0` by the answer `H q = d`. -/
theorem fullPrefix_fiber_split_query_and (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Fintype Msg]
    [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (E0 : ROCache Query Digest) (q : Query) (hq : E0 q = none)
    (Q : ROCache Query Digest → (Query → Digest) × (Fin P.rounds → Msg) ×
      AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl → Prop)
    (w : (Query → Digest) × (Fin P.rounds → Msg) ×
      AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl → ℝ) :
    open scoped Classical in
    (∑ x, if roAgreesCache x.1 E0 ∧ truncateTranscript hk x.2.1 = T_k ∧
      Q (Function.update E0 q (some (x.1 q))) x then w x else 0) =
    ∑ d : Digest, ∑ x, if roAgreesCache x.1 (Function.update E0 q (some d)) ∧
      truncateTranscript hk x.2.1 = T_k ∧ Q (Function.update E0 q (some d)) x
      then w x else 0 := by
  classical
  have h1 := fullPrefix_fiber_split_query P k hk T_k E0 q hq
    (fun E x => if Q E x then w x else 0)
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (h1.trans ?_)
  · exact ite_and3_eq_nested _ _ _ _
  · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x _ => ?_
    exact (ite_and3_eq_nested _ _ _ _).symm

/-- **Strengthened Single-Phase IR Stopping-Time Lemma**: if every stopping cache `E` has
conditional probability of `Bad` at least `lam`, then
`lam * Pr[stopped] ≤ Pr[Bad ∧ stopped]`. -/
theorem eveStopPhaseLoop_stopping_and_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (Bad : (Query → Digest) × (Fin P.rounds → Msg) ×
      AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl → Prop)
    (stop : ROCache Query Digest → Bool)
    (pick : ROCache Query Digest → Option Query) (lam : ℝ)
    (hstop : ∀ E, stop E = true →
      lam * realPrefixCacheProb P k hk E T_k ≤
        open scoped Classical in
        ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k ∧ Bad x then
          (fullPrefixLaw P P.rounds le_rfl x).toReal else 0)
    (fuel : ℕ) (E0 : ROCache Query Digest) :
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
    · simpa [hs, realPrefixCacheProb] using hstop E0 hs
    · simp [hs]
  | succ fuel ih =>
    simp only [eveStopPhaseLoop]
    by_cases hs : stop E0 = true
    · simpa [hs, realPrefixCacheProb] using hstop E0 hs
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
          exact (le_of_eq (congrArg (lam * ·) (Finset.sum_congr rfl fun _ _ => by congr 1))).trans
            ((ih (Function.update E0 q (some d))).trans
              (le_of_eq (Finset.sum_congr rfl fun _ _ => by congr 1)))
        · simp [hq]

/-- **Single-Phase Impagliazzo–Rudich Stopping-Time Lemma**: if every stopping cache `E` has
conditional probability of `Bad` at least `lam`, then `lam * Pr[stopped] ≤ Pr[Bad]`. -/
theorem eveStopPhaseLoop_stopping_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (Bad : (Query → Digest) × (Fin P.rounds → Msg) ×
      AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl → Prop)
    (stop : ROCache Query Digest → Bool)
    (pick : ROCache Query Digest → Option Query) (lam : ℝ)
    (hstop : ∀ E, stop E = true →
      lam * realPrefixCacheProb P k hk E T_k ≤
        open scoped Classical in
        ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k ∧ Bad x then
          (fullPrefixLaw P P.rounds le_rfl x).toReal else 0)
    (fuel : ℕ) (E0 : ROCache Query Digest) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    lam * (∑ x, if roAgreesCache x.1 E0 ∧ truncateTranscript hk x.2.1 = T_k ∧
        (eveStopPhaseLoop stop pick x.1 fuel E0).2 = true then (μ x).toReal else 0) ≤
      ∑ x, if roAgreesCache x.1 E0 ∧ truncateTranscript hk x.2.1 = T_k ∧ Bad x then
        (μ x).toReal else 0 := by
  classical
  refine (eveStopPhaseLoop_stopping_and_le P k hk T_k Bad stop pick lam hstop fuel E0).trans ?_
  exact Finset.sum_le_sum fun _ _ => by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.1, h1.2.2.1⟩ h2
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

end ROMKeyAgreement

end PaperLib.InformationTheory.Cryptography.KeyExchange
