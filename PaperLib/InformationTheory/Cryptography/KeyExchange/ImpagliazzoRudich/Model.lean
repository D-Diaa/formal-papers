module

public import CslibFrontier.Crypto.Computational.KeyExchange
public import Mathlib.Data.Fintype.BigOperators
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.OracleLog

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interactive Random-Oracle Key-Agreement Model and Disjoint-Run Factorization

This module defines interactive two-party key-agreement protocols in the random oracle model
(`ROMKeyAgreement`), bridges them to `Cslib.Crypto.KeyExchange`, and proves:

1. **Disjoint-Run Factorization (`posterior_eq_prod_on_disjoint`)**: for every pair `(vA, vB)`
   whose query intersection is covered by Eve's cache (`Q_A ∩ Q_B ⊆ dom(E)`),
   `Pr_H[vA ∧ vB ∧ E] = Pr[E] * P_A(vA | E) * P_B(vB | E)`.
2. **Key-Recovery Inequality (`eve_key_recovery_ge`)**: sampling `k_E` from Alice's independent
   consistent posterior `a(T, E, k) / a_tot(T, E)` yields
   `Pr[k_E = k_B] ≥ Pr[k_A = k_B] - Pr_real[HasIntersection] - Pr_indep[HasIntersection]`.

## References

- R. Impagliazzo and S. Rudich, *Limits on the provable consequences of one-way permutations*,
  STOC 1989, pp. 44–61, doi:10.1145/73007.73012, OpenAlex:W2004881597.
- B. Barak and M. Mahmoody, *Merkle Puzzles Are Optimal — An O(n²)-Query Attack on Any Key
  Exchange from a Random Oracle*, CRYPTO 2009, LNCS, pp. 374–390,
  doi:10.1007/978-3-642-03356-8_22, OpenAlex:W2100993438.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.KeyExchange

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal NNReal

/-! ### Interactive ROM Key-Agreement Protocol -/

/-- An interactive two-party key-agreement protocol in the random oracle model.
Alice speaks on turns `r` with `speaker r = false` and Bob speaks on turns `r` with
`speaker r = true`. Every turn is a `ProbOracleComp` certified by `IsQueryBounded`. -/
structure ROMKeyAgreement (Query Digest Msg Key : Type) where
  /-- Number of interactive turns. -/
  rounds : ℕ
  /-- Speaker schedule: `false` denotes Alice, `true` denotes Bob. -/
  speaker : Fin rounds → Bool
  /-- Alice's local state type. -/
  StateA : Type
  /-- Bob's local state type. -/
  StateB : Type
  /-- Alice's initial state. -/
  initA : StateA
  /-- Bob's initial state. -/
  initB : StateB
  /-- Alice's oracle step in turn `r` given her state and transcript prefix. -/
  aliceStep : Fin rounds → StateA → List Msg →
    ProbOracleComp (ROSpec Query Digest) (Msg × StateA)
  /-- Bob's oracle step in turn `r` given his state and transcript prefix. -/
  bobStep : Fin rounds → StateB → List Msg →
    ProbOracleComp (ROSpec Query Digest) (Msg × StateB)
  /-- Alice's final key computation from her terminal state and full transcript. -/
  aliceKey : StateA → List Msg → Key
  /-- Bob's final key computation from his terminal state and full transcript. -/
  bobKey : StateB → List Msg → Key
  /-- Query budget for turn `r`. -/
  stepBound : Fin rounds → ℕ
  /-- Alice's turns respect `stepBound`. -/
  aliceStep_bounded : ∀ r sA pref, speaker r = false →
    (aliceStep r sA pref).IsQueryBounded (stepBound r)
  /-- Bob's turns respect `stepBound`. -/
  bobStep_bounded : ∀ r sB pref, speaker r = true →
    (bobStep r sB pref).IsQueryBounded (stepBound r)

namespace ROMKeyAgreement

variable {Query Digest Msg Key : Type}

/-- Query budget for Alice in turn `r` (`0` on Bob's turns). -/
@[expose] def aliceTurnBound (P : ROMKeyAgreement Query Digest Msg Key) (r : Fin P.rounds) : ℕ :=
  if P.speaker r = false then P.stepBound r else 0

/-- Query budget for Bob in turn `r` (`0` on Alice's turns). -/
@[expose] def bobTurnBound (P : ROMKeyAgreement Query Digest Msg Key) (r : Fin P.rounds) : ℕ :=
  if P.speaker r = true then P.stepBound r else 0

/-- Alice's total query budget across all turns. -/
@[expose] def aliceBudget (P : ROMKeyAgreement Query Digest Msg Key) : ℕ :=
  ∑ r : Fin P.rounds, P.aliceTurnBound r

/-- Bob's total query budget across all turns. -/
@[expose] def bobBudget (P : ROMKeyAgreement Query Digest Msg Key) : ℕ :=
  ∑ r : Fin P.rounds, P.bobTurnBound r

/-- Combined total query budget across both parties. -/
@[expose] def totalBudget (P : ROMKeyAgreement Query Digest Msg Key) : ℕ :=
  ∑ r : Fin P.rounds, P.stepBound r

/-- Alice's and Bob's query budgets sum to the total budget. -/
theorem aliceBudget_add_bobBudget (P : ROMKeyAgreement Query Digest Msg Key) :
    P.aliceBudget + P.bobBudget = P.totalBudget := by
  rw [aliceBudget, bobBudget, totalBudget, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases h : P.speaker r <;> simp [aliceTurnBound, bobTurnBound, h]

/-- A protocol is in seminormal form (Barak–Mahmoody '09) if at most one oracle query is made in
each turn. -/
@[expose] def IsSeminormal (P : ROMKeyAgreement Query Digest Msg Key) : Prop :=
  ∀ r : Fin P.rounds, P.stepBound r ≤ 1

/-- Alice's local trace through the first `k` turns of protocol `P`. -/
structure AliceRun (P : ROMKeyAgreement Query Digest Msg Key) (k : ℕ) (hk : k ≤ P.rounds) where
  /-- Alice's state before each turn `0, ..., k`. -/
  state : Fin (k + 1) → P.StateA
  /-- Alice's bounded query log on each turn `0, ..., k - 1`. -/
  log : (r : Fin k) → BoundedLog Query Digest (P.aliceTurnBound ⟨r.1, lt_of_lt_of_le r.2 hk⟩)

/-- Bob's local trace through the first `k` turns of protocol `P`. -/
structure BobRun (P : ROMKeyAgreement Query Digest Msg Key) (k : ℕ) (hk : k ≤ P.rounds) where
  /-- Bob's state before each turn `0, ..., k`. -/
  state : Fin (k + 1) → P.StateB
  /-- Bob's bounded query log on each turn `0, ..., k - 1`. -/
  log : (r : Fin k) → BoundedLog Query Digest (P.bobTurnBound ⟨r.1, lt_of_lt_of_le r.2 hk⟩)

instance instDecidableEqAliceRun (P : ROMKeyAgreement Query Digest Msg Key) (k : ℕ)
    (hk : k ≤ P.rounds) [DecidableEq Query] [DecidableEq Digest] [DecidableEq P.StateA] :
    DecidableEq (AliceRun P k hk) := fun a b =>
  decidable_of_iff (a.state = b.state ∧ a.log = b.log)
    ⟨fun ⟨h1, h2⟩ => by cases a; cases b; simp_all, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

instance instDecidableEqBobRun (P : ROMKeyAgreement Query Digest Msg Key) (k : ℕ)
    (hk : k ≤ P.rounds) [DecidableEq Query] [DecidableEq Digest] [DecidableEq P.StateB] :
    DecidableEq (BobRun P k hk) := fun a b =>
  decidable_of_iff (a.state = b.state ∧ a.log = b.log)
    ⟨fun ⟨h1, h2⟩ => by cases a; cases b; simp_all, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

/-- Product equivalence witnessing finiteness of `AliceRun P k hk`. -/
@[expose] def aliceRunEquiv (P : ROMKeyAgreement Query Digest Msg Key) (k : ℕ) (hk : k ≤ P.rounds) :
    AliceRun P k hk ≃
      (Fin (k + 1) → P.StateA) ×
        ((r : Fin k) →
          BoundedLog Query Digest (P.aliceTurnBound ⟨r.1, lt_of_lt_of_le r.2 hk⟩)) where
  toFun v := (v.state, v.log)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Product equivalence witnessing finiteness of `BobRun P k hk`. -/
@[expose] def bobRunEquiv (P : ROMKeyAgreement Query Digest Msg Key) (k : ℕ) (hk : k ≤ P.rounds) :
    BobRun P k hk ≃
      (Fin (k + 1) → P.StateB) ×
        ((r : Fin k) → BoundedLog Query Digest (P.bobTurnBound ⟨r.1, lt_of_lt_of_le r.2 hk⟩)) where
  toFun v := (v.state, v.log)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeAliceRun (P : ROMKeyAgreement Query Digest Msg Key) (k : ℕ) (hk : k ≤ P.rounds)
    [Fintype Query] [Fintype Digest] [Fintype P.StateA] : Fintype (AliceRun P k hk) :=
  Fintype.ofEquiv _ (aliceRunEquiv P k hk).symm

instance instFintypeBobRun (P : ROMKeyAgreement Query Digest Msg Key) (k : ℕ) (hk : k ≤ P.rounds)
    [Fintype Query] [Fintype Digest] [Fintype P.StateB] : Fintype (BobRun P k hk) :=
  Fintype.ofEquiv _ (bobRunEquiv P k hk).symm

/-- Concatenated query-answer log of Alice through turn `k`. -/
@[expose] def AliceRun.allLog {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k ≤ P.rounds} (vA : AliceRun P k hk) : List (Query × Digest) :=
  (List.finRange k).flatMap fun r => (vA.log r).entries

/-- Concatenated query-answer log of Bob through turn `k`. -/
@[expose] def BobRun.allLog {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k ≤ P.rounds} (vB : BobRun P k hk) : List (Query × Digest) :=
  (List.finRange k).flatMap fun r => (vB.log r).entries

/-- Set of distinct queries made by Alice through turn `k`. -/
@[expose] def AliceRun.queries {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k ≤ P.rounds} [DecidableEq Query] (vA : AliceRun P k hk) : Finset Query :=
  roLogQueries vA.allLog

/-- Set of distinct queries made by Bob through turn `k`. -/
@[expose] def BobRun.queries {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k ≤ P.rounds} [DecidableEq Query] (vB : BobRun P k hk) : Finset Query :=
  roLogQueries vB.allLog

/-- Alice's final state at the end of a `k`-turn prefix. -/
@[expose] def AliceRun.lastState {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k ≤ P.rounds} (vA : AliceRun P k hk) : P.StateA :=
  vA.state (Fin.last k)

/-- Bob's final state at the end of a `k`-turn prefix. -/
@[expose] def BobRun.lastState {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k ≤ P.rounds} (vB : BobRun P k hk) : P.StateB :=
  vB.state (Fin.last k)

/-- Length of a `flatMap` over `finRange k` equals the sum of per-turn lengths. -/
private theorem length_flatMap_finRange {α : Type} (k : ℕ) (f : Fin k → List α) :
    ((List.finRange k).flatMap f).length = ∑ r : Fin k, (f r).length := by
  rw [List.length_flatMap, ← Fin.sum_univ_def]

/-- Alice makes at most `P.aliceBudget` distinct queries through any prefix `k`. -/
theorem AliceRun.card_queries_le {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k ≤ P.rounds} [DecidableEq Query] (vA : AliceRun P k hk) :
    vA.queries.card ≤ P.aliceBudget := by
  calc vA.queries.card
      ≤ (vA.allLog.map Prod.fst).length := List.toFinset_card_le _
    _ = vA.allLog.length := List.length_map Prod.fst
    _ = ∑ r : Fin k, (vA.log r).entries.length := length_flatMap_finRange k _
    _ ≤ ∑ r : Fin k, P.aliceTurnBound ⟨r.1, lt_of_lt_of_le r.2 hk⟩ :=
        Finset.sum_le_sum fun r _ => (vA.log r).length_le
    _ ≤ P.aliceBudget := by
        let emb : Fin k ↪ Fin P.rounds :=
          ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 hk⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
        calc ∑ r : Fin k, P.aliceTurnBound (emb r)
            = ∑ r ∈ Finset.univ.map emb, P.aliceTurnBound r := (Finset.sum_map _ _ _).symm
          _ ≤ ∑ r : Fin P.rounds, P.aliceTurnBound r :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Bob makes at most `P.bobBudget` distinct queries through any prefix `k`. -/
theorem BobRun.card_queries_le {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k ≤ P.rounds} [DecidableEq Query] (vB : BobRun P k hk) :
    vB.queries.card ≤ P.bobBudget := by
  calc vB.queries.card
      ≤ (vB.allLog.map Prod.fst).length := List.toFinset_card_le _
    _ = vB.allLog.length := List.length_map Prod.fst
    _ = ∑ r : Fin k, (vB.log r).entries.length := length_flatMap_finRange k _
    _ ≤ ∑ r : Fin k, P.bobTurnBound ⟨r.1, lt_of_lt_of_le r.2 hk⟩ :=
        Finset.sum_le_sum fun r _ => (vB.log r).length_le
    _ ≤ P.bobBudget := by
        let emb : Fin k ↪ Fin P.rounds :=
          ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 hk⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
        calc ∑ r : Fin k, P.bobTurnBound (emb r)
            = ∑ r ∈ Finset.univ.map emb, P.bobTurnBound r := (Finset.sum_map _ _ _).symm
          _ ≤ ∑ r : Fin P.rounds, P.bobTurnBound r :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Combined queries of Alice and Bob never exceed `P.totalBudget`. -/
theorem card_union_queries_le {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k ≤ P.rounds} [DecidableEq Query]
    (vA : AliceRun P k hk) (vB : BobRun P k hk) :
    (vA.queries ∪ vB.queries).card ≤ P.totalBudget := by
  calc (vA.queries ∪ vB.queries).card
      ≤ vA.queries.card + vB.queries.card := Finset.card_union_le _ _
    _ ≤ P.aliceBudget + P.bobBudget := Nat.add_le_add vA.card_queries_le vB.card_queries_le
    _ = P.totalBudget := P.aliceBudget_add_bobBudget

/-- Extend an `AliceRun` of length `k` by one turn with next state `s'` and log `L`. -/
@[expose] def AliceRun.snoc {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds}
    (vA : AliceRun P k (Nat.le_of_succ_le hk)) (s' : P.StateA)
    (L : BoundedLog Query Digest (P.aliceTurnBound ⟨k, hk⟩)) : AliceRun P (k + 1) hk where
  state := Fin.snoc vA.state s'
  log := Fin.snoc (α := fun r : Fin (k + 1) =>
    BoundedLog Query Digest (P.aliceTurnBound ⟨r.1, lt_of_lt_of_le r.2 hk⟩)) vA.log L

/-- Extend a `BobRun` of length `k` by one turn with next state `s'` and log `L`. -/
@[expose] def BobRun.snoc {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds}
    (vB : BobRun P k (Nat.le_of_succ_le hk)) (s' : P.StateB)
    (L : BoundedLog Query Digest (P.bobTurnBound ⟨k, hk⟩)) : BobRun P (k + 1) hk where
  state := Fin.snoc vB.state s'
  log := Fin.snoc (α := fun r : Fin (k + 1) =>
    BoundedLog Query Digest (P.bobTurnBound ⟨r.1, lt_of_lt_of_le r.2 hk⟩)) vB.log L

/-- Truncate an `AliceRun` of length `k + 1` to its length-`k` prefix. -/
@[expose] def AliceRun.init {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds} (vA : AliceRun P (k + 1) hk) :
    AliceRun P k (Nat.le_of_succ_le hk) where
  state := Fin.init vA.state
  log r := vA.log r.castSucc

/-- Truncate a `BobRun` of length `k + 1` to its length-`k` prefix. -/
@[expose] def BobRun.init {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds} (vB : BobRun P (k + 1) hk) :
    BobRun P k (Nat.le_of_succ_le hk) where
  state := Fin.init vB.state
  log r := vB.log r.castSucc

/-- `AliceRun.init` cancels `AliceRun.snoc`. -/
theorem AliceRun.init_snoc {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds} (vA : AliceRun P k (Nat.le_of_succ_le hk))
    (s' : P.StateA) (L : BoundedLog Query Digest (P.aliceTurnBound ⟨k, hk⟩)) :
    (vA.snoc s' L).init = vA := by
  cases vA with
  | mk st lg =>
    simp only [AliceRun.snoc, AliceRun.init, AliceRun.mk.injEq]
    exact ⟨by simp [Fin.init_snoc], funext fun r => by simp [Fin.snoc_castSucc]⟩

/-- `BobRun.init` cancels `BobRun.snoc`. -/
theorem BobRun.init_snoc {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds} (vB : BobRun P k (Nat.le_of_succ_le hk))
    (s' : P.StateB) (L : BoundedLog Query Digest (P.bobTurnBound ⟨k, hk⟩)) :
    (vB.snoc s' L).init = vB := by
  cases vB with
  | mk st lg =>
    simp only [BobRun.snoc, BobRun.init, BobRun.mk.injEq]
    exact ⟨by simp [Fin.init_snoc], funext fun r => by simp [Fin.snoc_castSucc]⟩

/-- `AliceRun.snoc` is inverse to `(init, lastState, lastLog)`. -/
theorem AliceRun.snoc_init {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds} (vA : AliceRun P (k + 1) hk) :
    vA.init.snoc vA.lastState (vA.log (Fin.last k)) = vA := by
  cases vA with
  | mk st lg =>
    simp only [AliceRun.snoc, AliceRun.init, AliceRun.lastState, AliceRun.mk.injEq]
    exact ⟨Fin.snoc_init_self st, Fin.snoc_init_self lg⟩

/-- `BobRun.snoc` is inverse to `(init, lastState, lastLog)`. -/
theorem BobRun.snoc_init {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds} (vB : BobRun P (k + 1) hk) :
    vB.init.snoc vB.lastState (vB.log (Fin.last k)) = vB := by
  cases vB with
  | mk st lg =>
    simp only [BobRun.snoc, BobRun.init, BobRun.lastState, BobRun.mk.injEq]
    exact ⟨Fin.snoc_init_self st, Fin.snoc_init_self lg⟩

/-- Oracle agreement with `vA.snoc` splits into agreement with `vA` and the new log. -/
theorem AliceRun.roAgreesLog_snoc {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds} (H : Query → Digest)
    (vA : AliceRun P k (Nat.le_of_succ_le hk)) (s' : P.StateA)
    (L : BoundedLog Query Digest (P.aliceTurnBound ⟨k, hk⟩)) :
    roAgreesLog H (vA.snoc s' L).allLog ↔ roAgreesLog H vA.allLog ∧ roAgreesLog H L.entries := by
  simp only [AliceRun.allLog, AliceRun.snoc, List.finRange_succ_last, List.flatMap_append,
    List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil, roAgreesLog,
    List.mem_append]
  constructor
  · intro h
    refine ⟨fun e he => h e (.inl ?_), fun e he => h e (.inr ?_)⟩
    · simpa [Function.comp_def, Fin.snoc_castSucc] using he
    · simpa [Fin.snoc_last] using he
  · rintro ⟨h1, h2⟩ e (he | he)
    · exact h1 e (by simpa [Function.comp_def, Fin.snoc_castSucc] using he)
    · exact h2 e (by simpa [Fin.snoc_last] using he)

/-- Oracle agreement with `vB.snoc` splits into agreement with `vB` and the new log. -/
theorem BobRun.roAgreesLog_snoc {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds} (H : Query → Digest)
    (vB : BobRun P k (Nat.le_of_succ_le hk)) (s' : P.StateB)
    (L : BoundedLog Query Digest (P.bobTurnBound ⟨k, hk⟩)) :
    roAgreesLog H (vB.snoc s' L).allLog ↔ roAgreesLog H vB.allLog ∧ roAgreesLog H L.entries := by
  simp only [BobRun.allLog, BobRun.snoc, List.finRange_succ_last, List.flatMap_append,
    List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil, roAgreesLog,
    List.mem_append]
  constructor
  · intro h
    refine ⟨fun e he => h e (.inl ?_), fun e he => h e (.inr ?_)⟩
    · simpa [Function.comp_def, Fin.snoc_castSucc] using he
    · simpa [Fin.snoc_last] using he
  · rintro ⟨h1, h2⟩ e (he | he)
    · exact h1 e (by simpa [Function.comp_def, Fin.snoc_castSucc] using he)
    · exact h2 e (by simpa [Fin.snoc_last] using he)

/-- List of messages before turn `r` in a length-`k` transcript `T`. -/
@[expose] def transcriptPrefix {k : ℕ} (T : Fin k → Msg) (r : Fin k) : List Msg :=
  (List.finRange r.1).map fun j => T ⟨j.1, lt_trans j.2 r.2⟩

/-- Execute the first `k` turns of protocol `P` against fixed oracle `H`. -/
@[expose] noncomputable def execPrefix (P : ROMKeyAgreement Query Digest Msg Key) :
    (k : ℕ) → (hk : k ≤ P.rounds) → (H : Query → Digest) →
      PMF ((Fin k → Msg) × AliceRun P k hk × BobRun P k hk)
  | 0, _, _ =>
      PMF.pure (Fin.elim0, ⟨fun _ => P.initA, fun r => r.elim0⟩,
        ⟨fun _ => P.initB, fun r => r.elim0⟩)
  | k + 1, hk, H =>
      (execPrefix P k (Nat.le_of_succ_le hk) H).bind fun (T, vA, vB) =>
        let r : Fin P.rounds := ⟨k, hk⟩
        if _ : P.speaker r = false then
          (roRunLog H (P.aliceStep r vA.lastState (List.ofFn T))).map fun ((m, sA'), raw) =>
            let L : BoundedLog Query Digest (P.aliceTurnBound r) :=
              if hlen : raw.length ≤ P.aliceTurnBound r then ⟨raw, hlen⟩ else BoundedLog.nil
            (Fin.snoc T m, vA.snoc sA' L, vB.snoc vB.lastState BoundedLog.nil)
        else
          (roRunLog H (P.bobStep r vB.lastState (List.ofFn T))).map fun ((m, sB'), raw) =>
            let L : BoundedLog Query Digest (P.bobTurnBound r) :=
              if hlen : raw.length ≤ P.bobTurnBound r then ⟨raw, hlen⟩ else BoundedLog.nil
            (Fin.snoc T m, vA.snoc vA.lastState BoundedLog.nil, vB.snoc sB' L)

/-- Alice's oracle-free intrinsic weight for local run `vA` on transcript `T`. -/
@[expose] noncomputable def aliceRunWeight (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq Msg] [DecidableEq P.StateA]
    (k : ℕ) (hk : k ≤ P.rounds) (T : Fin k → Msg) (vA : AliceRun P k hk) : ℝ≥0∞ :=
  (if vA.state 0 = P.initA then 1 else 0) *
    ∏ r : Fin k,
      let r' : Fin P.rounds := ⟨r.1, lt_of_lt_of_le r.2 hk⟩
      if P.speaker r' = false then
        roIntrinsicWeight (P.aliceStep r' (vA.state r.castSucc) (transcriptPrefix T r))
          (T r, vA.state r.succ) (vA.log r).entries
      else
        if vA.state r.succ = vA.state r.castSucc then 1 else 0

/-- Bob's oracle-free intrinsic weight for local run `vB` on transcript `T`. -/
@[expose] noncomputable def bobRunWeight (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq Msg] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T : Fin k → Msg) (vB : BobRun P k hk) : ℝ≥0∞ :=
  (if vB.state 0 = P.initB then 1 else 0) *
    ∏ r : Fin k,
      let r' : Fin P.rounds := ⟨r.1, lt_of_lt_of_le r.2 hk⟩
      if P.speaker r' = true then
        roIntrinsicWeight (P.bobStep r' (vB.state r.castSucc) (transcriptPrefix T r))
          (T r, vB.state r.succ) (vB.log r).entries
      else
        if vB.state r.succ = vB.state r.castSucc then 1 else 0

/-- `aliceRunWeight` recurrence for extending by one turn. -/
private theorem aliceRunWeight_succ (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq Msg] [DecidableEq P.StateA]
    {k : ℕ} {hk : k + 1 ≤ P.rounds} (T : Fin (k + 1) → Msg) (vA : AliceRun P (k + 1) hk) :
    aliceRunWeight P (k + 1) hk T vA =
      aliceRunWeight P k (Nat.le_of_succ_le hk) (Fin.init T) vA.init *
        (if P.speaker ⟨k, hk⟩ = false then
          roIntrinsicWeight
            (P.aliceStep ⟨k, hk⟩ vA.init.lastState (List.ofFn (Fin.init T)))
            (T (Fin.last k), vA.lastState) (vA.log (Fin.last k)).entries
        else
          if vA.lastState = vA.init.lastState then 1 else 0) := by
  simp only [aliceRunWeight, Fin.prod_univ_castSucc, ← mul_assoc]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun r _ => ?_)) ?_
  · have hp : transcriptPrefix T r.castSucc = transcriptPrefix (Fin.init T) r := by
      simp [transcriptPrefix, Fin.init]
    have hst1 : r.castSucc.succ = r.succ.castSucc := Fin.ext rfl
    simp only [AliceRun.init, Fin.init, hp, hst1]; rfl
  · have hlast : transcriptPrefix T (Fin.last k) = List.ofFn (Fin.init T) := by
      simp only [transcriptPrefix, List.ofFn_eq_map]; rfl
    have hst : vA.state (Fin.last k).castSucc = vA.init.lastState := rfl
    simp only [hlast, hst, AliceRun.lastState]; rfl

/-- `bobRunWeight` recurrence for extending by one turn. -/
private theorem bobRunWeight_succ (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq Msg] [DecidableEq P.StateB]
    {k : ℕ} {hk : k + 1 ≤ P.rounds} (T : Fin (k + 1) → Msg) (vB : BobRun P (k + 1) hk) :
    bobRunWeight P (k + 1) hk T vB =
      bobRunWeight P k (Nat.le_of_succ_le hk) (Fin.init T) vB.init *
        (if P.speaker ⟨k, hk⟩ = true then
          roIntrinsicWeight
            (P.bobStep ⟨k, hk⟩ vB.init.lastState (List.ofFn (Fin.init T)))
            (T (Fin.last k), vB.lastState) (vB.log (Fin.last k)).entries
        else
          if vB.lastState = vB.init.lastState then 1 else 0) := by
  simp only [bobRunWeight, Fin.prod_univ_castSucc, ← mul_assoc]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun r _ => ?_)) ?_
  · have hp : transcriptPrefix T r.castSucc = transcriptPrefix (Fin.init T) r := by
      simp [transcriptPrefix, Fin.init]
    have hst1 : r.castSucc.succ = r.succ.castSucc := Fin.ext rfl
    simp only [BobRun.init, Fin.init, hp, hst1]; rfl
  · have hlast : transcriptPrefix T (Fin.last k) = List.ofFn (Fin.init T) := by
      simp only [transcriptPrefix, List.ofFn_eq_map]; rfl
    have hst : vB.state (Fin.last k).castSucc = vB.init.lastState := rfl
    simp only [hlast, hst, BobRun.lastState]; rfl

/-- Helper: `tsum` vanishes when every summand is zero. -/
private theorem tsum_eq_zero_of_all {ι : Type*} {f : ι → ℝ≥0∞} (h : ∀ i, f i = 0) :
    ∑' i, f i = 0 := by
  rw [show f = fun _ => 0 from funext h, tsum_zero]

/-- Extending `(T0, vA0, vB0)` via `snoc` determines `(T0, vA0, vB0)` uniquely via `init`. -/
private theorem snoc_triple_init_eq {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds}
    {T0 : Fin k → Msg} {vA0 : AliceRun P k (Nat.le_of_succ_le hk)}
    {vB0 : BobRun P k (Nat.le_of_succ_le hk)}
    {m : Msg} {sA' : P.StateA} {sB' : P.StateB}
    {LA : BoundedLog Query Digest (P.aliceTurnBound ⟨k, hk⟩)}
    {LB : BoundedLog Query Digest (P.bobTurnBound ⟨k, hk⟩)}
    {T : Fin (k + 1) → Msg} {vA : AliceRun P (k + 1) hk} {vB : BobRun P (k + 1) hk}
    (heq : (T, vA, vB) = (Fin.snoc T0 m, vA0.snoc sA' LA, vB0.snoc sB' LB)) :
    (T0, vA0, vB0) = (Fin.init T, vA.init, vB.init) := by
  rcases Prod.mk.inj heq with ⟨hT, hv⟩
  rcases Prod.mk.inj hv with ⟨hvA, hvB⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [Fin.init_snoc] using (congrArg Fin.init hT).symm
  · simpa [AliceRun.init_snoc] using (congrArg AliceRun.init hvA).symm
  · simpa [BobRun.init_snoc] using (congrArg BobRun.init hvB).symm

/-- A `BoundedLog` with bound `0` is `BoundedLog.nil`. -/
private theorem boundedLog_eq_nil_of_zero {n : ℕ} (h0 : n = 0) (L : BoundedLog Query Digest n) :
    L = BoundedLog.nil := by
  cases L with
  | mk entries hlen =>
    rw [h0] at hlen
    simp [BoundedLog.nil, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)]

/-- Single-turn mass calculation for `execPrefix` when Alice speaks. -/
private theorem execPrefix_step_alice (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq P.StateB] {k : ℕ} {hk : k + 1 ≤ P.rounds} (H : Query → Digest)
    (hsp : P.speaker ⟨k, hk⟩ = false)
    (T : Fin (k + 1) → Msg) (vA : AliceRun P (k + 1) hk) (vB : BobRun P (k + 1) hk) :
    execPrefix P (k + 1) hk H (T, vA, vB) =
      execPrefix P k (Nat.le_of_succ_le hk) H (Fin.init T, vA.init, vB.init) *
        roRunLog H (P.aliceStep ⟨k, hk⟩ vA.init.lastState (List.ofFn (Fin.init T)))
          ((T (Fin.last k), vA.lastState), (vA.log (Fin.last k)).entries) *
        (if vB.lastState = vB.init.lastState then 1 else 0) := by
  classical
  rw [execPrefix, PMF.bind_apply, tsum_eq_single (Fin.init T, vA.init, vB.init)]
  · simp only [hsp, ↓reduceDIte, PMF.map_apply, mul_assoc]
    congr 1
    have hBzero : vB.log (Fin.last k) = BoundedLog.nil :=
      boundedLog_eq_nil_of_zero (by simp [bobTurnBound, hsp]) _
    by_cases hBs : vB.lastState = vB.init.lastState
    · simp only [hBs, ↓reduceIte, mul_one]
      have hsnocB : vB.init.snoc vB.init.lastState BoundedLog.nil = vB := by
        rw [← hBs, ← hBzero, vB.snoc_init]
      rw [tsum_eq_single ((T (Fin.last k), vA.lastState), (vA.log (Fin.last k)).entries)]
      · have hlen : (vA.log (Fin.last k)).entries.length ≤ P.aliceTurnBound ⟨k, hk⟩ :=
          (vA.log (Fin.last k)).length_le
        have hsnocA : vA.init.snoc vA.lastState ⟨(vA.log (Fin.last k)).entries, hlen⟩ = vA :=
          vA.snoc_init
        simp [hlen, Fin.snoc_init_self, hsnocA, hsnocB]
      · rintro ⟨⟨m, sA'⟩, raw⟩ hne
        simp only [ite_eq_right_iff]; intro heq
        by_cases hmem : ((m, sA'), raw) ∈
            (roRunLog H (P.aliceStep ⟨k, hk⟩ vA.init.lastState (List.ofFn (Fin.init T)))).support
        · have hlen : raw.length ≤ P.aliceTurnBound ⟨k, hk⟩ := by
            simpa [aliceTurnBound, hsp] using roRunLog_length_le_of_isQueryBounded H
              (P.aliceStep_bounded ⟨k, hk⟩ vA.init.lastState (List.ofFn (Fin.init T)) hsp) hmem
          simp only [hlen, ↓reduceDIte, Prod.mk.injEq] at heq
          rcases heq with ⟨hT, hvA, _⟩
          have hm : m = T (Fin.last k) := by
            simpa [Fin.snoc_last] using (congrFun hT (Fin.last k)).symm
          have hs : sA' = vA.lastState := by
            simpa [AliceRun.lastState, AliceRun.snoc, Fin.snoc_last] using
              (congrArg AliceRun.lastState hvA).symm
          have hraw : raw = (vA.log (Fin.last k)).entries := by
            simpa [AliceRun.snoc, Fin.snoc_last] using
              (congrArg (fun x => (x.log (Fin.last k)).entries) hvA).symm
          exact absurd (Prod.ext (Prod.ext hm hs) hraw) hne
        · exact (PMF.apply_eq_zero_iff _ _).mpr hmem
    · simp only [hBs, ↓reduceIte, mul_zero]
      refine tsum_eq_zero_of_all fun p => by
        simp only [ite_eq_right_iff]; intro heq; exfalso; apply hBs
        simpa [BobRun.lastState, BobRun.snoc, Fin.snoc_last] using
          congrArg (fun x => x.2.2.lastState) heq
  · rintro ⟨T0, vA0, vB0⟩ hne
    simp only [hsp, ↓reduceDIte, PMF.map_apply, mul_eq_zero]
    right
    exact tsum_eq_zero_of_all fun p => by
      simp only [ite_eq_right_iff]; intro heq; exact absurd (snoc_triple_init_eq heq) hne

/-- Single-turn mass calculation for `execPrefix` when Bob speaks. -/
private theorem execPrefix_step_bob (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq P.StateA] {k : ℕ} {hk : k + 1 ≤ P.rounds} (H : Query → Digest)
    (hsp : P.speaker ⟨k, hk⟩ = true)
    (T : Fin (k + 1) → Msg) (vA : AliceRun P (k + 1) hk) (vB : BobRun P (k + 1) hk) :
    execPrefix P (k + 1) hk H (T, vA, vB) =
      execPrefix P k (Nat.le_of_succ_le hk) H (Fin.init T, vA.init, vB.init) *
        roRunLog H (P.bobStep ⟨k, hk⟩ vB.init.lastState (List.ofFn (Fin.init T)))
          ((T (Fin.last k), vB.lastState), (vB.log (Fin.last k)).entries) *
        (if vA.lastState = vA.init.lastState then 1 else 0) := by
  classical
  rw [execPrefix, PMF.bind_apply, tsum_eq_single (Fin.init T, vA.init, vB.init)]
  · simp only [hsp, Bool.true_eq_false, ↓reduceDIte, PMF.map_apply, mul_assoc]
    congr 1
    have hAzero : vA.log (Fin.last k) = BoundedLog.nil :=
      boundedLog_eq_nil_of_zero (by simp [aliceTurnBound, hsp]) _
    by_cases hAs : vA.lastState = vA.init.lastState
    · simp only [hAs, ↓reduceIte, mul_one]
      have hsnocA : vA.init.snoc vA.init.lastState BoundedLog.nil = vA := by
        rw [← hAs, ← hAzero, vA.snoc_init]
      rw [tsum_eq_single ((T (Fin.last k), vB.lastState), (vB.log (Fin.last k)).entries)]
      · have hlen : (vB.log (Fin.last k)).entries.length ≤ P.bobTurnBound ⟨k, hk⟩ :=
          (vB.log (Fin.last k)).length_le
        have hsnocB : vB.init.snoc vB.lastState ⟨(vB.log (Fin.last k)).entries, hlen⟩ = vB :=
          vB.snoc_init
        simp [hlen, Fin.snoc_init_self, hsnocA, hsnocB]
      · rintro ⟨⟨m, sB'⟩, raw⟩ hne
        simp only [ite_eq_right_iff]; intro heq
        by_cases hmem : ((m, sB'), raw) ∈
            (roRunLog H (P.bobStep ⟨k, hk⟩ vB.init.lastState (List.ofFn (Fin.init T)))).support
        · have hlen : raw.length ≤ P.bobTurnBound ⟨k, hk⟩ := by
            simpa [bobTurnBound, hsp] using roRunLog_length_le_of_isQueryBounded H
              (P.bobStep_bounded ⟨k, hk⟩ vB.init.lastState (List.ofFn (Fin.init T)) hsp) hmem
          simp only [hlen, ↓reduceDIte, Prod.mk.injEq] at heq
          rcases heq with ⟨hT, _, hvB⟩
          have hm : m = T (Fin.last k) := by
            simpa [Fin.snoc_last] using (congrFun hT (Fin.last k)).symm
          have hs : sB' = vB.lastState := by
            simpa [BobRun.lastState, BobRun.snoc, Fin.snoc_last] using
              (congrArg BobRun.lastState hvB).symm
          have hraw : raw = (vB.log (Fin.last k)).entries := by
            simpa [BobRun.snoc, Fin.snoc_last] using
              (congrArg (fun x => (x.log (Fin.last k)).entries) hvB).symm
          exact absurd (Prod.ext (Prod.ext hm hs) hraw) hne
        · exact (PMF.apply_eq_zero_iff _ _).mpr hmem
    · simp only [hAs, ↓reduceIte, mul_zero]
      refine tsum_eq_zero_of_all fun p => by
        simp only [ite_eq_right_iff]; intro heq; exfalso; apply hAs
        simpa [AliceRun.lastState, AliceRun.snoc, Fin.snoc_last] using
          congrArg (fun x => x.2.1.lastState) heq
  · rintro ⟨T0, vA0, vB0⟩ hne
    simp only [hsp, Bool.true_eq_false, ↓reduceDIte, PMF.map_apply, mul_eq_zero]
    right
    exact tsum_eq_zero_of_all fun p => by
      simp only [ite_eq_right_iff]; intro heq; exact absurd (snoc_triple_init_eq heq) hne

/-- Base case (`k = 0`) of `execPrefix_apply`. -/
private theorem execPrefix_apply_zero (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq Msg]
    [DecidableEq P.StateA] [DecidableEq P.StateB]
    (hk : 0 ≤ P.rounds) (H : Query → Digest)
    (T : Fin 0 → Msg) (vA : AliceRun P 0 hk) (vB : BobRun P 0 hk) :
    open scoped Classical in
    execPrefix P 0 hk H (T, vA, vB) =
      (if roAgreesLog H vA.allLog ∧ roAgreesLog H vB.allLog then 1 else 0) *
        aliceRunWeight P 0 hk T vA * bobRunWeight P 0 hk T vB := by
  classical
  have hT : T = Fin.elim0 := funext fun i => i.elim0
  have hA_eq : vA = ⟨fun _ => P.initA, fun r => r.elim0⟩ ↔ vA.state 0 = P.initA := by
    cases vA with
    | mk st lg =>
      refine ⟨fun h => by cases h; rfl, fun h => ?_⟩
      simp only [AliceRun.mk.injEq]
      exact ⟨funext fun i => by fin_cases i; exact h, funext fun i => i.elim0⟩
  have hB_eq : vB = ⟨fun _ => P.initB, fun r => r.elim0⟩ ↔ vB.state 0 = P.initB := by
    cases vB with
    | mk st lg =>
      refine ⟨fun h => by cases h; rfl, fun h => ?_⟩
      simp only [BobRun.mk.injEq]
      exact ⟨funext fun i => by fin_cases i; exact h, funext fun i => i.elim0⟩
  simp only [execPrefix, PMF.pure_apply, Prod.mk.injEq, hT, true_and, hA_eq, hB_eq,
    aliceRunWeight, bobRunWeight, AliceRun.allLog, BobRun.allLog, List.finRange_zero,
    List.flatMap_nil, roAgreesLog, List.not_mem_nil, false_implies, implies_true, and_self,
    ↓reduceIte, Finset.univ_eq_empty, Finset.prod_empty, mul_one, one_mul]
  by_cases ha : vA.state 0 = P.initA <;> by_cases hb : vB.state 0 = P.initB <;> simp [ha, hb]

/-- Exact pointwise formula for `execPrefix`: the oracle enters only through agreement indicators
with Alice's and Bob's logs, multiplying their independent intrinsic weights. -/
theorem execPrefix_apply (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq Msg]
    [DecidableEq P.StateA] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (H : Query → Digest)
    (T : Fin k → Msg) (vA : AliceRun P k hk) (vB : BobRun P k hk) :
    open scoped Classical in
    execPrefix P k hk H (T, vA, vB) =
      (if roAgreesLog H vA.allLog ∧ roAgreesLog H vB.allLog then 1 else 0) *
        aliceRunWeight P k hk T vA * bobRunWeight P k hk T vB := by
  classical
  induction k with
  | zero => exact execPrefix_apply_zero P hk H T vA vB
  | succ k ih =>
    cases hsp : P.speaker ⟨k, hk⟩ with
    | false =>
      rw [execPrefix_step_alice P H hsp T vA vB, ih (Nat.le_of_succ_le hk),
        roRunLog_apply_eq_intrinsicWeight, aliceRunWeight_succ, bobRunWeight_succ]
      have hBnil : (vB.log (Fin.last k)).entries = [] := by
        rw [boundedLog_eq_nil_of_zero (by simp [bobTurnBound, hsp]) (vB.log (Fin.last k))]; rfl
      have hAgA : roAgreesLog H vA.allLog ↔
          roAgreesLog H vA.init.allLog ∧ roAgreesLog H (vA.log (Fin.last k)).entries := by
        simpa [vA.snoc_init] using AliceRun.roAgreesLog_snoc H vA.init vA.lastState
          (vA.log (Fin.last k))
      have hAgB : roAgreesLog H vB.allLog ↔ roAgreesLog H vB.init.allLog := by
        have h := BobRun.roAgreesLog_snoc H vB.init vB.lastState (vB.log (Fin.last k))
        rw [vB.snoc_init, hBnil] at h; simpa [roAgreesLog] using h
      simp only [hsp, Bool.false_eq_true, ↓reduceIte, hAgA, hAgB]
      by_cases h1 : roAgreesLog H vA.init.allLog <;>
        by_cases h2 : roAgreesLog H (vA.log (Fin.last k)).entries <;>
        by_cases h3 : roAgreesLog H vB.init.allLog <;>
        simp [h1, h2, h3, mul_assoc, mul_left_comm, mul_comm]
    | true =>
      rw [execPrefix_step_bob P H hsp T vA vB, ih (Nat.le_of_succ_le hk),
        roRunLog_apply_eq_intrinsicWeight, aliceRunWeight_succ, bobRunWeight_succ]
      have hAnil : (vA.log (Fin.last k)).entries = [] := by
        rw [boundedLog_eq_nil_of_zero (by simp [aliceTurnBound, hsp]) (vA.log (Fin.last k))]; rfl
      have hAgB : roAgreesLog H vB.allLog ↔
          roAgreesLog H vB.init.allLog ∧ roAgreesLog H (vB.log (Fin.last k)).entries := by
        simpa [vB.snoc_init] using BobRun.roAgreesLog_snoc H vB.init vB.lastState
          (vB.log (Fin.last k))
      have hAgA : roAgreesLog H vA.allLog ↔ roAgreesLog H vA.init.allLog := by
        have h := AliceRun.roAgreesLog_snoc H vA.init vA.lastState (vA.log (Fin.last k))
        rw [vA.snoc_init, hAnil] at h; simpa [roAgreesLog] using h
      simp only [hsp, Bool.true_eq_false, ↓reduceIte, hAgA, hAgB]
      by_cases h1 : roAgreesLog H vA.init.allLog <;>
        by_cases h2 : roAgreesLog H (vB.log (Fin.last k)).entries <;>
        by_cases h3 : roAgreesLog H vB.init.allLog <;>
        simp [h1, h2, h3, mul_assoc, mul_comm]

/-! ### Full execution, KeyExchange bridge, and Disjoint-Run Factorization -/

/-- Joint distribution of `(H, T, vA, vB)` over a uniform random oracle for the first `k` turns. -/
@[expose] noncomputable def fullPrefixLaw (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (k : ℕ) (hk : k ≤ P.rounds) :
    PMF ((Query → Digest) × (Fin k → Msg) × AliceRun P k hk × BobRun P k hk) :=
  (roUniformOracle Query Digest).bind fun H => (execPrefix P k hk H).map (H, ·)

/-- Real joint distribution of `(T, vA, vB)` under a uniform random oracle for a full run. -/
@[expose] noncomputable def jointFullLaw (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] :
    PMF ((Fin P.rounds → Msg) × AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl) :=
  (roUniformOracle Query Digest).bind fun H => execPrefix P P.rounds le_rfl H

/-- Real probability that Alice and Bob agree on the same key in a full ROM execution. -/
@[expose] noncomputable def agreementProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] : ℝ :=
  ((jointFullLaw P).toOuterMeasure
    {x | P.aliceKey x.2.1.lastState (List.ofFn x.1) =
         P.bobKey x.2.2.lastState (List.ofFn x.1)}).toReal

/-- Bridge an interactive ROM key-agreement protocol to `Cslib.Crypto.KeyExchange`. -/
@[expose] noncomputable def toKeyExchange (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] :
    Cslib.Crypto.KeyExchange (List Msg) (fun _ => Key) where
  execute _ := (jointFullLaw P).map fun (T, vA, vB) =>
    { transcript := List.ofFn T
      aliceKey := P.aliceKey vA.lastState (List.ofFn T)
      bobKey := P.bobKey vB.lastState (List.ofFn T) }

/-- Real eavesdropper view `(transcript, aliceKey)` under `Cslib.Crypto.KeyExchange.View`. -/
@[expose] noncomputable def keyExchangeRealView (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] :
    PMF (Cslib.Crypto.KeyExchange.View (List Msg) (fun _ => Key)) :=
  Cslib.Crypto.KeyExchange.realView (P.toKeyExchange.execute 0)

/-- `toKeyExchange` is `KeyExchange.Correct` iff `agreementProb P = 1`. -/
theorem toKeyExchange_correct_iff (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] :
    P.toKeyExchange.Correct ↔ P.agreementProb = 1 := by
  let S : Set ((Fin P.rounds → Msg) × AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl) :=
    {x | P.aliceKey x.2.1.lastState (List.ofFn x.1) = P.bobKey x.2.2.lastState (List.ofFn x.1)}
  have hiff : P.toKeyExchange.Correct ↔ (jointFullLaw P).toOuterMeasure Sᶜ = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    simp only [Cslib.Crypto.KeyExchange.Correct, toKeyExchange, PMF.mem_support_map_iff,
      Set.mem_compl_iff, Set.mem_ofPred_eq, S]
    constructor
    · intro h x hmem hx
      exact hx (h 0 _ ⟨x, hmem, rfl⟩)
    · rintro h _ _ ⟨x, hmem, rfl⟩
      by_contra hne
      exact h hmem hne
  rw [hiff, agreementProb]
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (jointFullLaw P) S
  constructor
  · intro h0
    rw [h0, ENNReal.toReal_zero, add_zero] at hadd
    exact hadd
  · intro h1
    have hcr : ((jointFullLaw P).toOuterMeasure Sᶜ).toReal = 0 := by linarith
    exact (ENNReal.toReal_eq_zero_iff _).mp hcr |>.resolve_right
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)

/-- Alice's independent consistent weight `P_A(vA | E_tab)` on transcript `T` under `complete E`. -/
@[expose] noncomputable def aliceIndepWeight (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [DecidableEq P.StateA]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest)
    (T : Fin k → Msg) (vA : AliceRun P k hk) : ℝ :=
  (aliceRunWeight P k hk T vA).toReal *
    ((Cslib.RandomOracle.complete (roUniformDist Query Digest) E).toOuterMeasure
      {H | roAgreesLog H vA.allLog}).toReal

/-- Bob's independent consistent weight `P_B(vB | E_tab)` on transcript `T` under `complete E`. -/
@[expose] noncomputable def bobIndepWeight (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest)
    (T : Fin k → Msg) (vB : BobRun P k hk) : ℝ :=
  (bobRunWeight P k hk T vB).toReal *
    ((Cslib.RandomOracle.complete (roUniformDist Query Digest) E).toOuterMeasure
      {H | roAgreesLog H vB.allLog}).toReal

/-- Nonnegativity of `aliceIndepWeight`. -/
theorem aliceIndepWeight_nonneg (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [DecidableEq P.StateA]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest)
    (T : Fin k → Msg) (vA : AliceRun P k hk) :
    0 ≤ aliceIndepWeight P k hk E T vA :=
  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Nonnegativity of `bobIndepWeight`. -/
theorem bobIndepWeight_nonneg (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest)
    (T : Fin k → Msg) (vB : BobRun P k hk) :
    0 ≤ bobIndepWeight P k hk E T vB :=
  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Real joint probability of `(T, vA, vB)` together with `roAgreesCache H E`. -/
@[expose] noncomputable def realRunWithCacheProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest)
    (T : Fin k → Msg) (vA : AliceRun P k hk) (vB : BobRun P k hk) : ℝ :=
  ((fullPrefixLaw P k hk).toOuterMeasure
    {x | roAgreesCache x.1 E ∧ x.2 = (T, vA, vB)}).toReal

/-- `aliceRunWeight` is at most `1`. -/
theorem aliceRunWeight_le_one (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq Msg] [DecidableEq P.StateA]
    (k : ℕ) (hk : k ≤ P.rounds) (T : Fin k → Msg) (vA : AliceRun P k hk) :
    aliceRunWeight P k hk T vA ≤ 1 := by
  unfold aliceRunWeight
  have h1 : (if vA.state 0 = P.initA then (1 : ℝ≥0∞) else 0) ≤ 1 := by split_ifs <;> simp
  have h2 : (∏ r : Fin k,
      let r' : Fin P.rounds := ⟨r.1, lt_of_lt_of_le r.2 hk⟩
      if P.speaker r' = false then
        roIntrinsicWeight (P.aliceStep r' (vA.state r.castSucc) (transcriptPrefix T r))
          (T r, vA.state r.succ) (vA.log r).entries
      else
        if vA.state r.succ = vA.state r.castSucc then 1 else 0) ≤ 1 := by
    refine Finset.prod_le_one fun r _ => ?_
    dsimp only
    split_ifs
    · exact roIntrinsicWeight_le_one _ _ _
    · exact le_rfl
    · exact zero_le
  exact (mul_le_mul' h1 h2).trans_eq (one_mul 1)

/-- `bobRunWeight` is at most `1`. -/
theorem bobRunWeight_le_one (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq Msg] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T : Fin k → Msg) (vB : BobRun P k hk) :
    bobRunWeight P k hk T vB ≤ 1 := by
  unfold bobRunWeight
  have h1 : (if vB.state 0 = P.initB then (1 : ℝ≥0∞) else 0) ≤ 1 := by split_ifs <;> simp
  have h2 : (∏ r : Fin k,
      let r' : Fin P.rounds := ⟨r.1, lt_of_lt_of_le r.2 hk⟩
      if P.speaker r' = true then
        roIntrinsicWeight (P.bobStep r' (vB.state r.castSucc) (transcriptPrefix T r))
          (T r, vB.state r.succ) (vB.log r).entries
      else
        if vB.state r.succ = vB.state r.castSucc then 1 else 0) ≤ 1 := by
    refine Finset.prod_le_one fun r _ => ?_
    dsimp only
    split_ifs
    · exact roIntrinsicWeight_le_one _ _ _
    · exact le_rfl
    · exact zero_le
  exact (mul_le_mul' h1 h2).trans_eq (one_mul 1)

/-- Express `realRunWithCacheProb` as intrinsic weights times oracle-agreement probability. -/
theorem realRunWithCacheProb_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [DecidableEq P.StateA] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest)
    (T : Fin k → Msg) (vA : AliceRun P k hk) (vB : BobRun P k hk) :
    realRunWithCacheProb P k hk E T vA vB =
      (aliceRunWeight P k hk T vA).toReal * (bobRunWeight P k hk T vB).toReal *
        ((roUniformOracle Query Digest).toOuterMeasure
          {H | roAgreesLog H vA.allLog ∧ roAgreesLog H vB.allLog ∧ roAgreesCache H E}).toReal := by
  classical
  unfold realRunWithCacheProb fullPrefixLaw
  have hmeas : ((roUniformOracle Query Digest).bind fun H => (execPrefix P k hk H).map (H, ·)
      ).toOuterMeasure {x | roAgreesCache x.1 E ∧ x.2 = (T, vA, vB)} =
      ∑ H : Query → Digest,
        if roAgreesCache H E then
          roUniformOracle Query Digest H * execPrefix P k hk H (T, vA, vB)
        else 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_prod', tsum_fintype]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [tsum_eq_single (T, vA, vB)]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, and_true,
        Cslib.Probability.PMF.bind_map_prodMk_apply]
    · intro x hx
      simp [Set.mem_ofPred_eq, hx]
  rw [hmeas]
  have hpt (H : Query → Digest) :
      (if roAgreesCache H E then
        roUniformOracle Query Digest H * execPrefix P k hk H (T, vA, vB) else 0) =
      (if roAgreesLog H vA.allLog ∧ roAgreesLog H vB.allLog ∧ roAgreesCache H E then
        roUniformOracle Query Digest H else 0) *
        (aliceRunWeight P k hk T vA * bobRunWeight P k hk T vB) := by
    rw [execPrefix_apply]
    by_cases h1 : roAgreesLog H vA.allLog <;>
      by_cases h2 : roAgreesLog H vB.allLog <;>
      by_cases h3 : roAgreesCache H E <;>
      simp [h1, h2, h3]
  simp_rw [hpt, ← Finset.sum_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_sum (fun H _ => by
    split_ifs <;> simp [PMF.apply_ne_top])]
  have hsum : (∑ H : Query → Digest,
      (if roAgreesLog H vA.allLog ∧ roAgreesLog H vB.allLog ∧ roAgreesCache H E then
        roUniformOracle Query Digest H else 0).toReal) =
      ((roUniformOracle Query Digest).toOuterMeasure
        {H | roAgreesLog H vA.allLog ∧ roAgreesLog H vB.allLog ∧ roAgreesCache H E}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    exact Finset.sum_congr rfl fun H _ => by simp only [Set.mem_ofPred_eq]; split_ifs <;> simp
  rw [hsum]; ring

/-- **Disjoint-Run Factorization Lemma** (Impagliazzo–Rudich '89, Barak–Mahmoody '09):
for every pair of runs `(vA, vB)` whose query intersection is covered by Eve's cache
(`vA.queries ∩ vB.queries ⊆ roCacheDom E`), the joint probability factors exactly as
`Pr[E_tab] * P_A(vA | E_tab) * P_B(vB | E_tab)`. -/
theorem posterior_eq_prod_on_disjoint (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [DecidableEq P.StateA] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest)
    (T : Fin k → Msg) (vA : AliceRun P k hk) (vB : BobRun P k hk)
    (hdisj : ¬ HasIntersection vA.queries vB.queries (roCacheDom E)) :
    realRunWithCacheProb P k hk E T vA vB =
      ((roUniformOracle Query Digest).toOuterMeasure {H | roAgreesCache H E}).toReal *
        aliceIndepWeight P k hk E T vA * bobIndepWeight P k hk E T vB := by
  have hsub : roLogQueries vA.allLog ∩ roLogQueries vB.allLog ⊆ roCacheDom E :=
    (not_hasIntersection_iff_inter_subset _ _ _).mp hdisj
  rw [realRunWithCacheProb_eq, roAgreesLog_prod_factorization E vA.allLog vB.allLog hsub,
    aliceIndepWeight, bobIndepWeight]
  ring

/-! ### Key-Recovery Inequality from Disjoint-Run Factorization -/

/-- Positive-total-weight case of `key_recovery_step_b`. -/
private theorem key_recovery_step_b_pos {α K : Type*} [Fintype α] [DecidableEq K]
    (w : α → ℝ) (u : ℝ) (p : α → ℝ) (D : α → Prop) [∀ a, Decidable (D a)]
    (kA : α → K) (kB : K)
    (hw : ∀ a, 0 ≤ w a) (hu : 0 ≤ u) (hp : ∀ a, 0 ≤ p a)
    (hprod : ∀ a, D a → p a = w a * u) (haPos : 0 < ∑ a, w a) :
    let aTot := ∑ a, w a
    let pB := ∑ a, p a
    (∑ a, if D a ∧ kA a = kB then w a * u else 0) ≤
      (∑ a', if kA a' = kB then (w a' / aTot) * pB else 0) +
      (∑ a', if ¬ D a' then (w a' / aTot) * pB else 0) := by
  intro aTot pB
  let WD := ∑ a, if D a then w a else 0
  let WI := ∑ a, if ¬ D a then w a else 0
  let Wmatch := ∑ a, if kA a = kB then w a else 0
  let WmatchD := ∑ a, if D a ∧ kA a = kB then w a else 0
  have hsumD : WD + WI = aTot := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by by_cases hD : D a <;> simp [hD]
  have hle1 : WmatchD ≤ Wmatch := Finset.sum_le_sum fun a _ => by
    by_cases hD : D a <;> by_cases hk : kA a = kB <;> simp [hD, hk, hw a]
  have hle2 : WmatchD ≤ WD := Finset.sum_le_sum fun a _ => by
    by_cases hD : D a <;> by_cases hk : kA a = kB <;> simp [hD, hk, hw a]
  have hWD_u : WD * u ≤ pB := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => by by_cases hD : D a <;> simp [hD, hprod, hp]
  have hWmatchD_u : (∑ a, if D a ∧ kA a = kB then w a * u else 0) = WmatchD * u := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  have hWD_nn : 0 ≤ WD := Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hw a]
  have hWI_nn : 0 ≤ WI := Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hw a]
  have hWm_nn : 0 ≤ Wmatch := Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hw a]
  have hmain : aTot * (WmatchD * u) ≤ (Wmatch + WI) * pB := calc
    aTot * (WmatchD * u) = WD * (WmatchD * u) + WI * (WmatchD * u) := by rw [← hsumD]; ring
    _ ≤ WD * (Wmatch * u) + WI * (WD * u) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle1 hu) hWD_nn)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle2 hu) hWI_nn)
    _ = (Wmatch + WI) * (WD * u) := by ring
    _ ≤ (Wmatch + WI) * pB := mul_le_mul_of_nonneg_left hWD_u (add_nonneg hWm_nn hWI_nn)
  have hdiv : WmatchD * u ≤ (Wmatch / aTot) * pB + (WI / aTot) * pB := by
    rw [← add_mul, ← add_div, div_mul_eq_mul_div, le_div_iff₀ haPos, mul_comm]; exact hmain
  have hE1 : (∑ a', if kA a' = kB then (w a' / aTot) * pB else 0) = (Wmatch / aTot) * pB := by
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  have hE2 : (∑ a', if ¬ D a' then (w a' / aTot) * pB else 0) = (WI / aTot) * pB := by
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  rw [hWmatchD_u, hE1, hE2]; exact hdiv

/-- Pointwise per-`b` step of `key_recovery_algebraic_bound`. -/
private theorem key_recovery_step_b {α K : Type*} [Fintype α] [DecidableEq K]
    (w : α → ℝ) (u : ℝ) (p : α → ℝ) (D : α → Prop) [∀ a, Decidable (D a)]
    (kA : α → K) (kB : K)
    (hw : ∀ a, 0 ≤ w a) (hu : 0 ≤ u) (hp : ∀ a, 0 ≤ p a)
    (hprod : ∀ a, D a → p a = w a * u) :
    let aTot := ∑ a, w a
    let pB := ∑ a, p a
    (∑ a, if kA a = kB then p a else 0) ≤
      (if aTot = 0 then 0 else ∑ a', if kA a' = kB then (w a' / aTot) * pB else 0) +
      (∑ a, if ¬ D a then p a else 0) +
      (if aTot = 0 then 0 else ∑ a', if ¬ D a' then (w a' / aTot) * pB else 0) := by
  intro aTot pB
  have hsplit : (∑ a, if kA a = kB then p a else 0) ≤
      (∑ a, if D a ∧ kA a = kB then w a * u else 0) +
      (∑ a, if ¬ D a then p a else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases hD : D a <;> by_cases hk : kA a = kB <;> simp [hD, hk, hprod, hp]
  by_cases ha0 : aTot = 0
  · have hw0 : ∀ a, w a = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hw x).mp ha0 a (Finset.mem_univ a)
    have hD0 : (∑ a, if D a ∧ kA a = kB then w a * u else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [hw0 a]
    simp only [ha0, ↓reduceIte, zero_add, add_zero]; linarith
  · have haPos : 0 < aTot := lt_of_le_of_ne (Finset.sum_nonneg fun a _ => hw a) (Ne.symm ha0)
    have hpos := key_recovery_step_b_pos w u p D kA kB hw hu hp hprod haPos
    simp only [ha0, ↓reduceIte]; linarith

/-- Core algebraic inequality for key recovery from independent consistent posterior sampling. -/
theorem key_recovery_algebraic_bound {α β K : Type*} [Fintype α] [Fintype β] [DecidableEq K]
    (w : α → ℝ) (u : β → ℝ) (p : α → β → ℝ) (D : α → β → Prop) [∀ a b, Decidable (D a b)]
    (kA : α → K) (kB : β → K)
    (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b) (hp : ∀ a b, 0 ≤ p a b)
    (hprod : ∀ a b, D a b → p a b = w a * u b) :
    let aTot := ∑ a, w a
    let pB := fun b => ∑ a, p a b
    (∑ a, ∑ b, if kA a = kB b then p a b else 0) ≤
      (if aTot = 0 then 0 else
        ∑ a', ∑ b, if kA a' = kB b then (w a' / aTot) * pB b else 0) +
      (∑ a, ∑ b, if ¬ D a b then p a b else 0) +
      (if aTot = 0 then 0 else
        ∑ a', ∑ b, if ¬ D a' b then (w a' / aTot) * pB b else 0) := by
  intro aTot pB
  have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
    key_recovery_step_b w (u b) (fun a => p a b) (fun a => D a b) kA (kB b)
      hw (hu b) (fun a => hp a b) (fun a hD => hprod a b hD)
  simp only [Finset.sum_add_distrib] at hsum
  have hswap1 : (∑ b : β, ∑ a : α, if kA a = kB b then p a b else 0) =
      ∑ a : α, ∑ b : β, if kA a = kB b then p a b else 0 := Finset.sum_comm
  have hswap2 : (∑ b : β, ∑ a : α, if ¬ D a b then p a b else 0) =
      ∑ a : α, ∑ b : β, if ¬ D a b then p a b else 0 := Finset.sum_comm
  rw [hswap1, hswap2] at hsum
  by_cases ha0 : aTot = 0
  · simp only [show (∑ a, w a) = aTot from rfl, ha0, ↓reduceIte, Finset.sum_const_zero,
      zero_add, add_zero] at hsum ⊢
    exact hsum
  · simp only [show (∑ a, w a) = aTot from rfl, ha0, ↓reduceIte] at hsum ⊢
    rw [Finset.sum_comm (f := fun b a' => if kA a' = kB b then (w a' / aTot) * pB b else 0),
      Finset.sum_comm (f := fun b a' => if ¬ D a' b then (w a' / aTot) * pB b else 0)] at hsum
    exact hsum

/-- Total independent Alice weight `a_tot(T, E)` for a full execution consistent with `(T, E)`. -/
@[expose] noncomputable def aliceIndepTotal (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    (E : ROCache Query Digest) (T : Fin P.rounds → Msg) : ℝ :=
  ∑ vA : AliceRun P P.rounds le_rfl, aliceIndepWeight P P.rounds le_rfl E T vA

/-- Alice's independent consistent posterior weight `a(T, E, k) / a_tot(T, E)` on key `k`. -/
@[expose] noncomputable def alicePosteriorKeyProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [DecidableEq Key]
    (E : ROCache Query Digest) (T : Fin P.rounds → Msg) (k : Key) : ℝ :=
  let aTot := aliceIndepTotal P E T
  if aTot = 0 then 0 else
    (∑ vA : AliceRun P P.rounds le_rfl,
      if P.aliceKey vA.lastState (List.ofFn T) = k then
        aliceIndepWeight P P.rounds le_rfl E T vA
      else 0) / aTot

/-- Conditional independent-intersection probability given `(T, E)` and Bob's run `vB`. -/
@[expose] noncomputable def indepIntersectionCondProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    (E : ROCache Query Digest) (T : Fin P.rounds → Msg) (vB : BobRun P P.rounds le_rfl) : ℝ :=
  open scoped Classical in
  let aTot := aliceIndepTotal P E T
  if aTot = 0 then 0 else
    (∑ vA' : AliceRun P P.rounds le_rfl,
      if HasIntersection vA'.queries vB.queries (roCacheDom E) then
        aliceIndepWeight P P.rounds le_rfl E T vA'
      else 0) / aTot

/-- Inner oracle-summation identity for `eve_fiber_decomp`. -/
private theorem eve_fiber_decomp_inner (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Finite Msg] [Finite P.StateA] [Finite P.StateB]
    (eveCache : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest)
    (eveValid : (Fin P.rounds → Msg) → ROCache Query Digest → Prop)
    (heve : ∀ H T E, eveCache H T = E ↔ eveValid T E ∧ roAgreesCache H E)
    (f : (Fin P.rounds → Msg) → ROCache Query Digest →
      AliceRun P P.rounds le_rfl → BobRun P P.rounds le_rfl → ℝ)
    (T : Fin P.rounds → Msg) (vA : AliceRun P P.rounds le_rfl)
    (vB : BobRun P P.rounds le_rfl) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ H : Query → Digest, (μ (H, T, vA, vB)).toReal * f T (eveCache H T) vA vB) =
      ∑ E : ROCache Query Digest,
        if eveValid T E then
          realRunWithCacheProb P P.rounds le_rfl E T vA vB * f T E vA vB else 0 := by
  classical
  have : Fintype Msg := Fintype.ofFinite Msg
  have : Fintype P.StateA := Fintype.ofFinite P.StateA
  have : Fintype P.StateB := Fintype.ofFinite P.StateB
  intro μ
  have h1 : (∑ H : Query → Digest, (μ (H, T, vA, vB)).toReal * f T (eveCache H T) vA vB) =
      ∑ E : ROCache Query Digest,
        (∑ H : Query → Digest, if eveCache H T = E then (μ (H, T, vA, vB)).toReal else 0) *
          f T E vA vB := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.sum_eq_single (eveCache H T)]
    · simp
    · intro E _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  refine Finset.sum_congr rfl fun E _ => ?_
  by_cases hv : eveValid T E
  · simp only [hv, ↓reduceIte]; congr 1
    unfold realRunWithCacheProb
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.sum_eq_single (T, vA, vB)]
    · simp [heve H T E, hv, μ]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hv, ↓reduceIte]
    have hzero : (∑ H : Query → Digest,
        if eveCache H T = E then (μ (H, T, vA, vB)).toReal else 0) = 0 :=
      Finset.sum_eq_zero fun H _ => by
        have : eveCache H T ≠ E := fun h => hv ((heve H T E).mp h).1
        simp [this]
    rw [hzero, zero_mul]

/-- Fiber decomposition of expectations over `fullPrefixLaw` by `(T, E)`. -/
private theorem eve_fiber_decomp (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (eveCache : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest)
    (eveValid : (Fin P.rounds → Msg) → ROCache Query Digest → Prop)
    (heve : ∀ H T E, eveCache H T = E ↔ eveValid T E ∧ roAgreesCache H E)
    (f : (Fin P.rounds → Msg) → ROCache Query Digest →
      AliceRun P P.rounds le_rfl → BobRun P P.rounds le_rfl → ℝ) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, (μ x).toReal * f x.2.1 (eveCache x.1 x.2.1) x.2.2.1 x.2.2.2) =
      ∑ T : Fin P.rounds → Msg, ∑ E : ROCache Query Digest,
        if eveValid T E then
          ∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB * f T E vA vB
        else 0 := by
  classical
  intro μ
  calc (∑ x, (μ x).toReal * f x.2.1 (eveCache x.1 x.2.1) x.2.2.1 x.2.2.2)
      = ∑ H, ∑ T, ∑ vA, ∑ vB, (μ (H, T, vA, vB)).toReal * f T (eveCache H T) vA vB := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ T, ∑ vA, ∑ vB, ∑ H, (μ (H, T, vA, vB)).toReal * f T (eveCache H T) vA vB := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ T, ∑ vA, ∑ vB, ∑ E,
          if eveValid T E then
            realRunWithCacheProb P P.rounds le_rfl E T vA vB * f T E vA vB else 0 :=
        Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun vA _ =>
          Finset.sum_congr rfl fun vB _ =>
            eve_fiber_decomp_inner P eveCache eveValid heve f T vA vB
    _ = ∑ T, ∑ E, if eveValid T E then
          ∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB * f T E vA vB else 0 := by
        refine Finset.sum_congr rfl fun T _ => ?_
        have h1 : ∀ vA, (∑ vB, ∑ E, if eveValid T E then
              realRunWithCacheProb P P.rounds le_rfl E T vA vB * f T E vA vB else 0) =
            ∑ E, ∑ vB, if eveValid T E then
              realRunWithCacheProb P P.rounds le_rfl E T vA vB * f T E vA vB else 0 :=
          fun _ => Finset.sum_comm
        simp_rw [h1]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun E _ => by by_cases hv : eveValid T E <;> simp [hv]

/-- Helper rewriting a posterior-weighted sum over `(vA, vB)`. -/
private theorem eve_fiber_weighted_sum {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (p : α → β → ℝ) (Q : α → β → Prop) [∀ a b, Decidable (Q a b)] :
    (∑ a, ∑ b, p a b *
      (if ∑ a', w a' = 0 then 0 else (∑ a', if Q a' b then w a' else 0) / ∑ a', w a')) =
    if ∑ a', w a' = 0 then 0 else
      ∑ a', ∑ b, if Q a' b then (w a' / ∑ x, w x) * ∑ a, p a b else 0 := by
  rw [Finset.sum_comm]
  by_cases h0 : ∑ a', w a' = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, mul_comm, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a' _ => by split_ifs <;> ring

/-- Per-`(T, E)` fiber inequality for `eve_key_recovery_ge`. -/
theorem eve_fiber_recovery_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB] [DecidableEq Key]
    (T : Fin P.rounds → Msg) (E : ROCache Query Digest) :
    open scoped Classical in
    (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
      if P.aliceKey vA.lastState (List.ofFn T) = P.bobKey vB.lastState (List.ofFn T)
      then 1 else 0) ≤
    (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
      alicePosteriorKeyProb P E T (P.bobKey vB.lastState (List.ofFn T))) +
    (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
      if HasIntersection vA.queries vB.queries (roCacheDom E) then 1 else 0) +
    (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
      indepIntersectionCondProb P E T vB) := by
  classical
  let cE := ((roUniformOracle Query Digest).toOuterMeasure {H | roAgreesCache H E}).toReal
  let w := fun vA => aliceIndepWeight P P.rounds le_rfl E T vA
  let u := fun vB => cE * bobIndepWeight P P.rounds le_rfl E T vB
  let p := fun vA vB => realRunWithCacheProb P P.rounds le_rfl E T vA vB
  let D := fun (vA : AliceRun P P.rounds le_rfl) (vB : BobRun P P.rounds le_rfl) =>
    ¬ HasIntersection vA.queries vB.queries (roCacheDom E)
  have hbound := key_recovery_algebraic_bound w u p D
    (fun vA => P.aliceKey vA.lastState (List.ofFn T))
    (fun vB => P.bobKey vB.lastState (List.ofFn T))
    (fun vA => aliceIndepWeight_nonneg P P.rounds le_rfl E T vA)
    (fun vB => mul_nonneg ENNReal.toReal_nonneg (bobIndepWeight_nonneg P P.rounds le_rfl E T vB))
    (fun _ _ => ENNReal.toReal_nonneg) (fun vA vB hD => by
      rw [show p vA vB = cE * w vA * bobIndepWeight P P.rounds le_rfl E T vB from
        posterior_eq_prod_on_disjoint P P.rounds le_rfl E T vA vB hD]
      simp only [u]; ring)
  have hL : (∑ vA, ∑ vB, p vA vB *
      if P.aliceKey vA.lastState (List.ofFn T) = P.bobKey vB.lastState (List.ofFn T)
      then 1 else 0) =
      ∑ vA, ∑ vB, if P.aliceKey vA.lastState (List.ofFn T) =
        P.bobKey vB.lastState (List.ofFn T) then p vA vB else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  have hI : (∑ vA, ∑ vB, p vA vB *
      if HasIntersection vA.queries vB.queries (roCacheDom E) then 1 else 0) =
      ∑ vA, ∑ vB, if ¬ D vA vB then p vA vB else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [D, not_not]; split_ifs <;> ring
  have hE := eve_fiber_weighted_sum w p
    (fun vA vB => P.aliceKey vA.lastState (List.ofFn T) = P.bobKey vB.lastState (List.ofFn T))
  have hII := eve_fiber_weighted_sum w p (fun vA vB => ¬ D vA vB)
  have hII' : (∑ vA, ∑ vB, p vA vB * indepIntersectionCondProb P E T vB) =
      ∑ vA, ∑ vB, p vA vB * (if ∑ a', w a' = 0 then 0 else
        (∑ a', if ¬ D a' vB then w a' else 0) / ∑ a', w a') :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun vB _ => congrArg _ (by
      by_cases h0 : ∑ a', w a' = 0 <;> simp only [indepIntersectionCondProb, aliceIndepTotal, w,
        h0, ↓reduceIte]
      exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ => by simp only [D, not_not]))
  rw [hL, hI, show (∑ vA, ∑ vB, p vA vB *
      alicePosteriorKeyProb P E T (P.bobKey vB.lastState (List.ofFn T))) = _ from hE, hII', hII]
  exact hbound

/-- **Key-Recovery Inequality** (Impagliazzo–Rudich '89, Barak–Mahmoody '09):
for any eavesdropper producing a deterministic cache `eveCache H T` determined by `(T, H)` via
`eveCache H T = E ↔ eveValid T E ∧ roAgreesCache H E`, sampling `k_E` from Alice's independent
consistent posterior `a(T, E, k) / a_tot(T, E)` satisfies
`Pr[k_E = k_B] ≥ Pr[k_A = k_B] - Pr_real[HasIntersection] - Pr_indep[HasIntersection]`. -/
theorem eve_key_recovery_ge (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (eveCache : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest)
    (eveValid : (Fin P.rounds → Msg) → ROCache Query Digest → Prop)
    (heve : ∀ H T E, eveCache H T = E ↔ eveValid T E ∧ roAgreesCache H E) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    let prAgree := ∑ x, (μ x).toReal *
      (if P.aliceKey x.2.2.1.lastState (List.ofFn x.2.1) =
          P.bobKey x.2.2.2.lastState (List.ofFn x.2.1) then 1 else 0)
    let prEve := ∑ x, (μ x).toReal *
      alicePosteriorKeyProb P (eveCache x.1 x.2.1) x.2.1
        (P.bobKey x.2.2.2.lastState (List.ofFn x.2.1))
    let prIntReal := ∑ x, (μ x).toReal *
      (if HasIntersection x.2.2.1.queries x.2.2.2.queries (roCacheDom (eveCache x.1 x.2.1))
       then 1 else 0)
    let prIntIndep := ∑ x, (μ x).toReal *
      indepIntersectionCondProb P (eveCache x.1 x.2.1) x.2.1 x.2.2.2
    prEve ≥ prAgree - prIntReal - prIntIndep := by
  classical
  intro μ prAgree prEve prIntReal prIntIndep
  have htotal : prAgree ≤ prEve + prIntReal + prIntIndep := by
    change (∑ x, (μ x).toReal * _) ≤ (∑ x, (μ x).toReal * _) + (∑ x, (μ x).toReal * _) +
      (∑ x, (μ x).toReal * _)
    rw [eve_fiber_decomp P eveCache eveValid heve (fun T _ vA vB =>
        if P.aliceKey vA.lastState (List.ofFn T) = P.bobKey vB.lastState (List.ofFn T)
        then 1 else 0),
      eve_fiber_decomp P eveCache eveValid heve
        (fun T E _ vB => alicePosteriorKeyProb P E T (P.bobKey vB.lastState (List.ofFn T))),
      eve_fiber_decomp P eveCache eveValid heve (fun _ E vA vB =>
        if HasIntersection vA.queries vB.queries (roCacheDom E) then 1 else 0),
      eve_fiber_decomp P eveCache eveValid heve
        (fun T E _ vB => indepIntersectionCondProb P E T vB)]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun T _ => Finset.sum_le_sum fun E _ => ?_
    by_cases hv : eveValid T E
    · simp only [hv, ↓reduceIte]; exact eve_fiber_recovery_le P T E
    · simp [hv]
  linarith

end ROMKeyAgreement

end PaperLib.InformationTheory.Cryptography.KeyExchange
