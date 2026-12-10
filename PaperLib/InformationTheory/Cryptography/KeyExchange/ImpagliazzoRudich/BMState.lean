module

public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.BipartiteGraph
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.HeavyQuery

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Barak–Mahmoody Good-Views Eavesdropper, Fiber Partition, and Query Bound

This module implements the stop-on-red heavy-query eavesdropper `bmHeavyQueryEve P δ` of
Barak–Mahmoody '09 for arbitrary-round ROM key-agreement protocols:

1. **Prefix Marginalization and Good-Views Mass**: `prefix_fiber_eq_realRun_sum`,
   `bmPrefixGoodProb`, `bmPrefixGoodQueryProb`, and bipartite-graph adapter lemmas
   (`bmGood_nonAdj_alice_le`, `bmGood_nonAdj_bob_le`, `bmGood_indepIntersection_le`).
2. **Stop-on-Red Multi-Round State**: `bmStop`, `bmPick`, `bmPrefixState`, `bmHeavyQueryEve`,
   validity characterization (`bmPrefixState_eq_iff`), fiber partition
   (`bmPrefix_fiber_partition`), monotonicity, and post-round non-heaviness.
3. **Expected Query Bound (`bmHeavyQueryEve_expected_queries_le`)**: every query asked while not
   red has conditional real probability `≥ δ / 2`, yielding `E[|E_final|] ≤ 2 * P.totalBudget / δ`.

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

/-! ### Prefix Marginalization and Good-Views Graph Weights -/

/-- Single-fiber marginalization of `execPrefix P P.rounds` onto `(T_k, vA, vB)`. -/
private theorem execPrefix_truncate_fiber (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [Fintype Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (H : Query → Digest) (T_k : Fin k → Msg)
    (vA : AliceRun P k hk) (vB : BobRun P k hk) :
    open scoped Classical in
    (∑ T : Fin P.rounds → Msg, ∑ vA' : AliceRun P P.rounds le_rfl,
      ∑ vB' : BobRun P P.rounds le_rfl,
        if truncateTranscript hk T = T_k ∧ truncateAliceRun hk vA' = vA ∧
            truncateBobRun hk vB' = vB then
          (execPrefix P P.rounds le_rfl H (T, vA', vB')).toReal else 0) =
      (execPrefix P k hk H (T_k, vA, vB)).toReal := by
  classical
  have heq := congrArg (fun p => (p (T_k, vA, vB)).toReal) (map_truncate_execPrefix P hk le_rfl H)
  rw [Cslib.Probability.PMF.map_apply_toReal] at heq
  simp only [Fintype.sum_prod_type] at heq
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_).trans heq
  simp only [Prod.mk.injEq]
  congr 1
  exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩⟩

/-- Fixed-oracle marginalization of `execPrefix P P.rounds` onto `(T_k, vA, vB)`. -/
theorem execPrefix_marginal_sum (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [Fintype Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (H : Query → Digest) (T_k : Fin k → Msg)
    (g : AliceRun P k hk → BobRun P k hk → ℝ) :
    open scoped Classical in
    (∑ T : Fin P.rounds → Msg, ∑ vA : AliceRun P P.rounds le_rfl,
      ∑ vB : BobRun P P.rounds le_rfl,
        if truncateTranscript hk T = T_k then
          (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal *
            g (truncateAliceRun hk vA) (truncateBobRun hk vB)
        else 0) =
    ∑ vA : AliceRun P k hk, ∑ vB : BobRun P k hk,
      (execPrefix P k hk H (T_k, vA, vB)).toReal * g vA vB := by
  classical
  have hexpand : ∀ (T : Fin P.rounds → Msg) (vA' : AliceRun P P.rounds le_rfl)
      (vB' : BobRun P P.rounds le_rfl),
      (if truncateTranscript hk T = T_k then
        (execPrefix P P.rounds le_rfl H (T, vA', vB')).toReal *
          g (truncateAliceRun hk vA') (truncateBobRun hk vB') else 0) =
      ∑ vA : AliceRun P k hk, ∑ vB : BobRun P k hk,
        if truncateTranscript hk T = T_k ∧ truncateAliceRun hk vA' = vA ∧
            truncateBobRun hk vB' = vB then
          (execPrefix P P.rounds le_rfl H (T, vA', vB')).toReal * g vA vB else 0 := by
    intro T vA' vB'
    rw [Finset.sum_eq_single (truncateAliceRun hk vA')]
    · rw [Finset.sum_eq_single (truncateBobRun hk vB')]
      · by_cases hT : truncateTranscript hk T = T_k
        · simp [hT]
        · simp only [hT, false_and, ↓reduceIte]
      · intro _ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hexpand]
  have hswap : ∀ (f : (Fin P.rounds → Msg) → AliceRun P P.rounds le_rfl →
      BobRun P P.rounds le_rfl → AliceRun P k hk → BobRun P k hk → ℝ),
      (∑ T, ∑ vA', ∑ vB', ∑ vA, ∑ vB, f T vA' vB' vA vB) =
      ∑ vA, ∑ vB, ∑ T, ∑ vA', ∑ vB', f T vA' vB' vA vB := fun f => by
    have h1 : ∀ T vA', (∑ vB', ∑ vA, ∑ vB, f T vA' vB' vA vB) =
        ∑ vA, ∑ vB, ∑ vB', f T vA' vB' vA vB := fun T vA' => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have h2 : ∀ T, (∑ vA', ∑ vA, ∑ vB, ∑ vB', f T vA' vB' vA vB) =
        ∑ vA, ∑ vB, ∑ vA', ∑ vB', f T vA' vB' vA vB := fun T => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp_rw [h1, h2]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun vA _ => Finset.sum_congr rfl fun vB _ => ?_
  rw [← execPrefix_truncate_fiber P k hk H T_k vA vB, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

/-- Prefix fiber marginalization: any prefix-level observable `g` on `(E, T_k)` averages against
`realRunWithCacheProb P k hk E T_k vA vB`. -/
theorem prefix_fiber_eq_realRun_sum (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg) (E : ROCache Query Digest)
    (g : AliceRun P k hk → BobRun P k hk → ℝ) :
    open scoped Classical in
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
      (fullPrefixLaw P P.rounds le_rfl x).toReal *
        g (truncateAliceRun hk x.2.2.1) (truncateBobRun hk x.2.2.2) else 0) =
    ∑ vA : AliceRun P k hk, ∑ vB : BobRun P k hk,
      realRunWithCacheProb P k hk E T_k vA vB * g vA vB := by
  classical
  simp only [Fintype.sum_prod_type]
  have hH (H : Query → Digest) :
      (∑ T, ∑ vA', ∑ vB', if roAgreesCache H E ∧ truncateTranscript hk T = T_k then
        (fullPrefixLaw P P.rounds le_rfl (H, T, vA', vB')).toReal *
          g (truncateAliceRun hk vA') (truncateBobRun hk vB') else 0) =
      ∑ vA : AliceRun P k hk, ∑ vB : BobRun P k hk,
        if roAgreesCache H E then (roUniformOracle Query Digest H).toReal *
          (execPrefix P k hk H (T_k, vA, vB)).toReal * g vA vB else 0 := by
    by_cases hE : roAgreesCache H E
    · simp only [hE, true_and, ↓reduceIte]
      have hpull : (∑ T, ∑ vA', ∑ vB', if truncateTranscript hk T = T_k then
          (fullPrefixLaw P P.rounds le_rfl (H, T, vA', vB')).toReal *
            g (truncateAliceRun hk vA') (truncateBobRun hk vB') else 0) =
          (roUniformOracle Query Digest H).toReal *
            ∑ T, ∑ vA', ∑ vB', if truncateTranscript hk T = T_k then
              (execPrefix P P.rounds le_rfl H (T, vA', vB')).toReal *
                g (truncateAliceRun hk vA') (truncateBobRun hk vB') else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        simp only [fullPrefixLaw, Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
        split_ifs <;> ring
      rw [hpull, execPrefix_marginal_sum P k hk H T_k g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    · simp [hE]
  simp_rw [hH]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun vA _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun vB _ => ?_
  unfold realRunWithCacheProb
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_eq_single (T_k, vA, vB)]
  · simp only [Set.mem_ofPred_eq, and_true, fullPrefixLaw,
      Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
    split_ifs <;> ring
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Total probability of good (intersection-free outside `E`) runs on prefix fiber `(E, T_k)`. -/
@[expose] noncomputable def bmPrefixGoodProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) : ℝ :=
  open scoped Classical in
  ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k ∧
      ¬ HasIntersection (truncateAliceRun hk x.2.2.1).queries
          (truncateBobRun hk x.2.2.2).queries (roCacheDom E) then
    (fullPrefixLaw P P.rounds le_rfl x).toReal else 0

/-- Total probability of good runs on prefix fiber `(E, T_k)` in which `q` was queried by Alice or
Bob through turn `k`. -/
@[expose] noncomputable def bmPrefixGoodQueryProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) (q : Query) : ℝ :=
  open scoped Classical in
  ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k ∧
      ¬ HasIntersection (truncateAliceRun hk x.2.2.1).queries
          (truncateBobRun hk x.2.2.2).queries (roCacheDom E) ∧
      q ∈ (truncateAliceRun hk x.2.2.1).queries ∪ (truncateBobRun hk x.2.2.2).queries then
    (fullPrefixLaw P P.rounds le_rfl x).toReal else 0

/-- `bmPrefixGoodProb` is nonnegative and bounded by `realPrefixCacheProb`. -/
theorem bmPrefixGoodProb_bounds (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) :
    0 ≤ bmPrefixGoodProb P k hk E T_k ∧
      bmPrefixGoodProb P k hk E T_k ≤ realPrefixCacheProb P k hk E T_k := by
  classical
  refine ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl],
    Finset.sum_le_sum fun x _ => ?_⟩
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.1⟩ h2
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- `bmPrefixGoodQueryProb` is bounded by `realPrefixQueryProb`. -/
theorem bmPrefixGoodQueryProb_le_real (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) (q : Query) :
    bmPrefixGoodQueryProb P k hk E T_k q ≤ realPrefixQueryProb P k hk E T_k q := by
  classical
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    refine ⟨h1.1, h1.2.1, ?_⟩
    rcases mem_union.mp h1.2.2.2 with hA | hB
    · exact mem_union_left _ (truncateAliceRun_queries_subset hk x.2.2.1 hA)
    · exact mem_union_right _ (truncateBobRun_queries_subset hk x.2.2.2 hB)
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- `roAgreesCache` probability is strictly positive for any nonempty digest type. -/
theorem roAgreesCache_prob_toReal_pos [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest] (E : ROCache Query Digest) :
    0 < ((roUniformOracle Query Digest).toOuterMeasure {H | roAgreesCache H E}).toReal := by
  rw [roAgreesCache_prob_toReal]
  have hd : (0 : ℝ) < Fintype.card Digest := Nat.cast_pos.mpr Fintype.card_pos
  positivity

/-- Exact bipartite-graph factorization of `bmPrefixGoodProb` via `posterior_eq_prod_on_disjoint`.
-/
theorem bmPrefixGoodProb_eq_graph (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) :
    open scoped Classical in
    bmPrefixGoodProb P k hk E T_k =
      ((roUniformOracle Query Digest).toOuterMeasure {H | roAgreesCache H E}).toReal *
        ∑ vA : AliceRun P k hk, ∑ vB : BobRun P k hk,
          if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
            aliceIndepWeight P k hk E T_k vA * bobIndepWeight P k hk E T_k vB
          else 0 := by
  classical
  have h1 : bmPrefixGoodProb P k hk E T_k =
      ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
        (fullPrefixLaw P P.rounds le_rfl x).toReal *
          (if ¬ HasIntersection (truncateAliceRun hk x.2.2.1).queries
              (truncateBobRun hk x.2.2.2).queries (roCacheDom E) then 1 else 0) else 0 := by
    unfold bmPrefixGoodProb
    exact Finset.sum_congr rfl fun x _ => by
      by_cases h1 : roAgreesCache x.1 E <;> by_cases h2 : truncateTranscript hk x.2.1 = T_k <;>
        by_cases h3 : ¬ HasIntersection (truncateAliceRun hk x.2.2.1).queries
          (truncateBobRun hk x.2.2.2).queries (roCacheDom E) <;> simp [h1, h2, h3]
  have h2 := h1.trans ((Finset.sum_congr rfl fun _ _ => by congr 1).trans
    (prefix_fiber_eq_realRun_sum P k hk T_k E
      (fun vA vB => if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then 1 else 0)))
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun vA _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun vB _ => ?_
  by_cases hG : HasIntersection vA.queries vB.queries (roCacheDom E)
  · simp [hG]
  · simp only [hG, not_false_eq_true, ↓reduceIte, mul_one,
      posterior_eq_prod_on_disjoint P k hk E T_k vA vB hG]
    ring

/-- Exact bipartite-graph factorization of `bmPrefixGoodQueryProb`. -/
private theorem bmPrefixGoodQueryProb_eq_graph (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) (q : Query) :
    open scoped Classical in
    bmPrefixGoodQueryProb P k hk E T_k q =
      ((roUniformOracle Query Digest).toOuterMeasure {H | roAgreesCache H E}).toReal *
        ∑ vA : AliceRun P k hk, ∑ vB : BobRun P k hk,
          if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) ∧
              q ∈ vA.queries ∪ vB.queries then
            aliceIndepWeight P k hk E T_k vA * bobIndepWeight P k hk E T_k vB
          else 0 := by
  classical
  have h1 : bmPrefixGoodQueryProb P k hk E T_k q =
      ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
        (fullPrefixLaw P P.rounds le_rfl x).toReal *
          (if ¬ HasIntersection (truncateAliceRun hk x.2.2.1).queries
              (truncateBobRun hk x.2.2.2).queries (roCacheDom E) ∧
              q ∈ (truncateAliceRun hk x.2.2.1).queries ∪
                (truncateBobRun hk x.2.2.2).queries then 1 else 0) else 0 := by
    unfold bmPrefixGoodQueryProb
    exact Finset.sum_congr rfl fun x _ => by
      by_cases h1 : roAgreesCache x.1 E <;> by_cases h2 : truncateTranscript hk x.2.1 = T_k <;>
        by_cases h3 : ¬ HasIntersection (truncateAliceRun hk x.2.2.1).queries
          (truncateBobRun hk x.2.2.2).queries (roCacheDom E) <;>
        by_cases h4 : q ∈ (truncateAliceRun hk x.2.2.1).queries ∪
          (truncateBobRun hk x.2.2.2).queries <;> simp [h1, h2, h3, h4]
  have h2 := h1.trans ((Finset.sum_congr rfl fun _ _ => by congr 1).trans
    (prefix_fiber_eq_realRun_sum P k hk T_k E
      (fun vA vB => if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) ∧
        q ∈ vA.queries ∪ vB.queries then 1 else 0)))
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun vA _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun vB _ => ?_
  by_cases hG : HasIntersection vA.queries vB.queries (roCacheDom E) <;>
    by_cases hq : q ∈ vA.queries ∪ vB.queries
  · simp [hG, hq]
  · simp [hG, hq]
  · simp only [hG, hq, not_false_eq_true, and_self, ↓reduceIte, mul_one,
      posterior_eq_prod_on_disjoint P k hk E T_k vA vB hG]; ring
  · simp [hG, hq]

/-- Relating Alice-side and Bob-side bipartite query weights to `bmPrefixGoodQueryProb`. -/
theorem bmGood_side_query_sums_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) (q : Query) :
    open scoped Classical in
    let pE := ((roUniformOracle Query Digest).toOuterMeasure {H | roAgreesCache H E}).toReal
    let w := aliceIndepWeight P k hk E T_k
    let u := bobIndepWeight P k hk E T_k
    let Eadj := fun (vA : AliceRun P k hk) (vB : BobRun P k hk) =>
      ¬ HasIntersection vA.queries vB.queries (roCacheDom E)
    (pE * ∑ vA, if q ∈ vA.queries then w vA * (∑ vB, if Eadj vA vB then u vB else 0) else 0) ≤
      bmPrefixGoodQueryProb P k hk E T_k q ∧
    (pE * ∑ vB, if q ∈ vB.queries then u vB * (∑ vA, if Eadj vA vB then w vA else 0) else 0) ≤
      bmPrefixGoodQueryProb P k hk E T_k q := by
  classical
  intro pE w u Eadj
  rw [bmPrefixGoodQueryProb_eq_graph P k hk E T_k q]
  have hpE_nn : 0 ≤ pE := (roAgreesCache_prob_toReal_pos E).le
  constructor
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun vA _ => ?_) hpE_nn
    by_cases hq : q ∈ vA.queries
    · simp only [hq, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_le_sum fun vB _ => ?_
      by_cases hG : Eadj vA vB <;> simp [hG, mem_union_left vB.queries hq, Eadj, w, u]
    · simp only [hq, ↓reduceIte]
      exact Finset.sum_nonneg fun vB _ => by
        split_ifs
        · exact mul_nonneg (aliceIndepWeight_nonneg _ _ _ _ _ vA)
            (bobIndepWeight_nonneg _ _ _ _ _ vB)
        · exact le_rfl
  · refine mul_le_mul_of_nonneg_left ?_ hpE_nn
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun vB _ => ?_
    by_cases hq : q ∈ vB.queries
    · simp only [hq, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_le_sum fun vA _ => ?_
      by_cases hG : Eadj vA vB <;> simp [hG, mem_union_right vA.queries hq, mul_comm, Eadj, w, u]
    · simp only [hq, ↓reduceIte]
      exact Finset.sum_nonneg fun vA _ => by
        split_ifs
        · exact mul_nonneg (aliceIndepWeight_nonneg _ _ _ _ _ vA)
            (bobIndepWeight_nonneg _ _ _ _ _ vB)
        · exact le_rfl

/-- Alice-side non-adjacency bound for `bmGraph_minDegree_ge` on a non-heavy good fiber. -/
theorem bmGood_nonAdj_alice_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P k hk E T_k q ≤ δ * bmPrefixGoodProb P k hk E T_k)
    (vA : AliceRun P k hk) :
    open scoped Classical in
    let w := aliceIndepWeight P k hk E T_k
    let u := bobIndepWeight P k hk E T_k
    let Eadj := fun (vA : AliceRun P k hk) (vB : BobRun P k hk) =>
      ¬ HasIntersection vA.queries vB.queries (roCacheDom E)
    (∑ vB, if ¬ Eadj vA vB then u vB * (∑ vA', if Eadj vA' vB then w vA' else 0) else 0) ≤
      ((P.totalBudget : ℝ) * δ) * ∑ vA', ∑ vB, if Eadj vA' vB then w vA' * u vB else 0 := by
  classical
  intro w u Eadj
  let WE := ∑ vA', ∑ vB, if Eadj vA' vB then w vA' * u vB else 0
  have hpE := roAgreesCache_prob_toReal_pos E
  have hWE_nn : 0 ≤ WE := Finset.sum_nonneg fun vA' _ => Finset.sum_nonneg fun vB _ => by
    split_ifs <;> [exact mul_nonneg (aliceIndepWeight_nonneg _ _ _ _ _ vA')
      (bobIndepWeight_nonneg _ _ _ _ _ vB); exact le_rfl]
  have hqB (q : Query) (hq : q ∉ roCacheDom E) :
      (∑ vB, if q ∈ vB.queries then u vB * (∑ vA', if Eadj vA' vB then w vA' else 0) else 0) ≤
        δ * WE := by
    have hB := (bmGood_side_query_sums_le P k hk E T_k q).2
    have h1 := hnoHeavy q hq
    rw [bmPrefixGoodProb_eq_graph P k hk E T_k] at h1
    exact le_of_mul_le_mul_left (by linarith) hpE
  have hun (vB : BobRun P k hk) :
      (if ¬ Eadj vA vB then u vB * (∑ vA', if Eadj vA' vB then w vA' else 0) else 0) ≤
      ∑ q ∈ vA.queries \ roCacheDom E,
        if q ∈ vB.queries then u vB * (∑ vA', if Eadj vA' vB then w vA' else 0) else 0 := by
    have hnn : 0 ≤ u vB * (∑ vA', if Eadj vA' vB then w vA' else 0) :=
      mul_nonneg (bobIndepWeight_nonneg _ _ _ _ _ vB) (Finset.sum_nonneg fun vA' _ => by
        split_ifs <;> [exact aliceIndepWeight_nonneg _ _ _ _ _ vA'; exact le_rfl])
    by_cases hG : Eadj vA vB
    · simp only [hG, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hnn; exact le_rfl]
    · simp only [hG, not_false_eq_true, ↓reduceIte]
      rcases not_not.mp hG with ⟨q, hqA, hqB', hqE⟩
      simpa [hqB'] using Finset.single_le_sum
        (f := fun q => if q ∈ vB.queries then
          u vB * (∑ vA', if Eadj vA' vB then w vA' else 0) else 0)
        (fun _ _ => by split_ifs <;> [exact hnn; exact le_rfl]) (mem_sdiff.mpr ⟨hqA, hqE⟩)
  calc _ ≤ ∑ vB, ∑ q ∈ vA.queries \ roCacheDom E,
            if q ∈ vB.queries then u vB * (∑ vA', if Eadj vA' vB then w vA' else 0) else 0 :=
          Finset.sum_le_sum fun vB _ => hun vB
    _ = ∑ q ∈ vA.queries \ roCacheDom E,
            ∑ vB, if q ∈ vB.queries then u vB * (∑ vA', if Eadj vA' vB then w vA' else 0) else 0 :=
          Finset.sum_comm
    _ ≤ ∑ q ∈ vA.queries \ roCacheDom E, δ * WE :=
          Finset.sum_le_sum fun q hq => hqB q (mem_sdiff.mp hq).2
    _ = ((vA.queries \ roCacheDom E).card : ℝ) * (δ * WE) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((P.totalBudget : ℝ) * δ) * WE := by
          rw [mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hδ hWE_nn)
          exact_mod_cast ((Finset.card_le_card Finset.sdiff_subset).trans vA.card_queries_le).trans
            (by rw [← P.aliceBudget_add_bobBudget]; omega)

/-- Bob-side non-adjacency bound for `bmGraph_minDegree_ge` on a non-heavy good fiber. -/
theorem bmGood_nonAdj_bob_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P k hk E T_k q ≤ δ * bmPrefixGoodProb P k hk E T_k)
    (vB : BobRun P k hk) :
    open scoped Classical in
    let w := aliceIndepWeight P k hk E T_k
    let u := bobIndepWeight P k hk E T_k
    let Eadj := fun (vA : AliceRun P k hk) (vB : BobRun P k hk) =>
      ¬ HasIntersection vA.queries vB.queries (roCacheDom E)
    (∑ vA, if ¬ Eadj vA vB then w vA * (∑ vB', if Eadj vA vB' then u vB' else 0) else 0) ≤
      ((P.totalBudget : ℝ) * δ) * ∑ vA, ∑ vB', if Eadj vA vB' then w vA * u vB' else 0 := by
  classical
  intro w u Eadj
  let WE := ∑ vA, ∑ vB', if Eadj vA vB' then w vA * u vB' else 0
  have hpE := roAgreesCache_prob_toReal_pos E
  have hWE_nn : 0 ≤ WE := Finset.sum_nonneg fun vA _ => Finset.sum_nonneg fun vB' _ => by
    split_ifs <;> [exact mul_nonneg (aliceIndepWeight_nonneg _ _ _ _ _ vA)
      (bobIndepWeight_nonneg _ _ _ _ _ vB'); exact le_rfl]
  have hqA (q : Query) (hq : q ∉ roCacheDom E) :
      (∑ vA, if q ∈ vA.queries then w vA * (∑ vB', if Eadj vA vB' then u vB' else 0) else 0) ≤
        δ * WE := by
    have hA := (bmGood_side_query_sums_le P k hk E T_k q).1
    have h1 := hnoHeavy q hq
    rw [bmPrefixGoodProb_eq_graph P k hk E T_k] at h1
    exact le_of_mul_le_mul_left (by linarith) hpE
  have hun (vA : AliceRun P k hk) :
      (if ¬ Eadj vA vB then w vA * (∑ vB', if Eadj vA vB' then u vB' else 0) else 0) ≤
      ∑ q ∈ vB.queries \ roCacheDom E,
        if q ∈ vA.queries then w vA * (∑ vB', if Eadj vA vB' then u vB' else 0) else 0 := by
    have hnn : 0 ≤ w vA * (∑ vB', if Eadj vA vB' then u vB' else 0) :=
      mul_nonneg (aliceIndepWeight_nonneg _ _ _ _ _ vA) (Finset.sum_nonneg fun vB' _ => by
        split_ifs <;> [exact bobIndepWeight_nonneg _ _ _ _ _ vB'; exact le_rfl])
    by_cases hG : Eadj vA vB
    · simp only [hG, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hnn; exact le_rfl]
    · simp only [hG, not_false_eq_true, ↓reduceIte]
      rcases not_not.mp hG with ⟨q, hqA', hqB, hqE⟩
      simpa [hqA'] using Finset.single_le_sum
        (f := fun q => if q ∈ vA.queries then
          w vA * (∑ vB', if Eadj vA vB' then u vB' else 0) else 0)
        (fun _ _ => by split_ifs <;> [exact hnn; exact le_rfl]) (mem_sdiff.mpr ⟨hqB, hqE⟩)
  calc _ ≤ ∑ vA, ∑ q ∈ vB.queries \ roCacheDom E,
            if q ∈ vA.queries then w vA * (∑ vB', if Eadj vA vB' then u vB' else 0) else 0 :=
          Finset.sum_le_sum fun vA _ => hun vA
    _ = ∑ q ∈ vB.queries \ roCacheDom E,
            ∑ vA, if q ∈ vA.queries then w vA * (∑ vB', if Eadj vA vB' then u vB' else 0) else 0 :=
          Finset.sum_comm
    _ ≤ ∑ q ∈ vB.queries \ roCacheDom E, δ * WE :=
          Finset.sum_le_sum fun q hq => hqA q (mem_sdiff.mp hq).2
    _ = ((vB.queries \ roCacheDom E).card : ℝ) * (δ * WE) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((P.totalBudget : ℝ) * δ) * WE := by
          rw [mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hδ hWE_nn)
          exact_mod_cast ((Finset.card_le_card Finset.sdiff_subset).trans vB.card_queries_le).trans
            (by rw [← P.aliceBudget_add_bobBudget]; omega)

/-- Pointwise independent-intersection bound on any positive-good-mass non-heavy fiber `(E, T)`:
`indepIntersectionCondProb P E T vB ≤ 2 * P.totalBudget * δ`. -/
theorem bmGood_indepIntersection_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB]
    (E : ROCache Query Digest) (T : Fin P.rounds → Msg)
    (δ : ℝ) (hδ : 0 ≤ δ) (hpos : 0 < bmPrefixGoodProb P P.rounds le_rfl E T)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P P.rounds le_rfl E T q ≤ δ * bmPrefixGoodProb P P.rounds le_rfl E T)
    (vB : BobRun P P.rounds le_rfl) :
    indepIntersectionCondProb P E T vB ≤ 2 * ((P.totalBudget : ℝ) * δ) := by
  classical
  have hpE := roAgreesCache_prob_toReal_pos E
  have hG := bmPrefixGoodProb_eq_graph P P.rounds le_rfl E T
  have hWE_pos : 0 < ∑ vA : AliceRun P P.rounds le_rfl, ∑ vB' : BobRun P P.rounds le_rfl,
      if ¬ HasIntersection vA.queries vB'.queries (roCacheDom E) then
        aliceIndepWeight P P.rounds le_rfl E T vA * bobIndepWeight P P.rounds le_rfl E T vB'
      else 0 := by
    rw [hG] at hpos; exact pos_of_mul_pos_right hpos hpE.le
  have ⟨_, hdB⟩ := bmGraph_minDegree_ge (aliceIndepWeight P P.rounds le_rfl E T)
    (bobIndepWeight P P.rounds le_rfl E T)
    (fun vA vB => ¬ HasIntersection vA.queries vB.queries (roCacheDom E))
    (aliceIndepWeight_nonneg _ _ _ _ _) (bobIndepWeight_nonneg _ _ _ _ _)
    ((P.totalBudget : ℝ) * δ) (mul_nonneg (Nat.cast_nonneg _) hδ) hWE_pos
    (bmGood_nonAdj_alice_le P P.rounds le_rfl E T δ hδ hnoHeavy)
    (bmGood_nonAdj_bob_le P P.rounds le_rfl E T δ hδ hnoHeavy)
  unfold indepIntersectionCondProb aliceIndepTotal
  dsimp only
  split_ifs with ha0
  · positivity
  · have haPos : 0 < ∑ vA, aliceIndepWeight P P.rounds le_rfl E T vA :=
      lt_of_le_of_ne (Finset.sum_nonneg fun vA _ => aliceIndepWeight_nonneg _ _ _ _ _ vA)
        (Ne.symm ha0)
    have hsplit : (∑ vA, if HasIntersection vA.queries vB.queries (roCacheDom E) then
          aliceIndepWeight P P.rounds le_rfl E T vA else 0) +
        (∑ vA, if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
          aliceIndepWeight P P.rounds le_rfl E T vA else 0) =
        ∑ vA, aliceIndepWeight P P.rounds le_rfl E T vA := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun vA _ => by
        by_cases h : HasIntersection vA.queries vB.queries (roCacheDom E) <;> simp [h]
    rw [div_le_iff₀ haPos]; linarith [hdB vB]

/-! ### Stop-on-Red Multi-Round Eavesdropper (`bmHeavyQueryEve`) -/

/-- Stop predicate ("red view") after turn `r`: `GViews` mass drops below `1 / 2` of fiber mass. -/
@[expose] noncomputable def bmStop (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (T_r : Fin (r.1 + 1) → Msg) (E : ROCache Query Digest) : Bool :=
  open scoped Classical in
  decide (bmPrefixGoodProb P (r.1 + 1) r.2 E T_r <
    (1 / 2 : ℝ) * realPrefixCacheProb P (r.1 + 1) r.2 E T_r)

/-- Heavy-query picker with respect to `GViews` after turn `r`. -/
@[expose] noncomputable def bmPick (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (r : Fin P.rounds) (T_r : Fin (r.1 + 1) → Msg) (E : ROCache Query Digest) :
    Option Query :=
  open scoped Classical in
  if h : ∃ q : Query, E q = none ∧
      δ * bmPrefixGoodProb P (r.1 + 1) r.2 E T_r ≤
        bmPrefixGoodQueryProb P (r.1 + 1) r.2 E T_r q then
    some (Classical.choose h)
  else none

/-- Reachability predicate for `eveStopPhaseLoop` independent of the oracle `H`. -/
@[expose] def eveStopPhaseValid [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query) :
    ℕ → ROCache Query Digest → ROCache Query Digest → Bool → Prop
  | 0, E0, E, ab => E = E0 ∧ ab = stop E0
  | fuel + 1, E0, E, ab =>
      if stop E0 then E = E0 ∧ ab = true
      else match pick E0 with
        | none => E = E0 ∧ ab = false
        | some q =>
            if E0 q = none then
              ∃ d : Digest, E q = some d ∧
                eveStopPhaseValid stop pick fuel (Function.update E0 q (some d)) E ab
            else E = E0 ∧ ab = false

/-- Cache entries only grow along `eveStopPhaseValid`. -/
theorem eveStopPhaseValid_extends [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (fuel : ℕ) (E0 E : ROCache Query Digest) (ab : Bool)
    (h : eveStopPhaseValid stop pick fuel E0 E ab) :
    ∀ x d, E0 x = some d → E x = some d := by
  induction fuel generalizing E0 with
  | zero => intro x d hx; rw [h.1]; exact hx
  | succ fuel ih =>
    intro x d hx
    simp only [eveStopPhaseValid] at h
    split_ifs at h with hs
    · rw [h.1]; exact hx
    · cases hp : pick E0 with
      | none => simp only [hp] at h; rw [h.1]; exact hx
      | some q =>
        simp only [hp] at h
        split_ifs at h with hq
        · rcases h with ⟨d0, _, hrec⟩
          refine ih (Function.update E0 q (some d0)) hrec x d ?_
          have hne : x ≠ q := fun heq => by rw [heq, hq] at hx; cases hx
          simp [Function.update_of_ne hne, hx]
        · rw [h.1]; exact hx

/-- Cache entries only grow during `eveStopPhaseLoop`. -/
theorem eveStopPhaseLoop_extends [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (fuel : ℕ) (E0 : ROCache Query Digest) :
    ∀ x d, E0 x = some d → (eveStopPhaseLoop stop pick H fuel E0).1 x = some d := by
  induction fuel generalizing E0 with
  | zero => intro x d hx; exact hx
  | succ fuel ih =>
    intro x d hx
    simp only [eveStopPhaseLoop]
    split_ifs with hs
    · exact hx
    · cases hp : pick E0 with
      | none => exact hx
      | some q =>
        by_cases hq : E0 q = none
        · simp only [hq, ↓reduceIte]
          refine ih (Function.update E0 q (some (H q))) x d ?_
          have hne : x ≠ q := fun h => by rw [h, hq] at hx; cases hx
          simp [Function.update_of_ne hne, hx]
        · simp only [hq, ↓reduceIte]; exact hx

/-- Exact characterization of `eveStopPhaseLoop`: output `(E, ab)` equals `eveStopPhaseLoop` iff
`(E, ab)` is valid and `H` agrees with `E`. -/
theorem eveStopPhaseLoop_eq_iff [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (fuel : ℕ) (E0 E : ROCache Query Digest) (ab : Bool)
    (hE0 : roAgreesCache H E0) :
    eveStopPhaseLoop stop pick H fuel E0 = (E, ab) ↔
      eveStopPhaseValid stop pick fuel E0 E ab ∧ roAgreesCache H E := by
  induction fuel generalizing E0 with
  | zero =>
    simp only [eveStopPhaseLoop, eveStopPhaseValid, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.symm, h2.symm⟩, h1 ▸ hE0⟩,
      fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1.symm, h2.symm⟩⟩
  | succ fuel ih =>
    simp only [eveStopPhaseLoop, eveStopPhaseValid]
    by_cases hs : stop E0 = true
    · simp only [hs, ↓reduceIte, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.symm, h2.symm⟩, h1 ▸ hE0⟩,
        fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1.symm, h2.symm⟩⟩
    · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte]
      cases hp : pick E0 with
      | none =>
        simp only [Prod.mk.injEq]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.symm, h2.symm⟩, h1 ▸ hE0⟩,
          fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1.symm, h2.symm⟩⟩
      | some q =>
        by_cases hq : E0 q = none
        · simp only [hq, ↓reduceIte]
          have hupd : roAgreesCache H (Function.update E0 q (some (H q))) := by
            intro y d hy; rcases eq_or_ne y q with rfl | hne
            · simp only [Function.update_self, Option.some.injEq] at hy; exact hy
            · simp only [Function.update_of_ne hne] at hy; exact hE0 y d hy
          constructor
          · intro heq
            obtain ⟨hv, hAg⟩ := (ih _ hupd).mp heq
            have hEq : E q = some (H q) := by
              have h1 := eveStopPhaseLoop_extends stop pick H fuel
                (Function.update E0 q (some (H q))) q (H q) (by simp)
              rw [heq] at h1; exact h1
            exact ⟨⟨H q, hEq, hv⟩, hAg⟩
          · rintro ⟨⟨d, hEq, hv⟩, hAg⟩
            have hd : H q = d := hAg q d hEq
            rw [hd]; exact (ih _ (hd ▸ hupd)).mpr ⟨hv, hAg⟩
        · simp only [hq, ↓reduceIte, Prod.mk.injEq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.symm, h2.symm⟩, h1 ▸ hE0⟩,
            fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1.symm, h2.symm⟩⟩

/-- When `eveStopPhaseLoop` terminates with `ab = false` and sufficient fuel, `stop E = false` and
no uncached query is picked. -/
theorem eveStopPhaseLoop_halted [Fintype Query] [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (fuel : ℕ) (E0 : ROCache Query Digest)
    (hfuel : Fintype.card Query - (roCacheDom E0).card ≤ fuel)
    (hnotAb : (eveStopPhaseLoop stop pick H fuel E0).2 = false) :
    let E := (eveStopPhaseLoop stop pick H fuel E0).1
    stop E = false ∧ ∀ q, pick E = some q → E q ≠ none := by
  induction fuel generalizing E0 with
  | zero =>
    simp only [eveStopPhaseLoop] at hnotAb ⊢
    refine ⟨hnotAb, fun q _ hq => ?_⟩
    have hcard : (roCacheDom E0).card < Fintype.card Query :=
      Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub => by
        have hmem := hsub (Finset.mem_univ q)
        simp [roCacheDom, hq] at hmem⟩
    omega
  | succ fuel ih =>
    simp only [eveStopPhaseLoop] at hnotAb ⊢
    by_cases hs : stop E0 = true
    · simp [hs] at hnotAb
    · have hsf : stop E0 = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hnotAb ⊢
      cases hp : pick E0 with
      | none => simp [hsf, hp]
      | some q =>
        simp only [hp] at hnotAb ⊢
        by_cases hq : E0 q = none
        · simp only [hq, ↓reduceIte] at hnotAb ⊢
          have hcard : (roCacheDom (Function.update E0 q (some (H q)))).card =
              (roCacheDom E0).card + 1 := by
            rw [roCacheDom_update_some, Finset.card_insert_of_notMem (by simp [roCacheDom, hq])]
          exact ih (Function.update E0 q (some (H q))) (by omega) hnotAb
        · simp [hsf, hp, hq]

/-- First projection of `eveStopPhaseLoop` equals `evePhaseLoop` with guarded picker. -/
theorem eveStopPhaseLoop_fst_eq_evePhaseLoop [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (fuel : ℕ) (E0 : ROCache Query Digest) :
    (eveStopPhaseLoop stop pick H fuel E0).1 =
      evePhaseLoop (fun E => if stop E then none else pick E) H fuel E0 := by
  induction fuel generalizing E0 with
  | zero => rfl
  | succ fuel ih =>
    simp only [eveStopPhaseLoop, evePhaseLoop]
    by_cases hs : stop E0 = true
    · simp [hs]
    · have hsf : stop E0 = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      cases pick E0 with
      | none => rfl
      | some q =>
        by_cases hq : E0 q = none
        · simp only [hq, ↓reduceIte]; exact ih _
        · simp [hq]

/-- State `(E_k, ab_k)` of Barak–Mahmoody's stop-on-red heavy-query Eve after `k` turns. -/
@[expose] noncomputable def bmPrefixState (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) :
    (k : ℕ) → k ≤ P.rounds → ROCache Query Digest × Bool
  | 0, _ => (roEmptyCache Query Digest, false)
  | k + 1, hk =>
      let prev := bmPrefixState P δ H T k (Nat.le_of_succ_le hk)
      if prev.2 then (prev.1, true)
      else eveStopPhaseLoop (bmStop P ⟨k, hk⟩ (truncateTranscript hk T))
        (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk T)) H (Fintype.card Query) prev.1

/-- Final `(E_final, ab_final)` produced by Barak–Mahmoody's eavesdropper after all rounds. -/
@[expose] noncomputable def bmHeavyQueryEve (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) : ROCache Query Digest × Bool :=
  bmPrefixState P δ H T P.rounds le_rfl

/-- Oracle-independent validity predicate for `bmPrefixState`. -/
@[expose] def bmValid (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (T : Fin P.rounds → Msg) :
    (k : ℕ) → k ≤ P.rounds → ROCache Query Digest → Bool → Prop
  | 0, _, E, ab => E = roEmptyCache Query Digest ∧ ab = false
  | k + 1, hk, E, ab =>
      ∃ E_prev ab_prev, bmValid P δ T k (Nat.le_of_succ_le hk) E_prev ab_prev ∧
        ((ab_prev = true ∧ E = E_prev ∧ ab = true) ∨
          (ab_prev = false ∧
            eveStopPhaseValid (bmStop P ⟨k, hk⟩ (truncateTranscript hk T))
              (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk T)) (Fintype.card Query) E_prev E ab))

/-- `bmPrefixState` agrees with `H` on its entire cache. -/
theorem bmPrefixState_roAgreesCache (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) (k : ℕ) (hk : k ≤ P.rounds) :
    roAgreesCache H (bmPrefixState P δ H T k hk).1 := by
  induction k with
  | zero => intro _ _ h; simp [bmPrefixState, roEmptyCache] at h
  | succ k ih =>
    simp only [bmPrefixState]
    split_ifs with hab
    · exact ih (Nat.le_of_succ_le hk)
    · exact ((eveStopPhaseLoop_eq_iff _ _ H _ _ _ _ (ih (Nat.le_of_succ_le hk))).mp rfl).2

/-- Cache entries only grow across rounds of `bmPrefixState`. -/
theorem bmPrefixState_extends_step (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) (k : ℕ) (hk : k + 1 ≤ P.rounds) :
    ∀ x d, (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).1 x = some d →
      (bmPrefixState P δ H T (k + 1) hk).1 x = some d := by
  intro x d hx
  simp only [bmPrefixState]
  split_ifs
  · exact hx
  · exact eveStopPhaseLoop_extends _ _ H _ _ x d hx

/-- Cache domains only grow across rounds of `bmPrefixState`. -/
theorem bmPrefixState_dom_mono (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ P.rounds) :
    roCacheDom (bmPrefixState P δ H T k₁ (le_trans h12 hk₂)).1 ⊆
      roCacheDom (bmPrefixState P δ H T k₂ hk₂).1 := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.le_zero.mp h12
    exact Finset.Subset.refl _
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact Finset.Subset.refl _
    · refine (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hk₂)).trans ?_
      intro x hx
      simp only [roCacheDom, Finset.mem_filter, Finset.mem_univ, true_and,
        Option.isSome_iff_exists] at hx ⊢
      rcases hx with ⟨d, hd⟩
      exact ⟨d, bmPrefixState_extends_step P δ H T k₂ hk₂ x d hd⟩

/-- Abort flag is monotone: once `ab_k = true`, `ab_{k'} = true` for all `k' ≥ k`. -/
theorem bmPrefixState_ab_mono (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ P.rounds)
    (hab : (bmPrefixState P δ H T k₁ (le_trans h12 hk₂)).2 = true) :
    (bmPrefixState P δ H T k₂ hk₂).2 = true := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.le_zero.mp h12
    exact hab
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact hab
    · have hprev := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hk₂) hab
      simp [bmPrefixState, hprev]

/-- Exact characterization `bmPrefixState = (E, ab) ↔ bmValid ∧ roAgreesCache H E`. -/
theorem bmPrefixState_eq_iff (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg)
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (ab : Bool) :
    bmPrefixState P δ H T k hk = (E, ab) ↔ bmValid P δ T k hk E ab ∧ roAgreesCache H E := by
  induction k generalizing E ab with
  | zero =>
    simp only [bmPrefixState, bmValid, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.symm, h2.symm⟩, fun _ _ h => by simp [← h1, roEmptyCache] at h⟩,
      fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1.symm, h2.symm⟩⟩
  | succ k ih =>
    have hprevAg := bmPrefixState_roAgreesCache P δ H T k (Nat.le_of_succ_le hk)
    constructor
    · intro heq
      obtain ⟨hvPrev, _⟩ := (ih (Nat.le_of_succ_le hk)
        (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).1
        (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2).mp rfl
      simp only [bmPrefixState] at heq
      by_cases habp : (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 = true
      · simp only [habp, ↓reduceIte, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨⟨_, _, hvPrev, Or.inl ⟨habp, rfl, rfl⟩⟩, hprevAg⟩
      · have hbf : (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 = false :=
          Bool.eq_false_iff.mpr habp
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at heq
        obtain ⟨hvStep, hAg⟩ := (eveStopPhaseLoop_eq_iff _ _ H _ _ _ _ hprevAg).mp heq
        exact ⟨⟨_, _, hvPrev, Or.inr ⟨hbf, hvStep⟩⟩, hAg⟩
    · rintro ⟨⟨E_prev, ab_prev, hvPrev, hcase⟩, hAg⟩
      have hAgPrev : roAgreesCache H E_prev := by
        rcases hcase with ⟨_, rfl, _⟩ | ⟨_, hvStep⟩
        · exact hAg
        · exact fun x d hx => hAg x d (eveStopPhaseValid_extends _ _ _ _ _ _ hvStep x d hx)
      have hPrevEq := (ih (Nat.le_of_succ_le hk) E_prev ab_prev).mpr ⟨hvPrev, hAgPrev⟩
      simp only [bmPrefixState, hPrevEq]
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hvStep⟩
      · simp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (eveStopPhaseLoop_eq_iff _ _ H _ _ _ _ hAgPrev).mpr ⟨hvStep, hAg⟩

/-- `bmPrefixState` at prefix `k` depends only on `truncateTranscript hk T`. -/
theorem bmPrefixState_congr_prefix (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T₁ T₂ : Fin P.rounds → Msg)
    (k : ℕ) (hk : k ≤ P.rounds)
    (hT : truncateTranscript hk T₁ = truncateTranscript hk T₂) :
    bmPrefixState P δ H T₁ k hk = bmPrefixState P δ H T₂ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hTprev : truncateTranscript (Nat.le_of_succ_le hk) T₁ =
        truncateTranscript (Nat.le_of_succ_le hk) T₂ :=
      funext fun i => by simpa [truncateTranscript] using congrFun hT ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    simp only [bmPrefixState, ih (Nat.le_of_succ_le hk) hTprev, hT]

/-- `bmValid` at prefix `k` depends only on `truncateTranscript hk T`. -/
theorem bmValid_congr_prefix (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (T₁ T₂ : Fin P.rounds → Msg) (k : ℕ) (hk : k ≤ P.rounds)
    (E : ROCache Query Digest) (ab : Bool)
    (hT : truncateTranscript hk T₁ = truncateTranscript hk T₂) :
    bmValid P δ T₁ k hk E ab ↔ bmValid P δ T₂ k hk E ab := by
  let H0 : Query → Digest := fun q => (E q).getD (Classical.choice inferInstance)
  have hAg : roAgreesCache H0 E := fun q d hq => by simp [H0, hq]
  have h1 := bmPrefixState_eq_iff P δ H0 T₁ k hk E ab
  have h2 := bmPrefixState_eq_iff P δ H0 T₂ k hk E ab
  rw [bmPrefixState_congr_prefix P δ H0 T₁ T₂ k hk hT] at h1
  exact ⟨fun hv => (h2.mp (h1.mpr ⟨hv, hAg⟩)).1, fun hv => (h1.mp (h2.mpr ⟨hv, hAg⟩)).1⟩

/-- Pointwise fiber indicator decomposition for `bmPrefix_fiber_partition`. -/
private theorem bmPrefix_fiber_pointwise (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ) (hk : k ≤ P.rounds)
    (f : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest → Bool →
      AliceRun P P.rounds le_rfl → BobRun P P.rounds le_rfl → ℝ)
    (x : (Query → Digest) × (Fin P.rounds → Msg) ×
      AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl) :
    open scoped Classical in
    (fullPrefixLaw P P.rounds le_rfl x).toReal *
      f x.1 x.2.1 (bmPrefixState P δ x.1 x.2.1 k hk).1
        (bmPrefixState P δ x.1 x.2.1 k hk).2 x.2.2.1 x.2.2.2 =
    ∑ T_k : Fin k → Msg, ∑ E : ROCache Query Digest, ∑ ab : Bool,
      if ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T k hk E ab then
        if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
          (fullPrefixLaw P P.rounds le_rfl x).toReal * f x.1 x.2.1 E ab x.2.2.1 x.2.2.2 else 0
      else 0 := by
  classical
  rw [Finset.sum_eq_single (truncateTranscript hk x.2.1)]
  · rw [Finset.sum_eq_single (bmPrefixState P δ x.1 x.2.1 k hk).1]
    · rw [Finset.sum_eq_single (bmPrefixState P δ x.1 x.2.1 k hk).2]
      · obtain ⟨hv, hAg⟩ := (bmPrefixState_eq_iff P δ x.1 x.2.1 k hk _ _).mp rfl
        have hex : ∃ T, truncateTranscript hk T = truncateTranscript hk x.2.1 ∧
            bmValid P δ T k hk (bmPrefixState P δ x.1 x.2.1 k hk).1
              (bmPrefixState P δ x.1 x.2.1 k hk).2 := ⟨x.2.1, rfl, hv⟩
        simp [hex, hAg]
      · intro ab _ hne; split_ifs with hex hcond
        · rcases hex with ⟨T, hT, hv⟩
          have hv' := (bmValid_congr_prefix P δ T x.2.1 k hk _ ab hT).mp hv
          have heq := (bmPrefixState_eq_iff P δ x.1 x.2.1 k hk _ ab).mpr ⟨hv', hcond.1⟩
          exact absurd (congrArg Prod.snd heq).symm hne
        · rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro E _ hne; exact Finset.sum_eq_zero fun ab _ => by
        split_ifs with hex hcond
        · rcases hex with ⟨T, hT, hv⟩
          have hv' := (bmValid_congr_prefix P δ T x.2.1 k hk E ab hT).mp hv
          have heq := (bmPrefixState_eq_iff P δ x.1 x.2.1 k hk E ab).mpr ⟨hv', hcond.1⟩
          exact absurd (congrArg Prod.fst heq).symm hne
        · rfl
        · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro T_k _ hne; exact Finset.sum_eq_zero fun E _ => Finset.sum_eq_zero fun ab _ => by
      split_ifs with hex hcond
      · exact absurd hcond.2.symm hne
      · rfl
      · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Fiber partition of `fullPrefixLaw` by `(T_k, E_k, ab_k)` of `bmPrefixState`. -/
theorem bmPrefix_fiber_partition (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ) (hk : k ≤ P.rounds)
    (f : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest → Bool →
      AliceRun P P.rounds le_rfl → BobRun P P.rounds le_rfl → ℝ) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, (μ x).toReal *
      f x.1 x.2.1 (bmPrefixState P δ x.1 x.2.1 k hk).1
        (bmPrefixState P δ x.1 x.2.1 k hk).2 x.2.2.1 x.2.2.2) =
    ∑ T_k : Fin k → Msg, ∑ E : ROCache Query Digest, ∑ ab : Bool,
      if ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T k hk E ab then
        ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
          (μ x).toReal * f x.1 x.2.1 E ab x.2.2.1 x.2.2.2 else 0
      else 0 := by
  classical
  intro μ
  dsimp only [μ]
  rw [Finset.sum_congr rfl fun x _ => bmPrefix_fiber_pointwise P δ k hk f x]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun T_k _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun E _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ab _ => ?_
  split_ifs <;> simp

/-- When `bmPrefixState` finishes a nonempty prefix `k > 0` with `ab = false`, `stop` is `false`
and no uncached query is `δ`-heavy for `GViews`. -/
theorem bmPrefixState_not_ab_no_heavy (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg)
    (k : ℕ) (hk0 : 0 < k) (hk : k ≤ P.rounds)
    (hnotAb : (bmPrefixState P δ H T k hk).2 = false) :
    let E := (bmPrefixState P δ H T k hk).1
    (1 / 2 : ℝ) * realPrefixCacheProb P k hk E (truncateTranscript hk T) ≤
      bmPrefixGoodProb P k hk E (truncateTranscript hk T) ∧
    ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P k hk E (truncateTranscript hk T) q ≤
        δ * bmPrefixGoodProb P k hk E (truncateTranscript hk T) := by
  classical
  cases k with
  | zero => omega
  | succ m =>
    intro E
    have hprevNotAb : (bmPrefixState P δ H T m (Nat.le_of_succ_le hk)).2 = false := by
      by_contra h
      have htr : (bmPrefixState P δ H T m (Nat.le_of_succ_le hk)).2 = true :=
        Bool.eq_true_of_not_eq_false h
      have := bmPrefixState_ab_mono P δ H T (Nat.le_succ m) hk htr
      rw [hnotAb] at this; cases this
    have hstep : bmPrefixState P δ H T (m + 1) hk =
        eveStopPhaseLoop (bmStop P ⟨m, hk⟩ (truncateTranscript hk T))
          (bmPick P δ ⟨m, hk⟩ (truncateTranscript hk T)) H (Fintype.card Query)
          (bmPrefixState P δ H T m (Nat.le_of_succ_le hk)).1 := by
      simp [bmPrefixState, hprevNotAb]
    have hhalted := eveStopPhaseLoop_halted (bmStop P ⟨m, hk⟩ (truncateTranscript hk T))
      (bmPick P δ ⟨m, hk⟩ (truncateTranscript hk T)) H (Fintype.card Query)
      (bmPrefixState P δ H T m (Nat.le_of_succ_le hk)).1 (Nat.sub_le _ _) (by rwa [← hstep])
    have hEeq : (eveStopPhaseLoop (bmStop P ⟨m, hk⟩ (truncateTranscript hk T))
        (bmPick P δ ⟨m, hk⟩ (truncateTranscript hk T)) H (Fintype.card Query)
        (bmPrefixState P δ H T m (Nat.le_of_succ_le hk)).1).1 = E := congrArg Prod.fst hstep.symm
    rw [hEeq] at hhalted
    constructor
    · have hsf : bmStop P ⟨m, hk⟩ (truncateTranscript hk T) E = false := hhalted.1
      unfold bmStop at hsf
      simpa [decide_eq_false_iff_not, not_lt] using hsf
    · intro q hq
      have hnone : E q = none := by simpa [roCacheDom, Option.isSome_iff_ne_none] using hq
      by_contra hgt; push Not at hgt
      have hex : ∃ q', E q' = none ∧
          δ * bmPrefixGoodProb P (m + 1) hk E (truncateTranscript hk T) ≤
            bmPrefixGoodQueryProb P (m + 1) hk E (truncateTranscript hk T) q' :=
        ⟨q, hnone, hgt.le⟩
      have hpick : bmPick P δ ⟨m, hk⟩ (truncateTranscript hk T) E =
          some (Classical.choose hex) := by unfold bmPick; simp [hex]
      exact hhalted.2 _ hpick (Classical.choose_spec hex).1

/-! ### Expected Query Bound (`bmHeavyQueryEve_expected_queries_le`) -/

/-- Split a length-`k` fiber sum over the next transcript message `m : Msg`. -/
theorem bmPrefix_split_next_msg (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k + 1 ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg)
    (f : (Query → Digest) × (Fin P.rounds → Msg) ×
      AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl → ℝ) :
    open scoped Classical in
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript (Nat.le_of_succ_le hk) x.2.1 = T_k then
      f x else 0) =
    ∑ m : Msg, ∑ x, if roAgreesCache x.1 E ∧
      truncateTranscript hk x.2.1 = Fin.snoc T_k m then f x else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (x.2.1 ⟨k, hk⟩)]
  · have hiff : truncateTranscript hk x.2.1 = Fin.snoc T_k (x.2.1 ⟨k, hk⟩) ↔
        truncateTranscript (Nat.le_of_succ_le hk) x.2.1 = T_k := by
      constructor
      · intro h; ext i
        simpa [truncateTranscript, Fin.snoc_castSucc] using congrFun h i.castSucc
      · intro h; ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [truncateTranscript, Fin.snoc_last]
        · simpa [truncateTranscript, Fin.snoc_castSucc] using congrFun h j
    simp only [hiff]
  · intro m _ hne
    have hnot : truncateTranscript hk x.2.1 ≠ Fin.snoc T_k m := fun h =>
      hne (by simpa [truncateTranscript, Fin.snoc_last] using (congrFun h (Fin.last k)).symm)
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Any query picked when `bmStop` is false has conditional real weight `≥ δ / 2`. -/
private theorem bmPick_guarded_heavy_real (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (hk : k + 1 ≤ P.rounds)
    (T_next : Fin (k + 1) → Msg) (E' : ROCache Query Digest) (q : Query)
    (hp : (if bmStop P ⟨k, hk⟩ T_next E' then none else bmPick P δ ⟨k, hk⟩ T_next E') = some q) :
    (δ / 2) * realPrefixCacheProb P (k + 1) hk E' T_next ≤
      realPrefixQueryProb P (k + 1) hk E' T_next q := by
  by_cases hs : bmStop P ⟨k, hk⟩ T_next E' = true
  · simp [hs] at hp
  · have hsf : bmStop P ⟨k, hk⟩ T_next E' = false := Bool.eq_false_iff.mpr hs
    simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hp
    unfold bmStop at hsf
    have hgood : (1 / 2 : ℝ) * realPrefixCacheProb P (k + 1) hk E' T_next ≤
        bmPrefixGoodProb P (k + 1) hk E' T_next := by
      simpa [decide_eq_false_iff_not, not_lt] using hsf
    unfold bmPick at hp
    split_ifs at hp with hexq
    injection hp with hq; subst hq
    have h1 := (Classical.choose_spec hexq).2
    have h2 := bmPrefixGoodQueryProb_le_real P (k + 1) hk E' T_next (Classical.choose hexq)
    nlinarith

/-- Single-round potential submartingale for `bmPrefixState` with threshold `δ / 2`. -/
private theorem bmPrefixState_potential_step (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (hk : k + 1 ≤ P.rounds) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    let Φ := fun (x : (Query → Digest) × (Fin P.rounds → Msg) ×
        AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl) (E : ROCache Query Digest) =>
      (((x.2.2.1.queries ∪ x.2.2.2.queries) ∩ roCacheDom E).card : ℝ) -
        (δ / 2) * ((roCacheDom E).card : ℝ)
    (∑ x, (μ x).toReal * Φ x (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).1) ≤
      (∑ x, (μ x).toReal * Φ x (bmPrefixState P δ x.1 x.2.1 (k + 1) hk).1) := by
  classical
  intro μ Φ
  have hpart0 := bmPrefix_fiber_partition P δ k (Nat.le_of_succ_le hk)
    (fun H T E _ vA vB => Φ (H, T, vA, vB) E)
  have hpart1 := bmPrefix_fiber_partition P δ k (Nat.le_of_succ_le hk)
    (fun H T E ab vA vB => Φ (H, T, vA, vB)
      (if ab then E else (eveStopPhaseLoop (bmStop P ⟨k, hk⟩ (truncateTranscript hk T))
        (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk T)) H (Fintype.card Query) E).1))
  dsimp only at hpart0 hpart1
  have hstepEq : (∑ x, (μ x).toReal * Φ x (bmPrefixState P δ x.1 x.2.1 (k + 1) hk).1) =
      ∑ x, (μ x).toReal * Φ x (if (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).2 then
        (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).1
      else (eveStopPhaseLoop (bmStop P ⟨k, hk⟩ (truncateTranscript hk x.2.1))
        (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk x.2.1)) x.1 (Fintype.card Query)
        (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).1).1) :=
    Finset.sum_congr rfl fun x _ => by simp only [bmPrefixState]; split_ifs <;> rfl
  rw [hstepEq, hpart0, hpart1]
  refine Finset.sum_le_sum fun T_k _ => Finset.sum_le_sum fun E _ =>
    Finset.sum_le_sum fun ab _ => ?_
  split_ifs with hex hab
  · exact le_rfl
  · rw [bmPrefix_split_next_msg P k hk E T_k, bmPrefix_split_next_msg P k hk E T_k]
    refine Finset.sum_le_sum fun m _ => ?_
    have hsub := evePhaseLoop_potential_submartingale P (k + 1) hk (Fin.snoc T_k m)
      (fun E' => if bmStop P ⟨k, hk⟩ (Fin.snoc T_k m) E' then none
        else bmPick P δ ⟨k, hk⟩ (Fin.snoc T_k m) E')
      (δ / 2) (fun E' q hp _ => bmPick_guarded_heavy_real P δ hδ k hk (Fin.snoc T_k m) E' q hp)
      (Fintype.card Query) E
    dsimp only at hsub
    refine (Finset.sum_congr rfl fun _ _ => by simp only [Φ]).le.trans
      (hsub.trans (Finset.sum_congr rfl fun x _ => ?_).le)
    split_ifs with hcond
    · simp only [Φ, hcond.2, eveStopPhaseLoop_fst_eq_evePhaseLoop]
    · rfl
  · exact le_rfl

/-- **Expected Query Bound for `bmHeavyQueryEve`**: across arbitrary rounds,
`E[|(bmHeavyQueryEve P δ H T).1|] ≤ 2 * P.totalBudget / δ`. -/
theorem bmHeavyQueryEve_expected_queries_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 < δ) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, (μ x).toReal * ((roCacheDom (bmHeavyQueryEve P δ x.1 x.2.1).1).card : ℝ)) ≤
      2 * (P.totalBudget : ℝ) / δ := by
  classical
  intro μ
  let Φ := fun (x : (Query → Digest) × (Fin P.rounds → Msg) ×
      AliceRun P P.rounds le_rfl × BobRun P P.rounds le_rfl) (E : ROCache Query Digest) =>
    (((x.2.2.1.queries ∪ x.2.2.2.queries) ∩ roCacheDom E).card : ℝ) -
      (δ / 2) * ((roCacheDom E).card : ℝ)
  have htele : ∀ k (hk : k ≤ P.rounds),
      0 ≤ ∑ x, (μ x).toReal * Φ x (bmPrefixState P δ x.1 x.2.1 k hk).1 := by
    intro k hk; induction k with
    | zero =>
      have hdom0 : roCacheDom (roEmptyCache Query Digest) = ∅ := by
        ext q; simp [roCacheDom, roEmptyCache]
      simp [bmPrefixState, Φ, hdom0]
    | succ k ih =>
      exact (ih (Nat.le_of_succ_le hk)).trans (bmPrefixState_potential_step P δ hδ k hk)
  have hfinal := htele P.rounds le_rfl
  have hpot_le : (∑ x, (μ x).toReal *
      (((x.2.2.1.queries ∪ x.2.2.2.queries) ∩
        roCacheDom (bmHeavyQueryEve P δ x.1 x.2.1).1).card : ℝ)) ≤ (P.totalBudget : ℝ) := by
    calc _ ≤ ∑ x, (μ x).toReal * (P.totalBudget : ℝ) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_left).trans
              (card_union_queries_le x.2.2.1 x.2.2.2))) ENNReal.toReal_nonneg
      _ = (P.totalBudget : ℝ) := by
          rw [← Finset.sum_mul, ← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
            show (∑ x, μ x) = 1 from by simpa [tsum_fintype] using μ.tsum_coe,
            ENNReal.toReal_one, one_mul]
  have hrew : (∑ x, (μ x).toReal * Φ x (bmHeavyQueryEve P δ x.1 x.2.1).1) =
      (∑ x, (μ x).toReal * (((x.2.2.1.queries ∪ x.2.2.2.queries) ∩
        roCacheDom (bmHeavyQueryEve P δ x.1 x.2.1).1).card : ℝ)) -
      (δ / 2) * (∑ x, (μ x).toReal *
        ((roCacheDom (bmHeavyQueryEve P δ x.1 x.2.1).1).card : ℝ)) := by
    simp only [Φ, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  change 0 ≤ ∑ x, (μ x).toReal * Φ x (bmHeavyQueryEve P δ x.1 x.2.1).1 at hfinal
  rw [hrew] at hfinal
  rw [le_div_iff₀ hδ]; linarith

end ROMKeyAgreement

end PaperLib.InformationTheory.Cryptography.KeyExchange
