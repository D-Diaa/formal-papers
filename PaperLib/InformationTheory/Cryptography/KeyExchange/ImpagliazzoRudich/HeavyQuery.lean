module

public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.AdaptiveEve

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heavy-Query Eavesdropper (`heavyQueryEve δ`)

This module defines the unconditioned heavy-query eavesdropper `heavyQueryEve P δ`, proves its
potential-function expected-query bound (`≤ q / δ`, hence `≤ 2 * q ^ 2 / ε` for
`δ = ε / (2 * q)`), derives Markov tail and truncation-loss bounds, and proves its unconditional
independent-intersection bound (`≤ P.aliceBudget * δ` across arbitrary rounds).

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

/-! ### Unconditioned Heavy-Query Eavesdropper (`heavyQueryEve δ`) -/

/-- Query picker for `heavyQueryEve δ`: selects an uncached query `q` with
`Pr_real[q ∈ Q_A ∪ Q_B | T_{≤ r+1}, E] ≥ δ` if one exists. -/
@[expose] noncomputable def heavyQueryPick (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (r : Fin P.rounds) (T_r : Fin (r.1 + 1) → Msg) (E : ROCache Query Digest) :
    Option Query :=
  open scoped Classical in
  if h : ∃ q : Query, E q = none ∧
      δ * realPrefixCacheProb P (r.1 + 1) r.2 E T_r ≤
        realPrefixQueryProb P (r.1 + 1) r.2 E T_r q then
    some (Classical.choose h)
  else none

/-- Cache produced by `heavyQueryEve δ` after running all rounds of protocol `P`. -/
@[expose] noncomputable def heavyQueryEve (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) : ROCache Query Digest :=
  eveMultiRoundCache P (heavyQueryPick P δ) H T

/-- **Expected Query Bound for `heavyQueryEve δ`**: across arbitrary rounds,
`E[|E_final|] ≤ P.totalBudget / δ`. -/
theorem heavyQueryEve_expected_queries_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 < δ) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, (μ x).toReal * ((roCacheDom (heavyQueryEve P δ x.1 x.2.1)).card : ℝ)) ≤
      (P.totalBudget : ℝ) / δ := by
  apply adaptiveEve_expected_queries_le P (heavyQueryPick P δ) δ hδ
  intro r T_r E q hpick _
  unfold heavyQueryPick at hpick
  split_ifs at hpick with hex
  injection hpick with hq; rw [← hq]; exact (Classical.choose_spec hex).2

/-- Quadratic expected-query bound for `δ = ε / (2 * q)`: `E[|E_final|] ≤ 2 * q ^ 2 / ε`. -/
theorem heavyQueryEve_expected_queries_quad (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (ε : ℝ) (hε : 0 < ε) (hq : 0 < P.totalBudget) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    let δ := ε / (2 * (P.totalBudget : ℝ))
    (∑ x, (μ x).toReal * ((roCacheDom (heavyQueryEve P δ x.1 x.2.1)).card : ℝ)) ≤
      2 * (P.totalBudget : ℝ) ^ 2 / ε := by
  intro μ δ
  have hqR : (0 : ℝ) < P.totalBudget := Nat.cast_pos.mpr hq
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine (heavyQueryEve_expected_queries_le P δ hδ).trans_eq ?_
  simp only [δ]; field_simp

/-- Generic Markov tail bound on a finite `PMF`: if `E[f] ≤ B`, then `Pr[Q_max < f] ≤ B / Q_max`. -/
theorem markov_tail_of_expected_le {α : Type} [Fintype α]
    (μ : PMF α) (f : α → ℕ) (B : ℝ) (hE : (∑ x, (μ x).toReal * (f x : ℝ)) ≤ B)
    (Q_max : ℕ) (hQ : 0 < Q_max) :
    (μ.toOuterMeasure {x | Q_max < f x}).toReal ≤ B / (Q_max : ℝ) := by
  classical
  have hQR : (0 : ℝ) < Q_max := Nat.cast_pos.mpr hQ
  have hmarkov : (Q_max : ℝ) * (μ.toOuterMeasure {x | Q_max < f x}).toReal ≤
      ∑ x, (μ x).toReal * (f x : ℝ) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs with hlt
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_lt hlt)) ENNReal.toReal_nonneg
    · rw [mul_zero]; exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  rw [le_div_iff₀ hQR, mul_comm]; exact hmarkov.trans hE

/-- Markov tail bound: probability that `heavyQueryEve δ` exceeds `Q_max` queries is at most
`P.totalBudget / (δ * Q_max)`. -/
theorem heavyQueryEve_markov_tail (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 < δ) (Q_max : ℕ) (hQ : 0 < Q_max) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (μ.toOuterMeasure {x | Q_max < (roCacheDom (heavyQueryEve P δ x.1 x.2.1)).card}).toReal ≤
      (P.totalBudget : ℝ) / (δ * (Q_max : ℝ)) := by
  intro μ
  refine (markov_tail_of_expected_le μ
    (fun x => (roCacheDom (heavyQueryEve P δ x.1 x.2.1)).card) ((P.totalBudget : ℝ) / δ)
    (heavyQueryEve_expected_queries_le P δ hδ) Q_max hQ).trans_eq ?_
  rw [div_div]

/-- Posterior key probability always lies in `[0, 1]`. -/
theorem alicePosteriorKeyProb_bounds (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [DecidableEq Key]
    (E : ROCache Query Digest) (T : Fin P.rounds → Msg) (k : Key) :
    0 ≤ alicePosteriorKeyProb P E T k ∧ alicePosteriorKeyProb P E T k ≤ 1 := by
  unfold alicePosteriorKeyProb aliceIndepTotal
  dsimp only
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have haPos : 0 < ∑ vA, aliceIndepWeight P P.rounds le_rfl E T vA :=
      lt_of_le_of_ne (Finset.sum_nonneg fun vA _ => aliceIndepWeight_nonneg _ _ _ _ _ vA)
        (Ne.symm h0)
    refine ⟨div_nonneg (Finset.sum_nonneg fun vA _ => by
      split_ifs <;> [exact aliceIndepWeight_nonneg _ _ _ _ _ vA; exact le_rfl]) haPos.le, ?_⟩
    rw [div_le_one haPos]
    exact Finset.sum_le_sum fun vA _ => by
      split_ifs <;> [exact le_rfl; exact aliceIndepWeight_nonneg _ _ _ _ _ vA]

/-- Generic truncation-loss lemma: if an oracle computation `truncComp` reproduces `eveCache H T`
whenever `|roCacheDom (eveCache H T)| ≤ Q_max`, then truncating loses at most the Markov tail. -/
theorem truncated_eve_recovery_loss_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (eveCache : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest)
    (truncComp : (Fin P.rounds → Msg) → ProbOracleComp (ROSpec Query Digest) (ROCache Query Digest))
    (Q_max : ℕ)
    (hmatch : ∀ H T, (roCacheDom (eveCache H T)).card ≤ Q_max →
      (roRunLog H (truncComp T)).map Prod.fst = PMF.pure (eveCache H T)) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, (μ x).toReal * alicePosteriorKeyProb P (eveCache x.1 x.2.1) x.2.1
        (P.bobKey x.2.2.2.lastState (List.ofFn x.2.1))) -
      (∑ x, (μ x).toReal *
        (((roRunLog x.1 (truncComp x.2.1)).map Prod.fst) (eveCache x.1 x.2.1)).toReal *
        alicePosteriorKeyProb P (eveCache x.1 x.2.1) x.2.1
          (P.bobKey x.2.2.2.lastState (List.ofFn x.2.1))) ≤
      (μ.toOuterMeasure {x | Q_max < (roCacheDom (eveCache x.1 x.2.1)).card}).toReal := by
  classical
  intro μ
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [Set.mem_ofPred_eq]
  by_cases hfit : (roCacheDom (eveCache x.1 x.2.1)).card ≤ Q_max
  · have hnot : ¬ Q_max < (roCacheDom (eveCache x.1 x.2.1)).card := by omega
    simp only [hnot, ↓reduceIte, hmatch x.1 x.2.1 hfit, PMF.pure_apply_self, ENNReal.toReal_one,
      mul_one, sub_self, le_rfl]
  · have hlt : Q_max < (roCacheDom (eveCache x.1 x.2.1)).card := by omega
    have ⟨hpost_nn, hpost_le1⟩ := alicePosteriorKeyProb_bounds P (eveCache x.1 x.2.1) x.2.1
      (P.bobKey x.2.2.2.lastState (List.ofFn x.2.1))
    simp only [hlt, ↓reduceIte]
    have hnn : 0 ≤ (μ x).toReal *
        (((roRunLog x.1 (truncComp x.2.1)).map Prod.fst) (eveCache x.1 x.2.1)).toReal *
        alicePosteriorKeyProb P (eveCache x.1 x.2.1) x.2.1
          (P.bobKey x.2.2.2.lastState (List.ofFn x.2.1)) :=
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hpost_nn
    have hle := mul_le_of_le_one_right (a := (μ x).toReal) ENNReal.toReal_nonneg hpost_le1
    linarith

/-! ### Unconditional Independent-Intersection Bound Across Arbitrary Rounds -/

/-- Equivalence of `realPrefixCacheProb`/`realPrefixQueryProb` at `(P.rounds - 1) + 1` and
`P.rounds`. -/
theorem realPrefix_last_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hR : 0 < P.rounds) (E : ROCache Query Digest) (T : Fin P.rounds → Msg) (q : Query) :
    let rLast : Fin P.rounds := ⟨P.rounds - 1, by omega⟩
    realPrefixCacheProb P (rLast.1 + 1) rLast.2 E (truncateTranscript rLast.2 T) =
      realPrefixCacheProb P P.rounds le_rfl E T ∧
    realPrefixQueryProb P (rLast.1 + 1) rLast.2 E (truncateTranscript rLast.2 T) q =
      realPrefixQueryProb P P.rounds le_rfl E T q := by
  classical
  intro rLast
  have htr : ∀ (T' : Fin P.rounds → Msg),
      truncateTranscript rLast.2 T' = truncateTranscript rLast.2 T ↔ T' = T := fun T' => by
    refine ⟨fun h => funext fun i => ?_, fun h => h ▸ rfl⟩
    have hi : i.1 < rLast.1 + 1 := by simp [rLast]; omega
    simpa [truncateTranscript] using congrFun h ⟨i.1, hi⟩
  have htr0 : ∀ (T' : Fin P.rounds → Msg), truncateTranscript le_rfl T' = T ↔ T' = T := fun _ =>
    ⟨fun h => funext fun i => congrFun h i, fun h => h ▸ rfl⟩
  constructor
  · unfold realPrefixCacheProb
    exact Finset.sum_congr rfl fun x _ => by simp [htr, htr0]
  · unfold realPrefixQueryProb
    exact Finset.sum_congr rfl fun x _ => by simp [htr, htr0]

/-- After the final round, no uncached query remains `δ`-heavy for `heavyQueryEve P δ`. -/
theorem heavyQueryEve_no_heavy_left (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hR : 0 < P.rounds) (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) (q : Query)
    (hq : q ∉ roCacheDom (heavyQueryEve P δ H T)) :
    realPrefixQueryProb P P.rounds le_rfl (heavyQueryEve P δ H T) T q <
      δ * realPrefixCacheProb P P.rounds le_rfl (heavyQueryEve P δ H T) T := by
  classical
  let rLast : Fin P.rounds := ⟨P.rounds - 1, by omega⟩
  have hcast : ∀ k (hk : k = P.rounds) (hk' : k ≤ P.rounds),
      evePrefixCache P (heavyQueryPick P δ) H T k hk' = heavyQueryEve P δ H T := by
    intro k hk hk'; subst hk; rfl
  have hstep : heavyQueryEve P δ H T =
      evePhaseLoop (heavyQueryPick P δ rLast (truncateTranscript rLast.2 T)) H
        (Fintype.card Query)
        (evePrefixCache P (heavyQueryPick P δ) H T (P.rounds - 1) (by omega)) := by
    conv_lhs => rw [← hcast ((P.rounds - 1) + 1) (by omega) rLast.2]
    rfl
  have hhalted := evePhaseLoop_halted (heavyQueryPick P δ rLast (truncateTranscript rLast.2 T))
    H (Fintype.card Query)
    (evePrefixCache P (heavyQueryPick P δ) H T (P.rounds - 1) (by omega)) (Nat.sub_le _ _)
  rw [← hstep] at hhalted
  have hnone : heavyQueryEve P δ H T q = none := by
    simpa [roCacheDom, Option.isSome_iff_ne_none] using hq
  by_contra hge; push Not at hge
  have ⟨hcEq, hqEq⟩ := realPrefix_last_eq P hR (heavyQueryEve P δ H T) T q
  have hex : ∃ q', heavyQueryEve P δ H T q' = none ∧
      δ * realPrefixCacheProb P (rLast.1 + 1) rLast.2 (heavyQueryEve P δ H T)
          (truncateTranscript rLast.2 T) ≤
        realPrefixQueryProb P (rLast.1 + 1) rLast.2 (heavyQueryEve P δ H T)
          (truncateTranscript rLast.2 T) q' := ⟨q, hnone, by rw [hcEq, hqEq]; exact hge⟩
  have hpick : heavyQueryPick P δ rLast (truncateTranscript rLast.2 T) (heavyQueryEve P δ H T) =
      some (Classical.choose hex) := by unfold heavyQueryPick; simp [hex]
  exact hhalted _ hpick (Classical.choose_spec hex).1

/-- Relating Bob's query-hit sum on fiber `(T, E)` to `realPrefixQueryProb`. -/
private theorem bob_query_sum_le_realPrefixQueryProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (T : Fin P.rounds → Msg) (E : ROCache Query Digest) (q : Query) :
    open scoped Classical in
    (∑ vB : BobRun P P.rounds le_rfl, if q ∈ vB.queries then
        ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0) ≤
      realPrefixQueryProb P P.rounds le_rfl E T q := by
  classical
  have hrel : (∑ vB, if q ∈ vB.queries then
        ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0) =
      ∑ H, ∑ vA, ∑ vB, if roAgreesCache H E ∧ q ∈ vB.queries then
        (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0 := by
    have h1 : (∑ vB, if q ∈ vB.queries then
          ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0) =
        ∑ vA, ∑ vB, ∑ H, if roAgreesCache H E ∧ q ∈ vB.queries then
          (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0 := by
      have hpull : (∑ vB, if q ∈ vB.queries then
            ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0) =
          ∑ vB, ∑ vA, if q ∈ vB.queries then
            realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0 :=
        Finset.sum_congr rfl fun vB _ => by by_cases h : q ∈ vB.queries <;> simp [h]
      rw [hpull, Finset.sum_comm]
      refine Finset.sum_congr rfl fun vA _ => Finset.sum_congr rfl fun vB _ => ?_
      by_cases hqB : q ∈ vB.queries
      · simp only [hqB, ↓reduceIte, and_true, realRunWithCacheProb]
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun H _ => ?_
        rw [Finset.sum_eq_single (T, vA, vB)]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hqB]
    rw [h1]
    have h2 : ∀ vA, (∑ vB, ∑ H, if roAgreesCache H E ∧ q ∈ vB.queries then
          (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0) =
        ∑ H, ∑ vB, if roAgreesCache H E ∧ q ∈ vB.queries then
          (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0 := fun _ => Finset.sum_comm
    simp_rw [h2]; exact Finset.sum_comm
  rw [hrel]; unfold realPrefixQueryProb; simp only [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun H _ => ?_
  have hT : (∑ vA, ∑ vB, if roAgreesCache H E ∧ q ∈ vB.queries then
        (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0) =
      ∑ T', if T' = T then ∑ vA, ∑ vB, if roAgreesCache H E ∧ q ∈ vB.queries then
        (fullPrefixLaw P P.rounds le_rfl (H, T', vA, vB)).toReal else 0 else 0 := by
    rw [Finset.sum_eq_single T]
    · simp
    · intro _ _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hT]; refine Finset.sum_le_sum fun T' _ => ?_
  by_cases hTT : T' = T
  · subst hTT; simp only [↓reduceIte]
    refine Finset.sum_le_sum fun vA _ => Finset.sum_le_sum fun vB _ => ?_
    have htr : truncateTranscript le_rfl T' = T' := rfl
    by_cases h1 : roAgreesCache H E ∧ q ∈ vB.queries
    · simp [h1, mem_union_right vA.queries h1.2, htr]
    · simp only [h1, ↓reduceIte]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  · simp only [hTT, ↓reduceIte]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Per-`(vA')` union bound inside `heavyQueryEve_indep_fiber_le`. -/
private theorem heavyQueryEve_indep_inner_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 ≤ δ) (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      realPrefixQueryProb P P.rounds le_rfl E T q ≤
        δ * realPrefixCacheProb P P.rounds le_rfl E T)
    (vA' : AliceRun P P.rounds le_rfl) :
    open scoped Classical in
    (∑ vB, if HasIntersection vA'.queries vB.queries (roCacheDom E) then
        ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0) ≤
      (P.aliceBudget : ℝ) * δ * realPrefixCacheProb P P.rounds le_rfl E T := by
  classical
  let Z := realPrefixCacheProb P P.rounds le_rfl E T
  have hZ_nn : 0 ≤ Z :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hunion (vB : BobRun P P.rounds le_rfl) :
      (if HasIntersection vA'.queries vB.queries (roCacheDom E) then
        ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0) ≤
      ∑ q ∈ vA'.queries \ roCacheDom E, if q ∈ vB.queries then
        ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0 := by
    by_cases hi : HasIntersection vA'.queries vB.queries (roCacheDom E)
    · simp only [hi, ↓reduceIte]
      rcases hi with ⟨q, hqA, hqB, hqE⟩
      have hterm : (∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB) =
          if q ∈ vB.queries then
            ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0 := by simp [hqB]
      conv_lhs => rw [hterm]
      exact Finset.single_le_sum (f := fun q => if q ∈ vB.queries then
          ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0)
        (fun _ _ => by
          split_ifs
          · exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
          · exact le_rfl) (mem_sdiff.mpr ⟨hqA, hqE⟩)
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by
        split_ifs
        · exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        · exact le_rfl
  calc _ ≤ ∑ vB, ∑ q ∈ vA'.queries \ roCacheDom E, if q ∈ vB.queries then
            ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0 :=
          Finset.sum_le_sum fun vB _ => hunion vB
    _ = ∑ q ∈ vA'.queries \ roCacheDom E, ∑ vB, if q ∈ vB.queries then
            ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0 := Finset.sum_comm
    _ ≤ ∑ q ∈ vA'.queries \ roCacheDom E, δ * Z := Finset.sum_le_sum fun q hq =>
          (bob_query_sum_le_realPrefixQueryProb P T E q).trans (hnoHeavy q (mem_sdiff.mp hq).2)
    _ = ((vA'.queries \ roCacheDom E).card : ℝ) * (δ * Z) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P.aliceBudget : ℝ) * δ * Z := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hδ hZ_nn)
        exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans vA'.card_queries_le

/-- Per-fiber independent-intersection bound for `heavyQueryEve P δ`. -/
private theorem heavyQueryEve_indep_fiber_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 ≤ δ) (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      realPrefixQueryProb P P.rounds le_rfl E T q ≤
        δ * realPrefixCacheProb P P.rounds le_rfl E T) :
    open scoped Classical in
    (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
      indepIntersectionCondProb P E T vB) ≤
      (P.aliceBudget : ℝ) * δ * realPrefixCacheProb P P.rounds le_rfl E T := by
  classical
  let w := fun vA => aliceIndepWeight P P.rounds le_rfl E T vA
  let p := fun vA vB => realRunWithCacheProb P P.rounds le_rfl E T vA vB
  let Z := realPrefixCacheProb P P.rounds le_rfl E T
  have hZ_nn : 0 ≤ Z :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  by_cases ha0 : ∑ vA, w vA = 0
  · have hz : (∑ vA, ∑ vB, p vA vB * indepIntersectionCondProb P E T vB) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [indepIntersectionCondProb, aliceIndepTotal, w, ha0]
    rw [hz]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ) hZ_nn
  · have haPos : 0 < ∑ vA, w vA :=
      lt_of_le_of_ne (Finset.sum_nonneg fun vA _ => aliceIndepWeight_nonneg _ _ _ _ _ vA)
        (Ne.symm ha0)
    have hrew : (∑ vA, ∑ vB, p vA vB * indepIntersectionCondProb P E T vB) =
        ∑ vA', (w vA' / ∑ vA, w vA) *
          (∑ vB, if HasIntersection vA'.queries vB.queries (roCacheDom E) then
            ∑ vA, p vA vB else 0) := by
      have h1 : (∑ vA, ∑ vB, p vA vB * indepIntersectionCondProb P E T vB) =
          ∑ vA', ∑ vB, if HasIntersection vA'.queries vB.queries (roCacheDom E) then
            (w vA' / ∑ vA, w vA) * ∑ vA, p vA vB else 0 := by
        rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun vB _ => ?_
        simp only [indepIntersectionCondProb, aliceIndepTotal, w, ha0, ↓reduceIte]
        rw [← Finset.sum_mul, mul_comm, Finset.sum_div, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [h1]; refine Finset.sum_congr rfl fun vA' _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hrew]
    calc _ ≤ ∑ vA', (w vA' / ∑ vA, w vA) * ((P.aliceBudget : ℝ) * δ * Z) :=
          Finset.sum_le_sum fun vA' _ => mul_le_mul_of_nonneg_left
            (heavyQueryEve_indep_inner_le P δ hδ T E hnoHeavy vA')
            (div_nonneg (aliceIndepWeight_nonneg _ _ _ _ _ vA') haPos.le)
      _ = ((∑ vA', w vA') / ∑ vA, w vA) * ((P.aliceBudget : ℝ) * δ * Z) := by
          rw [← Finset.sum_mul, Finset.sum_div]
      _ = (P.aliceBudget : ℝ) * δ * Z := by rw [div_self ha0, one_mul]

/-- Rewrite a full-transcript fiber sum of `g vA vB` as `∑ vA, ∑ vB, realRunWithCacheProb * g`. -/
theorem full_fiber_eq_realRun_sum (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (g : AliceRun P P.rounds le_rfl → BobRun P P.rounds le_rfl → ℝ) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
      (μ x).toReal * g x.2.2.1 x.2.2.2 else 0) =
    ∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB * g vA vB := by
  classical
  intro μ
  simp only [Fintype.sum_prod_type]
  have htr : ∀ T', truncateTranscript le_rfl T' = T ↔ T' = T := fun _ =>
    ⟨fun h => funext fun i => congrFun h i, fun h => h ▸ rfl⟩
  have h1 : (∑ H, ∑ T', ∑ vA, ∑ vB, if roAgreesCache H E ∧ truncateTranscript le_rfl T' = T then
        (μ (H, T', vA, vB)).toReal * g vA vB else 0) =
      ∑ H, ∑ vA, ∑ vB, if roAgreesCache H E then (μ (H, T, vA, vB)).toReal * g vA vB else 0 := by
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.sum_eq_single T]
    · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [htr]
    · intro T' _ hne; exact Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [htr, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun vA _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun vB _ => ?_
  unfold realRunWithCacheProb
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_eq_single (T, vA, vB)]
  · by_cases hE : roAgreesCache H E <;> simp [hE, μ]
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Valid-fiber specialization of `heavyQueryEve_indep_fiber_le`. -/
private theorem heavyQueryEve_indep_valid_fiber_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB]
    (hR : 0 < P.rounds) (δ : ℝ) (hδ : 0 ≤ δ) (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (hv : evePrefixValid P (heavyQueryPick P δ) T P.rounds le_rfl E) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
      (μ x).toReal * indepIntersectionCondProb P E x.2.1 x.2.2.2 else 0) ≤
    (P.aliceBudget : ℝ) * δ *
      ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (μ x).toReal * (1 : ℝ) else 0 := by
  classical
  intro μ
  have hZeq : (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
      (μ x).toReal * (1 : ℝ) else 0) = realPrefixCacheProb P P.rounds le_rfl E T := by
    unfold realPrefixCacheProb
    exact Finset.sum_congr rfl fun _ _ => by simp only [mul_one, μ]; congr 1
  have hcongr : (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
      (μ x).toReal * indepIntersectionCondProb P E x.2.1 x.2.2.2 else 0) =
      ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (μ x).toReal * indepIntersectionCondProb P E T x.2.2.2 else 0 :=
    Finset.sum_congr rfl fun x _ => by
      split_ifs with h
      · rw [show x.2.1 = T from funext fun i => congrFun h.2 i]
      · rfl
  have hfib := full_fiber_eq_realRun_sum P T E (fun _ vB => indepIntersectionCondProb P E T vB)
  dsimp only at hfib
  have hfib' : (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
      (μ x).toReal * indepIntersectionCondProb P E T x.2.2.2 else 0) =
      ∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
        indepIntersectionCondProb P E T vB :=
    (Finset.sum_congr rfl fun _ _ => by congr 1).trans hfib
  rw [hcongr, hfib', hZeq]
  refine heavyQueryEve_indep_fiber_le P δ hδ T E fun q hq => ?_
  let H0 : Query → Digest := fun x => (E x).getD (Classical.choice inferInstance)
  have hEq : heavyQueryEve P δ H0 T = E :=
    (eveMultiRoundCache_eq_iff P (heavyQueryPick P δ) H0 T E).mpr
      ⟨hv, fun x d hx => by simp [H0, hx]⟩
  have hlt := heavyQueryEve_no_heavy_left P hR δ H0 T q (by simpa [hEq] using hq)
  rw [hEq] at hlt; exact hlt.le

/-- **Unconditional Independent-Intersection Bound for `heavyQueryEve δ`**: for every protocol `P`
with `P.rounds > 0` and `δ ≥ 0`,
`Pr_indep[HasIntersection Q_A' Q_B (roCacheDom (heavyQueryEve P δ H T))] ≤ P.aliceBudget * δ`. -/
theorem heavyQueryEve_indep_intersection_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB]
    (hR : 0 < P.rounds) (δ : ℝ) (hδ : 0 ≤ δ) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, (μ x).toReal * indepIntersectionCondProb P (heavyQueryEve P δ x.1 x.2.1) x.2.1 x.2.2.2) ≤
      (P.aliceBudget : ℝ) * δ := by
  classical
  intro μ
  have hpart := evePrefix_fiber_partition P (heavyQueryPick P δ) P.rounds le_rfl
    (fun _ T E _ vB => indepIntersectionCondProb P E T vB)
  have hZpart := evePrefix_fiber_partition P (heavyQueryPick P δ) P.rounds le_rfl
    (fun _ _ _ _ _ => (1 : ℝ))
  dsimp only at hpart hZpart
  have hsum1 : (∑ x, (μ x).toReal * (1 : ℝ)) = 1 := by
    simp only [mul_one]
    rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
      show (∑ x, μ x) = 1 from by simpa [tsum_fintype] using μ.tsum_coe, ENNReal.toReal_one]
  rw [hsum1] at hZpart
  change (∑ x, (μ x).toReal * indepIntersectionCondProb P
    (evePrefixCache P (heavyQueryPick P δ) x.1 x.2.1 P.rounds le_rfl) x.2.1 x.2.2.2) ≤ _
  rw [hpart]
  calc _ ≤ ∑ T : Fin P.rounds → Msg, ∑ E : ROCache Query Digest,
          if ∃ T', truncateTranscript le_rfl T' = T ∧
              evePrefixValid P (heavyQueryPick P δ) T' P.rounds le_rfl E then
            (P.aliceBudget : ℝ) * δ *
              ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
                (μ x).toReal * (1 : ℝ) else 0 else 0 := by
        refine Finset.sum_le_sum fun T _ => Finset.sum_le_sum fun E _ => ?_
        split_ifs with hex
        · rcases hex with ⟨T', hT', hv⟩
          have hTT : T' = T := funext fun i => congrFun hT' i
          rw [hTT] at hv
          exact (le_of_eq (Finset.sum_congr rfl fun _ _ => by congr 1)).trans
            ((heavyQueryEve_indep_valid_fiber_le P hR δ hδ T E hv).trans
              (le_of_eq (congrArg _ (Finset.sum_congr rfl fun _ _ => by congr 1))))
        · exact le_rfl
    _ = (P.aliceBudget : ℝ) * δ := by
        have hpull : ∀ T E,
            (if ∃ T', truncateTranscript le_rfl T' = T ∧
                evePrefixValid P (heavyQueryPick P δ) T' P.rounds le_rfl E then
              (P.aliceBudget : ℝ) * δ *
                ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
                  (μ x).toReal * (1 : ℝ) else 0 else 0) =
            (P.aliceBudget : ℝ) * δ *
              (if ∃ T', truncateTranscript le_rfl T' = T ∧
                  evePrefixValid P (heavyQueryPick P δ) T' P.rounds le_rfl E then
                ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
                  (μ x).toReal * (1 : ℝ) else 0 else 0) := fun _ _ => by split_ifs <;> ring
        simp_rw [hpull, ← Finset.mul_sum]
        rw [(Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          split_ifs; · exact Finset.sum_congr rfl fun _ _ => by congr 1
          · rfl).trans hZpart.symm, mul_one]

end ROMKeyAgreement

end PaperLib.InformationTheory.Cryptography.KeyExchange
