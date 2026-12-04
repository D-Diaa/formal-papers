/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Robust.NestedAssortmentMILP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tuple-Space and Compact Layered-Flow Linear Programs for Robust Nested Assortment Optimization

This module develops exact linear programming reformulations for worst-case and best-case expected
revenue evaluation over the data-driven ranking ambiguity set `Optimization.rankingAmbiguitySet`:

1. **Tuple-space linear program (`Optimization.IsTupleLPFeasible`, `Optimization.tupleLPObj`,
   `Optimization.worstCaseAssortmentRevenue_eq_sInf_tupleLP`)**: exact aggregation of ranking
   distributions `lam : Equiv.Perm α → ℝ` onto consistent choice tuples
   `consistentChoiceTuples past`, valid for arbitrary finite families of nonempty historical
   assortments `past : ι → Finset α`, error norms `ErrNormKind`, and tolerance `eta`.
2. **Compact layered-flow linear program (`Optimization.IsNestedRelaxedFlowFeasible`,
   `Optimization.IsNestedCompactLPFeasible`, `Optimization.nestedCompactLPObj`,
   `Optimization.nestedPenalizedLPObj`)**: polynomial-size multi-stage network-flow formulation on
   the layered revenue-state DAG `(nestedRevenueStateVertices, nestedRevenueStateEdges)` when
   historical assortments `(past m)_{m : Fin M}` are strictly nested.
3. **Aggregation, path-decomposition bounds, and exact equivalences**:
   - Forward aggregation (`Optimization.tupleToCompactVertexFlow`,
     `Optimization.tupleToCompactEdgeFlow`,
     `Optimization.tupleToCompact_isNestedCompactLPFeasible_and_obj`).
   - Reverse path-decomposition bound (`Optimization.exists_tupleLP_le_penalized_of_relaxedFlow`).
   - Exact worst-case, exact-penalty, and best-case equivalences
     (`Optimization.worstCaseAssortmentRevenue_eq_sInf_nestedCompactLP`,
     `Optimization.nestedCompactLP_eq_sInf_penalizedLP`,
     `Optimization.bestCaseAssortmentRevenue_eq_sSup_nestedCompactLP`).
4. **Non-vacuity and separation witnesses on `Fin 3`**: concrete two-stage nested assortment
   instances verifying compact-LP feasibility, exact worst-case equivalence, and separation of
   relaxed flows violating blocked vertices from compact-LP feasible flows.

## Verification

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators

namespace Optimization

open ProbabilityTheory Combinatorics.Digraph

/-! ### 1. Tuple-Space Linear Program Reformulation -/

section TupleLP

variable {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι] [DecidableEq ι]

/-- Feasibility predicate for the tuple-space linear program over consistent choice tuples
`consistentChoiceTuples past` and historical residual vector `eps`. -/
def IsTupleLPFeasible (past : ι → Finset α) (v : ι → α → ℝ) (normKind : ErrNormKind) (eta : ℝ)
    (mu : (ι → α) → ℝ) (eps : ι → α → ℝ) : Prop :=
  (∀ sel, 0 ≤ mu sel) ∧
  (∀ sel, sel ∉ consistentChoiceTuples past → mu sel = 0) ∧
  (∑ sel ∈ consistentChoiceTuples past, mu sel = 1) ∧
  (∀ m : ι, ∀ i ∈ past m,
    (∑ sel ∈ (consistentChoiceTuples past).filter (fun s ↦ s m = i), mu sel) - eps m i = v m i) ∧
  assortmentErrNorm normKind past eps ≤ eta

/-- Definitional unfolding of `Optimization.IsTupleLPFeasible`. -/
theorem isTupleLPFeasible_def (past : ι → Finset α) (v : ι → α → ℝ) (normKind : ErrNormKind)
    (eta : ℝ) (mu : (ι → α) → ℝ) (eps : ι → α → ℝ) :
    IsTupleLPFeasible past v normKind eta mu eps =
      ((∀ sel, 0 ≤ mu sel) ∧
        (∀ sel, sel ∉ consistentChoiceTuples past → mu sel = 0) ∧
        (∑ sel ∈ consistentChoiceTuples past, mu sel = 1) ∧
        (∀ m : ι, ∀ i ∈ past m,
          (∑ sel ∈ (consistentChoiceTuples past).filter (fun s ↦ s m = i), mu sel) - eps m i =
            v m i) ∧
        assortmentErrNorm normKind past eps ≤ eta) := by
  rfl

/-- Characterization of `Optimization.IsTupleLPFeasible`. -/
@[simp, grind =]
theorem isTupleLPFeasible_iff {past : ι → Finset α} {v : ι → α → ℝ} {normKind : ErrNormKind}
    {eta : ℝ} {mu : (ι → α) → ℝ} {eps : ι → α → ℝ} :
    IsTupleLPFeasible past v normKind eta mu eps ↔
      (∀ sel, 0 ≤ mu sel) ∧
      (∀ sel, sel ∉ consistentChoiceTuples past → mu sel = 0) ∧
      (∑ sel ∈ consistentChoiceTuples past, mu sel = 1) ∧
      (∀ m : ι, ∀ i ∈ past m,
        (∑ sel ∈ (consistentChoiceTuples past).filter (fun s ↦ s m = i), mu sel) - eps m i =
          v m i) ∧
      assortmentErrNorm normKind past eps ≤ eta :=
  Iff.rfl

/-- Linear objective of the tuple-space LP for assortment `S` under revenue vector `r`. -/
noncomputable def tupleLPObj (r : α → ℝ) (past : ι → Finset α) (S : Finset α)
    (mu : (ι → α) → ℝ) : ℝ :=
  ∑ sel ∈ consistentChoiceTuples past, minConsistentRevenue r past sel S * mu sel

/-- Definitional unfolding of `Optimization.tupleLPObj`. -/
theorem tupleLPObj_def (r : α → ℝ) (past : ι → Finset α) (S : Finset α) (mu : (ι → α) → ℝ) :
    tupleLPObj r past S mu =
      ∑ sel ∈ consistentChoiceTuples past, minConsistentRevenue r past sel S * mu sel := by
  rfl

private theorem biUnion_filter_tupleRankings_eq_topChoice {past : ι → Finset α}
    (hpast : ∀ m : ι, (past m).Nonempty) (m : ι) (i : α) :
    ((consistentChoiceTuples past).filter (fun s ↦ s m = i)).biUnion (tupleRankings past) =
      topChoiceFinset (past m) i := by
  ext σ
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  refine ⟨fun ⟨_, ⟨_, h⟩, hσ⟩ ↦ h ▸ mem_tupleRankings.mp hσ m, fun hσ ↦ ?_⟩
  have hmem : σ ∈ (consistentChoiceTuples past).biUnion (tupleRankings past) := by
    rw [biUnion_tupleRankings hpast]; exact Finset.mem_univ σ
  obtain ⟨sel, hsel, hσsel⟩ := Finset.mem_biUnion.mp hmem
  refine ⟨sel, ⟨hsel, ?_⟩, hσsel⟩
  by_contra hne
  exact Finset.disjoint_left.mp (disjoint_topChoiceFinset (past m) hne)
    (mem_tupleRankings.mp hσsel m) hσ

private theorem sum_pushforward_indicator {β γ : Type*} [DecidableEq γ]
    (A : Finset β) (T : Finset γ) (φ : β → γ) (w : β → ℝ) :
    ∑ y ∈ T, ∑ x ∈ A.filter (fun a ↦ φ a = y), w x =
      ∑ x ∈ A.filter (fun a ↦ φ a ∈ T), w x := by
  calc
    ∑ y ∈ T, ∑ x ∈ A.filter (fun a ↦ φ a = y), w x
        = ∑ y ∈ T, ∑ x ∈ A, if φ x = y then w x else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
    _ = ∑ x ∈ A, ∑ y ∈ T, if φ x = y then w x else 0 := Finset.sum_comm
    _ = ∑ x ∈ A, if φ x ∈ T then w x else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : φ x ∈ T
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), Finset.sum_eq_single (φ x)]
            · simp
            · intro y _ hyne; simp [Ne.symm hyne]
            · intro hnot; exact absurd hx hnot
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
            exact Finset.sum_eq_zero fun y hy ↦ by simp [show φ x ≠ y from fun h ↦ hx (h ▸ hy)]
    _ = ∑ x ∈ A.filter (fun a ↦ φ a ∈ T), w x := (Finset.sum_filter _ _).symm

/-- Forward aggregation: any ranking distribution `lam ∈ rankingAmbiguitySet` aggregates onto
consistent choice tuples to yield a tuple-LP feasible pair `(mu, eps)` whose objective is at most
`rankingExpectedRevenue r lam S`. -/
theorem exists_isTupleLPFeasible_le_rankingExpectedRevenue (r : α → ℝ) {past : ι → Finset α}
    (hpast : ∀ m : ι, (past m).Nonempty) {v : ι → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    {S : Finset α} (hS : S.Nonempty) {lam : Equiv.Perm α → ℝ}
    (hlam : lam ∈ rankingAmbiguitySet past v normKind eta) :
    ∃ mu eps, IsTupleLPFeasible past v normKind eta mu eps ∧
      tupleLPObj r past S mu ≤ rankingExpectedRevenue r lam S := by
  obtain ⟨hprob, eps, heps, hmatch⟩ := mem_rankingAmbiguitySet.mp hlam
  let mu : (ι → α) → ℝ := fun sel ↦
    if sel ∈ consistentChoiceTuples past then ∑ σ ∈ tupleRankings past sel, lam σ else 0
  refine ⟨mu, eps, ?_, ?_⟩
  · rw [isTupleLPFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, heps⟩
    · intro sel; dsimp only [mu]; split_ifs
      · exact Finset.sum_nonneg fun σ _ ↦ hprob.nonneg σ
      · exact le_rfl
    · intro sel hnot; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    · calc
        ∑ sel ∈ consistentChoiceTuples past, mu sel
            = ∑ sel ∈ consistentChoiceTuples past, ∑ σ ∈ tupleRankings past sel, lam σ :=
              Finset.sum_congr rfl fun sel hsel ↦ ite_eq_left_iff.mpr fun h ↦ absurd hsel h
        _ = ∑ σ ∈ (consistentChoiceTuples past).biUnion (tupleRankings past), lam σ :=
              (Finset.sum_biUnion (pairwise_disjoint_tupleRankings past)).symm
        _ = 1 := by rw [biUnion_tupleRankings hpast]; exact hprob.sum_eq_one
    · intro m i hi
      have hdisj : (((consistentChoiceTuples past).filter (fun s ↦ s m = i) : Finset (ι → α)) :
          Set (ι → α)).PairwiseDisjoint (tupleRankings past) :=
        fun _ _ _ _ hne ↦ disjoint_tupleRankings past hne
      have hsum : ∑ sel ∈ (consistentChoiceTuples past).filter (fun s ↦ s m = i), mu sel =
          rankingChoiceProb lam (past m) i := by
        calc
          ∑ sel ∈ (consistentChoiceTuples past).filter (fun s ↦ s m = i), mu sel
              = ∑ sel ∈ (consistentChoiceTuples past).filter (fun s ↦ s m = i),
                  ∑ σ ∈ tupleRankings past sel, lam σ :=
                Finset.sum_congr rfl fun sel hsel ↦
                  ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hsel).1 h
          _ = ∑ σ ∈ ((consistentChoiceTuples past).filter (fun s ↦ s m = i)).biUnion
                (tupleRankings past), lam σ := (Finset.sum_biUnion hdisj).symm
          _ = rankingChoiceProb lam (past m) i := by
                rw [biUnion_filter_tupleRankings_eq_topChoice hpast m i]; rfl
      linarith [hmatch m i hi, hsum]
  · rw [tupleLPObj_def, rankingExpectedRevenue_eq_sum_assortment]
    have hpart : ∀ i ∈ S, topChoiceFinset S i = (consistentChoiceTuples past).biUnion
        (fun sel ↦ tupleRankings past sel ∩ topChoiceFinset S i) := by
      intro i _; ext σ; simp only [Finset.mem_biUnion, Finset.mem_inter]
      refine ⟨fun hσ ↦ ?_, fun ⟨_, _, _, hσ⟩ ↦ hσ⟩
      have hmem : σ ∈ (consistentChoiceTuples past).biUnion (tupleRankings past) := by
        rw [biUnion_tupleRankings hpast]; exact Finset.mem_univ σ
      obtain ⟨sel, hsel, hσsel⟩ := Finset.mem_biUnion.mp hmem
      exact ⟨sel, hsel, hσsel, hσ⟩
    have hrev_decomp : ∑ i ∈ S, r i * rankingChoiceProb lam S i =
        ∑ sel ∈ consistentChoiceTuples past,
          ∑ i ∈ S, ∑ σ ∈ tupleRankings past sel ∩ topChoiceFinset S i, r i * lam σ := by
      calc
        ∑ i ∈ S, r i * rankingChoiceProb lam S i
            = ∑ i ∈ S, ∑ σ ∈ topChoiceFinset S i, r i * lam σ :=
              Finset.sum_congr rfl fun i _ ↦ by rw [rankingChoiceProb_def, Finset.mul_sum]
        _ = ∑ i ∈ S, ∑ sel ∈ consistentChoiceTuples past,
              ∑ σ ∈ tupleRankings past sel ∩ topChoiceFinset S i, r i * lam σ := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              conv_lhs => rw [hpart i hi]
              refine Finset.sum_biUnion fun s₁ _ s₂ _ hne ↦ ?_
              exact Finset.disjoint_of_subset_left Finset.inter_subset_left
                (Finset.disjoint_of_subset_right Finset.inter_subset_left
                  (disjoint_tupleRankings past hne))
        _ = _ := Finset.sum_comm
    rw [hrev_decomp]
    refine Finset.sum_le_sum fun sel hsel ↦ ?_
    have hmu_eq : mu sel = ∑ σ ∈ tupleRankings past sel, lam σ :=
      ite_eq_left_iff.mpr fun h ↦ absurd hsel h
    have hdisj_S : (S : Set α).PairwiseDisjoint
        (fun i ↦ tupleRankings past sel ∩ topChoiceFinset S i) :=
      fun _ _ _ _ hij ↦ disjoint_tupleRankings_inter_topChoice past sel S hij
    calc
      minConsistentRevenue r past sel S * mu sel
          = minConsistentRevenue r past sel S *
              ∑ i ∈ S, ∑ σ ∈ tupleRankings past sel ∩ topChoiceFinset S i, lam σ := by
            rw [hmu_eq, ← Finset.sum_biUnion hdisj_S,
              biUnion_tupleRankings_inter_topChoice past sel hS]
      _ = ∑ i ∈ S, ∑ σ ∈ tupleRankings past sel ∩ topChoiceFinset S i,
            minConsistentRevenue r past sel S * lam σ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ S, ∑ σ ∈ tupleRankings past sel ∩ topChoiceFinset S i, r i * lam σ :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun σ hσ ↦
              mul_le_mul_of_nonneg_right (minConsistentRevenue_le_of_mem r hσ) (hprob.nonneg σ)

/-- Reverse lifting: any tuple-LP feasible pair `(mu, eps)` lifts to a ranking distribution
`lam ∈ rankingAmbiguitySet` whose expected revenue equals `tupleLPObj r past S mu`. -/
theorem exists_mem_rankingAmbiguitySet_eq_tupleLPObj (r : α → ℝ) {past : ι → Finset α}
    {v : ι → α → ℝ} {normKind : ErrNormKind} {eta : ℝ} {S : Finset α} (hS : S.Nonempty)
    {mu : (ι → α) → ℝ} {eps : ι → α → ℝ} (hmu : IsTupleLPFeasible past v normKind eta mu eps) :
    ∃ lam ∈ rankingAmbiguitySet past v normKind eta,
      rankingExpectedRevenue r lam S = tupleLPObj r past S mu := by
  classical
  obtain ⟨hmu0, _, hmu_sum, hmu_match, heps⟩ := isTupleLPFeasible_iff.mp hmu
  have hex : ∀ sel ∈ consistentChoiceTuples past,
      ∃ (i : α) (σ : Equiv.Perm α),
        i ∈ S ∧ r i = minConsistentRevenue r past sel S ∧
          σ ∈ tupleRankings past sel ∧ σ ∈ topChoiceFinset S i := by
    intro sel hsel
    obtain ⟨i, hi_ctc, hri⟩ := exists_mem_consistentTopChoices_r_eq_minConsistentRevenue r
      (consistentTopChoices_nonempty (mem_consistentChoiceTuples.mp hsel).2 hS)
    obtain ⟨hiS, σ, hσ⟩ := mem_consistentTopChoices.mp hi_ctc
    exact ⟨i, σ, hiS, hri, (Finset.mem_inter.mp hσ).1, (Finset.mem_inter.mp hσ).2⟩
  let iOf : (ι → α) → α := fun sel ↦
    if h : sel ∈ consistentChoiceTuples past then (hex sel h).choose else hS.choose
  let σOf : (ι → α) → Equiv.Perm α := fun sel ↦
    if h : sel ∈ consistentChoiceTuples past then (hex sel h).choose_spec.choose else 1
  have hspec : ∀ sel (h : sel ∈ consistentChoiceTuples past),
      iOf sel ∈ S ∧ r (iOf sel) = minConsistentRevenue r past sel S ∧
        σOf sel ∈ tupleRankings past sel ∧ σOf sel ∈ topChoiceFinset S (iOf sel) := by
    intro sel h
    simpa only [iOf, σOf, dite_eq_left h] using (hex sel h).choose_spec.choose_spec
  let lam : Equiv.Perm α → ℝ := fun σ ↦
    ∑ sel ∈ (consistentChoiceTuples past).filter (fun s ↦ σOf s = σ), mu sel
  have hprob : IsProbDist lam := by
    rw [isProbDist_iff]
    refine ⟨fun _ ↦ Finset.sum_nonneg fun sel _ ↦ hmu0 sel, ?_⟩
    have hsum := sum_pushforward_indicator (consistentChoiceTuples past) Finset.univ σOf mu
    rw [Finset.filter_true_of_mem (fun _ _ ↦ Finset.mem_univ _)] at hsum
    exact hsum.trans hmu_sum
  have hlam_mem : lam ∈ rankingAmbiguitySet past v normKind eta := by
    rw [mem_rankingAmbiguitySet]
    refine ⟨hprob, eps, heps, fun m i hi ↦ ?_⟩
    rw [rankingChoiceProb_def]
    have hpush := sum_pushforward_indicator (consistentChoiceTuples past)
      (topChoiceFinset (past m) i) σOf mu
    have hfilt : (consistentChoiceTuples past).filter (fun s ↦ σOf s ∈ topChoiceFinset (past m) i) =
        (consistentChoiceTuples past).filter (fun s ↦ s m = i) := by
      ext sel; simp only [Finset.mem_filter]
      refine and_congr_right fun hsel ↦ ?_
      have htop_sel := mem_tupleRankings.mp (hspec sel hsel).2.2.1 m
      refine ⟨fun htop_i ↦ ?_, fun h ↦ h ▸ htop_sel⟩
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_topChoiceFinset (past m) hne) htop_sel htop_i
    rw [hfilt] at hpush
    linarith [hmu_match m i hi, hpush]
  refine ⟨lam, hlam_mem, ?_⟩
  rw [rankingExpectedRevenue_eq_sum_assortment, tupleLPObj_def]
  have hS_prob : ∀ i ∈ S, rankingChoiceProb lam S i =
      ∑ sel ∈ (consistentChoiceTuples past).filter (fun s ↦ iOf s = i), mu sel := by
    intro i _
    rw [rankingChoiceProb_def]
    have hpush := sum_pushforward_indicator (consistentChoiceTuples past)
      (topChoiceFinset S i) σOf mu
    have hfilt : (consistentChoiceTuples past).filter (fun s ↦ σOf s ∈ topChoiceFinset S i) =
        (consistentChoiceTuples past).filter (fun s ↦ iOf s = i) := by
      ext sel; simp only [Finset.mem_filter]
      refine and_congr_right fun hsel ↦ ?_
      have htop_sel := (hspec sel hsel).2.2.2
      refine ⟨fun htop_i ↦ ?_, fun h ↦ h ▸ htop_sel⟩
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_topChoiceFinset S hne) htop_sel htop_i
    rw [hfilt] at hpush
    exact hpush
  calc
    ∑ i ∈ S, r i * rankingChoiceProb lam S i
        = ∑ i ∈ S, ∑ sel ∈ (consistentChoiceTuples past).filter (fun s ↦ iOf s = i),
            minConsistentRevenue r past sel S * mu sel := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hS_prob i hi, Finset.mul_sum]
          refine Finset.sum_congr rfl fun sel hsel ↦ ?_
          obtain ⟨hsel_mem, hiof⟩ := Finset.mem_filter.mp hsel
          rw [← hiof, (hspec sel hsel_mem).2.1]
    _ = ∑ sel ∈ consistentChoiceTuples past, minConsistentRevenue r past sel S * mu sel :=
          Finset.sum_fiberwise_of_maps_to (fun sel hsel ↦ (hspec sel hsel).1) _

/-- Every tuple-LP feasible solution `(mu, eps)` has objective at least
`worstCaseAssortmentRevenue`. -/
theorem forall_tupleLPObj_ge_worstCaseAssortmentRevenue (r : α → ℝ) {past : ι → Finset α}
    {v : ι → α → ℝ} {normKind : ErrNormKind} {eta : ℝ} {S : Finset α} (hS : S.Nonempty)
    {mu : (ι → α) → ℝ} {eps : ι → α → ℝ} (hmu : IsTupleLPFeasible past v normKind eta mu eps) :
    worstCaseAssortmentRevenue r past v normKind eta S ≤ tupleLPObj r past S mu := by
  obtain ⟨lam, hlam, heq⟩ := exists_mem_rankingAmbiguitySet_eq_tupleLPObj r hS hmu
  exact heq ▸ worstCaseAssortmentRevenue_le_of_mem r S hlam

/-- Attainment of `worstCaseAssortmentRevenue` by a tuple-LP feasible pair `(mu, eps)`. -/
theorem exists_isTupleLPFeasible_eq_worstCaseAssortmentRevenue (r : α → ℝ) {past : ι → Finset α}
    (hpast : ∀ m : ι, (past m).Nonempty) {v : ι → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) {S : Finset α} (hS : S.Nonempty) :
    ∃ mu eps, IsTupleLPFeasible past v normKind eta mu eps ∧
      tupleLPObj r past S mu = worstCaseAssortmentRevenue r past v normKind eta S := by
  obtain ⟨lam, hlam, hlam_eq⟩ := exists_mem_rankingAmbiguitySet_eq_worstCaseAssortmentRevenue r hU S
  obtain ⟨mu, eps, hmu, hle⟩ := exists_isTupleLPFeasible_le_rankingExpectedRevenue r hpast hS hlam
  exact ⟨mu, eps, hmu, le_antisymm (hle.trans_eq hlam_eq)
    (forall_tupleLPObj_ge_worstCaseAssortmentRevenue r hS hmu)⟩

/-- **Exact Tuple-Space LP Reformulation**: for any nonempty family of historical assortments
`(past m)_{m : ι}`, nonempty ambiguity set, and nonempty assortment `S`,
`worstCaseAssortmentRevenue` equals the infimum of the tuple-space LP objective. -/
theorem worstCaseAssortmentRevenue_eq_sInf_tupleLP (r : α → ℝ) {past : ι → Finset α}
    (hpast : ∀ m : ι, (past m).Nonempty) {v : ι → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) {S : Finset α} (hS : S.Nonempty) :
    worstCaseAssortmentRevenue r past v normKind eta S =
      sInf {z : ℝ | ∃ mu eps, IsTupleLPFeasible past v normKind eta mu eps ∧
        z = tupleLPObj r past S mu} := by
  obtain ⟨mu₀, eps₀, hmu₀, heq₀⟩ :=
    exists_isTupleLPFeasible_eq_worstCaseAssortmentRevenue r hpast hU hS
  have hlb : ∀ z ∈ {z : ℝ | ∃ mu eps, IsTupleLPFeasible past v normKind eta mu eps ∧
      z = tupleLPObj r past S mu}, worstCaseAssortmentRevenue r past v normKind eta S ≤ z := by
    rintro z ⟨mu, eps, hmu, rfl⟩
    exact forall_tupleLPObj_ge_worstCaseAssortmentRevenue r hS hmu
  exact le_antisymm (le_csInf ⟨_, mu₀, eps₀, hmu₀, rfl⟩ hlb)
    (heq₀ ▸ csInf_le ⟨_, hlb⟩ ⟨mu₀, eps₀, hmu₀, rfl⟩)

end TupleLP

/-! ### 2. Compact Layered-Flow Linear Program Definitions -/

section CompactLPObjDef

variable {α : Type*} {M : ℕ} [NeZero M]

/-- Objective of the compact layered-flow LP: expected terminal revenue coordinate at stage
`M - 1`. -/
noncomputable def nestedCompactLPObj (r : α → ℝ) (past : Fin M → Finset α)
    (g : Fin M → α × ℝ → ℝ) : ℝ :=
  ∑ u ∈ nestedRevenueStateLayer r past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩,
    u.2 * g ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ u

/-- Definitional unfolding of `Optimization.nestedCompactLPObj`. -/
theorem nestedCompactLPObj_def (r : α → ℝ) (past : Fin M → Finset α) (g : Fin M → α × ℝ → ℝ) :
    nestedCompactLPObj r past g =
      ∑ u ∈ nestedRevenueStateLayer r past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩,
        u.2 * g ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ u := by
  rfl

end CompactLPObjDef

section CompactLPDefs

variable {α : Type*} [DecidableEq α] {M : ℕ} [NeZero M]

/-- Feasibility predicate for the relaxed layered-flow LP on the revenue-state DAG
`(nestedRevenueStateVertices r past, nestedRevenueStateEdges r past)` without blocked-vertex
exclusions. -/
def IsNestedRelaxedFlowFeasible (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) (g : Fin M → α × ℝ → ℝ)
    (f : Fin M → α × ℝ → α × ℝ → ℝ) (eps : Fin M → α → ℝ) : Prop :=
  (∀ m u, 0 ≤ g m u) ∧
  (∀ m u w, 0 ≤ f m u w) ∧
  (∀ m u, (m, u) ∉ nestedRevenueStateVertices r past → g m u = 0) ∧
  (∀ (m : Fin M) (hm : m.val + 1 < M) u w,
    ((m, u), (⟨m.val + 1, hm⟩, w)) ∉ nestedRevenueStateEdges r past → f m u w = 0) ∧
  (∀ m : Fin M, ∀ i ∈ past m, (∑ κ ∈ (past m).image r, g m (i, κ)) - eps m i = v m i) ∧
  (∀ (m : Fin M) (hm : m.val + 1 < M), ∀ u ∈ nestedRevenueStateLayer r past m,
    ∑ w ∈ nestedRevenueStateLayer r past ⟨m.val + 1, hm⟩, f m u w = g m u) ∧
  (∀ m : Fin M, 0 < m.val → ∀ w ∈ nestedRevenueStateLayer r past m,
    ∑ u ∈ nestedRevenueStateLayer r past ⟨m.val - 1, by omega⟩,
      f ⟨m.val - 1, by omega⟩ u w = g m w) ∧
  (∑ u ∈ nestedRevenueStateLayer r past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩,
    g ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ u = 1) ∧
  assortmentErrNorm normKind past eps ≤ eta

/-- Definitional unfolding of `Optimization.IsNestedRelaxedFlowFeasible`. -/
theorem isNestedRelaxedFlowFeasible_def (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) (g : Fin M → α × ℝ → ℝ)
    (f : Fin M → α × ℝ → α × ℝ → ℝ) (eps : Fin M → α → ℝ) :
    IsNestedRelaxedFlowFeasible r past v normKind eta g f eps =
      ((∀ m u, 0 ≤ g m u) ∧ (∀ m u w, 0 ≤ f m u w) ∧
        (∀ m u, (m, u) ∉ nestedRevenueStateVertices r past → g m u = 0) ∧
        (∀ (m : Fin M) (hm : m.val + 1 < M) u w,
          ((m, u), (⟨m.val + 1, hm⟩, w)) ∉ nestedRevenueStateEdges r past → f m u w = 0) ∧
        (∀ m : Fin M, ∀ i ∈ past m, (∑ κ ∈ (past m).image r, g m (i, κ)) - eps m i = v m i) ∧
        (∀ (m : Fin M) (hm : m.val + 1 < M), ∀ u ∈ nestedRevenueStateLayer r past m,
          ∑ w ∈ nestedRevenueStateLayer r past ⟨m.val + 1, hm⟩, f m u w = g m u) ∧
        (∀ m : Fin M, 0 < m.val → ∀ w ∈ nestedRevenueStateLayer r past m,
          ∑ u ∈ nestedRevenueStateLayer r past ⟨m.val - 1, by omega⟩,
            f ⟨m.val - 1, by omega⟩ u w = g m w) ∧
        (∑ u ∈ nestedRevenueStateLayer r past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩,
          g ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ u = 1) ∧
        assortmentErrNorm normKind past eps ≤ eta) := by
  rfl

/-- Characterization of `Optimization.IsNestedRelaxedFlowFeasible`. -/
@[simp, grind =]
theorem isNestedRelaxedFlowFeasible_iff {r : α → ℝ} {past : Fin M → Finset α} {v : Fin M → α → ℝ}
    {normKind : ErrNormKind} {eta : ℝ} {g : Fin M → α × ℝ → ℝ}
    {f : Fin M → α × ℝ → α × ℝ → ℝ} {eps : Fin M → α → ℝ} :
    IsNestedRelaxedFlowFeasible r past v normKind eta g f eps ↔
      (∀ m u, 0 ≤ g m u) ∧ (∀ m u w, 0 ≤ f m u w) ∧
      (∀ m u, (m, u) ∉ nestedRevenueStateVertices r past → g m u = 0) ∧
      (∀ (m : Fin M) (hm : m.val + 1 < M) u w,
        ((m, u), (⟨m.val + 1, hm⟩, w)) ∉ nestedRevenueStateEdges r past → f m u w = 0) ∧
      (∀ m : Fin M, ∀ i ∈ past m, (∑ κ ∈ (past m).image r, g m (i, κ)) - eps m i = v m i) ∧
      (∀ (m : Fin M) (hm : m.val + 1 < M), ∀ u ∈ nestedRevenueStateLayer r past m,
        ∑ w ∈ nestedRevenueStateLayer r past ⟨m.val + 1, hm⟩, f m u w = g m u) ∧
      (∀ m : Fin M, 0 < m.val → ∀ w ∈ nestedRevenueStateLayer r past m,
        ∑ u ∈ nestedRevenueStateLayer r past ⟨m.val - 1, by omega⟩,
          f ⟨m.val - 1, by omega⟩ u w = g m w) ∧
      (∑ u ∈ nestedRevenueStateLayer r past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩,
        g ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ u = 1) ∧
      assortmentErrNorm normKind past eps ≤ eta :=
  Iff.rfl

/-- Stage-wise flow conservation forces the total vertex flow at every stage `m : Fin M` to equal
`1`. -/
theorem sum_nestedRevenueStateLayer_eq_one_of_isNestedRelaxedFlowFeasible
    {r : α → ℝ} {past : Fin M → Finset α} {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    {g : Fin M → α × ℝ → ℝ} {f : Fin M → α × ℝ → α × ℝ → ℝ} {eps : Fin M → α → ℝ}
    (hfg : IsNestedRelaxedFlowFeasible r past v normKind eta g f eps) (m : Fin M) :
    ∑ u ∈ nestedRevenueStateLayer r past m, g m u = 1 := by
  obtain ⟨_, _, _, _, _, h_out, h_in, h_last, _⟩ := isNestedRelaxedFlowFeasible_iff.mp hfg
  have hM : 0 < M := NeZero.pos M
  have hstep : ∀ d : ℕ, ∀ (k : Fin M), k.val + d = M - 1 →
      ∑ u ∈ nestedRevenueStateLayer r past k, g k u = 1 := by
    intro d; induction d with
    | zero =>
      intro k hk; rw [show k = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ from Fin.ext (by omega)]
      exact h_last
    | succ d ih =>
      intro k hk
      have hk_lt : k.val + 1 < M := by omega
      let k' : Fin M := ⟨k.val + 1, hk_lt⟩
      have hprev : (⟨k'.val - 1, by omega⟩ : Fin M) = k := by ext; simp [k']
      calc
        ∑ u ∈ nestedRevenueStateLayer r past k, g k u
            = ∑ u ∈ nestedRevenueStateLayer r past k,
                ∑ w ∈ nestedRevenueStateLayer r past k', f k u w :=
              Finset.sum_congr rfl fun u hu ↦ (h_out k hk_lt u hu).symm
        _ = ∑ w ∈ nestedRevenueStateLayer r past k',
              ∑ u ∈ nestedRevenueStateLayer r past k, f k u w := Finset.sum_comm
        _ = ∑ w ∈ nestedRevenueStateLayer r past k', g k' w :=
              Finset.sum_congr rfl fun w hw ↦ by simpa [hprev] using h_in k' (by simp [k']) w hw
        _ = 1 := ih k' (by simp [k']; omega)
  exact hstep (M - 1 - m.val) m (by omega)

/-- Under any feasible relaxed layered flow, every vertex flow value `g m u` is at most `1`. -/
theorem g_le_one_of_isNestedRelaxedFlowFeasible {r : α → ℝ} {past : Fin M → Finset α}
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ} {g : Fin M → α × ℝ → ℝ}
    {f : Fin M → α × ℝ → α × ℝ → ℝ} {eps : Fin M → α → ℝ}
    (hfg : IsNestedRelaxedFlowFeasible r past v normKind eta g f eps) (m : Fin M) (u : α × ℝ) :
    g m u ≤ 1 := by
  obtain ⟨hg0, _, hg_supp, _, _, _, _, _, _⟩ := isNestedRelaxedFlowFeasible_iff.mp hfg
  by_cases hu : u ∈ nestedRevenueStateLayer r past m
  · exact (Finset.single_le_sum (fun x _ ↦ hg0 m x) hu).trans_eq
      (sum_nestedRevenueStateLayer_eq_one_of_isNestedRelaxedFlowFeasible hfg m)
  · rw [hg_supp m u fun h ↦
      hu (mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp h))]
    exact zero_le_one

/-- Feasibility predicate for the compact layered-flow LP for assortment `S`: a relaxed layered
flow vanishing on every blocked vertex in `nestedRevenueBlockedVertices r past S`. -/
def IsNestedCompactLPFeasible (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) (S : Finset α) (g : Fin M → α × ℝ → ℝ)
    (f : Fin M → α × ℝ → α × ℝ → ℝ) (eps : Fin M → α → ℝ) : Prop :=
  IsNestedRelaxedFlowFeasible r past v normKind eta g f eps ∧
    ∀ x ∈ nestedRevenueBlockedVertices r past S, g x.1 x.2 = 0

/-- Definitional unfolding of `Optimization.IsNestedCompactLPFeasible`. -/
theorem isNestedCompactLPFeasible_def (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) (S : Finset α) (g : Fin M → α × ℝ → ℝ)
    (f : Fin M → α × ℝ → α × ℝ → ℝ) (eps : Fin M → α → ℝ) :
    IsNestedCompactLPFeasible r past v normKind eta S g f eps =
      (IsNestedRelaxedFlowFeasible r past v normKind eta g f eps ∧
        ∀ x ∈ nestedRevenueBlockedVertices r past S, g x.1 x.2 = 0) := by
  rfl

/-- Characterization of `Optimization.IsNestedCompactLPFeasible`. -/
@[simp, grind =]
theorem isNestedCompactLPFeasible_iff {r : α → ℝ} {past : Fin M → Finset α} {v : Fin M → α → ℝ}
    {normKind : ErrNormKind} {eta : ℝ} {S : Finset α} {g : Fin M → α × ℝ → ℝ}
    {f : Fin M → α × ℝ → α × ℝ → ℝ} {eps : Fin M → α → ℝ} :
    IsNestedCompactLPFeasible r past v normKind eta S g f eps ↔
      IsNestedRelaxedFlowFeasible r past v normKind eta g f eps ∧
        ∀ x ∈ nestedRevenueBlockedVertices r past S, g x.1 x.2 = 0 :=
  Iff.rfl

/-- Penalized layered-flow LP objective adding vertex penalties `pen x * g x.1 x.2` over all state
vertices `nestedRevenueStateVertices r past`. -/
noncomputable def nestedPenalizedLPObj (r : α → ℝ) (past : Fin M → Finset α)
    (pen : Fin M × α × ℝ → ℝ) (g : Fin M → α × ℝ → ℝ) : ℝ :=
  nestedCompactLPObj r past g +
    ∑ x ∈ nestedRevenueStateVertices r past, pen x * g x.1 x.2

/-- Definitional unfolding of `Optimization.nestedPenalizedLPObj`. -/
theorem nestedPenalizedLPObj_def (r : α → ℝ) (past : Fin M → Finset α)
    (pen : Fin M × α × ℝ → ℝ) (g : Fin M → α × ℝ → ℝ) :
    nestedPenalizedLPObj r past pen g =
      nestedCompactLPObj r past g +
        ∑ x ∈ nestedRevenueStateVertices r past, pen x * g x.1 x.2 := by
  rfl

end CompactLPDefs

/-! ### 3. Forward Aggregation, Path-Decomposition Bounds, and Exact Equivalences -/

section AggregationDefs

variable {α : Type*} [Fintype α] [LinearOrder α] {M : ℕ}

/-- Vertex-flow aggregation mapping tuple weights `mu : (Fin M → α) → ℝ` onto the layered
revenue-state DAG vertices. -/
noncomputable def tupleToCompactVertexFlow (r : α → ℝ) (past : Fin M → Finset α) (S : Finset α)
    (mu : (Fin M → α) → ℝ) (m : Fin M) (u : α × ℝ) : ℝ :=
  ∑ sel ∈ (consistentChoiceTuples past).filter
    (fun s ↦ s m = u.1 ∧ minConsistentRevenue r past s (S ∩ past m) = u.2), mu sel

/-- Definitional unfolding of `Optimization.tupleToCompactVertexFlow`. -/
theorem tupleToCompactVertexFlow_def (r : α → ℝ) (past : Fin M → Finset α) (S : Finset α)
    (mu : (Fin M → α) → ℝ) :
    tupleToCompactVertexFlow r past S mu = fun m u ↦
      ∑ sel ∈ (consistentChoiceTuples past).filter
        (fun s ↦ s m = u.1 ∧ minConsistentRevenue r past s (S ∩ past m) = u.2), mu sel := by
  rfl

/-- Evaluation of `Optimization.tupleToCompactVertexFlow` at `(m, u)`. -/
@[simp, grind =]
theorem tupleToCompactVertexFlow_apply (r : α → ℝ) (past : Fin M → Finset α) (S : Finset α)
    (mu : (Fin M → α) → ℝ) (m : Fin M) (u : α × ℝ) :
    tupleToCompactVertexFlow r past S mu m u =
      ∑ sel ∈ (consistentChoiceTuples past).filter
        (fun s ↦ s m = u.1 ∧ minConsistentRevenue r past s (S ∩ past m) = u.2), mu sel := by
  rfl

/-- Edge-flow aggregation mapping tuple weights `mu : (Fin M → α) → ℝ` onto consecutive stage
transitions of the layered revenue-state DAG. -/
noncomputable def tupleToCompactEdgeFlow (r : α → ℝ) (past : Fin M → Finset α) (S : Finset α)
    (mu : (Fin M → α) → ℝ) (m : Fin M) (u w : α × ℝ) : ℝ :=
  if hm : m.val + 1 < M then
    ∑ sel ∈ (consistentChoiceTuples past).filter
      (fun s ↦ s m = u.1 ∧ minConsistentRevenue r past s (S ∩ past m) = u.2 ∧
        s ⟨m.val + 1, hm⟩ = w.1 ∧
        minConsistentRevenue r past s (S ∩ past ⟨m.val + 1, hm⟩) = w.2), mu sel
  else 0

/-- Definitional unfolding of `Optimization.tupleToCompactEdgeFlow`. -/
theorem tupleToCompactEdgeFlow_def (r : α → ℝ) (past : Fin M → Finset α) (S : Finset α)
    (mu : (Fin M → α) → ℝ) :
    tupleToCompactEdgeFlow r past S mu = fun m u w ↦
      if hm : m.val + 1 < M then
        ∑ sel ∈ (consistentChoiceTuples past).filter
          (fun s ↦ s m = u.1 ∧ minConsistentRevenue r past s (S ∩ past m) = u.2 ∧
            s ⟨m.val + 1, hm⟩ = w.1 ∧
            minConsistentRevenue r past s (S ∩ past ⟨m.val + 1, hm⟩) = w.2), mu sel
      else 0 := by
  rfl

/-- Evaluation of `Optimization.tupleToCompactEdgeFlow` at `(m, u, w)`. -/
@[simp, grind =]
theorem tupleToCompactEdgeFlow_apply (r : α → ℝ) (past : Fin M → Finset α) (S : Finset α)
    (mu : (Fin M → α) → ℝ) (m : Fin M) (u w : α × ℝ) :
    tupleToCompactEdgeFlow r past S mu m u w =
      if hm : m.val + 1 < M then
        ∑ sel ∈ (consistentChoiceTuples past).filter
          (fun s ↦ s m = u.1 ∧ minConsistentRevenue r past s (S ∩ past m) = u.2 ∧
            s ⟨m.val + 1, hm⟩ = w.1 ∧
            minConsistentRevenue r past s (S ∩ past ⟨m.val + 1, hm⟩) = w.2), mu sel
      else 0 := by
  rfl

end AggregationDefs

section NegReflectionHelpers

private theorem past_nonempty_of_nested_inter {α : Type*} [DecidableEq α] {M : ℕ} [NeZero M]
    {past : Fin M → Finset α} (hnest : IsNestedAssortmentFamily past) {S : Finset α}
    (hS1 : (S ∩ past ⟨0, NeZero.pos M⟩).Nonempty) (m : Fin M) :
    (past m).Nonempty := by
  obtain ⟨x, hx⟩ := hS1
  have hx0 : x ∈ past ⟨0, NeZero.pos M⟩ := (Finset.mem_inter.mp hx).2
  rcases eq_or_lt_of_le (show (⟨0, NeZero.pos M⟩ : Fin M) ≤ m from Nat.zero_le m.val) with
    h0 | hlt
  · exact ⟨x, h0 ▸ hx0⟩
  · exact ⟨x, (hnest hlt).subset hx0⟩

private theorem nestedCompactLPObj_neg {α : Type*} {M : ℕ} [NeZero M] (r : α → ℝ)
    (past : Fin M → Finset α) (g : Fin M → α × ℝ → ℝ) :
    nestedCompactLPObj (fun j ↦ -r j) past (fun m u ↦ g m (u.1, -u.2)) =
      -nestedCompactLPObj r past g := by
  let mLast : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩
  have hmem_layer : ∀ u : α × ℝ, u ∈ nestedRevenueStateLayer (fun j ↦ -r j) past mLast ↔
      (u.1, -u.2) ∈ nestedRevenueStateLayer r past mLast := fun u ↦ by
    simp only [mem_nestedRevenueStateLayer]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, by linarith⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, hj, by linarith⟩⟩
  rw [nestedCompactLPObj_def, nestedCompactLPObj_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun u _ ↦ (u.1, -u.2))
    (fun u hu ↦ (hmem_layer u).mp hu)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (neg_inj.mp (Prod.mk.inj h).2))
    (fun u hu ↦ ⟨(u.1, -u.2), (hmem_layer _).mpr (by simpa using hu), by simp⟩)
    (fun u _ ↦ by simp)

private theorem isNestedCompactLPFeasible_neg {α : Type*} [DecidableEq α] {M : ℕ} [NeZero M]
    {r : α → ℝ} {past : Fin M → Finset α} {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    {S : Finset α} {g : Fin M → α × ℝ → ℝ} {f : Fin M → α × ℝ → α × ℝ → ℝ}
    {eps : Fin M → α → ℝ} (hfg : IsNestedCompactLPFeasible r past v normKind eta S g f eps) :
    IsNestedCompactLPFeasible (fun j ↦ -r j) past v normKind eta S
      (fun m u ↦ g m (u.1, -u.2)) (fun m u w ↦ f m (u.1, -u.2) (w.1, -w.2)) eps := by
  have hmem_im : ∀ (T : Finset α) (κ : ℝ), κ ∈ T.image (fun j ↦ -r j) ↔ -κ ∈ T.image r :=
    fun T κ ↦ by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, by linarith⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, hj, by linarith⟩⟩
  have hmem_layer : ∀ (m : Fin M) (u : α × ℝ), u ∈ nestedRevenueStateLayer (fun j ↦ -r j) past m ↔
      (u.1, -u.2) ∈ nestedRevenueStateLayer r past m := fun m u ↦ by
    simp only [mem_nestedRevenueStateLayer]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, by linarith⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, hj, by linarith⟩⟩
  have hmem_vert : ∀ (m : Fin M) (u : α × ℝ),
      (m, u) ∈ nestedRevenueStateVertices (fun j ↦ -r j) past ↔
        (m, (u.1, -u.2)) ∈ nestedRevenueStateVertices r past := fun m u ↦ by
    simp only [mem_nestedRevenueStateVertices]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, by linarith⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, hj, by linarith⟩⟩
  have hmem_edge : ∀ (m : Fin M) (hm : m.val + 1 < M) (u w : α × ℝ),
      ((m, u), (⟨m.val + 1, hm⟩, w)) ∈ nestedRevenueStateEdges (fun j ↦ -r j) past ↔
        ((m, (u.1, -u.2)), (⟨m.val + 1, hm⟩, (w.1, -w.2))) ∈ nestedRevenueStateEdges r past := by
    intro m hm u w
    simp only [mem_nestedRevenueStateEdges, hmem_vert, Finset.mem_insert, hmem_im, neg_inj]
  have hmem_blk : ∀ (m : Fin M) (u : α × ℝ),
      (m, u) ∈ nestedRevenueBlockedVertices (fun j ↦ -r j) past S ↔
        (m, (u.1, -u.2)) ∈ nestedRevenueBlockedVertices r past S := by
    intro m u
    simp only [mem_nestedRevenueBlockedVertices, hmem_vert, hmem_im]
    refine and_congr_right fun _ ↦ ?_
    have hne : u.2 ≠ -r u.1 ↔ -u.2 ≠ r u.1 := ⟨fun h e ↦ h (by linarith), fun h e ↦ h (by linarith)⟩
    simp [hne]
  have hsum_layer : ∀ (m : Fin M) (h : α × ℝ → ℝ),
      ∑ u ∈ nestedRevenueStateLayer (fun j ↦ -r j) past m, h (u.1, -u.2) =
        ∑ u ∈ nestedRevenueStateLayer r past m, h u := fun m h ↦
    Finset.sum_bij (fun u _ ↦ (u.1, -u.2)) (fun u hu ↦ (hmem_layer m u).mp hu)
      (fun _ _ _ _ e ↦ Prod.ext (Prod.mk.inj e).1 (neg_inj.mp (Prod.mk.inj e).2))
      (fun u hu ↦ ⟨(u.1, -u.2), (hmem_layer m _).mpr (by simpa using hu), by simp⟩)
      (fun _ _ ↦ rfl)
  have hsum_im : ∀ (m : Fin M) (i : α),
      ∑ κ ∈ (past m).image (fun j ↦ -r j), g m (i, -κ) = ∑ κ ∈ (past m).image r, g m (i, κ) :=
    fun m i ↦ Finset.sum_bij (fun κ _ ↦ -κ) (fun κ hκ ↦ (hmem_im (past m) κ).mp hκ)
      (fun _ _ _ _ e ↦ neg_inj.mp e)
      (fun κ hκ ↦ ⟨-κ, (hmem_im (past m) _).mpr (by simpa using hκ), neg_neg κ⟩)
      (fun _ _ ↦ rfl)
  obtain ⟨⟨hg0, hf0, hg_supp, hf_supp, hmatch, h_out, h_in, h_last, heps⟩, hblk⟩ :=
    isNestedCompactLPFeasible_iff.mp hfg
  rw [isNestedCompactLPFeasible_iff, isNestedRelaxedFlowFeasible_iff]
  refine ⟨⟨fun m u ↦ hg0 m _, fun m u w ↦ hf0 m _ _,
    fun m u hu ↦ hg_supp m _ fun h ↦ hu ((hmem_vert m u).mpr h),
    fun m hm u w huw ↦ hf_supp m hm _ _ fun h ↦ huw ((hmem_edge m hm u w).mpr h),
    fun m i hi ↦ by rw [hsum_im]; exact hmatch m i hi,
    fun m hm u hu ↦ by
      rw [hsum_layer ⟨m.val + 1, hm⟩ (fun w ↦ f m (u.1, -u.2) w)]
      exact h_out m hm _ ((hmem_layer m u).mp hu),
    fun m hm w hw ↦ by
      rw [hsum_layer ⟨m.val - 1, by omega⟩ (fun u ↦ f ⟨m.val - 1, by omega⟩ u (w.1, -w.2))]
      exact h_in m hm _ ((hmem_layer m w).mp hw),
    by rw [hsum_layer]; exact h_last, heps⟩,
    fun x hx ↦ hblk (x.1, (x.2.1, -x.2.2)) ((hmem_blk x.1 x.2).mp hx)⟩

end NegReflectionHelpers

section NestedLPEquivalence

variable {α : Type*} [Fintype α] [LinearOrder α] {M : ℕ} [NeZero M]

omit [NeZero M] in
private theorem filter_tupleToStatePath_eq (r : α → ℝ) (past : Fin M → Finset α) (S : Finset α)
    (m : Fin M) (u : α × ℝ) :
    (consistentChoiceTuples past).filter
        (fun s ↦ s m = u.1 ∧ minConsistentRevenue r past s (S ∩ past m) = u.2) =
      (consistentChoiceTuples past).filter (fun s ↦ tupleToStatePath r past S s m = u) := by
  ext s; simp only [Finset.mem_filter, tupleToStatePath_apply, Prod.ext_iff]

private theorem tupleToCompact_out_in_conservation {r : α → ℝ} {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past) {S : Finset α}
    (hS1 : (S ∩ past ⟨0, NeZero.pos M⟩).Nonempty) (mu : (Fin M → α) → ℝ) :
    (∀ (m : Fin M) (hm : m.val + 1 < M), ∀ u ∈ nestedRevenueStateLayer r past m,
      ∑ w ∈ nestedRevenueStateLayer r past ⟨m.val + 1, hm⟩,
        tupleToCompactEdgeFlow r past S mu m u w = tupleToCompactVertexFlow r past S mu m u) ∧
    (∀ m : Fin M, 0 < m.val → ∀ w ∈ nestedRevenueStateLayer r past m,
      ∑ u ∈ nestedRevenueStateLayer r past ⟨m.val - 1, by omega⟩,
        tupleToCompactEdgeFlow r past S mu ⟨m.val - 1, by omega⟩ u w =
          tupleToCompactVertexFlow r past S mu m w) := by
  have hM : 0 < M := NeZero.pos M
  have hlayer : ∀ sel ∈ consistentChoiceTuples past, ∀ m : Fin M,
      tupleToStatePath r past S sel m ∈ nestedRevenueStateLayer r past m := fun sel hsel m ↦
    mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp
      ((mem_nestedRevenueStatePaths.mp
        (tupleToStatePath_mem_nestedRevenueStatePaths r hnest hM hS1 hsel)).1 m))
  constructor
  · intro m hm u _
    let m' : Fin M := ⟨m.val + 1, hm⟩
    have hmaps : ∀ sel ∈ (consistentChoiceTuples past).filter
          (fun s ↦ tupleToStatePath r past S s m = u),
        tupleToStatePath r past S sel m' ∈ nestedRevenueStateLayer r past m' :=
      fun sel hsel ↦ hlayer sel (Finset.mem_filter.mp hsel).1 m'
    rw [tupleToCompactVertexFlow_apply, filter_tupleToStatePath_eq,
      ← Finset.sum_fiberwise_of_maps_to hmaps mu]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [tupleToCompactEdgeFlow_apply, dite_eq_left hm]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext sel
    simp only [Finset.mem_filter, tupleToStatePath_apply, Prod.ext_iff, m']
    exact ⟨fun ⟨h, h1, h2, h3, h4⟩ ↦ ⟨⟨h, h1, h2⟩, h3, h4⟩,
      fun ⟨⟨h, h1, h2⟩, h3, h4⟩ ↦ ⟨h, h1, h2, h3, h4⟩⟩
  · intro m hm w _
    let m₀ : Fin M := ⟨m.val - 1, by omega⟩
    have hm₀ : m.val - 1 + 1 < M := by omega
    have hsucc : (⟨m.val - 1 + 1, hm₀⟩ : Fin M) = m := Fin.ext (Nat.sub_add_cancel hm)
    have hmaps : ∀ sel ∈ (consistentChoiceTuples past).filter
          (fun s ↦ tupleToStatePath r past S s m = w),
        tupleToStatePath r past S sel m₀ ∈ nestedRevenueStateLayer r past m₀ :=
      fun sel hsel ↦ hlayer sel (Finset.mem_filter.mp hsel).1 m₀
    rw [tupleToCompactVertexFlow_apply, filter_tupleToStatePath_eq,
      ← Finset.sum_fiberwise_of_maps_to hmaps mu]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [tupleToCompactEdgeFlow_apply, dite_eq_left hm₀]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext sel
    simp only [Finset.mem_filter, tupleToStatePath_apply, Prod.ext_iff, m₀, hsucc]
    exact ⟨fun ⟨h, h1, h2, h3, h4⟩ ↦ ⟨⟨h, h3, h4⟩, h1, h2⟩,
      fun ⟨⟨h, h3, h4⟩, h1, h2⟩ ↦ ⟨h, h1, h2, h3, h4⟩⟩

/-- **Forward Aggregation (`tupleLP` to `nestedCompactLP`)**: under injective revenues `r`, nested
historical assortments `past` with `past (M - 1) = univ`, and nonempty `S ∩ past 0`, aggregating
any tuple-LP feasible `(mu, eps)` produces a compact-LP feasible flow `(g, f, eps)` with the exact
same objective value. -/
theorem tupleToCompact_isNestedCompactLPFeasible_and_obj {r : α → ℝ}
    (hr_inj : Function.Injective r) {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ} {S : Finset α}
    (hS1 : (S ∩ past ⟨0, NeZero.pos M⟩).Nonempty) {mu : (Fin M → α) → ℝ} {eps : Fin M → α → ℝ}
    (hmu : IsTupleLPFeasible past v normKind eta mu eps) :
    IsNestedCompactLPFeasible r past v normKind eta S
        (tupleToCompactVertexFlow r past S mu) (tupleToCompactEdgeFlow r past S mu) eps ∧
      nestedCompactLPObj r past (tupleToCompactVertexFlow r past S mu) =
        tupleLPObj r past S mu := by
  have hM : 0 < M := NeZero.pos M
  obtain ⟨hmu0, _, hmu_sum, hmu_match, heps⟩ := isTupleLPFeasible_iff.mp hmu
  have hpath : ∀ sel ∈ consistentChoiceTuples past,
      tupleToStatePath r past S sel ∈ nestedRevenueStatePaths r past :=
    fun sel hsel ↦ tupleToStatePath_mem_nestedRevenueStatePaths r hnest hM hS1 hsel
  have hlayer : ∀ sel ∈ consistentChoiceTuples past, ∀ m : Fin M,
      tupleToStatePath r past S sel m ∈ nestedRevenueStateLayer r past m := fun sel hsel m ↦
    mem_nestedRevenueStateLayer.mpr
      (mem_nestedRevenueStateVertices.mp ((mem_nestedRevenueStatePaths.mp (hpath sel hsel)).1 m))
  obtain ⟨h_out, h_in⟩ := tupleToCompact_out_in_conservation hnest hS1 mu
  let mLast : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
  have hmaps_last : ∀ sel ∈ consistentChoiceTuples past,
      tupleToStatePath r past S sel mLast ∈ nestedRevenueStateLayer r past mLast :=
    fun sel hsel ↦ hlayer sel hsel mLast
  refine ⟨?_, ?_⟩
  · rw [isNestedCompactLPFeasible_iff, isNestedRelaxedFlowFeasible_iff]
    refine ⟨⟨fun _ _ ↦ Finset.sum_nonneg fun sel _ ↦ hmu0 sel,
      fun m u w ↦ by
        rw [tupleToCompactEdgeFlow_apply]; split_ifs
        · exact Finset.sum_nonneg fun sel _ ↦ hmu0 sel
        · exact le_rfl,
      fun m u hu ↦ by
        rw [tupleToCompactVertexFlow_apply, filter_tupleToStatePath_eq]
        refine Finset.sum_eq_zero fun sel hsel ↦ ?_
        obtain ⟨hsel_mem, hpeq⟩ := Finset.mem_filter.mp hsel
        exact absurd (hpeq ▸ (mem_nestedRevenueStatePaths.mp (hpath sel hsel_mem)).1 m) hu,
      fun m hm u w huw ↦ by
        rw [tupleToCompactEdgeFlow_apply, dite_eq_left hm]
        refine Finset.sum_eq_zero fun sel hsel ↦ ?_
        obtain ⟨hsel_mem, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hsel
        have hedge := (mem_nestedRevenueStatePaths.mp (hpath sel hsel_mem)).2 m hm
        have hu_eq : tupleToStatePath r past S sel m = u := Prod.ext h1 h2
        have hw_eq : tupleToStatePath r past S sel ⟨m.val + 1, hm⟩ = w := Prod.ext h3 h4
        rw [hu_eq, hw_eq] at hedge
        exact absurd hedge huw,
      ?_, h_out, h_in, ?_, heps⟩, ?_⟩
    · intro m i hi
      have hmaps : ∀ sel ∈ (consistentChoiceTuples past).filter (fun s ↦ s m = i),
          minConsistentRevenue r past sel (S ∩ past m) ∈ (past m).image r := fun sel hsel ↦ by
        obtain ⟨j, hj, hrj⟩ := (mem_nestedRevenueStateLayer.mp
          (hlayer sel (Finset.mem_filter.mp hsel).1 m)).2
        exact Finset.mem_image.mpr ⟨j, hj, hrj⟩
      have hsum : ∑ κ ∈ (past m).image r, tupleToCompactVertexFlow r past S mu m (i, κ) =
          ∑ sel ∈ (consistentChoiceTuples past).filter (fun s ↦ s m = i), mu sel := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps mu]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        rw [tupleToCompactVertexFlow_apply]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext sel; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨⟨h, h1⟩, h2⟩, fun ⟨⟨h, h1⟩, h2⟩ ↦ ⟨h, h1, h2⟩⟩
      rw [hsum]; exact hmu_match m i hi
    · calc
        ∑ u ∈ nestedRevenueStateLayer r past mLast,
            tupleToCompactVertexFlow r past S mu mLast u
            = ∑ u ∈ nestedRevenueStateLayer r past mLast,
                ∑ sel ∈ (consistentChoiceTuples past).filter
                  (fun s ↦ tupleToStatePath r past S s mLast = u), mu sel :=
              Finset.sum_congr rfl fun u _ ↦ by
                rw [tupleToCompactVertexFlow_apply, filter_tupleToStatePath_eq]
        _ = ∑ sel ∈ consistentChoiceTuples past, mu sel :=
              Finset.sum_fiberwise_of_maps_to hmaps_last mu
        _ = 1 := hmu_sum
    · intro x hx
      rw [tupleToCompactVertexFlow_apply, filter_tupleToStatePath_eq]
      refine Finset.sum_eq_zero fun sel hsel ↦ ?_
      obtain ⟨hsel_mem, hpeq⟩ := Finset.mem_filter.mp hsel
      have hnb := tupleToStatePath_notMem_blocked hr_inj hnest hM hS1 hsel_mem x.1
      rw [hpeq] at hnb
      exact absurd hx hnb
  · rw [nestedCompactLPObj_def, tupleLPObj_def]
    calc
      ∑ u ∈ nestedRevenueStateLayer r past mLast,
          u.2 * tupleToCompactVertexFlow r past S mu mLast u
          = ∑ u ∈ nestedRevenueStateLayer r past mLast,
              ∑ sel ∈ (consistentChoiceTuples past).filter
                (fun s ↦ tupleToStatePath r past S s mLast = u),
                minConsistentRevenue r past sel S * mu sel := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [tupleToCompactVertexFlow_apply, filter_tupleToStatePath_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun sel hsel ↦ ?_
            have hu2 : u.2 = minConsistentRevenue r past sel (S ∩ past mLast) :=
              (congrArg Prod.snd (Finset.mem_filter.mp hsel).2).symm
            rw [hu2, hpast_univ, Finset.inter_univ]
      _ = ∑ sel ∈ consistentChoiceTuples past, minConsistentRevenue r past sel S * mu sel :=
            Finset.sum_fiberwise_of_maps_to hmaps_last _

private theorem exists_tupleLP_from_pathDecomp {r : α → ℝ} {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past) {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    {g : Fin M → α × ℝ → ℝ} {f : Fin M → α × ℝ → α × ℝ → ℝ} {eps : Fin M → α → ℝ}
    (hfg : IsNestedRelaxedFlowFeasible r past v normKind eta g f eps) :
    ∃ (π : (Fin M → α × ℝ) → ℝ) (mu : (Fin M → α) → ℝ),
      (∀ p, 0 ≤ π p) ∧
      (∀ m u, g m u = pathVertexFlow (nestedRevenueStatePaths r past) π m u) ∧
      IsTupleLPFeasible past v normKind eta mu eps ∧
      (∀ S : Finset α, tupleLPObj r past S mu =
        ∑ p ∈ nestedRevenueStatePaths r past,
          minConsistentRevenue r past (statePathToTuple p) S * π p) ∧
      nestedCompactLPObj r past g =
        ∑ p ∈ nestedRevenueStatePaths r past,
          (p ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩).2 * π p := by
  classical
  have hM : 0 < M := NeZero.pos M
  obtain ⟨hg0, hf0, hg_supp, hf_supp, hmatch, h_out, h_in, h_last, heps⟩ :=
    isNestedRelaxedFlowFeasible_iff.mp hfg
  obtain ⟨π, hπ0, _, hπ_v, _⟩ := exists_nestedRevenueStatePaths_decomposition r past g f
    hg0 hf0 hg_supp hf_supp h_out h_in
  let P := nestedRevenueStatePaths r past
  let mLast : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
  let mu : (Fin M → α) → ℝ := fun sel ↦
    ∑ p ∈ P.filter (fun p ↦ statePathToTuple p = sel), π p
  have hmaps_sel : ∀ p ∈ P, statePathToTuple p ∈ consistentChoiceTuples past :=
    fun p hp ↦ statePathToTuple_mem_consistentChoiceTuples hnest hp
  have hmaps_layer : ∀ (m : Fin M), ∀ p ∈ P, p m ∈ nestedRevenueStateLayer r past m :=
    fun m p hp ↦ mem_nestedRevenueStateLayer.mpr
      (mem_nestedRevenueStateVertices.mp ((mem_nestedRevenueStatePaths.mp hp).1 m))
  have hfilter_pvf : ∀ (m : Fin M) (u : α × ℝ),
      pathVertexFlow P π m u = ∑ p ∈ P.filter (fun p ↦ p m = u), π p := fun m u ↦ by
    rw [pathVertexFlow_def]; exact Finset.sum_congr (by ext p; simp) fun _ _ ↦ rfl
  have hsum_P : ∑ p ∈ P, π p = 1 := by
    calc
      ∑ p ∈ P, π p = ∑ u ∈ nestedRevenueStateLayer r past mLast,
            ∑ p ∈ P.filter (fun p ↦ p mLast = u), π p :=
          (Finset.sum_fiberwise_of_maps_to (hmaps_layer mLast) π).symm
      _ = ∑ u ∈ nestedRevenueStateLayer r past mLast, g mLast u :=
          Finset.sum_congr rfl fun u _ ↦ by rw [hπ_v mLast u, hfilter_pvf]
      _ = 1 := h_last
  have hmu_feas : IsTupleLPFeasible past v normKind eta mu eps := by
    rw [isTupleLPFeasible_iff]
    refine ⟨fun _ ↦ Finset.sum_nonneg fun p _ ↦ hπ0 p, ?_, ?_, ?_, heps⟩
    · intro sel hnot
      exact Finset.sum_eq_zero fun p hp ↦
        absurd ((Finset.mem_filter.mp hp).2 ▸ hmaps_sel p (Finset.mem_filter.mp hp).1) hnot
    · exact (Finset.sum_fiberwise_of_maps_to hmaps_sel π).trans hsum_P
    · intro m i hi
      have hlhs : ∑ sel ∈ (consistentChoiceTuples past).filter (fun s ↦ s m = i), mu sel =
          ∑ p ∈ P.filter (fun p ↦ (p m).1 = i), π p := by
        have hmaps' : ∀ p ∈ P.filter (fun p ↦ (p m).1 = i),
            statePathToTuple p ∈ (consistentChoiceTuples past).filter (fun s ↦ s m = i) :=
          fun p hp ↦ Finset.mem_filter.mpr
            ⟨hmaps_sel p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps' π]
        refine Finset.sum_congr rfl fun sel hsel ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
        have hsm : sel m = i := (Finset.mem_filter.mp hsel).2
        ext p; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hpP, hpeq⟩ ↦ ⟨⟨hpP, by rw [← hsm, ← hpeq, statePathToTuple_apply]⟩, hpeq⟩,
          fun ⟨⟨hpP, _⟩, hpeq⟩ ↦ ⟨hpP, hpeq⟩⟩
      have hrhs : ∑ κ ∈ (past m).image r, g m (i, κ) =
          ∑ p ∈ P.filter (fun p ↦ (p m).1 = i), π p := by
        have hmaps_r : ∀ p ∈ P.filter (fun p ↦ (p m).1 = i), (p m).2 ∈ (past m).image r := by
          intro p hp
          obtain ⟨j, hj, hrj⟩ := (mem_nestedRevenueStateLayer.mp
            (hmaps_layer m p (Finset.mem_filter.mp hp).1)).2
          exact Finset.mem_image.mpr ⟨j, hj, hrj⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_r π]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        rw [hπ_v m (i, κ), hfilter_pvf]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p; simp only [Finset.mem_filter, Prod.ext_iff]
        exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨⟨h, h1⟩, h2⟩, fun ⟨⟨h, h1⟩, h2⟩ ↦ ⟨h, h1, h2⟩⟩
      rw [hlhs, ← hrhs]; exact hmatch m i hi
  refine ⟨π, mu, hπ0, hπ_v, hmu_feas, fun S ↦ ?_, ?_⟩
  · rw [tupleLPObj_def, ← Finset.sum_fiberwise_of_maps_to hmaps_sel]
    refine Finset.sum_congr rfl fun sel _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  · rw [nestedCompactLPObj_def, ← Finset.sum_fiberwise_of_maps_to (hmaps_layer mLast)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hπ_v mLast u, hfilter_pvf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]

/-- **Reverse Path-Decomposition Bound**: any relaxed layered flow `(g, f, eps)` lifts via path
decomposition to a tuple-LP feasible solution `(mu, eps)` whose objective is bounded above by the
compact objective plus `rMax` times the total flow on blocked vertices. -/
theorem exists_tupleLP_le_penalized_of_relaxedFlow {r : α → ℝ} {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ} {S : Finset α}
    (hS1 : (S ∩ past ⟨0, NeZero.pos M⟩).Nonempty) (hr_nonneg : ∀ j, 0 ≤ r j)
    {rMax : ℝ} (hr_le : ∀ j, r j ≤ rMax) {g : Fin M → α × ℝ → ℝ}
    {f : Fin M → α × ℝ → α × ℝ → ℝ} {eps : Fin M → α → ℝ}
    (hfg : IsNestedRelaxedFlowFeasible r past v normKind eta g f eps) :
    ∃ mu, IsTupleLPFeasible past v normKind eta mu eps ∧
      tupleLPObj r past S mu ≤
        nestedCompactLPObj r past g +
          ∑ x ∈ nestedRevenueBlockedVertices r past S, rMax * g x.1 x.2 := by
  classical
  have hM : 0 < M := NeZero.pos M
  have hS : S.Nonempty := hS1.mono Finset.inter_subset_left
  have hrMax_nonneg : 0 ≤ rMax := by
    obtain ⟨j₀, _⟩ := hS
    exact (hr_nonneg j₀).trans (hr_le j₀)
  obtain ⟨π, mu, hπ0, hπ_v, hmu_feas, hobj_mu, hobj_g⟩ := exists_tupleLP_from_pathDecomp hnest hfg
  let P := nestedRevenueStatePaths r past
  let B := nestedRevenueBlockedVertices r past S
  let mLast : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
  have hpen_swap : ∑ x ∈ B, rMax * g x.1 x.2 =
      ∑ p ∈ P, (∑ x ∈ B.filter (fun x ↦ p x.1 = x.2), rMax) * π p := by
    calc
      ∑ x ∈ B, rMax * g x.1 x.2
          = ∑ x ∈ B, ∑ p ∈ P, if p x.1 = x.2 then rMax * π p else 0 :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [hπ_v x.1 x.2, pathVertexFlow_def, Finset.mul_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      _ = ∑ p ∈ P, ∑ x ∈ B, if p x.1 = x.2 then rMax * π p else 0 := Finset.sum_comm
      _ = ∑ p ∈ P, (∑ x ∈ B.filter (fun x ↦ p x.1 = x.2), rMax) * π p :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter, Finset.sum_mul]
  refine ⟨mu, hmu_feas, ?_⟩
  rw [hobj_mu S, hobj_g, hpen_swap, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hπ0 p)
  by_cases hunblocked : ∀ m : Fin M, (m, p m) ∉ B
  · have hle := minConsistentRevenue_le_statePath_end hnest hM hpast_univ hS1 hp hunblocked
    have hpen0 : 0 ≤ ∑ x ∈ B.filter (fun x ↦ p x.1 = x.2), rMax :=
      Finset.sum_nonneg fun _ _ ↦ hrMax_nonneg
    linarith
  · push Not at hunblocked
    obtain ⟨m₀, hm₀⟩ := hunblocked
    have hrMax_le_sum : rMax ≤ ∑ x ∈ B.filter (fun x ↦ p x.1 = x.2), rMax :=
      Finset.single_le_sum (fun _ _ ↦ hrMax_nonneg) (Finset.mem_filter.mpr ⟨hm₀, rfl⟩)
    have hpend_nonneg : 0 ≤ (p mLast).2 := by
      obtain ⟨_, j, _, hrj⟩ := mem_nestedRevenueStateVertices.mp
        ((mem_nestedRevenueStatePaths.mp hp).1 mLast)
      exact hrj ▸ hr_nonneg j
    have hmin_le : minConsistentRevenue r past (statePathToTuple p) S ≤ rMax := by
      have hne_tr := (mem_consistentChoiceTuples.mp
        (statePathToTuple_mem_consistentChoiceTuples hnest hp)).2
      obtain ⟨j, _, hrj⟩ := exists_mem_consistentTopChoices_r_eq_minConsistentRevenue r
        (consistentTopChoices_nonempty hne_tr hS)
      exact hrj ▸ hr_le j
    linarith

private theorem forall_nestedCompactLPObj_ge_worstCase {r : α → ℝ} {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ} {S : Finset α}
    (hS1 : (S ∩ past ⟨0, NeZero.pos M⟩).Nonempty) {g : Fin M → α × ℝ → ℝ}
    {f : Fin M → α × ℝ → α × ℝ → ℝ} {eps : Fin M → α → ℝ}
    (hfg : IsNestedCompactLPFeasible r past v normKind eta S g f eps) :
    worstCaseAssortmentRevenue r past v normKind eta S ≤ nestedCompactLPObj r past g := by
  have hM : 0 < M := NeZero.pos M
  have hS : S.Nonempty := hS1.mono Finset.inter_subset_left
  obtain ⟨hrel, hblk⟩ := isNestedCompactLPFeasible_iff.mp hfg
  obtain ⟨π, mu, hπ0, hπ_v, hmu_feas, hobj_mu, hobj_g⟩ := exists_tupleLP_from_pathDecomp hnest hrel
  have hle_obj : tupleLPObj r past S mu ≤ nestedCompactLPObj r past g := by
    rw [hobj_mu S, hobj_g]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rcases eq_or_lt_of_le (hπ0 p) with hzero | hpos
    · simp [← hzero]
    · have hunblocked : ∀ m : Fin M, (m, p m) ∉ nestedRevenueBlockedVertices r past S := by
        intro m hbm
        have hg0 : g m (p m) = 0 := hblk (m, p m) hbm
        have hpos_g : 0 < g m (p m) := by
          rw [hπ_v m (p m), pathVertexFlow_def]
          have hmem : p ∈ @Finset.filter _ (fun q : Fin M → α × ℝ ↦ q m = p m)
              (Classical.decPred _) (nestedRevenueStatePaths r past) := by simp [hp]
          exact hpos.trans_le (Finset.single_le_sum (fun q _ ↦ hπ0 q) hmem)
        linarith
      exact mul_le_mul_of_nonneg_right
        (minConsistentRevenue_le_statePath_end hnest hM hpast_univ hS1 hp hunblocked) (hπ0 p)
  exact (forall_tupleLPObj_ge_worstCaseAssortmentRevenue r hS hmu_feas).trans hle_obj

/-- Attainment of `worstCaseAssortmentRevenue` by a compact layered-flow LP feasible solution. -/
theorem exists_isNestedCompactLPFeasible_eq_worstCaseAssortmentRevenue {r : α → ℝ}
    (hr_inj : Function.Injective r) {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) {S : Finset α}
    (hS1 : (S ∩ past ⟨0, NeZero.pos M⟩).Nonempty) :
    ∃ g f eps, IsNestedCompactLPFeasible r past v normKind eta S g f eps ∧
      nestedCompactLPObj r past g = worstCaseAssortmentRevenue r past v normKind eta S := by
  have hpast : ∀ m : Fin M, (past m).Nonempty := past_nonempty_of_nested_inter hnest hS1
  have hS : S.Nonempty := hS1.mono Finset.inter_subset_left
  obtain ⟨mu, eps, hmu, heq_mu⟩ :=
    exists_isTupleLPFeasible_eq_worstCaseAssortmentRevenue r hpast hU hS
  obtain ⟨hfeas, hobj⟩ :=
    tupleToCompact_isNestedCompactLPFeasible_and_obj hr_inj hnest hpast_univ hS1 hmu
  exact ⟨_, _, eps, hfeas, hobj.trans heq_mu⟩

/-- **Exact Compact Layered-Flow LP Reformulation (Worst-Case Revenue)**: under injective revenues
`r`, nested historical assortments `past` with `past (M - 1) = univ`, nonempty `S ∩ past 0`, and
nonempty ambiguity set, `worstCaseAssortmentRevenue` equals the infimum of the compact layered-flow
LP objective. -/
theorem worstCaseAssortmentRevenue_eq_sInf_nestedCompactLP {r : α → ℝ}
    (hr_inj : Function.Injective r) {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) {S : Finset α}
    (hS1 : (S ∩ past ⟨0, NeZero.pos M⟩).Nonempty) :
    worstCaseAssortmentRevenue r past v normKind eta S =
      sInf {z : ℝ | ∃ g f eps, IsNestedCompactLPFeasible r past v normKind eta S g f eps ∧
        z = nestedCompactLPObj r past g} := by
  obtain ⟨g₀, f₀, eps₀, hfg₀, heq₀⟩ :=
    exists_isNestedCompactLPFeasible_eq_worstCaseAssortmentRevenue hr_inj hnest hpast_univ hU hS1
  have hlb : ∀ z ∈ {z : ℝ | ∃ g f eps, IsNestedCompactLPFeasible r past v normKind eta S g f eps ∧
      z = nestedCompactLPObj r past g}, worstCaseAssortmentRevenue r past v normKind eta S ≤ z := by
    rintro z ⟨g, f, eps, hfg, rfl⟩
    exact forall_nestedCompactLPObj_ge_worstCase hnest hpast_univ hS1 hfg
  exact le_antisymm (le_csInf ⟨_, g₀, f₀, eps₀, hfg₀, rfl⟩ hlb)
    (heq₀ ▸ csInf_le ⟨_, hlb⟩ ⟨g₀, f₀, eps₀, hfg₀, rfl⟩)

/-- Attainment of `worstCaseAssortmentRevenue` by a relaxed layered flow under any exact penalty
function vanishing outside blocked vertices. -/
theorem exists_isNestedRelaxedFlowFeasible_penalized_eq_worstCaseAssortmentRevenue {r : α → ℝ}
    (hr_inj : Function.Injective r) {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) {S : Finset α}
    (hS1 : (S ∩ past ⟨0, NeZero.pos M⟩).Nonempty) (pen : Fin M × α × ℝ → ℝ)
    (hpen_zero : ∀ x ∈ nestedRevenueStateVertices r past,
      x ∉ nestedRevenueBlockedVertices r past S → pen x = 0) :
    ∃ g f eps, IsNestedRelaxedFlowFeasible r past v normKind eta g f eps ∧
      nestedPenalizedLPObj r past pen g = worstCaseAssortmentRevenue r past v normKind eta S := by
  obtain ⟨g₀, f₀, eps₀, hfg₀, heq₀⟩ :=
    exists_isNestedCompactLPFeasible_eq_worstCaseAssortmentRevenue hr_inj hnest hpast_univ hU hS1
  obtain ⟨hrel₀, hblk₀⟩ := isNestedCompactLPFeasible_iff.mp hfg₀
  refine ⟨g₀, f₀, eps₀, hrel₀, ?_⟩
  rw [nestedPenalizedLPObj_def, heq₀]
  have hsum0 : ∑ x ∈ nestedRevenueStateVertices r past, pen x * g₀ x.1 x.2 = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      by_cases hbx : x ∈ nestedRevenueBlockedVertices r past S
      · rw [hblk₀ x hbx, mul_zero]
      · rw [hpen_zero x hx hbx, zero_mul]
  rw [hsum0, add_zero]

/-- **Exact Penalty Reformulation**: replacing the hard blocked-vertex constraints
`g x = 0` (`x ∈ nestedRevenueBlockedVertices r past S`) by any nonnegative vertex penalty `pen`
satisfying `rMax ≤ pen x` on blocked vertices and `pen x = 0` on unblocked vertices preserves the
exact worst-case expected revenue over `IsNestedRelaxedFlowFeasible`. -/
theorem nestedCompactLP_eq_sInf_penalizedLP {r : α → ℝ} (hr_inj : Function.Injective r)
    (hr_nonneg : ∀ j, 0 ≤ r j) {rMax : ℝ} (hr_le : ∀ j, r j ≤ rMax) {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) {S : Finset α}
    (hS1 : (S ∩ past ⟨0, NeZero.pos M⟩).Nonempty) (pen : Fin M × α × ℝ → ℝ)
    (hpen_ge : ∀ x ∈ nestedRevenueBlockedVertices r past S, rMax ≤ pen x)
    (hpen_zero : ∀ x ∈ nestedRevenueStateVertices r past,
      x ∉ nestedRevenueBlockedVertices r past S → pen x = 0) :
    worstCaseAssortmentRevenue r past v normKind eta S =
      sInf {z : ℝ | ∃ g f eps, IsNestedRelaxedFlowFeasible r past v normKind eta g f eps ∧
        z = nestedPenalizedLPObj r past pen g} := by
  have hS : S.Nonempty := hS1.mono Finset.inter_subset_left
  have hlb : ∀ z ∈ {z : ℝ | ∃ g f eps, IsNestedRelaxedFlowFeasible r past v normKind eta g f eps ∧
      z = nestedPenalizedLPObj r past pen g},
      worstCaseAssortmentRevenue r past v normKind eta S ≤ z := by
    rintro z ⟨g, f, eps, hrel, rfl⟩
    obtain ⟨mu, hmu, hle⟩ :=
      exists_tupleLP_le_penalized_of_relaxedFlow hnest hpast_univ hS1 hr_nonneg hr_le hrel
    have hge_wc := forall_tupleLPObj_ge_worstCaseAssortmentRevenue r hS hmu
    have hg0 := (isNestedRelaxedFlowFeasible_iff.mp hrel).1
    have hpen_eq : ∑ x ∈ nestedRevenueStateVertices r past, pen x * g x.1 x.2 =
        ∑ x ∈ nestedRevenueBlockedVertices r past S, pen x * g x.1 x.2 :=
      (Finset.sum_subset (fun x hx ↦ (mem_nestedRevenueBlockedVertices.mp hx).1)
        fun x hxV hxB ↦ by rw [hpen_zero x hxV hxB, zero_mul]).symm
    have hpen_le : ∑ x ∈ nestedRevenueBlockedVertices r past S, rMax * g x.1 x.2 ≤
        ∑ x ∈ nestedRevenueStateVertices r past, pen x * g x.1 x.2 := by
      rw [hpen_eq]
      exact Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (hpen_ge x hx) (hg0 x.1 x.2)
    rw [nestedPenalizedLPObj_def]; linarith
  obtain ⟨g₀, f₀, eps₀, hrel₀, heq₀⟩ :=
    exists_isNestedRelaxedFlowFeasible_penalized_eq_worstCaseAssortmentRevenue
      hr_inj hnest hpast_univ hU hS1 pen hpen_zero
  exact le_antisymm (le_csInf ⟨_, g₀, f₀, eps₀, hrel₀, rfl⟩ hlb)
    (heq₀ ▸ csInf_le ⟨_, hlb⟩ ⟨g₀, f₀, eps₀, hrel₀, rfl⟩)

omit [NeZero M] in
private theorem bestCaseAssortmentRevenue_eq_neg_worstCase_neg (r : α → ℝ)
    (past : Fin M → Finset α) (v : Fin M → α → ℝ) (normKind : ErrNormKind) (eta : ℝ)
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) (S : Finset α) :
    bestCaseAssortmentRevenue r past v normKind eta S =
      -worstCaseAssortmentRevenue (fun j ↦ -r j) past v normKind eta S := by
  have hneg : ∀ lam : Equiv.Perm α → ℝ,
      rankingExpectedRevenue (fun j ↦ -r j) lam S = -rankingExpectedRevenue r lam S :=
    fun lam ↦ by simp [rankingExpectedRevenue_def, Finset.sum_neg_distrib]
  refine le_antisymm ?_ ?_
  · rw [bestCaseAssortmentRevenue_le_iff r hU S]
    intro lam hlam
    have hle := worstCaseAssortmentRevenue_le_of_mem (fun j ↦ -r j) S hlam
    rw [hneg] at hle; linarith
  · obtain ⟨lam, hlam, heq⟩ :=
      exists_mem_rankingAmbiguitySet_eq_worstCaseAssortmentRevenue (fun j ↦ -r j) hU S
    have hle := rankingExpectedRevenue_le_bestCaseAssortmentRevenue_of_mem r S hlam
    rw [hneg] at heq; linarith

/-- Attainment of `bestCaseAssortmentRevenue` by a compact layered-flow LP feasible solution. -/
theorem exists_isNestedCompactLPFeasible_eq_bestCaseAssortmentRevenue {r : α → ℝ}
    (hr_inj : Function.Injective r) {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) {S : Finset α}
    (hS1 : (S ∩ past ⟨0, NeZero.pos M⟩).Nonempty) :
    ∃ g f eps, IsNestedCompactLPFeasible r past v normKind eta S g f eps ∧
      nestedCompactLPObj r past g = bestCaseAssortmentRevenue r past v normKind eta S := by
  have hr'_inj : Function.Injective (fun j ↦ -r j) := neg_injective.comp hr_inj
  obtain ⟨g', f', eps, hfg', heq'⟩ :=
    exists_isNestedCompactLPFeasible_eq_worstCaseAssortmentRevenue hr'_inj hnest hpast_univ hU hS1
  have hfg : IsNestedCompactLPFeasible r past v normKind eta S
      (fun m u ↦ g' m (u.1, -u.2)) (fun m u w ↦ f' m (u.1, -u.2) (w.1, -w.2)) eps := by
    simpa only [neg_neg] using isNestedCompactLPFeasible_neg hfg'
  refine ⟨_, _, eps, hfg, ?_⟩
  have hobj := nestedCompactLPObj_neg (fun j ↦ -r j) past g'
  simp only [neg_neg] at hobj
  rw [hobj, heq', bestCaseAssortmentRevenue_eq_neg_worstCase_neg r past v normKind eta hU S]

/-- **Exact Compact Layered-Flow LP Reformulation (Best-Case Revenue)**: under injective revenues
`r`, nested historical assortments `past` with `past (M - 1) = univ`, nonempty `S ∩ past 0`, and
nonempty ambiguity set, `bestCaseAssortmentRevenue` equals the supremum of the compact layered-flow
LP objective. -/
theorem bestCaseAssortmentRevenue_eq_sSup_nestedCompactLP {r : α → ℝ}
    (hr_inj : Function.Injective r) {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) {S : Finset α}
    (hS1 : (S ∩ past ⟨0, NeZero.pos M⟩).Nonempty) :
    bestCaseAssortmentRevenue r past v normKind eta S =
      sSup {z : ℝ | ∃ g f eps, IsNestedCompactLPFeasible r past v normKind eta S g f eps ∧
        z = nestedCompactLPObj r past g} := by
  have hub : ∀ z ∈ {z : ℝ | ∃ g f eps, IsNestedCompactLPFeasible r past v normKind eta S g f eps ∧
      z = nestedCompactLPObj r past g}, z ≤ bestCaseAssortmentRevenue r past v normKind eta S := by
    rintro z ⟨g, f, eps, hfg, rfl⟩
    have hle := forall_nestedCompactLPObj_ge_worstCase hnest hpast_univ hS1
      (isNestedCompactLPFeasible_neg hfg)
    rw [nestedCompactLPObj_neg] at hle
    rw [bestCaseAssortmentRevenue_eq_neg_worstCase_neg r past v normKind eta hU S]
    linarith
  obtain ⟨g₀, f₀, eps₀, hfg₀, heq₀⟩ :=
    exists_isNestedCompactLPFeasible_eq_bestCaseAssortmentRevenue hr_inj hnest hpast_univ hU hS1
  exact le_antisymm (heq₀ ▸ le_csSup ⟨_, hub⟩ ⟨g₀, f₀, eps₀, hfg₀, rfl⟩)
    (csSup_le ⟨_, g₀, f₀, eps₀, hfg₀, rfl⟩ hub)

end NestedLPEquivalence

/-! ### 4. Positive and Negative Witnesses on `Fin 3` -/

section Witnesses

/-- Positive witness on `Fin 3` (`M = 2`): for nested assortments `past = ![{0, 1}, {0, 1, 2}]`,
revenues `r = ![0, 10, 20]`, and `S = {0, 2}`, a nontrivial ranking mixture produces a compact
layered-flow LP feasible solution attaining `worstCaseAssortmentRevenue`, and
`worstCaseAssortmentRevenue` equals the compact layered-flow LP infimum. -/
theorem nestedCompactLP_fin3_positive_witness :
    let past : Fin 2 → Finset (Fin 3) := ![{0, 1}, {0, 1, 2}]
    let r : Fin 3 → ℝ := ![0, 10, 20]
    let S : Finset (Fin 3) := {0, 2}
    let lam₀ : Equiv.Perm (Fin 3) → ℝ := fun σ ↦
      if σ = 1 then (1 / 2 : ℝ) else if σ = Equiv.swap (0 : Fin 3) 2 then (1 / 2 : ℝ) else 0
    let v : Fin 2 → Fin 3 → ℝ := fun m i ↦ rankingChoiceProb lam₀ (past m) i
    (∃ g f eps, IsNestedCompactLPFeasible r past v .l1 0 S g f eps ∧
        nestedCompactLPObj r past g = worstCaseAssortmentRevenue r past v .l1 0 S) ∧
      worstCaseAssortmentRevenue r past v .l1 0 S =
        sInf {z : ℝ | ∃ g f eps, IsNestedCompactLPFeasible r past v .l1 0 S g f eps ∧
          z = nestedCompactLPObj r past g} := by
  intro past r S lam₀ v
  have hr_inj : Function.Injective r := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [r] at hab ⊢
  have hnest : IsNestedAssortmentFamily past := by rw [isNestedAssortmentFamily_iff]; decide
  have hpast_univ : past ⟨1, by decide⟩ = Finset.univ := by decide
  have hS1 : (S ∩ past ⟨0, by decide⟩).Nonempty := ⟨0, by decide⟩
  have hswap_ne : Equiv.swap (0 : Fin 3) 2 ≠ 1 := by decide
  have hprob : IsProbDist lam₀ := by
    rw [isProbDist_iff]
    refine ⟨fun σ ↦ by dsimp only [lam₀]; split_ifs <;> norm_num, ?_⟩
    rw [← Finset.sum_subset (Finset.subset_univ ({1, Equiv.swap (0 : Fin 3) 2} : Finset _))]
    · rw [Finset.sum_pair hswap_ne.symm]; simp [lam₀, hswap_ne]; norm_num
    · intro σ _ hnot
      simp [lam₀, show σ ≠ 1 from fun h ↦ hnot (by simp [h]),
        show σ ≠ Equiv.swap (0 : Fin 3) 2 from fun h ↦ hnot (by simp [h])]
  have hU : (rankingAmbiguitySet past v .l1 0).Nonempty :=
    ⟨lam₀, (rankingAmbiguitySet_zero_iff past v .l1 lam₀).mpr ⟨hprob, fun _ _ _ ↦ rfl⟩⟩
  exact ⟨exists_isNestedCompactLPFeasible_eq_worstCaseAssortmentRevenue
      hr_inj hnest hpast_univ hU hS1,
    worstCaseAssortmentRevenue_eq_sInf_nestedCompactLP hr_inj hnest hpast_univ hU hS1⟩

/-- Negative witness on `Fin 3` (`M = 2`): a relaxed layered flow placing unit mass on the blocked
vertex `(0, 0, 10) ∈ nestedRevenueBlockedVertices r past {0, 2}` satisfies
`IsNestedRelaxedFlowFeasible` yet fails `IsNestedCompactLPFeasible`. -/
theorem nestedCompactLP_fin3_negative_witness :
    let past : Fin 2 → Finset (Fin 3) := ![{0, 1}, {0, 1, 2}]
    let r : Fin 3 → ℝ := ![0, 10, 20]
    let S : Finset (Fin 3) := {0, 2}
    let v : Fin 2 → Fin 3 → ℝ := fun _ i ↦ if i = 0 then 1 else 0
    let g : Fin 2 → Fin 3 × ℝ → ℝ := fun _ u ↦ if u = (0, 10) then 1 else 0
    let f : Fin 2 → Fin 3 × ℝ → Fin 3 × ℝ → ℝ := fun _ u w ↦
      if u = (0, 10) ∧ w = (0, 10) then 1 else 0
    IsNestedRelaxedFlowFeasible r past v .l1 0 g f 0 ∧
      ¬ IsNestedCompactLPFeasible r past v .l1 0 S g f 0 := by
  intro past r S v g f
  have hlayer0 : ((0 : Fin 3), (10 : ℝ)) ∈ nestedRevenueStateLayer r past 0 :=
    mem_nestedRevenueStateLayer.mpr ⟨by decide, 1, by decide, rfl⟩
  have hlayer1 : ((0 : Fin 3), (10 : ℝ)) ∈ nestedRevenueStateLayer r past 1 :=
    mem_nestedRevenueStateLayer.mpr ⟨by decide, 1, by decide, rfl⟩
  have hv0 : ((0 : Fin 2), (0 : Fin 3), (10 : ℝ)) ∈ nestedRevenueStateVertices r past :=
    mem_nestedRevenueStateVertices.mpr (mem_nestedRevenueStateLayer.mp hlayer0)
  have hv1 : ((1 : Fin 2), (0 : Fin 3), (10 : ℝ)) ∈ nestedRevenueStateVertices r past :=
    mem_nestedRevenueStateVertices.mpr (mem_nestedRevenueStateLayer.mp hlayer1)
  have hedge : (((0 : Fin 2), (0 : Fin 3), (10 : ℝ)), ((1 : Fin 2), (0 : Fin 3), (10 : ℝ))) ∈
      nestedRevenueStateEdges r past :=
    mem_nestedRevenueStateEdges.mpr ⟨hv0, hv1, rfl, Finset.mem_insert_self _ _,
      Finset.mem_insert_self _ _⟩
  have hrel : IsNestedRelaxedFlowFeasible r past v .l1 0 g f 0 := by
    rw [isNestedRelaxedFlowFeasible_iff]
    refine ⟨fun _ u ↦ by dsimp only [g]; split_ifs <;> norm_num,
      fun _ u w ↦ by dsimp only [f]; split_ifs <;> norm_num,
      fun m u hu ↦ by
        dsimp only [g]; split_ifs with heq
        · subst heq; fin_cases m
          · exact absurd hv0 hu
          · exact absurd hv1 hu
        · rfl,
      fun m hm u w huw ↦ by
        dsimp only [f]; split_ifs with heq
        · obtain ⟨rfl, rfl⟩ := heq; obtain rfl : m = 0 := Fin.ext (by omega); exact absurd hedge huw
        · rfl,
      fun m i _ ↦ by
        simp only [Pi.zero_apply, sub_zero]
        have h10 : (10 : ℝ) ∈ (past m).image r := by
          fin_cases m <;> exact Finset.mem_image.mpr ⟨1, by decide, rfl⟩
        by_cases hi0 : i = 0
        · subst hi0; rw [Finset.sum_eq_single (10 : ℝ)]
          · simp [g, v]
          · intro κ _ hκ; simp [g, hκ]
          · exact fun hnot ↦ absurd h10 hnot
        · rw [Finset.sum_eq_zero fun κ _ ↦ by simp [g, hi0]]; simp [v, hi0],
      fun m hm u _ ↦ by
        obtain rfl : m = 0 := Fin.ext (by omega)
        by_cases hu : u = (0, 10)
        · subst hu; rw [Finset.sum_eq_single ((0 : Fin 3), (10 : ℝ))]
          · simp [f, g]
          · intro w _ hw; simp [f, hw]
          · exact fun hnot ↦ absurd hlayer1 hnot
        · rw [Finset.sum_eq_zero fun w _ ↦ by simp [f, hu]]; simp [g, hu],
      fun m hm w _ ↦ by
        obtain rfl : m = 1 := Fin.ext (by omega)
        by_cases hw : w = (0, 10)
        · subst hw; rw [Finset.sum_eq_single ((0 : Fin 3), (10 : ℝ))]
          · simp [f, g]
          · intro u _ hu; simp [f, hu]
          · exact fun hnot ↦ absurd hlayer0 hnot
        · rw [Finset.sum_eq_zero fun u _ ↦ by simp [f, hw]]; simp [g, hw],
      by
        rw [Finset.sum_eq_single ((0 : Fin 3), (10 : ℝ))]
        · simp [g]
        · intro u _ hu; simp [g, hu]
        · exact fun hnot ↦ absurd hlayer1 hnot,
      by simp⟩
  refine ⟨hrel, fun hcomp ↦ ?_⟩
  have hblk_mem : ((0 : Fin 2), (0 : Fin 3), (10 : ℝ)) ∈ nestedRevenueBlockedVertices r past S := by
    rw [mem_nestedRevenueBlockedVertices]
    refine ⟨hv0, Or.inl ⟨by decide, ?_, by norm_num [r]⟩⟩
    change (0 : Fin 3) ∈ freshAssortmentBlock past ⟨0, by decide⟩
    rw [freshAssortmentBlock_zero past (by decide)]
    decide
  have hzero := (isNestedCompactLPFeasible_iff.mp hcomp).2 _ hblk_mem
  norm_num [g] at hzero

end Witnesses

end Optimization
