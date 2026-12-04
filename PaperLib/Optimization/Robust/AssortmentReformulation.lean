/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.ChoiceDominance
public import PaperLib.Optimization.Robust.AssortmentOptimization

import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact

/-!
# Tuple-Indexed Linear Reformulation and Dominance-Closure Structure for Robust Assortment

This module formalizes the consistent-choice-tuple linear reformulation of worst-case expected
revenue under ranking-based choice models (`Optimization.tupleMarginal`,
`Optimization.tupleAmbiguitySet`, `Optimization.tupleObjective`, `Optimization.rankingToTupleDist`,
`Optimization.worstCaseAssortmentRevenue_eq_sInf_tupleObjective`), together with graphical
insertion formulas (`Optimization.nonReachableSet_insert`,
`Optimization.minConsistentRevenue_insert_of_mem_nonReachableSet`), dominance-closure exchange and
optimal assortment structure (`Optimization.minConsistentRevenue_le_dominanceClosure`,
`Optimization.exists_isDominanceClosedAssortment_eq_maxRobust`), and support restriction
(`Optimization.maxRobustAssortmentValue_eq_image_inter_biUnion`).
-/

public section

open scoped BigOperators

namespace Optimization

open ProbabilityTheory

/-! ### 1. Tuple-Indexed Ambiguity Set and Linear Reformulation -/

section TupleReformulation

variable {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι] [DecidableEq ι]

/-- Marginal choice probability of `i` in `past m` induced by a tuple distribution `μ`. -/
@[expose]
def tupleMarginal (past : ι → Finset α) (μ : (ι → α) → ℝ) (m : ι) (i : α) : ℝ :=
  ∑ sel ∈ (consistentChoiceTuples past).filter (fun sel ↦ sel m = i), μ sel

/-- Definitional unfolding of `Optimization.tupleMarginal`. -/
theorem tupleMarginal_def (past : ι → Finset α) (μ : (ι → α) → ℝ) (m : ι) (i : α) :
    tupleMarginal past μ m i =
      ∑ sel ∈ (consistentChoiceTuples past).filter (fun sel ↦ sel m = i), μ sel := rfl

/-- `Optimization.tupleMarginal` is nonnegative whenever `μ` is pointwise nonnegative. -/
theorem tupleMarginal_nonneg (past : ι → Finset α) {μ : (ι → α) → ℝ}
    (hμ : ∀ sel, 0 ≤ μ sel) (m : ι) (i : α) : 0 ≤ tupleMarginal past μ m i :=
  Finset.sum_nonneg fun sel _ ↦ hμ sel

private lemma tupleMarginal_smul_add (past : ι → Finset α) (a b : ℝ) (μ₁ μ₂ : (ι → α) → ℝ)
    (m : ι) (i : α) :
    tupleMarginal past (a • μ₁ + b • μ₂) m i =
      a * tupleMarginal past μ₁ m i + b * tupleMarginal past μ₂ m i := by
  simp only [tupleMarginal_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

private lemma continuous_tupleMarginal (past : ι → Finset α) (m : ι) (i : α) :
    Continuous fun μ : (ι → α) → ℝ ↦ tupleMarginal past μ m i := by
  simp only [tupleMarginal_def]; fun_prop

/-- Tuple-indexed ambiguity set of probability distributions supported on
`consistentChoiceTuples past` matching `v` within `normKind` tolerance `eta`. -/
@[expose]
def tupleAmbiguitySet (past : ι → Finset α) (v : ι → α → ℝ) (normKind : ErrNormKind)
    (eta : ℝ) : Set ((ι → α) → ℝ) :=
  {μ | (∀ sel, 0 ≤ μ sel) ∧ (∀ sel, sel ∉ consistentChoiceTuples past → μ sel = 0) ∧
    (∑ sel ∈ consistentChoiceTuples past, μ sel = 1) ∧
    ∃ eps : ι → α → ℝ, assortmentErrNorm normKind past eps ≤ eta ∧
      ∀ m : ι, ∀ i ∈ past m, tupleMarginal past μ m i - eps m i = v m i}

/-- Definitional unfolding of `Optimization.tupleAmbiguitySet`. -/
theorem tupleAmbiguitySet_def (past : ι → Finset α) (v : ι → α → ℝ) (normKind : ErrNormKind)
    (eta : ℝ) :
    tupleAmbiguitySet past v normKind eta =
      {μ | (∀ sel, 0 ≤ μ sel) ∧ (∀ sel, sel ∉ consistentChoiceTuples past → μ sel = 0) ∧
        (∑ sel ∈ consistentChoiceTuples past, μ sel = 1) ∧
        ∃ eps : ι → α → ℝ, assortmentErrNorm normKind past eps ≤ eta ∧
          ∀ m : ι, ∀ i ∈ past m, tupleMarginal past μ m i - eps m i = v m i} := rfl

/-- Membership characterization for `Optimization.tupleAmbiguitySet`. -/
theorem mem_tupleAmbiguitySet {past : ι → Finset α} {v : ι → α → ℝ} {normKind : ErrNormKind}
    {eta : ℝ} {μ : (ι → α) → ℝ} :
    μ ∈ tupleAmbiguitySet past v normKind eta ↔
      (∀ sel, 0 ≤ μ sel) ∧ (∀ sel, sel ∉ consistentChoiceTuples past → μ sel = 0) ∧
      (∑ sel ∈ consistentChoiceTuples past, μ sel = 1) ∧
      ∃ eps : ι → α → ℝ, assortmentErrNorm normKind past eps ≤ eta ∧
        ∀ m : ι, ∀ i ∈ past m, tupleMarginal past μ m i - eps m i = v m i := Iff.rfl

/-- Residual-free characterization of `Optimization.tupleAmbiguitySet`. -/
theorem mem_tupleAmbiguitySet_iff_norm_sub_le {past : ι → Finset α} {v : ι → α → ℝ}
    {normKind : ErrNormKind} {eta : ℝ} {μ : (ι → α) → ℝ} :
    μ ∈ tupleAmbiguitySet past v normKind eta ↔
      (∀ sel, 0 ≤ μ sel) ∧ (∀ sel, sel ∉ consistentChoiceTuples past → μ sel = 0) ∧
      (∑ sel ∈ consistentChoiceTuples past, μ sel = 1) ∧
      assortmentErrNorm normKind past (fun m i ↦ tupleMarginal past μ m i - v m i) ≤ eta := by
  rw [mem_tupleAmbiguitySet]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_,
    fun hnorm ↦ ⟨fun m i ↦ tupleMarginal past μ m i - v m i, hnorm, fun _ _ _ ↦ by ring⟩⟩
  rintro ⟨eps, heps, hmatch⟩
  have hcongr : ∀ m : ι, ∀ i ∈ past m, tupleMarginal past μ m i - v m i = eps m i :=
    fun m i hi ↦ by linarith [hmatch m i hi]
  rwa [assortmentErrNorm_congr normKind past hcongr]

/-- At `eta = 0`, `tupleAmbiguitySet` matches `v` identically on observed pairs. -/
theorem tupleAmbiguitySet_zero_iff (past : ι → Finset α) (v : ι → α → ℝ)
    (normKind : ErrNormKind) (μ : (ι → α) → ℝ) :
    μ ∈ tupleAmbiguitySet past v normKind 0 ↔
      (∀ sel, 0 ≤ μ sel) ∧ (∀ sel, sel ∉ consistentChoiceTuples past → μ sel = 0) ∧
      (∑ sel ∈ consistentChoiceTuples past, μ sel = 1) ∧
      ∀ m : ι, ∀ i ∈ past m, tupleMarginal past μ m i = v m i := by
  rw [mem_tupleAmbiguitySet_iff_norm_sub_le, assortmentErrNorm_le_zero_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
    simp [sub_eq_zero]

/-- `Optimization.tupleAmbiguitySet` is convex. -/
theorem convex_tupleAmbiguitySet (past : ι → Finset α) (v : ι → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) : Convex ℝ (tupleAmbiguitySet past v normKind eta) := by
  intro μ₁ h₁ μ₂ h₂ a b ha hb hab
  rw [mem_tupleAmbiguitySet_iff_norm_sub_le] at h₁ h₂ ⊢
  rcases h₁ with ⟨h₁nn, h₁supp, h₁sum, h₁norm⟩; rcases h₂ with ⟨h₂nn, h₂supp, h₂sum, h₂norm⟩
  refine ⟨fun sel ↦ add_nonneg (mul_nonneg ha (h₁nn sel)) (mul_nonneg hb (h₂nn sel)),
    fun sel hnot ↦ by simp [h₁supp sel hnot, h₂supp sel hnot], by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h₁sum, h₂sum]; linarith, ?_⟩
  let eps₁ : ι → α → ℝ := fun m i ↦ tupleMarginal past μ₁ m i - v m i
  let eps₂ : ι → α → ℝ := fun m i ↦ tupleMarginal past μ₂ m i - v m i
  rw [assortmentErrNorm_congr normKind past (eps₂ := a • eps₁ + b • eps₂) fun m i _ ↦ by
    simp only [eps₁, eps₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tupleMarginal_smul_add]
    linear_combination (v m i) * hab]
  calc assortmentErrNorm normKind past (a • eps₁ + b • eps₂)
      ≤ assortmentErrNorm normKind past (a • eps₁) + assortmentErrNorm normKind past (b • eps₂) :=
        assortmentErrNorm_add_le normKind past _ _
    _ = a * assortmentErrNorm normKind past eps₁ + b * assortmentErrNorm normKind past eps₂ := by
        rw [assortmentErrNorm_smul, assortmentErrNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * eta + b * eta :=
        add_le_add (mul_le_mul_of_nonneg_left h₁norm ha) (mul_le_mul_of_nonneg_left h₂norm hb)
    _ = eta := by linear_combination eta * hab

/-- `Optimization.tupleAmbiguitySet` is closed in `(ι → α) → ℝ`. -/
theorem isClosed_tupleAmbiguitySet (past : ι → Finset α) (v : ι → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) : IsClosed (tupleAmbiguitySet past v normKind eta) := by
  have heq : tupleAmbiguitySet past v normKind eta =
      (((⋂ sel : ι → α, {μ : (ι → α) → ℝ | 0 ≤ μ sel}) ∩
        (⋂ sel : ι → α, ⋂ (_ : sel ∉ consistentChoiceTuples past), {μ | μ sel = 0})) ∩
        {μ | ∑ sel ∈ consistentChoiceTuples past, μ sel = 1}) ∩
      {μ | assortmentErrNorm normKind past (fun m i ↦ tupleMarginal past μ m i - v m i) ≤ eta} := by
    ext μ; simp only [mem_tupleAmbiguitySet_iff_norm_sub_le, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, and_assoc]
  rw [heq]
  have hsum : Continuous fun μ : (ι → α) → ℝ ↦ ∑ sel ∈ consistentChoiceTuples past, μ sel := by
    fun_prop
  have hcont : Continuous fun μ : (ι → α) → ℝ ↦
      assortmentErrNorm normKind past (fun m i ↦ tupleMarginal past μ m i - v m i) :=
    (continuous_assortmentErrNorm normKind past).comp <| continuous_pi fun m ↦
      continuous_pi fun i ↦ (continuous_tupleMarginal past m i).sub continuous_const
  exact (((isClosed_iInter fun sel ↦ isClosed_le continuous_const (continuous_apply sel)).inter
    (isClosed_iInter fun sel ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply sel) continuous_const)).inter
    (isClosed_eq hsum continuous_const)).inter (isClosed_le hcont continuous_const)

/-- `Optimization.tupleAmbiguitySet` is compact in `(ι → α) → ℝ`. -/
theorem isCompact_tupleAmbiguitySet (past : ι → Finset α) (v : ι → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) : IsCompact (tupleAmbiguitySet past v normKind eta) := by
  refine (isCompact_univ_pi fun _ : ι → α ↦
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_tupleAmbiguitySet past v normKind eta) fun μ hμ sel _ ↦ ?_
  rcases mem_tupleAmbiguitySet_iff_norm_sub_le.mp hμ with ⟨hnn, hsupp, hsum, _⟩
  refine ⟨hnn sel, ?_⟩
  by_cases hmem : sel ∈ consistentChoiceTuples past
  · exact (Finset.single_le_sum (fun sel' _ ↦ hnn sel') hmem).trans hsum.le
  · rw [hsupp sel hmem]; norm_num

/-- Linear tuple-indexed objective $\sum_{\mathbf{i} \in \mathcal{I}} \rho_{\mathbf{i}}(S)
\mu_{\mathbf{i}}$ over consistent choice tuples. -/
@[expose]
noncomputable def tupleObjective (r : α → ℝ) (past : ι → Finset α) (S : Finset α)
    (μ : (ι → α) → ℝ) : ℝ :=
  ∑ sel ∈ consistentChoiceTuples past, minConsistentRevenue r past sel S * μ sel

/-- Definitional unfolding of `Optimization.tupleObjective`. -/
theorem tupleObjective_def (r : α → ℝ) (past : ι → Finset α) (S : Finset α) (μ : (ι → α) → ℝ) :
    tupleObjective r past S μ =
      ∑ sel ∈ consistentChoiceTuples past, minConsistentRevenue r past sel S * μ sel := rfl

/-- Continuity of `Optimization.tupleObjective` in the tuple distribution `μ`. -/
theorem continuous_tupleObjective (r : α → ℝ) (past : ι → Finset α) (S : Finset α) :
    Continuous (tupleObjective r past S) := by unfold tupleObjective; fun_prop

/-- Pushforward of a ranking distribution `lam : Equiv.Perm α → ℝ` to a tuple distribution. -/
@[expose]
def rankingToTupleDist (past : ι → Finset α) (lam : Equiv.Perm α → ℝ) : (ι → α) → ℝ :=
  fun sel ↦ if sel ∈ consistentChoiceTuples past then ∑ σ ∈ tupleRankings past sel, lam σ else 0

/-- Definitional unfolding of `Optimization.rankingToTupleDist`. -/
theorem rankingToTupleDist_def (past : ι → Finset α) (lam : Equiv.Perm α → ℝ) :
    rankingToTupleDist past lam = fun sel ↦
      if sel ∈ consistentChoiceTuples past then ∑ σ ∈ tupleRankings past sel, lam σ else 0 := rfl

/-- Pointwise evaluation of `Optimization.rankingToTupleDist`. -/
@[simp]
theorem rankingToTupleDist_apply (past : ι → Finset α) (lam : Equiv.Perm α → ℝ) (sel : ι → α) :
    rankingToTupleDist past lam sel =
      if sel ∈ consistentChoiceTuples past then ∑ σ ∈ tupleRankings past sel, lam σ else 0 := rfl

private lemma biUnion_filter_tupleRankings_eq_topChoiceFinset {past : ι → Finset α}
    (hpast : ∀ m : ι, (past m).Nonempty) (m : ι) (i : α) :
    ((consistentChoiceTuples past).filter (fun sel ↦ sel m = i)).biUnion (tupleRankings past) =
      topChoiceFinset (past m) i := by
  ext σ; simp only [Finset.mem_biUnion, Finset.mem_filter]
  refine ⟨fun ⟨sel, ⟨_, hselm⟩, hσ⟩ ↦ by simpa [hselm] using mem_tupleRankings.mp hσ m,
    fun hσ ↦ ?_⟩
  obtain ⟨sel, hsel, hσsel⟩ := Finset.mem_biUnion.mp (by rw [biUnion_tupleRankings hpast]; simp)
  refine ⟨sel, ⟨hsel, ?_⟩, hσsel⟩
  by_contra hne
  exact Finset.disjoint_left.mp (disjoint_topChoiceFinset (past m) hne)
    (mem_tupleRankings.mp hσsel m) hσ

private lemma tupleMarginal_rankingToTupleDist {past : ι → Finset α}
    (hpast : ∀ m : ι, (past m).Nonempty) (lam : Equiv.Perm α → ℝ) (m : ι) (i : α) :
    tupleMarginal past (rankingToTupleDist past lam) m i = rankingChoiceProb lam (past m) i := by
  rw [tupleMarginal_def, rankingChoiceProb_def,
    Finset.sum_congr rfl (g := fun sel ↦ ∑ σ ∈ tupleRankings past sel, lam σ)
      fun sel hsel ↦ by simp [(Finset.mem_filter.mp hsel).1],
    ← Finset.sum_biUnion (fun _ _ _ _ hne ↦ disjoint_tupleRankings past hne),
    biUnion_filter_tupleRankings_eq_topChoiceFinset hpast m i]

/-- `rankingToTupleDist past lam` maps `rankingAmbiguitySet` into `tupleAmbiguitySet`. -/
theorem rankingToTupleDist_mem_tupleAmbiguitySet {past : ι → Finset α}
    (hpast : ∀ m : ι, (past m).Nonempty) {v : ι → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    {lam : Equiv.Perm α → ℝ} (hlam : lam ∈ rankingAmbiguitySet past v normKind eta) :
    rankingToTupleDist past lam ∈ tupleAmbiguitySet past v normKind eta := by
  rw [mem_rankingAmbiguitySet_iff_norm_sub_le] at hlam
  rw [mem_tupleAmbiguitySet_iff_norm_sub_le]
  refine ⟨fun sel ↦ ?_, fun sel hnot ↦ by simp [hnot], ?_, ?_⟩
  · simp only [rankingToTupleDist_apply]
    split_ifs
    · exact Finset.sum_nonneg fun σ _ ↦ hlam.1.nonneg σ
    · exact le_rfl
  · rw [Finset.sum_congr rfl (g := fun sel ↦ ∑ σ ∈ tupleRankings past sel, lam σ)
        fun sel hsel ↦ by simp [hsel],
      ← Finset.sum_biUnion (pairwise_disjoint_tupleRankings past), biUnion_tupleRankings hpast]
    exact hlam.1.sum_eq_one
  · rw [assortmentErrNorm_congr normKind past fun m i _ ↦ by
      rw [tupleMarginal_rankingToTupleDist hpast lam m i]]
    exact hlam.2

/-- `tupleObjective` at `rankingToTupleDist past lam` lower-bounds `rankingExpectedRevenue`. -/
theorem tupleObjective_rankingToTupleDist_le (r : α → ℝ) {past : ι → Finset α}
    (hpast : ∀ m : ι, (past m).Nonempty) {S : Finset α} (hS : S.Nonempty)
    {lam : Equiv.Perm α → ℝ} (hlam : IsProbDist lam) :
    tupleObjective r past S (rankingToTupleDist past lam) ≤ rankingExpectedRevenue r lam S := by
  rw [rankingExpectedRevenue_eq_sum_assortment, tupleObjective_def]
  have hpart : ∀ i ∈ S, topChoiceFinset S i = (consistentChoiceTuples past).biUnion
      (fun sel ↦ tupleRankings past sel ∩ topChoiceFinset S i) := fun i _ ↦ by
    ext σ; simp only [Finset.mem_biUnion, Finset.mem_inter]
    refine ⟨fun hσ ↦ ?_, fun ⟨_, _, _, hσ⟩ ↦ hσ⟩
    obtain ⟨sel, hsel, hσsel⟩ := Finset.mem_biUnion.mp (by rw [biUnion_tupleRankings hpast]; simp)
    exact ⟨sel, hsel, hσsel, hσ⟩
  have hstep : ∑ i ∈ S, r i * rankingChoiceProb lam S i = ∑ i ∈ S,
      ∑ sel ∈ consistentChoiceTuples past,
        ∑ σ ∈ tupleRankings past sel ∩ topChoiceFinset S i, r i * lam σ :=
    Finset.sum_congr rfl fun i hi ↦ by
      conv_lhs => rw [rankingChoiceProb_def, Finset.mul_sum, hpart i hi]
      exact Finset.sum_biUnion fun _ _ _ _ hne ↦
        (disjoint_tupleRankings past hne).mono Finset.inter_subset_left Finset.inter_subset_left
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_le_sum fun sel hsel ↦ ?_
  have hdist : rankingToTupleDist past lam sel = ∑ σ ∈ tupleRankings past sel, lam σ := by
    simp [hsel]
  conv_lhs =>
    rw [hdist, ← biUnion_tupleRankings_inter_topChoice past sel hS,
      Finset.sum_biUnion (fun _ _ _ _ hij ↦ disjoint_tupleRankings_inter_topChoice past sel S hij),
      Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun σ hσ ↦
      mul_le_mul_of_nonneg_right (minConsistentRevenue_le_of_mem r hσ) (hlam.nonneg σ)

private lemma sum_filter_eq_sum_filter_mem {β γ : Type*} [DecidableEq β]
    (s : Finset γ) (T : Finset β) (f : γ → β) (g : γ → ℝ) :
    ∑ b ∈ T, ∑ c ∈ s.filter (fun c ↦ f c = b), g c =
      ∑ c ∈ s.filter (fun c ↦ f c ∈ T), g c := by
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_ite_eq T (f c) (fun _ ↦ g c)

private lemma rankingChoiceProb_lift {past : ι → Finset α} (μ : (ι → α) → ℝ)
    (pickSigma : (ι → α) → Equiv.Perm α) (S : Finset α) (pickItem : (ι → α) → α)
    (htop : ∀ sel ∈ consistentChoiceTuples past, pickSigma sel ∈ topChoiceFinset S (pickItem sel))
    (i : α) :
    rankingChoiceProb (fun σ ↦ ∑ sel ∈ (consistentChoiceTuples past).filter
        (fun sel ↦ pickSigma sel = σ), μ sel) S i =
      ∑ sel ∈ (consistentChoiceTuples past).filter (fun sel ↦ pickItem sel = i), μ sel := by
  rw [rankingChoiceProb_def, sum_filter_eq_sum_filter_mem]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext sel; simp only [Finset.mem_filter]
  refine and_congr_right fun hsel ↦ ⟨fun hmem ↦ ?_, fun heq ↦ heq ▸ htop sel hsel⟩
  by_contra hne
  exact Finset.disjoint_left.mp (disjoint_topChoiceFinset S hne) (htop sel hsel) hmem

private lemma lift_dist_mem_rankingAmbiguitySet {past : ι → Finset α}
    {v : ι → α → ℝ} {normKind : ErrNormKind} {eta : ℝ} {μ : (ι → α) → ℝ}
    (hμ : μ ∈ tupleAmbiguitySet past v normKind eta) (pickSigma : (ι → α) → Equiv.Perm α)
    (hpick : ∀ sel ∈ consistentChoiceTuples past, pickSigma sel ∈ tupleRankings past sel) :
    (fun σ ↦ ∑ sel ∈ (consistentChoiceTuples past).filter (fun sel ↦ pickSigma sel = σ), μ sel) ∈
      rankingAmbiguitySet past v normKind eta := by
  rcases mem_tupleAmbiguitySet_iff_norm_sub_le.mp hμ with ⟨hnn, _, hsum, hnorm⟩
  refine mem_rankingAmbiguitySet_iff_norm_sub_le.mpr ⟨isProbDist_iff.mpr
    ⟨fun _ ↦ Finset.sum_nonneg fun sel _ ↦ hnn sel, ?_⟩, ?_⟩
  · change ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm α)),
        ∑ sel ∈ (consistentChoiceTuples past).filter (fun sel ↦ pickSigma sel = σ), μ sel = 1
    rw [sum_filter_eq_sum_filter_mem]; simpa using hsum
  · rw [assortmentErrNorm_congr normKind past
        (eps₂ := fun m i ↦ tupleMarginal past μ m i - v m i) fun m i _ ↦ by
      rw [rankingChoiceProb_lift μ pickSigma (past m) (fun sel ↦ sel m)
        (fun sel hsel ↦ mem_tupleRankings.mp (hpick sel hsel) m) i, ← tupleMarginal_def]]
    exact hnorm

/-- Reverse lifting from `tupleAmbiguitySet` to `rankingAmbiguitySet` achieving exact expected
revenue `tupleObjective r past S μ`. -/
theorem exists_ranking_mem_ambiguitySet_of_mem_tupleAmbiguitySet (r : α → ℝ)
    {past : ι → Finset α} {v : ι → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    {S : Finset α} (hS : S.Nonempty)
    {μ : (ι → α) → ℝ} (hμ : μ ∈ tupleAmbiguitySet past v normKind eta) :
    ∃ lam ∈ rankingAmbiguitySet past v normKind eta,
      rankingExpectedRevenue r lam S = tupleObjective r past S μ := by
  classical
  have hex : ∀ sel ∈ consistentChoiceTuples past, ∃ p : α × Equiv.Perm α,
      p.1 ∈ S ∧ r p.1 = minConsistentRevenue r past sel S ∧
      p.2 ∈ tupleRankings past sel ∧ p.2 ∈ topChoiceFinset S p.1 := fun sel hsel ↦ by
    obtain ⟨i, hi, hri⟩ := exists_mem_consistentTopChoices_r_eq_minConsistentRevenue r
      (consistentTopChoices_nonempty (mem_consistentChoiceTuples.mp hsel).2 hS)
    obtain ⟨hiS, σ, hσ⟩ := mem_consistentTopChoices.mp hi
    rw [Finset.mem_inter] at hσ; exact ⟨⟨i, σ⟩, hiS, hri, hσ.1, hσ.2⟩
  let pickItem : (ι → α) → α := fun sel ↦
    if h : sel ∈ consistentChoiceTuples past then (hex sel h).choose.1 else hS.choose
  let pickSigma : (ι → α) → Equiv.Perm α := fun sel ↦
    if h : sel ∈ consistentChoiceTuples past then (hex sel h).choose.2 else 1
  have hspec : ∀ sel ∈ consistentChoiceTuples past, pickItem sel ∈ S ∧
      r (pickItem sel) = minConsistentRevenue r past sel S ∧
      pickSigma sel ∈ tupleRankings past sel ∧
      pickSigma sel ∈ topChoiceFinset S (pickItem sel) := fun sel hsel ↦ by
    simp only [pickItem, pickSigma, hsel, ↓reduceDIte]; exact (hex sel hsel).choose_spec
  let lam : Equiv.Perm α → ℝ :=
    fun σ ↦ ∑ sel ∈ (consistentChoiceTuples past).filter (fun sel ↦ pickSigma sel = σ), μ sel
  refine ⟨lam, lift_dist_mem_rankingAmbiguitySet hμ pickSigma fun s hs ↦ (hspec s hs).2.2.1, ?_⟩
  rw [rankingExpectedRevenue_eq_sum_assortment, tupleObjective_def]
  calc ∑ i ∈ S, r i * rankingChoiceProb lam S i
      = ∑ i ∈ S, ∑ sel ∈ consistentChoiceTuples past,
          if pickItem sel = i then r i * μ sel else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [rankingChoiceProb_lift μ pickSigma S pickItem (fun s hs ↦ (hspec s hs).2.2.2) i,
            Finset.mul_sum, Finset.sum_filter]
    _ = ∑ sel ∈ consistentChoiceTuples past, ∑ i ∈ S,
          if pickItem sel = i then r i * μ sel else 0 := Finset.sum_comm
    _ = ∑ sel ∈ consistentChoiceTuples past, minConsistentRevenue r past sel S * μ sel :=
        Finset.sum_congr rfl fun sel hsel ↦ by
          rw [Finset.sum_ite_eq S (pickItem sel) (fun i ↦ r i * μ sel)]
          simp [(hspec sel hsel).1, (hspec sel hsel).2.1]

/-- Nonemptiness equivalence between `tupleAmbiguitySet` and `rankingAmbiguitySet`. -/
theorem tupleAmbiguitySet_nonempty_iff {past : ι → Finset α}
    (hpast : ∀ m : ι, (past m).Nonempty) (v : ι → α → ℝ) (normKind : ErrNormKind) (eta : ℝ) :
    (tupleAmbiguitySet past v normKind eta).Nonempty ↔
      (rankingAmbiguitySet past v normKind eta).Nonempty := by
  classical
  refine ⟨fun ⟨μ, hμ⟩ ↦ ?_, fun ⟨lam, hlam⟩ ↦
    ⟨rankingToTupleDist past lam, rankingToTupleDist_mem_tupleAmbiguitySet hpast hlam⟩⟩
  let pickSigma : (ι → α) → Equiv.Perm α := fun sel ↦
    if h : sel ∈ consistentChoiceTuples past then (mem_consistentChoiceTuples.mp h).2.choose else 1
  exact ⟨_, lift_dist_mem_rankingAmbiguitySet hμ pickSigma fun sel hsel ↦ by
    simp only [pickSigma, hsel, ↓reduceDIte]
    exact (mem_consistentChoiceTuples.mp hsel).2.choose_spec⟩

/-- Exact linear reformulation of `worstCaseAssortmentRevenue` over `tupleAmbiguitySet`. -/
theorem worstCaseAssortmentRevenue_eq_sInf_tupleObjective (r : α → ℝ) {past : ι → Finset α}
    (hpast : ∀ m : ι, (past m).Nonempty) {v : ι → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) {S : Finset α} (hS : S.Nonempty) :
    worstCaseAssortmentRevenue r past v normKind eta S =
      sInf (tupleObjective r past S '' tupleAmbiguitySet past v normKind eta) := by
  have hcomp :=
    (isCompact_tupleAmbiguitySet past v normKind eta).image (continuous_tupleObjective r past S)
  refine le_antisymm (le_csInf (((tupleAmbiguitySet_nonempty_iff hpast v normKind eta).mpr hU).image
      _) ?_) ?_
  · rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨lam, hlam, heq⟩ := exists_ranking_mem_ambiguitySet_of_mem_tupleAmbiguitySet r hS hμ
    rw [← heq]; exact worstCaseAssortmentRevenue_le_of_mem r S hlam
  · rw [le_worstCaseAssortmentRevenue_iff r hU]
    exact fun lam hlam ↦ (csInf_le hcomp.bddBelow
      ⟨rankingToTupleDist past lam, rankingToTupleDist_mem_tupleAmbiguitySet hpast hlam, rfl⟩).trans
      (tupleObjective_rankingToTupleDist_le r hpast hS (mem_rankingAmbiguitySet.mp hlam).1)

/-- Attainment of `worstCaseAssortmentRevenue` by a distribution in `tupleAmbiguitySet`. -/
theorem exists_mem_tupleAmbiguitySet_eq_worstCaseAssortmentRevenue (r : α → ℝ)
    {past : ι → Finset α} (hpast : ∀ m : ι, (past m).Nonempty) {v : ι → α → ℝ}
    {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) {S : Finset α} (hS : S.Nonempty) :
    ∃ μ ∈ tupleAmbiguitySet past v normKind eta,
      tupleObjective r past S μ = worstCaseAssortmentRevenue r past v normKind eta S := by
  have hcomp :=
    (isCompact_tupleAmbiguitySet past v normKind eta).image (continuous_tupleObjective r past S)
  rw [worstCaseAssortmentRevenue_eq_sInf_tupleObjective r hpast hU hS]
  exact hcomp.isClosed.csInf_mem (((tupleAmbiguitySet_nonempty_iff hpast v normKind eta).mpr
    hU).image _) hcomp.bddBelow

/-- Pointwise dominance of `minConsistentRevenue` implies dominance of worst-case revenues. -/
theorem worstCaseAssortmentRevenue_mono_of_minConsistentRevenue_le (r : α → ℝ)
    {past : ι → Finset α} (hpast : ∀ m : ι, (past m).Nonempty) {v : ι → α → ℝ}
    {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) {S₁ S₂ : Finset α}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hmono : ∀ sel ∈ consistentChoiceTuples past,
      minConsistentRevenue r past sel S₁ ≤ minConsistentRevenue r past sel S₂) :
    worstCaseAssortmentRevenue r past v normKind eta S₁ ≤
      worstCaseAssortmentRevenue r past v normKind eta S₂ := by
  obtain ⟨μ, hμ, heq⟩ := exists_mem_tupleAmbiguitySet_eq_worstCaseAssortmentRevenue r hpast hU hS₂
  have hcomp₁ :=
    (isCompact_tupleAmbiguitySet past v normKind eta).image (continuous_tupleObjective r past S₁)
  rw [worstCaseAssortmentRevenue_eq_sInf_tupleObjective r hpast hU hS₁, ← heq]
  exact (csInf_le hcomp₁.bddBelow ⟨μ, hμ, rfl⟩).trans <| Finset.sum_le_sum fun sel hsel ↦
    mul_le_mul_of_nonneg_right (hmono sel hsel) ((mem_tupleAmbiguitySet.mp hμ).1 sel)

/-- Upper bound on consistent choice tuples by the product of historical assortment sizes. -/
theorem card_consistentChoiceTuples_le_prod (past : ι → Finset α) :
    (consistentChoiceTuples past).card ≤ ∏ m : ι, (past m).card :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Fintype.card_piFinset past)

/-- Exponential upper bound `(consistentChoiceTuples past).card ≤ |α| ^ |ι|`. -/
theorem card_consistentChoiceTuples_le_pow (past : ι → Finset α) :
    (consistentChoiceTuples past).card ≤ (Fintype.card α) ^ (Fintype.card ι) :=
  (card_consistentChoiceTuples_le_prod past).trans <|
    (Finset.prod_le_prod fun m _ ↦ Finset.card_le_univ (past m)).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ])

end TupleReformulation
/-! ### 2. Insertion Formula, Dominance-Closure Exchange, and Support Restriction -/
section InsertionAndDominance

variable {α ι : Type*} [Fintype α] [LinearOrder α]

/-- Reachability update for `nonReachableSet` under inserting a single alternative `i` into `S`. -/
theorem nonReachableSet_insert (past : ι → Finset α) (sel : ι → α) (S : Finset α) (i : α) :
    nonReachableSet past sel (insert i S) =
      nonReachableSet past sel S ∩
        @Finset.filter α
          (fun j ↦ ¬ Relation.TransGen (choiceDominanceDigraph past sel).Adj j i)
          (Classical.decPred _) Finset.univ := by
  ext j; simp only [mem_nonReachableSet_iff_forall_not_transGen, Finset.mem_inter,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert, and_comm]

/-- Inserting `i ∉ nonReachableSet past sel S` leaves `minConsistentRevenue` unchanged. -/
theorem minConsistentRevenue_insert_of_notMem_nonReachableSet [Fintype ι] (r : α → ℝ)
    {past : ι → Finset α} {sel : ι → α} (hsel : (tupleRankings past sel).Nonempty)
    {S : Finset α} (hS : S.Nonempty) {i : α} (hi : i ∉ nonReachableSet past sel S) :
    minConsistentRevenue r past sel (insert i S) = minConsistentRevenue r past sel S := by
  rw [mem_nonReachableSet_iff_forall_not_transGen] at hi; push Not at hi
  obtain ⟨k, hkS, hik⟩ := hi
  have heq :
      insert i S ∩ nonReachableSet past sel (insert i S) = S ∩ nonReachableSet past sel S := by
    ext j; simp only [Finset.mem_inter, Finset.mem_insert, nonReachableSet_insert,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hj, hjnr, _⟩ ↦ hj.elim
      (fun h ↦ absurd (h ▸ hik) (mem_nonReachableSet_iff_forall_not_transGen.mp hjnr k hkS))
      (fun hjS ↦ ⟨hjS, hjnr⟩),
      fun ⟨hjS, hjnr⟩ ↦ ⟨Or.inr hjS, hjnr, fun hji ↦
        mem_nonReachableSet_iff_forall_not_transGen.mp hjnr k hkS (hji.trans hik)⟩⟩
  rw [minConsistentRevenue_eq_inf'_nonReachableSet r hsel (Finset.insert_nonempty i S),
    minConsistentRevenue_eq_inf'_nonReachableSet r hsel hS]; congr 1

/-- Graphical `Finset.inf'` insertion formula when `i ∈ nonReachableSet past sel S`. -/
theorem minConsistentRevenue_insert_of_mem_nonReachableSet_eq_inf' [Fintype ι] (r : α → ℝ)
    {past : ι → Finset α} {sel : ι → α} (hsel : (tupleRankings past sel).Nonempty)
    {S : Finset α} {i : α} (hi : i ∈ nonReachableSet past sel S) :
    let A := @Finset.filter α
      (fun j ↦ ¬ Relation.TransGen (choiceDominanceDigraph past sel).Adj j i)
      (Classical.decPred _) (S ∩ nonReachableSet past sel S)
    minConsistentRevenue r past sel (insert i S) =
      (insert i A).inf' (Finset.insert_nonempty i A) r := by
  intro A
  have heq : insert i S ∩ nonReachableSet past sel (insert i S) = insert i A := by
    ext j; simp only [A, Finset.mem_inter, Finset.mem_insert, nonReachableSet_insert,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hj, hjnr, hji⟩ ↦ hj.elim Or.inl (fun hjS ↦ Or.inr ⟨⟨hjS, hjnr⟩, hji⟩), ?_⟩
    rintro (rfl | ⟨⟨hjS, hjnr⟩, hji⟩)
    · exact ⟨Or.inl rfl, hi, isAcyclic_choiceDominanceDigraph_of_nonempty_tupleRankings hsel _⟩
    · exact ⟨Or.inr hjS, hjnr, hji⟩
  rw [minConsistentRevenue_eq_inf'_nonReachableSet r hsel (Finset.insert_nonempty i S)]; congr 1

/-- Insertion formula for `minConsistentRevenue` when `i ∈ nonReachableSet past sel S`. -/
theorem minConsistentRevenue_insert_of_mem_nonReachableSet [Fintype ι] (r : α → ℝ)
    {past : ι → Finset α} {sel : ι → α} (hsel : (tupleRankings past sel).Nonempty)
    {S : Finset α} {i : α} (hi : i ∈ nonReachableSet past sel S) :
    let A := @Finset.filter α
      (fun j ↦ ¬ Relation.TransGen (choiceDominanceDigraph past sel).Adj j i)
      (Classical.decPred _) (S ∩ nonReachableSet past sel S)
    minConsistentRevenue r past sel (insert i S) =
      if h : A.Nonempty then min (A.inf' h r) (r i) else r i := by
  intro A; rw [minConsistentRevenue_insert_of_mem_nonReachableSet_eq_inf' r hsel hi]
  change (insert i A).inf' (Finset.insert_nonempty i A) r = _
  split_ifs with hA
  · rw [Finset.inf'_insert hA, min_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]; simp

/-- Dominance-exchange lemma: inserting a dominating product never decreases
`minConsistentRevenue`. -/
theorem minConsistentRevenue_le_insert_of_dominated [Fintype ι] (r : α → ℝ)
    {past : ι → Finset α} {sel : ι → α} (hsel : (tupleRankings past sel).Nonempty)
    {S : Finset α} (hS : S.Nonempty) {i iStar : α} (hiStar : iStar ∈ S) (hr : r iStar < r i)
    (hcov : assortmentCover past iStar ⊆ assortmentCover past i) :
    minConsistentRevenue r past sel S ≤ minConsistentRevenue r past sel (insert i S) := by
  classical
  by_cases hiS : i ∈ S
  · rw [Finset.insert_eq_of_mem hiS]
  by_cases hi : i ∈ nonReachableSet past sel S
  · have hiStar_nr : iStar ∈ nonReachableSet past sel S := by
      rw [mem_nonReachableSet_iff_forall_not_transGen]; intro k hkS htr
      obtain ⟨_, hadj, hrt⟩ := Relation.TransGen.head'_iff.mp htr
      obtain ⟨m, hiStar_m, _, rfl⟩ := (choiceDominanceDigraph_adj _ _ _ _).mp hadj
      have hi_m := mem_assortmentCover.mp (hcov (mem_assortmentCover.mpr hiStar_m))
      by_cases hisel : i = sel m
      · rw [← hisel] at hrt
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hrt with rfl | htr'
        · exact hiS hkS
        · exact mem_nonReachableSet_iff_forall_not_transGen.mp hi k hkS htr'
      · exact mem_nonReachableSet_iff_forall_not_transGen.mp hi k hkS
          (Relation.TransGen.head' ((choiceDominanceDigraph_adj _ _ _ _).mpr ⟨m, hi_m, hisel, rfl⟩)
            hrt)
    have hle_iStar := (le_minConsistentRevenue_iff r hsel hS _).mp le_rfl iStar
      (Finset.mem_inter.mpr ⟨hiStar, hiStar_nr⟩)
    rw [minConsistentRevenue_insert_of_mem_nonReachableSet_eq_inf' r hsel hi]
    refine Finset.le_inf' _ _ fun j hj ↦ ?_
    rcases Finset.mem_insert.mp hj with rfl | hjA
    · exact hle_iStar.trans hr.le
    · simp only [Finset.mem_filter] at hjA
      exact (le_minConsistentRevenue_iff r hsel hS _).mp le_rfl j hjA.1
  · rw [minConsistentRevenue_insert_of_notMem_nonReachableSet r hsel hS hi]

/-- Passing to `dominanceClosure r past S` never decreases `minConsistentRevenue`. -/
theorem minConsistentRevenue_le_dominanceClosure [Fintype ι] (r : α → ℝ) {past : ι → Finset α}
    {sel : ι → α} (hsel : (tupleRankings past sel).Nonempty) {S : Finset α} (hS : S.Nonempty) :
    minConsistentRevenue r past sel S ≤
      minConsistentRevenue r past sel (dominanceClosure r past S) := by
  let D : Finset α := dominanceClosure r past S
  have hstep : ∀ n : ℕ, ∀ T : Finset α, S ⊆ T → T ⊆ D → (D \ T).card = n →
      minConsistentRevenue r past sel T ≤ minConsistentRevenue r past sel D := by
    intro n; induction n with
    | zero =>
      intro T _ hTD hcard
      rw [Finset.Subset.antisymm hTD
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))]
    | succ n ih =>
      intro T hST hTD hcard
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (D \ T).card)
      obtain ⟨hiD, hiT⟩ := Finset.mem_sdiff.mp hi
      rcases mem_dominanceClosure.mp hiD with hiS | ⟨iStar, hiStarS, hr, hcov⟩
      · exact absurd (hST hiS) hiT
      · have hsdiff : D \ insert i T = (D \ T).erase i := by
          ext x; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, and_assoc, and_comm]
        exact (minConsistentRevenue_le_insert_of_dominated r hsel (hS.mono hST) (hST hiStarS) hr
          hcov).trans (ih (insert i T) (hST.trans (Finset.subset_insert i T))
          (Finset.insert_subset_iff.mpr ⟨hiD, hTD⟩)
          (by rw [hsdiff, Finset.card_erase_of_mem hi, hcard]; omega))
  exact hstep (D \ S).card S Finset.Subset.rfl (subset_dominanceClosure r past S) rfl

/-- Dominance closure never decreases worst-case expected revenue. -/
theorem worstCaseAssortmentRevenue_le_dominanceClosure [Fintype ι] (r : α → ℝ)
    {past : ι → Finset α} (hpast : ∀ m : ι, (past m).Nonempty) {v : ι → α → ℝ}
    {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) {S : Finset α} (hS : S.Nonempty) :
    worstCaseAssortmentRevenue r past v normKind eta S ≤
      worstCaseAssortmentRevenue r past v normKind eta (dominanceClosure r past S) := by
  classical
  exact worstCaseAssortmentRevenue_mono_of_minConsistentRevenue_le r hpast hU hS
    (hS.mono (subset_dominanceClosure r past S)) fun _ hsel ↦
      minConsistentRevenue_le_dominanceClosure r (mem_consistentChoiceTuples.mp hsel).2 hS

/-- Existence of a dominance-closed optimal assortment when `𝒜` is closed under
`dominanceClosure r past`. -/
theorem exists_isDominanceClosedAssortment_eq_maxRobust [Fintype ι] (r : α → ℝ)
    {past : ι → Finset α} (hpast : ∀ m : ι, (past m).Nonempty) {v : ι → α → ℝ}
    {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hne : ∀ S ∈ 𝒜, S.Nonempty)
    (hclosed : ∀ S ∈ 𝒜, dominanceClosure r past S ∈ 𝒜) :
    ∃ S ∈ 𝒜, IsDominanceClosedAssortment r past S ∧
      worstCaseAssortmentRevenue r past v normKind eta S =
        maxRobustAssortmentValue r past v normKind eta 𝒜 := by
  obtain ⟨S₀, hS₀, heq₀⟩ := exists_mem_eq_maxRobustAssortmentValue r past v normKind eta h𝒜
  exact ⟨dominanceClosure r past S₀, hclosed S₀ hS₀,
    isDominanceClosedAssortment_dominanceClosure r past S₀, le_antisymm
      (worstCaseAssortmentRevenue_le_maxRobustAssortmentValue r past v normKind eta
        (hclosed S₀ hS₀))
      (heq₀ ▸ worstCaseAssortmentRevenue_le_dominanceClosure r hpast hU (hne S₀ hS₀))⟩

/-- Restricting a dominance-closure-invariant family `𝒜` to dominance-closed assortments preserves
`maxRobustAssortmentValue`. -/
theorem maxRobustAssortmentValue_eq_filter_isDominanceClosed [Fintype ι] (r : α → ℝ)
    {past : ι → Finset α} (hpast : ∀ m : ι, (past m).Nonempty) {v : ι → α → ℝ}
    {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hne : ∀ S ∈ 𝒜, S.Nonempty)
    (hclosed : ∀ S ∈ 𝒜, dominanceClosure r past S ∈ 𝒜) :
    maxRobustAssortmentValue r past v normKind eta 𝒜 =
      maxRobustAssortmentValue r past v normKind eta
        (@Finset.filter _ (IsDominanceClosedAssortment r past) (Classical.decPred _) 𝒜) := by
  classical
  let 𝒜' := @Finset.filter _ (IsDominanceClosedAssortment r past) (Classical.decPred _) 𝒜
  obtain ⟨S, hS, hdc, heq⟩ :=
    exists_isDominanceClosedAssortment_eq_maxRobust r hpast hU h𝒜 hne hclosed
  have hS' : S ∈ 𝒜' := Finset.mem_filter.mpr ⟨hS, hdc⟩
  refine le_antisymm
    (heq ▸ worstCaseAssortmentRevenue_le_maxRobustAssortmentValue r past v normKind eta hS') ?_
  rw [maxRobustAssortmentValue_le_iff r past v normKind eta ⟨S, hS'⟩]
  exact fun _ hT ↦ worstCaseAssortmentRevenue_le_maxRobustAssortmentValue r past v normKind eta
    (Finset.mem_filter.mp hT).1

/-- Intersecting `S` with the union of historical assortments leaves `nonReachableSet` invariant. -/
theorem nonReachableSet_inter_biUnion [Fintype ι] {past : ι → Finset α} {sel : ι → α}
    (hmem : ∀ m : ι, sel m ∈ past m) (S : Finset α) :
    nonReachableSet past sel (S ∩ Finset.univ.biUnion past) = nonReachableSet past sel S := by
  ext j; simp only [mem_nonReachableSet, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  exact forall_congr' fun m ↦ imp_congr_left ⟨fun h ↦ h.1, fun h ↦ ⟨h, m, hmem m⟩⟩

/-- Dropping never-offered products never decreases `minConsistentRevenue`. -/
theorem minConsistentRevenue_le_inter_biUnion [Fintype ι] [DecidableEq ι] (r : α → ℝ)
    {past : ι → Finset α} {sel : ι → α} (hsel : sel ∈ consistentChoiceTuples past)
    {S : Finset α} (hS : S.Nonempty) (hinter : (S ∩ Finset.univ.biUnion past).Nonempty) :
    minConsistentRevenue r past sel S ≤
      minConsistentRevenue r past sel (S ∩ Finset.univ.biUnion past) := by
  obtain ⟨hmem, htr⟩ := mem_consistentChoiceTuples.mp hsel
  rw [le_minConsistentRevenue_iff r htr hinter]
  intro i hi; rw [nonReachableSet_inter_biUnion hmem S, Finset.mem_inter] at hi
  exact (le_minConsistentRevenue_iff r htr hS _).mp le_rfl i
    (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi.1).1, hi.2⟩)

/-- Support restriction: restricting assortments to historically offered products preserves
`maxRobustAssortmentValue`. -/
theorem maxRobustAssortmentValue_eq_image_inter_biUnion [Fintype ι] (r : α → ℝ)
    {past : ι → Finset α} (hpast : ∀ m : ι, (past m).Nonempty) {v : ι → α → ℝ}
    {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hne : ∀ S ∈ 𝒜, (S ∩ Finset.univ.biUnion past).Nonempty)
    (hclosed : ∀ S ∈ 𝒜, S ∩ Finset.univ.biUnion past ∈ 𝒜) :
    maxRobustAssortmentValue r past v normKind eta 𝒜 =
      maxRobustAssortmentValue r past v normKind eta
        (𝒜.image fun S ↦ S ∩ Finset.univ.biUnion past) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [maxRobustAssortmentValue_le_iff r past v normKind eta h𝒜]
    exact fun S hS ↦ (worstCaseAssortmentRevenue_mono_of_minConsistentRevenue_le r hpast hU
      ((hne S hS).mono Finset.inter_subset_left) (hne S hS) fun _ hsel ↦
        minConsistentRevenue_le_inter_biUnion r hsel ((hne S hS).mono Finset.inter_subset_left)
          (hne S hS)).trans (worstCaseAssortmentRevenue_le_maxRobustAssortmentValue r past v
        normKind eta (Finset.mem_image_of_mem _ hS))
  · rw [maxRobustAssortmentValue_le_iff r past v normKind eta (h𝒜.image _)]
    intro S' hS'; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hS'
    exact worstCaseAssortmentRevenue_le_maxRobustAssortmentValue r past v normKind eta
      (hclosed S hS)

end InsertionAndDominance

end Optimization
