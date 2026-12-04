/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.DiscreteChoice.RankingChoice

import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact

/-!
# Robust Assortment Optimization Under Ranking-Based Choice Models

This module formalizes the mathematical framework of data-driven robust assortment optimization over
ranking-based discrete choice models:

1. **Historical error norms (`Optimization.ErrNormKind`, `Optimization.assortmentErrNorm`)**:
   $\ell_1$ and $\ell_\infty$ residual norms over observed product-assortment pairs
   `(m, i)` with `i ∈ past m`, establishing nonnegativity, subadditivity, absolute homogeneity,
   continuity, and zero-norm characterization.
2. **Assortment covers and dominance closure (`Optimization.assortmentCover`,
   `Optimization.IsRevenueOrdered`, `Optimization.IsDominanceClosedAssortment`,
   `Optimization.dominanceClosure`)**: historical coverage sets $\mathcal{M}_i$, revenue-ordered
   assortments, dominance-closed assortments relative to historical offerings, and the closure
   operator turning any assortment into a dominance-closed superset.
3. **Data-driven ambiguity sets and robust objectives (`Optimization.rankingAmbiguitySet`,
   `Optimization.worstCaseAssortmentRevenue`, `Optimization.bestCaseAssortmentRevenue`,
   `Optimization.maxRobustAssortmentValue`, `Optimization.IsStrictlyImprovingAssortment`)**:
   non-parametric ranking-mixture ambiguity sets within error tolerance $\eta$, convexity,
   closedness, compactness, attainment of worst-case and best-case expected revenues, and the
   exact zero-tolerance characterization of strictly improving assortments.
4. **Non-vacuity and separation witnesses on `Fin 2`**: explicit two-assortment instance
   separating `IsDominanceClosedAssortment` from `IsRevenueOrdered` while inhabiting the
   zero-tolerance ambiguity set under both norms.

## Main declarations

* `Optimization.ErrNormKind`, `Optimization.activePastPairs`, `Optimization.assortmentErrNorm`
* `Optimization.assortmentCover`, `Optimization.IsRevenueOrdered`,
  `Optimization.IsDominanceClosedAssortment`, `Optimization.dominanceClosure`,
  `Optimization.isDominanceClosedAssortment_dominanceClosure`
* `Optimization.rankingAmbiguitySet`, `Optimization.mem_rankingAmbiguitySet_iff_norm_sub_le`,
  `Optimization.rankingAmbiguitySet_zero_iff`, `Optimization.convex_rankingAmbiguitySet`,
  `Optimization.isClosed_rankingAmbiguitySet`, `Optimization.isCompact_rankingAmbiguitySet`
* `Optimization.worstCaseAssortmentRevenue`, `Optimization.bestCaseAssortmentRevenue`,
  `Optimization.maxRobustAssortmentValue`, `Optimization.IsStrictlyImprovingAssortment`,
  `Optimization.isStrictlyImprovingAssortment_iff_of_eta_zero`,
  `Optimization.exists_isStrictlyImprovingAssortment_iff_of_eta_zero`
* `Optimization.assortmentOptimization_fin2_witness`
-/

@[expose] public section

open scoped BigOperators

namespace Optimization

open ProbabilityTheory

/-! ### 1. Historical Error Norms on Active Assortment Pairs -/

section ErrorNorm

/-- Norm selection (`ℓ₁` sum of absolute errors or `ℓ∞` maximum absolute error) used to measure
residuals over historical product-assortment pairs. -/
inductive ErrNormKind : Type
  | l1
  | lInf
  deriving DecidableEq, Repr

variable {α ι : Type*} [Fintype ι]

/-- Finite set of active product-assortment pairs `(m, i)` where alternative `i` belongs to past
assortment `past m`. -/
def activePastPairs (past : ι → Finset α) : Finset (ι × α) :=
  (Finset.univ.sigma past).map (Equiv.sigmaEquivProd ι α).toEmbedding

/-- Definitional unfolding of `Optimization.activePastPairs`. -/
theorem activePastPairs_def (past : ι → Finset α) :
    activePastPairs past = (Finset.univ.sigma past).map (Equiv.sigmaEquivProd ι α).toEmbedding :=
  rfl

/-- Membership characterization for `Optimization.activePastPairs`. -/
@[simp, grind =]
theorem mem_activePastPairs {past : ι → Finset α} {p : ι × α} :
    p ∈ activePastPairs past ↔ p.2 ∈ past p.1 := by
  rw [activePastPairs_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨m, i⟩, hmi, rfl⟩
    simpa using Finset.mem_sigma.mp hmi |>.2
  · intro hp
    exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ p.1, hp⟩, rfl⟩

/-- Residual error norm (`ℓ₁` or `ℓ∞`) of `eps : ι → α → ℝ` restricted to the observed pairs
`activePastPairs past`. -/
def assortmentErrNorm (normKind : ErrNormKind) (past : ι → Finset α)
    (eps : ι → α → ℝ) : ℝ :=
  match normKind with
  | .l1 => ∑ p ∈ activePastPairs past, |eps p.1 p.2|
  | .lInf =>
    if h : (activePastPairs past).Nonempty then
      (activePastPairs past).sup' h fun p ↦ |eps p.1 p.2|
    else 0

/-- Definitional unfolding of `Optimization.assortmentErrNorm`. -/
theorem assortmentErrNorm_def (normKind : ErrNormKind) (past : ι → Finset α)
    (eps : ι → α → ℝ) :
    assortmentErrNorm normKind past eps =
      match normKind with
      | .l1 => ∑ p ∈ activePastPairs past, |eps p.1 p.2|
      | .lInf =>
        if h : (activePastPairs past).Nonempty then
          (activePastPairs past).sup' h fun p ↦ |eps p.1 p.2|
        else 0 :=
  rfl

/-- Evaluation of `Optimization.assortmentErrNorm` under the `ℓ₁` norm. -/
@[simp]
theorem assortmentErrNorm_l1 (past : ι → Finset α) (eps : ι → α → ℝ) :
    assortmentErrNorm .l1 past eps = ∑ p ∈ activePastPairs past, |eps p.1 p.2| :=
  rfl

/-- Evaluation of `Optimization.assortmentErrNorm` under the `ℓ∞` norm. -/
@[simp]
theorem assortmentErrNorm_lInf (past : ι → Finset α) (eps : ι → α → ℝ) :
    assortmentErrNorm .lInf past eps =
      if h : (activePastPairs past).Nonempty then
        (activePastPairs past).sup' h fun p ↦ |eps p.1 p.2|
      else 0 :=
  rfl

/-- Nested-sum evaluation of the `ℓ₁` residual norm over past assortments and products. -/
theorem assortmentErrNorm_l1_eq_sum_sum (past : ι → Finset α) (eps : ι → α → ℝ) :
    assortmentErrNorm .l1 past eps = ∑ m : ι, ∑ i ∈ past m, |eps m i| := by
  rw [assortmentErrNorm_l1, activePastPairs_def, Finset.sum_map, Finset.sum_sigma']
  rfl

/-- Congruence of `Optimization.assortmentErrNorm` under pointwise equality on active pairs. -/
theorem assortmentErrNorm_congr (normKind : ErrNormKind) (past : ι → Finset α)
    {eps₁ eps₂ : ι → α → ℝ} (h : ∀ m : ι, ∀ i ∈ past m, eps₁ m i = eps₂ m i) :
    assortmentErrNorm normKind past eps₁ = assortmentErrNorm normKind past eps₂ := by
  have hpair : ∀ p ∈ activePastPairs past, |eps₁ p.1 p.2| = |eps₂ p.1 p.2| := fun p hp ↦ by
    rw [h p.1 p.2 (mem_activePastPairs.mp hp)]
  cases normKind with
  | l1 =>
    simp only [assortmentErrNorm_l1]
    exact Finset.sum_congr rfl hpair
  | lInf =>
    simp only [assortmentErrNorm_lInf]
    split_ifs with hne
    · exact Finset.sup'_congr hne rfl hpair
    · rfl

/-- `Optimization.assortmentErrNorm` is always nonnegative. -/
theorem assortmentErrNorm_nonneg (normKind : ErrNormKind) (past : ι → Finset α)
    (eps : ι → α → ℝ) :
    0 ≤ assortmentErrNorm normKind past eps := by
  cases normKind with
  | l1 =>
    simp only [assortmentErrNorm_l1]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  | lInf =>
    simp only [assortmentErrNorm_lInf]
    split_ifs with hne
    · obtain ⟨p, hp⟩ := hne
      exact (abs_nonneg _).trans (Finset.le_sup' (fun p ↦ |eps p.1 p.2|) hp)
    · exact le_rfl

/-- `Optimization.assortmentErrNorm` vanishes at `0`. -/
@[simp]
theorem assortmentErrNorm_zero (normKind : ErrNormKind) (past : ι → Finset α) :
    assortmentErrNorm normKind past 0 = 0 := by
  cases normKind with
  | l1 => simp
  | lInf =>
    simp only [assortmentErrNorm_lInf]
    split_ifs with hne
    · refine le_antisymm (Finset.sup'_le hne _ fun _ _ ↦ by simp) ?_
      obtain ⟨p, hp⟩ := hne
      exact (abs_nonneg _).trans (Finset.le_sup' (fun q : ι × α ↦ |(0 : ι → α → ℝ) q.1 q.2|) hp)
    · rfl

/-- Triangle inequality for `Optimization.assortmentErrNorm`. -/
theorem assortmentErrNorm_add_le (normKind : ErrNormKind) (past : ι → Finset α)
    (eps₁ eps₂ : ι → α → ℝ) :
    assortmentErrNorm normKind past (eps₁ + eps₂) ≤
      assortmentErrNorm normKind past eps₁ + assortmentErrNorm normKind past eps₂ := by
  cases normKind with
  | l1 =>
    simp only [assortmentErrNorm_l1, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ ↦ abs_add_le _ _
  | lInf =>
    simp only [assortmentErrNorm_lInf]
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun p hp ↦ ?_
      have h1 : |eps₁ p.1 p.2| ≤ (activePastPairs past).sup' hne fun q ↦ |eps₁ q.1 q.2| :=
        Finset.le_sup' (fun q ↦ |eps₁ q.1 q.2|) hp
      have h2 : |eps₂ p.1 p.2| ≤ (activePastPairs past).sup' hne fun q ↦ |eps₂ q.1 q.2| :=
        Finset.le_sup' (fun q ↦ |eps₂ q.1 q.2|) hp
      exact (abs_add_le (eps₁ p.1 p.2) (eps₂ p.1 p.2)).trans (add_le_add h1 h2)
    · norm_num

/-- Absolute homogeneity of `Optimization.assortmentErrNorm`. -/
theorem assortmentErrNorm_smul (normKind : ErrNormKind) (past : ι → Finset α)
    (c : ℝ) (eps : ι → α → ℝ) :
    assortmentErrNorm normKind past (c • eps) =
      |c| * assortmentErrNorm normKind past eps := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  cases normKind with
  | l1 =>
    simp only [assortmentErrNorm_l1, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
  | lInf =>
    simp only [assortmentErrNorm_lInf, Pi.smul_apply, smul_eq_mul, abs_mul]
    split_ifs with hne
    · refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hne _ fun p hp ↦ ?_
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun q ↦ |eps q.1 q.2|) hp) (abs_nonneg c)
      · have hcpos : 0 < |c| := abs_pos.mpr hc
        rw [← le_div_iff₀' hcpos]
        refine Finset.sup'_le hne _ fun p hp ↦ ?_
        rw [le_div_iff₀' hcpos]
        exact Finset.le_sup' (fun q ↦ |c| * |eps q.1 q.2|) hp
    · simp

/-- Zero-norm characterization: `assortmentErrNorm normKind past eps ≤ 0` holds if and only if
`eps m i = 0` for every observed pair `i ∈ past m`. -/
theorem assortmentErrNorm_le_zero_iff (normKind : ErrNormKind) (past : ι → Finset α)
    (eps : ι → α → ℝ) :
    assortmentErrNorm normKind past eps ≤ 0 ↔ ∀ m : ι, ∀ i ∈ past m, eps m i = 0 := by
  constructor
  · intro h m i hi
    have hmem : (m, i) ∈ activePastPairs past := mem_activePastPairs.mpr hi
    cases normKind with
    | l1 =>
      rw [assortmentErrNorm_l1] at h
      have hle : |eps m i| ≤ ∑ p ∈ activePastPairs past, |eps p.1 p.2| :=
        Finset.single_le_sum (f := fun p : ι × α ↦ |eps p.1 p.2|)
          (fun _ _ ↦ abs_nonneg _) hmem
      exact abs_nonpos_iff.mp (hle.trans h)
    | lInf =>
      rw [assortmentErrNorm_lInf] at h
      split_ifs at h with hne
      · have hle : |eps m i| ≤ (activePastPairs past).sup' hne fun p ↦ |eps p.1 p.2| :=
          Finset.le_sup' (fun p ↦ |eps p.1 p.2|) hmem
        exact abs_nonpos_iff.mp (hle.trans h)
      · exact absurd ⟨(m, i), hmem⟩ hne
  · intro hzero
    have heq : assortmentErrNorm normKind past eps = assortmentErrNorm normKind past 0 :=
      assortmentErrNorm_congr normKind past fun m i hi ↦ hzero m i hi
    rw [heq, assortmentErrNorm_zero]

private lemma continuous_finset_sup' {β γ : Type*} [TopologicalSpace β]
    (s : Finset γ) (hs : s.Nonempty) (f : γ → β → ℝ) (hf : ∀ c ∈ s, Continuous (f c)) :
    Continuous fun x ↦ s.sup' hs (f · x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · have hsingle : (fun x ↦ Finset.sup' (insert a ∅) hs fun c ↦ f c x) = f a := by
        ext x; simp
      rw [hsingle]
      exact hf a (Finset.mem_singleton_self a)
    · have hsup : (fun x ↦ Finset.sup' (insert a t) hs fun c ↦ f c x) =
          fun x ↦ max (f a x) (Finset.sup' t ht fun c ↦ f c x) := by
        ext x
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le hs (fun y ↦ f y x) fun c hc ↦ ?_
          rcases Finset.mem_insert.mp hc with rfl | hct
          · exact le_max_left _ _
          · exact le_max_of_le_right (Finset.le_sup' (fun y ↦ f y x) hct)
        · refine max_le ?_ ?_
          · exact Finset.le_sup' (fun y ↦ f y x) (Finset.mem_insert_self a t)
          · exact Finset.sup'_le ht (fun y ↦ f y x) fun c hc ↦
              Finset.le_sup' (fun y ↦ f y x) (Finset.mem_insert_of_mem hc)
      rw [hsup]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

/-- Continuity of `assortmentErrNorm` as a function of `eps : ι → α → ℝ`. -/
theorem continuous_assortmentErrNorm (normKind : ErrNormKind) (past : ι → Finset α) :
    Continuous (fun eps : ι → α → ℝ ↦ assortmentErrNorm normKind past eps) := by
  cases normKind with
  | l1 =>
    simp only [assortmentErrNorm_l1]
    fun_prop
  | lInf =>
    simp only [assortmentErrNorm_lInf]
    split_ifs with hne
    · exact continuous_finset_sup' (activePastPairs past) hne _ fun p _ ↦
        continuous_abs.comp ((continuous_apply p.2).comp (continuous_apply p.1))
    · exact continuous_const

end ErrorNorm

/-! ### 2. Assortment Covers and Dominance-Closed Assortments -/

section DominanceClosure

variable {α ι : Type*}

/-- Set of historical assortment indices `m : ι` that offered product `i`. -/
def assortmentCover [DecidableEq α] [Fintype ι] (past : ι → Finset α) (i : α) : Finset ι :=
  Finset.univ.filter fun m ↦ i ∈ past m

/-- Definitional unfolding of `Optimization.assortmentCover`. -/
theorem assortmentCover_def [DecidableEq α] [Fintype ι] (past : ι → Finset α) (i : α) :
    assortmentCover past i = Finset.univ.filter fun m ↦ i ∈ past m :=
  rfl

/-- Membership characterization for `Optimization.assortmentCover`. -/
@[simp, grind =]
theorem mem_assortmentCover [DecidableEq α] [Fintype ι] {past : ι → Finset α} {i : α}
    {m : ι} :
    m ∈ assortmentCover past i ↔ i ∈ past m := by
  simp [assortmentCover_def]

/-- Revenue-ordered assortment predicate: offering `i'` forces offering every strictly more
profitable product `i` with `r i' < r i`. -/
def IsRevenueOrdered (r : α → ℝ) (S : Finset α) : Prop :=
  ∀ ⦃i' i : α⦄, i' ∈ S → r i' < r i → i ∈ S

/-- Definitional unfolding of `Optimization.IsRevenueOrdered`. -/
theorem isRevenueOrdered_def (r : α → ℝ) (S : Finset α) :
    IsRevenueOrdered r S = ∀ ⦃i' i : α⦄, i' ∈ S → r i' < r i → i ∈ S :=
  rfl

/-- Membership characterization for `Optimization.IsRevenueOrdered`. -/
@[simp, grind =]
theorem isRevenueOrdered_iff {r : α → ℝ} {S : Finset α} :
    IsRevenueOrdered r S ↔ ∀ ⦃i' i : α⦄, i' ∈ S → r i' < r i → i ∈ S :=
  Iff.rfl

/-- Dominance-closed assortment predicate relative to historical offerings `(past m)_{m : ι}`:
if `i' ∈ S`, `r i' < r i`, and `assortmentCover past i' ⊆ assortmentCover past i`, then `i ∈ S`. -/
def IsDominanceClosedAssortment [DecidableEq α] [Fintype ι] (r : α → ℝ)
    (past : ι → Finset α) (S : Finset α) : Prop :=
  ∀ ⦃i' i : α⦄,
    i' ∈ S → r i' < r i → assortmentCover past i' ⊆ assortmentCover past i → i ∈ S

/-- Definitional unfolding of `Optimization.IsDominanceClosedAssortment`. -/
theorem isDominanceClosedAssortment_def [DecidableEq α] [Fintype ι] (r : α → ℝ)
    (past : ι → Finset α) (S : Finset α) :
    IsDominanceClosedAssortment r past S =
      ∀ ⦃i' i : α⦄,
        i' ∈ S → r i' < r i → assortmentCover past i' ⊆ assortmentCover past i → i ∈ S :=
  rfl

/-- Membership characterization for `Optimization.IsDominanceClosedAssortment`. -/
@[simp, grind =]
theorem isDominanceClosedAssortment_iff [DecidableEq α] [Fintype ι] {r : α → ℝ}
    {past : ι → Finset α} {S : Finset α} :
    IsDominanceClosedAssortment r past S ↔
      ∀ ⦃i' i : α⦄,
        i' ∈ S → r i' < r i → assortmentCover past i' ⊆ assortmentCover past i → i ∈ S :=
  Iff.rfl

/-- Every revenue-ordered assortment is dominance-closed relative to any historical assortment
family. -/
theorem IsRevenueOrdered.isDominanceClosedAssortment [DecidableEq α] [Fintype ι]
    {r : α → ℝ} {S : Finset α} (h : IsRevenueOrdered r S) (past : ι → Finset α) :
    IsDominanceClosedAssortment r past S :=
  fun _ _ hi' hlt _ ↦ h hi' hlt

/-- Every previously offered assortment `past m` is dominance-closed relative to `past`. -/
theorem isDominanceClosedAssortment_past [DecidableEq α] [Fintype ι] (r : α → ℝ)
    (past : ι → Finset α) (m : ι) :
    IsDominanceClosedAssortment r past (past m) := by
  intro i' i hi' _ hsub
  exact mem_assortmentCover.mp (hsub (mem_assortmentCover.mpr hi'))

/-- Dominance closure of an assortment `S`, adjoining every `i : α` dominating some `i' ∈ S` in
both revenue (`r i' < r i`) and historical coverage (`assortmentCover past i' ⊆ assortmentCover
past i`). -/
noncomputable def dominanceClosure [Fintype α] [DecidableEq α] [Fintype ι] (r : α → ℝ)
    (past : ι → Finset α) (S : Finset α) : Finset α :=
  S ∪ @Finset.filter α (fun i ↦
    ∃ i' ∈ S, r i' < r i ∧ assortmentCover past i' ⊆ assortmentCover past i)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Optimization.dominanceClosure`. -/
theorem dominanceClosure_def [Fintype α] [DecidableEq α] [Fintype ι] (r : α → ℝ)
    (past : ι → Finset α) (S : Finset α) :
    dominanceClosure r past S =
      S ∪ @Finset.filter α (fun i ↦
        ∃ i' ∈ S, r i' < r i ∧ assortmentCover past i' ⊆ assortmentCover past i)
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `Optimization.dominanceClosure`. -/
@[simp, grind =]
theorem mem_dominanceClosure [Fintype α] [DecidableEq α] [Fintype ι] {r : α → ℝ}
    {past : ι → Finset α} {S : Finset α} {i : α} :
    i ∈ dominanceClosure r past S ↔
      i ∈ S ∨ ∃ i' ∈ S, r i' < r i ∧ assortmentCover past i' ⊆ assortmentCover past i := by
  rw [dominanceClosure_def]
  simp

/-- Every assortment `S` is a subset of `dominanceClosure r past S`. -/
theorem subset_dominanceClosure [Fintype α] [DecidableEq α] [Fintype ι] (r : α → ℝ)
    (past : ι → Finset α) (S : Finset α) :
    S ⊆ dominanceClosure r past S :=
  fun _ hi ↦ mem_dominanceClosure.mpr (Or.inl hi)

/-- `dominanceClosure r past S` is always a dominance-closed assortment. -/
theorem isDominanceClosedAssortment_dominanceClosure [Fintype α] [DecidableEq α] [Fintype ι]
    (r : α → ℝ) (past : ι → Finset α) (S : Finset α) :
    IsDominanceClosedAssortment r past (dominanceClosure r past S) := by
  intro i' i hi' hlt hsub
  rcases mem_dominanceClosure.mp hi' with hi'S | ⟨i₀, hi₀S, hlt₀, hsub₀⟩
  · exact mem_dominanceClosure.mpr (Or.inr ⟨i', hi'S, hlt, hsub⟩)
  · exact mem_dominanceClosure.mpr (Or.inr ⟨i₀, hi₀S, hlt₀.trans hlt, hsub₀.trans hsub⟩)

/-- An assortment `S` equals its dominance closure if and only if `S` is dominance-closed. -/
theorem dominanceClosure_eq_self_iff [Fintype α] [DecidableEq α] [Fintype ι] (r : α → ℝ)
    (past : ι → Finset α) (S : Finset α) :
    dominanceClosure r past S = S ↔ IsDominanceClosedAssortment r past S := by
  constructor
  · intro heq
    simpa [heq] using isDominanceClosedAssortment_dominanceClosure r past S
  · intro hdc
    refine Finset.Subset.antisymm (fun i hi ↦ ?_) (subset_dominanceClosure r past S)
    rcases mem_dominanceClosure.mp hi with hiS | ⟨i', hi'S, hlt, hsub⟩
    · exact hiS
    · exact hdc hi'S hlt hsub

end DominanceClosure

/-! ### 3. Ranking Ambiguity Set and Robust Assortment Objectives -/

section StrictlyImprovingDef

variable {α ι : Type*} [Fintype α] [LinearOrder α]

/-- Strictly improving assortment property: for every model `lam ∈ U`, offering `S` yields
expected revenue strictly exceeding every historical assortment `past m`. -/
def IsStrictlyImprovingAssortment (r : α → ℝ) (past : ι → Finset α)
    (U : Set (Equiv.Perm α → ℝ)) (S : Finset α) : Prop :=
  ∀ lam ∈ U, ∀ m : ι, rankingExpectedRevenue r lam (past m) < rankingExpectedRevenue r lam S

/-- Definitional unfolding of `Optimization.IsStrictlyImprovingAssortment`. -/
theorem isStrictlyImprovingAssortment_def (r : α → ℝ) (past : ι → Finset α)
    (U : Set (Equiv.Perm α → ℝ)) (S : Finset α) :
    IsStrictlyImprovingAssortment r past U S =
      ∀ lam ∈ U, ∀ m : ι, rankingExpectedRevenue r lam (past m) < rankingExpectedRevenue r lam S :=
  rfl

/-- Characterization of `Optimization.IsStrictlyImprovingAssortment`. -/
@[simp, grind =]
theorem isStrictlyImprovingAssortment_iff {r : α → ℝ} {past : ι → Finset α}
    {U : Set (Equiv.Perm α → ℝ)} {S : Finset α} :
    IsStrictlyImprovingAssortment r past U S ↔
      ∀ lam ∈ U, ∀ m : ι, rankingExpectedRevenue r lam (past m) < rankingExpectedRevenue r lam S :=
  Iff.rfl

/-- Reformulation of `Optimization.IsStrictlyImprovingAssortment` via `Finset.sup'` when `ι` is
finite and nonempty. -/
theorem isStrictlyImprovingAssortment_iff_sup' [Fintype ι] [Nonempty ι] {r : α → ℝ}
    {past : ι → Finset α} {U : Set (Equiv.Perm α → ℝ)} {S : Finset α} :
    IsStrictlyImprovingAssortment r past U S ↔
      ∀ lam ∈ U, Finset.univ.sup' Finset.univ_nonempty
        (fun m ↦ rankingExpectedRevenue r lam (past m)) < rankingExpectedRevenue r lam S := by
  simp [isStrictlyImprovingAssortment_iff, Finset.sup'_lt_iff]

end StrictlyImprovingDef

section AmbiguitySetAndObjectives

variable {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]

/-- Data-driven ambiguity set $\mathcal{U}$ of probability distributions `lam` over
`Equiv.Perm α` consistent with historical sales data `(past, v)` within `normKind` error
tolerance `eta`. -/
def rankingAmbiguitySet (past : ι → Finset α) (v : ι → α → ℝ) (normKind : ErrNormKind)
    (eta : ℝ) : Set (Equiv.Perm α → ℝ) :=
  {lam | IsProbDist lam ∧ ∃ eps : ι → α → ℝ,
    assortmentErrNorm normKind past eps ≤ eta ∧
      ∀ m : ι, ∀ i ∈ past m, rankingChoiceProb lam (past m) i - v m i = eps m i}

/-- Definitional unfolding of `Optimization.rankingAmbiguitySet`. -/
theorem rankingAmbiguitySet_def (past : ι → Finset α) (v : ι → α → ℝ) (normKind : ErrNormKind)
    (eta : ℝ) :
    rankingAmbiguitySet past v normKind eta =
      {lam | IsProbDist lam ∧ ∃ eps : ι → α → ℝ,
        assortmentErrNorm normKind past eps ≤ eta ∧
          ∀ m : ι, ∀ i ∈ past m, rankingChoiceProb lam (past m) i - v m i = eps m i} :=
  rfl

/-- Membership characterization for `Optimization.rankingAmbiguitySet`. -/
@[simp, grind =]
theorem mem_rankingAmbiguitySet {past : ι → Finset α} {v : ι → α → ℝ} {normKind : ErrNormKind}
    {eta : ℝ} {lam : Equiv.Perm α → ℝ} :
    lam ∈ rankingAmbiguitySet past v normKind eta ↔
      IsProbDist lam ∧ ∃ eps : ι → α → ℝ,
        assortmentErrNorm normKind past eps ≤ eta ∧
          ∀ m : ι, ∀ i ∈ past m, rankingChoiceProb lam (past m) i - v m i = eps m i :=
  Iff.rfl

/-- Residual-free characterization of `Optimization.rankingAmbiguitySet`: `lam` belongs to the
ambiguity set if and only if `IsProbDist lam` and the active-pair error norm of
`rankingChoiceProb lam (past m) i - v m i` is at most `eta`. -/
theorem mem_rankingAmbiguitySet_iff_norm_sub_le {past : ι → Finset α} {v : ι → α → ℝ}
    {normKind : ErrNormKind} {eta : ℝ} {lam : Equiv.Perm α → ℝ} :
    lam ∈ rankingAmbiguitySet past v normKind eta ↔
      IsProbDist lam ∧
        assortmentErrNorm normKind past
          (fun m i ↦ rankingChoiceProb lam (past m) i - v m i) ≤ eta := by
  rw [mem_rankingAmbiguitySet]
  constructor
  · rintro ⟨hlam, eps, heps, hmatch⟩
    refine ⟨hlam, ?_⟩
    rwa [assortmentErrNorm_congr normKind past hmatch]
  · rintro ⟨hlam, hnorm⟩
    exact ⟨hlam, fun m i ↦ rankingChoiceProb lam (past m) i - v m i, hnorm, fun _ _ _ ↦ rfl⟩

/-- At error tolerance `eta = 0`, `rankingAmbiguitySet` consists exactly of ranking probability
distributions matching `v` identically on every observed pair `i ∈ past m`. -/
theorem rankingAmbiguitySet_zero_iff (past : ι → Finset α) (v : ι → α → ℝ)
    (normKind : ErrNormKind) (lam : Equiv.Perm α → ℝ) :
    lam ∈ rankingAmbiguitySet past v normKind 0 ↔
      IsProbDist lam ∧ ∀ m : ι, ∀ i ∈ past m, rankingChoiceProb lam (past m) i = v m i := by
  rw [mem_rankingAmbiguitySet_iff_norm_sub_le, assortmentErrNorm_le_zero_iff]
  refine and_congr_right fun _ ↦ ?_
  simp [sub_eq_zero]

/-- Monotonicity of `Optimization.rankingAmbiguitySet` with respect to tolerance `eta`. -/
theorem rankingAmbiguitySet_mono_eta (past : ι → Finset α) (v : ι → α → ℝ)
    (normKind : ErrNormKind) {eta₁ eta₂ : ℝ} (h : eta₁ ≤ eta₂) :
    rankingAmbiguitySet past v normKind eta₁ ⊆ rankingAmbiguitySet past v normKind eta₂ := by
  intro lam hlam
  rw [mem_rankingAmbiguitySet_iff_norm_sub_le] at hlam ⊢
  exact ⟨hlam.1, hlam.2.trans h⟩

private lemma rankingChoiceProb_smul_add (a b : ℝ) (lam₁ lam₂ : Equiv.Perm α → ℝ)
    (S : Finset α) (i : α) :
    rankingChoiceProb (a • lam₁ + b • lam₂) S i =
      a * rankingChoiceProb lam₁ S i + b * rankingChoiceProb lam₂ S i := by
  simp only [rankingChoiceProb_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- `Optimization.rankingAmbiguitySet` is convex. -/
theorem convex_rankingAmbiguitySet (past : ι → Finset α) (v : ι → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) :
    Convex ℝ (rankingAmbiguitySet past v normKind eta) := by
  intro lam₁ h₁ lam₂ h₂ a b ha hb hab
  rw [mem_rankingAmbiguitySet_iff_norm_sub_le] at h₁ h₂ ⊢
  refine ⟨?_, ?_⟩
  · rw [isProbDist_iff]
    refine ⟨fun σ ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (h₁.1.nonneg σ)) (mul_nonneg hb (h₂.1.nonneg σ))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h₁.1.sum_eq_one, h₂.1.sum_eq_one]
      linarith
  · let eps₁ : ι → α → ℝ := fun m i ↦ rankingChoiceProb lam₁ (past m) i - v m i
    let eps₂ : ι → α → ℝ := fun m i ↦ rankingChoiceProb lam₂ (past m) i - v m i
    have hcongr :
        assortmentErrNorm normKind past
          (fun m i ↦ rankingChoiceProb (a • lam₁ + b • lam₂) (past m) i - v m i) =
        assortmentErrNorm normKind past (a • eps₁ + b • eps₂) := by
      refine assortmentErrNorm_congr normKind past fun m i _ ↦ ?_
      simp only [eps₁, eps₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        rankingChoiceProb_smul_add]
      linear_combination (v m i) * hab
    rw [hcongr]
    calc assortmentErrNorm normKind past (a • eps₁ + b • eps₂)
        ≤ assortmentErrNorm normKind past (a • eps₁) +
            assortmentErrNorm normKind past (b • eps₂) :=
          assortmentErrNorm_add_le normKind past _ _
      _ = |a| * assortmentErrNorm normKind past eps₁ +
            |b| * assortmentErrNorm normKind past eps₂ := by
          rw [assortmentErrNorm_smul, assortmentErrNorm_smul]
      _ = a * assortmentErrNorm normKind past eps₁ +
            b * assortmentErrNorm normKind past eps₂ := by
          rw [abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * eta + b * eta :=
          add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha) (mul_le_mul_of_nonneg_left h₂.2 hb)
      _ = eta := by linear_combination eta * hab

/-- `Optimization.rankingAmbiguitySet` is closed in `Equiv.Perm α → ℝ`. -/
theorem isClosed_rankingAmbiguitySet (past : ι → Finset α) (v : ι → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) :
    IsClosed (rankingAmbiguitySet past v normKind eta) := by
  have heq : rankingAmbiguitySet past v normKind eta =
      ((⋂ σ : Equiv.Perm α, {lam : Equiv.Perm α → ℝ | 0 ≤ lam σ}) ∩
        {lam : Equiv.Perm α → ℝ | ∑ σ : Equiv.Perm α, lam σ = 1}) ∩
      {lam : Equiv.Perm α → ℝ | assortmentErrNorm normKind past
        (fun m i ↦ rankingChoiceProb lam (past m) i - v m i) ≤ eta} := by
    ext lam
    simp only [mem_rankingAmbiguitySet_iff_norm_sub_le, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, isProbDist_iff]
  rw [heq]
  have hsum : Continuous fun lam : Equiv.Perm α → ℝ ↦ ∑ σ : Equiv.Perm α, lam σ := by
    fun_prop
  refine ((isClosed_iInter fun σ ↦ isClosed_le continuous_const (continuous_apply σ)).inter
    (isClosed_eq hsum continuous_const)).inter ?_
  have hcont : Continuous fun lam : Equiv.Perm α → ℝ ↦
      assortmentErrNorm normKind past (fun m i ↦ rankingChoiceProb lam (past m) i - v m i) :=
    (continuous_assortmentErrNorm normKind past).comp <|
      continuous_pi fun m ↦ continuous_pi fun i ↦
        (continuous_rankingChoiceProb (past m) i).sub continuous_const
  exact isClosed_le hcont continuous_const

/-- `Optimization.rankingAmbiguitySet` is compact in `Equiv.Perm α → ℝ`. -/
theorem isCompact_rankingAmbiguitySet (past : ι → Finset α) (v : ι → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) :
    IsCompact (rankingAmbiguitySet past v normKind eta) := by
  have hbox : IsCompact (Set.univ.pi fun _ : Equiv.Perm α ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_rankingAmbiguitySet past v normKind eta) ?_
  intro lam hlam σ _
  exact ((mem_rankingAmbiguitySet_iff_norm_sub_le.mp hlam).1.mem_Icc σ)

/-- Worst-case expected revenue $\min_{\lambda \in \mathcal{U}} \mathscr{R}^\lambda(S)$ of
assortment `S` over the ambiguity set `rankingAmbiguitySet past v normKind eta`. -/
noncomputable def worstCaseAssortmentRevenue (r : α → ℝ) (past : ι → Finset α)
    (v : ι → α → ℝ) (normKind : ErrNormKind) (eta : ℝ) (S : Finset α) : ℝ :=
  sInf ((fun lam ↦ rankingExpectedRevenue r lam S) '' rankingAmbiguitySet past v normKind eta)

/-- Definitional unfolding of `Optimization.worstCaseAssortmentRevenue`. -/
theorem worstCaseAssortmentRevenue_def (r : α → ℝ) (past : ι → Finset α) (v : ι → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) (S : Finset α) :
    worstCaseAssortmentRevenue r past v normKind eta S =
      sInf ((fun lam ↦ rankingExpectedRevenue r lam S) ''
        rankingAmbiguitySet past v normKind eta) :=
  rfl

/-- Best-case expected revenue $\max_{\lambda \in \mathcal{U}} \mathscr{R}^\lambda(S)$ of
assortment `S` over the ambiguity set `rankingAmbiguitySet past v normKind eta`. -/
noncomputable def bestCaseAssortmentRevenue (r : α → ℝ) (past : ι → Finset α)
    (v : ι → α → ℝ) (normKind : ErrNormKind) (eta : ℝ) (S : Finset α) : ℝ :=
  sSup ((fun lam ↦ rankingExpectedRevenue r lam S) '' rankingAmbiguitySet past v normKind eta)

/-- Definitional unfolding of `Optimization.bestCaseAssortmentRevenue`. -/
theorem bestCaseAssortmentRevenue_def (r : α → ℝ) (past : ι → Finset α) (v : ι → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) (S : Finset α) :
    bestCaseAssortmentRevenue r past v normKind eta S =
      sSup ((fun lam ↦ rankingExpectedRevenue r lam S) ''
        rankingAmbiguitySet past v normKind eta) :=
  rfl

/-- Compactness of the image of `rankingAmbiguitySet` under expected revenue. -/
theorem isCompact_rankingExpectedRevenue_image (r : α → ℝ) (past : ι → Finset α)
    (v : ι → α → ℝ) (normKind : ErrNormKind) (eta : ℝ) (S : Finset α) :
    IsCompact ((fun lam ↦ rankingExpectedRevenue r lam S) ''
      rankingAmbiguitySet past v normKind eta) :=
  (isCompact_rankingAmbiguitySet past v normKind eta).image
    (continuous_rankingExpectedRevenue r S)

/-- Every `lam ∈ rankingAmbiguitySet past v normKind eta` yields expected revenue at least
`worstCaseAssortmentRevenue`. -/
theorem worstCaseAssortmentRevenue_le_of_mem (r : α → ℝ) {past : ι → Finset α}
    {v : ι → α → ℝ} {normKind : ErrNormKind} {eta : ℝ} (S : Finset α)
    {lam : Equiv.Perm α → ℝ} (hlam : lam ∈ rankingAmbiguitySet past v normKind eta) :
    worstCaseAssortmentRevenue r past v normKind eta S ≤ rankingExpectedRevenue r lam S :=
  csInf_le (isCompact_rankingExpectedRevenue_image r past v normKind eta S).bddBelow
    ⟨lam, hlam, rfl⟩

/-- Lower-bound characterization of `worstCaseAssortmentRevenue` whenever the ambiguity set is
nonempty. -/
theorem le_worstCaseAssortmentRevenue_iff (r : α → ℝ) {past : ι → Finset α} {v : ι → α → ℝ}
    {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) (S : Finset α) (c : ℝ) :
    c ≤ worstCaseAssortmentRevenue r past v normKind eta S ↔
      ∀ lam ∈ rankingAmbiguitySet past v normKind eta, c ≤ rankingExpectedRevenue r lam S := by
  rw [worstCaseAssortmentRevenue_def, le_csInf_iff
    (isCompact_rankingExpectedRevenue_image r past v normKind eta S).bddBelow (hU.image _)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Attainment of `worstCaseAssortmentRevenue` by a distribution inside `rankingAmbiguitySet`
whenever the ambiguity set is nonempty. -/
theorem exists_mem_rankingAmbiguitySet_eq_worstCaseAssortmentRevenue (r : α → ℝ)
    {past : ι → Finset α} {v : ι → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) (S : Finset α) :
    ∃ lam ∈ rankingAmbiguitySet past v normKind eta,
      rankingExpectedRevenue r lam S = worstCaseAssortmentRevenue r past v normKind eta S := by
  have hc := isCompact_rankingExpectedRevenue_image r past v normKind eta S
  have hmem : worstCaseAssortmentRevenue r past v normKind eta S ∈
      (fun lam ↦ rankingExpectedRevenue r lam S) '' rankingAmbiguitySet past v normKind eta :=
    hc.isClosed.csInf_mem (hU.image _) hc.bddBelow
  rcases hmem with ⟨lam, hlam, heq⟩
  exact ⟨lam, hlam, heq⟩

/-- Every `lam ∈ rankingAmbiguitySet past v normKind eta` yields expected revenue at most
`bestCaseAssortmentRevenue`. -/
theorem rankingExpectedRevenue_le_bestCaseAssortmentRevenue_of_mem (r : α → ℝ)
    {past : ι → Finset α} {v : ι → α → ℝ} {normKind : ErrNormKind} {eta : ℝ} (S : Finset α)
    {lam : Equiv.Perm α → ℝ} (hlam : lam ∈ rankingAmbiguitySet past v normKind eta) :
    rankingExpectedRevenue r lam S ≤ bestCaseAssortmentRevenue r past v normKind eta S :=
  le_csSup (isCompact_rankingExpectedRevenue_image r past v normKind eta S).bddAbove
    ⟨lam, hlam, rfl⟩

/-- Upper-bound characterization of `bestCaseAssortmentRevenue` whenever the ambiguity set is
nonempty. -/
theorem bestCaseAssortmentRevenue_le_iff (r : α → ℝ) {past : ι → Finset α} {v : ι → α → ℝ}
    {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) (S : Finset α) (c : ℝ) :
    bestCaseAssortmentRevenue r past v normKind eta S ≤ c ↔
      ∀ lam ∈ rankingAmbiguitySet past v normKind eta, rankingExpectedRevenue r lam S ≤ c := by
  rw [bestCaseAssortmentRevenue_def, csSup_le_iff
    (isCompact_rankingExpectedRevenue_image r past v normKind eta S).bddAbove (hU.image _)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Attainment of `bestCaseAssortmentRevenue` by a distribution inside `rankingAmbiguitySet`
whenever the ambiguity set is nonempty. -/
theorem exists_mem_rankingAmbiguitySet_eq_bestCaseAssortmentRevenue (r : α → ℝ)
    {past : ι → Finset α} {v : ι → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) (S : Finset α) :
    ∃ lam ∈ rankingAmbiguitySet past v normKind eta,
      rankingExpectedRevenue r lam S = bestCaseAssortmentRevenue r past v normKind eta S := by
  have hc := isCompact_rankingExpectedRevenue_image r past v normKind eta S
  have hmem : bestCaseAssortmentRevenue r past v normKind eta S ∈
      (fun lam ↦ rankingExpectedRevenue r lam S) '' rankingAmbiguitySet past v normKind eta :=
    hc.isClosed.csSup_mem (hU.image _) hc.bddAbove
  rcases hmem with ⟨lam, hlam, heq⟩
  exact ⟨lam, hlam, heq⟩

/-- Whenever `rankingAmbiguitySet` is nonempty, worst-case expected revenue is at most best-case
expected revenue. -/
theorem worstCaseAssortmentRevenue_le_bestCaseAssortmentRevenue (r : α → ℝ)
    {past : ι → Finset α} {v : ι → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) (S : Finset α) :
    worstCaseAssortmentRevenue r past v normKind eta S ≤
      bestCaseAssortmentRevenue r past v normKind eta S := by
  obtain ⟨lam, hlam, heq⟩ := exists_mem_rankingAmbiguitySet_eq_worstCaseAssortmentRevenue r hU S
  exact heq ▸ rankingExpectedRevenue_le_bestCaseAssortmentRevenue_of_mem r S hlam

/-- Optimal value $\max_{S \in \mathcal{A}} \min_{\lambda \in \mathcal{U}} \mathscr{R}^\lambda(S)$
of the robust assortment optimization problem over candidate assortments `assortments`, returning
`0` when `assortments` is empty. -/
noncomputable def maxRobustAssortmentValue (r : α → ℝ) (past : ι → Finset α)
    (v : ι → α → ℝ) (normKind : ErrNormKind) (eta : ℝ)
    (assortments : Finset (Finset α)) : ℝ :=
  if h : assortments.Nonempty then
    assortments.sup' h fun S ↦ worstCaseAssortmentRevenue r past v normKind eta S
  else 0

/-- Definitional unfolding of `Optimization.maxRobustAssortmentValue`. -/
theorem maxRobustAssortmentValue_def (r : α → ℝ) (past : ι → Finset α) (v : ι → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) (assortments : Finset (Finset α)) :
    maxRobustAssortmentValue r past v normKind eta assortments =
      if h : assortments.Nonempty then
        assortments.sup' h fun S ↦ worstCaseAssortmentRevenue r past v normKind eta S
      else 0 :=
  rfl

/-- Evaluation of `Optimization.maxRobustAssortmentValue` as `Finset.sup'` when `assortments` is
nonempty. -/
theorem maxRobustAssortmentValue_eq_sup' (r : α → ℝ) (past : ι → Finset α) (v : ι → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) {assortments : Finset (Finset α)}
    (h : assortments.Nonempty) :
    maxRobustAssortmentValue r past v normKind eta assortments =
      assortments.sup' h fun S ↦ worstCaseAssortmentRevenue r past v normKind eta S := by
  rw [maxRobustAssortmentValue_def]
  split_ifs
  rfl

/-- Upper bound for `worstCaseAssortmentRevenue r ... S` by `maxRobustAssortmentValue` when
`S ∈ assortments`. -/
theorem worstCaseAssortmentRevenue_le_maxRobustAssortmentValue (r : α → ℝ) (past : ι → Finset α)
    (v : ι → α → ℝ) (normKind : ErrNormKind) (eta : ℝ)
    {assortments : Finset (Finset α)} {S : Finset α} (hS : S ∈ assortments) :
    worstCaseAssortmentRevenue r past v normKind eta S ≤
      maxRobustAssortmentValue r past v normKind eta assortments := by
  rw [maxRobustAssortmentValue_eq_sup' r past v normKind eta ⟨S, hS⟩]
  exact Finset.le_sup' (fun T ↦ worstCaseAssortmentRevenue r past v normKind eta T) hS

/-- Upper-bound characterization of `maxRobustAssortmentValue` on nonempty `assortments`. -/
theorem maxRobustAssortmentValue_le_iff (r : α → ℝ) (past : ι → Finset α) (v : ι → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) {assortments : Finset (Finset α)}
    (h : assortments.Nonempty) (c : ℝ) :
    maxRobustAssortmentValue r past v normKind eta assortments ≤ c ↔
      ∀ S ∈ assortments, worstCaseAssortmentRevenue r past v normKind eta S ≤ c := by
  rw [maxRobustAssortmentValue_eq_sup' r past v normKind eta h, Finset.sup'_le_iff]

/-- Attainment of `maxRobustAssortmentValue` by some assortment `S ∈ assortments` whenever
`assortments` is nonempty. -/
theorem exists_mem_eq_maxRobustAssortmentValue (r : α → ℝ) (past : ι → Finset α)
    (v : ι → α → ℝ) (normKind : ErrNormKind) (eta : ℝ) {assortments : Finset (Finset α)}
    (h : assortments.Nonempty) :
    ∃ S ∈ assortments,
      worstCaseAssortmentRevenue r past v normKind eta S =
        maxRobustAssortmentValue r past v normKind eta assortments := by
  obtain ⟨S, hS, heq⟩ := Finset.exists_mem_eq_sup' h
    (fun T ↦ worstCaseAssortmentRevenue r past v normKind eta T)
  exact ⟨S, hS, heq.symm.trans (maxRobustAssortmentValue_eq_sup' r past v normKind eta h).symm⟩

/-- Under zero tolerance `eta = 0` and vanishing off-assortment historical frequencies `v m i = 0`
for `i ∉ past m`, every `lam ∈ rankingAmbiguitySet past v normKind 0` satisfies
`rankingExpectedRevenue r lam (past m) = dotProduct r (v m)`. -/
theorem rankingExpectedRevenue_past_eq_dotProduct_of_mem_rankingAmbiguitySet_zero (r : α → ℝ)
    {past : ι → Finset α} {v : ι → α → ℝ} (hv0 : ∀ m : ι, ∀ i : α, i ∉ past m → v m i = 0)
    {normKind : ErrNormKind} {lam : Equiv.Perm α → ℝ}
    (hlam : lam ∈ rankingAmbiguitySet past v normKind 0) (m : ι) :
    rankingExpectedRevenue r lam (past m) = dotProduct r (v m) := by
  rw [rankingAmbiguitySet_zero_iff] at hlam
  rw [rankingExpectedRevenue_eq_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ past m
  · rw [hlam.2 m i hi]
  · rw [rankingChoiceProb_eq_zero_of_notMem lam hi, hv0 m i hi]

/-- At `eta = 0` (with nonempty ambiguity set and `v m i = 0` off `past m`), `S` is strictly
improving if and only if its worst-case expected revenue strictly exceeds `dotProduct r (v m)` for
every `m : ι`. -/
theorem isStrictlyImprovingAssortment_iff_of_eta_zero (r : α → ℝ) {past : ι → Finset α}
    {v : ι → α → ℝ} (hv0 : ∀ m : ι, ∀ i : α, i ∉ past m → v m i = 0)
    {normKind : ErrNormKind} (hU : (rankingAmbiguitySet past v normKind 0).Nonempty)
    (S : Finset α) :
    IsStrictlyImprovingAssortment r past (rankingAmbiguitySet past v normKind 0) S ↔
      ∀ m : ι, dotProduct r (v m) < worstCaseAssortmentRevenue r past v normKind 0 S := by
  constructor
  · intro himp m
    obtain ⟨lam, hlam, heq⟩ := exists_mem_rankingAmbiguitySet_eq_worstCaseAssortmentRevenue r hU S
    rw [← heq,
      ← rankingExpectedRevenue_past_eq_dotProduct_of_mem_rankingAmbiguitySet_zero r hv0 hlam]
    exact himp lam hlam m
  · intro hlt lam hlam m
    rw [rankingExpectedRevenue_past_eq_dotProduct_of_mem_rankingAmbiguitySet_zero r hv0 hlam]
    exact (hlt m).trans_le (worstCaseAssortmentRevenue_le_of_mem r S hlam)

/-- At `eta = 0` with nonempty `ι`, `S` is strictly improving if and only if its worst-case
expected revenue strictly exceeds the highest historical expected revenue
`max_{m} rᵀ v_m`. -/
theorem isStrictlyImprovingAssortment_iff_sup'_lt_worstCase_of_eta_zero [Nonempty ι] (r : α → ℝ)
    {past : ι → Finset α} {v : ι → α → ℝ} (hv0 : ∀ m : ι, ∀ i : α, i ∉ past m → v m i = 0)
    {normKind : ErrNormKind} (hU : (rankingAmbiguitySet past v normKind 0).Nonempty)
    (S : Finset α) :
    IsStrictlyImprovingAssortment r past (rankingAmbiguitySet past v normKind 0) S ↔
      Finset.univ.sup' Finset.univ_nonempty (fun m ↦ dotProduct r (v m)) <
        worstCaseAssortmentRevenue r past v normKind 0 S := by
  rw [isStrictlyImprovingAssortment_iff_of_eta_zero r hv0 hU S, Finset.sup'_lt_iff]
  simp

/-- At `eta = 0`, an improving assortment exists in `assortments` if and only if
`max_{m} rᵀ v_m < maxRobustAssortmentValue r past v normKind 0 assortments`. -/
theorem exists_isStrictlyImprovingAssortment_iff_of_eta_zero [Nonempty ι] (r : α → ℝ)
    {past : ι → Finset α} {v : ι → α → ℝ} (hv0 : ∀ m : ι, ∀ i : α, i ∉ past m → v m i = 0)
    {normKind : ErrNormKind} (hU : (rankingAmbiguitySet past v normKind 0).Nonempty)
    {assortments : Finset (Finset α)} (hass : assortments.Nonempty) :
    (∃ S ∈ assortments,
        IsStrictlyImprovingAssortment r past (rankingAmbiguitySet past v normKind 0) S) ↔
      Finset.univ.sup' Finset.univ_nonempty (fun m ↦ dotProduct r (v m)) <
        maxRobustAssortmentValue r past v normKind 0 assortments := by
  constructor
  · rintro ⟨S, hS, himp⟩
    have hlt :=
      (isStrictlyImprovingAssortment_iff_sup'_lt_worstCase_of_eta_zero r hv0 hU S).mp himp
    exact hlt.trans_le
      (worstCaseAssortmentRevenue_le_maxRobustAssortmentValue r past v normKind 0 hS)
  · intro hlt
    obtain ⟨S, hS, heq⟩ := exists_mem_eq_maxRobustAssortmentValue r past v normKind 0 hass
    refine ⟨S, hS,
      (isStrictlyImprovingAssortment_iff_sup'_lt_worstCase_of_eta_zero r hv0 hU S).mpr ?_⟩
    exact heq ▸ hlt

/-- If at least one assortment in `assortments` is strictly improving at `eta = 0`, then every
optimal robust assortment in `assortments` is also strictly improving. -/
theorem isStrictlyImprovingAssortment_of_worstCaseAssortmentRevenue_eq_maxRobust [Nonempty ι]
    (r : α → ℝ) {past : ι → Finset α} {v : ι → α → ℝ}
    (hv0 : ∀ m : ι, ∀ i : α, i ∉ past m → v m i = 0)
    {normKind : ErrNormKind} (hU : (rankingAmbiguitySet past v normKind 0).Nonempty)
    {assortments : Finset (Finset α)} {S₀ S : Finset α} (hS₀ : S₀ ∈ assortments)
    (himp₀ : IsStrictlyImprovingAssortment r past (rankingAmbiguitySet past v normKind 0) S₀)
    (heq : worstCaseAssortmentRevenue r past v normKind 0 S =
      maxRobustAssortmentValue r past v normKind 0 assortments) :
    IsStrictlyImprovingAssortment r past (rankingAmbiguitySet past v normKind 0) S := by
  have hass : assortments.Nonempty := ⟨S₀, hS₀⟩
  have hlt :=
    (exists_isStrictlyImprovingAssortment_iff_of_eta_zero r hv0 hU hass).mp ⟨S₀, hS₀, himp₀⟩
  rw [← heq] at hlt
  exact (isStrictlyImprovingAssortment_iff_sup'_lt_worstCase_of_eta_zero r hv0 hU S).mpr hlt

end AmbiguitySetAndObjectives

/-! ### 4. Non-Vacuity and Separation Witnesses on `Fin 2` -/

section Witnesses

/-- Two-assortment witness on `Fin 2`: separates `IsDominanceClosedAssortment` from
`IsRevenueOrdered` on `{0}`, verifies nonemptiness of `rankingAmbiguitySet` at `eta = 0` under both
`ErrNormKind.l1` and `ErrNormKind.lInf`, and excludes incompatible ranking distributions. -/
theorem assortmentOptimization_fin2_witness :
    let past : Fin 2 → Finset (Fin 2) := ![{0}, {0, 1}]
    let r : Fin 2 → ℝ := ![0, 10]
    let lam₀ : Equiv.Perm (Fin 2) → ℝ := fun σ ↦ if σ = 1 then (1 / 3 : ℝ)
      else if σ = Equiv.swap (0 : Fin 2) 1 then (2 / 3 : ℝ) else 0
    let v : Fin 2 → Fin 2 → ℝ := ![rankingChoiceProb lam₀ {0}, rankingChoiceProb lam₀ {0, 1}]
    (IsDominanceClosedAssortment r past {0} ∧ ¬ IsRevenueOrdered r {0}) ∧
      (lam₀ ∈ rankingAmbiguitySet past v .l1 0 ∧
        lam₀ ∈ rankingAmbiguitySet past v .lInf 0) ∧
      ((fun _ : Equiv.Perm (Fin 2) ↦ (0 : ℝ)) ∉ rankingAmbiguitySet past v .l1 0) := by
  intro past r lam₀ v
  have hswap : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
  have hlam : IsProbDist lam₀ := by
    rw [isProbDist_iff]
    refine ⟨fun σ ↦ ?_, ?_⟩
    · dsimp only [lam₀]
      split_ifs <;> norm_num
    · have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
          {1, Equiv.swap (0 : Fin 2) 1} := by
        decide
      rw [huniv, Finset.sum_pair hswap.symm]
      simp [lam₀, hswap]
      norm_num
  have hdc : IsDominanceClosedAssortment r past {0} :=
    isDominanceClosedAssortment_past r past 0
  have hnro : ¬ IsRevenueOrdered r {0} := by
    intro hro
    have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) :=
      hro (Finset.mem_singleton_self 0) (by norm_num [r])
    exact absurd h1 (by decide)
  have hv_match : ∀ m : Fin 2, ∀ i ∈ past m, rankingChoiceProb lam₀ (past m) i = v m i := by
    intro m i _
    fin_cases m <;> rfl
  have hl1 : lam₀ ∈ rankingAmbiguitySet past v .l1 0 :=
    (rankingAmbiguitySet_zero_iff past v .l1 lam₀).mpr ⟨hlam, hv_match⟩
  have hlInf : lam₀ ∈ rankingAmbiguitySet past v .lInf 0 :=
    (rankingAmbiguitySet_zero_iff past v .lInf lam₀).mpr ⟨hlam, hv_match⟩
  have hzero : (fun _ : Equiv.Perm (Fin 2) ↦ (0 : ℝ)) ∉ rankingAmbiguitySet past v .l1 0 := by
    rw [rankingAmbiguitySet_zero_iff]
    exact fun h ↦ not_isProbDist_zero h.1
  exact ⟨⟨hdc, hnro⟩, ⟨hl1, hlInf⟩, hzero⟩

end Witnesses

end Optimization
