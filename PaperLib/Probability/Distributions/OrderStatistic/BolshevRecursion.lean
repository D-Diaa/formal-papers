/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases

/-!
# Bolshev's Recursion for Uniform Order Statistics

This module formalizes **Bolshev's recursion** for the joint upper-tail probability of the order
statistics of `m` independent standard uniform random variables on `[0, 1]` under standard Lean
axioms (G. R. Shorack and J. A. Wellner, *Empirical Processes with Applications to Statistics*,
SIAM, 2009, Chapter 9; V. P. Kotel'nikova and E. V. Chmaladze, *Theory of Probability and Its
Applications* 27 (1983), 640–648).

Given a threshold vector `a : Fin m → ℝ`, `ProbabilityTheory.uniformOrderStatUpperProb m a`
denotes the product-measure probability that the `j`-th order statistic `TauCeti.orderStatistic j u`
strictly exceeds `a j` for every `j : Fin m` under `m` independent draws from
`TauCeti.Probability.uniformMeasure 0 1`. When `a` is monotone (`a 0 ≤ a 1 ≤ ⋯ ≤ a (m - 1)`) and
takes values in `[0, 1]`, partitioning the sample space according to the largest index `k : Fin m`
at which `orderStatistic k u ≤ a k` and decomposing that event over the `m.choose (k + 1)` subsets
`I ⊆ Fin m` of cardinality `k + 1` on which `u i ≤ a k` yields Bolshev's exact identity
`uniformOrderStatUpperProb m a = 1 - ∑ k : Fin m, (m.choose (k + 1)) * (a k) ^ (k + 1) *
  uniformOrderStatUpperProb (m - (k + 1)) (fun j ↦ a (k + 1 + j))`
without any conditional-probability division by zero at boundary values `a k = 0`, `a k = 1`, or
tied thresholds `a k = a (k + 1)`.

## Main declarations

* `ProbabilityTheory.uniformOrderStatUpperProb`: joint upper-tail probability
  `ℙ(∀ j : Fin m, a j < U_{(j)})` under the `m`-fold product of `uniformMeasure 0 1`, paired with
  `ProbabilityTheory.uniformOrderStatUpperProb_def`.
* `ProbabilityTheory.uniformOrderStatUpperProb_zero`,
  `ProbabilityTheory.uniformOrderStatUpperProb_nonneg`,
  `ProbabilityTheory.uniformOrderStatUpperProb_le_one`,
  `ProbabilityTheory.uniformOrderStatUpperProb_antitone`, and
  `ProbabilityTheory.measurable_uniformOrderStatUpperProb`: empty-sample evaluation, `[0, 1]`
  bounds, antitonicity in the threshold vector, and Borel measurability.
* `ProbabilityTheory.measureReal_forall_gt_orderStatistic_iid_uniformMeasure`: identification of
  `P.real {ω | ∀ j, a j < orderStatistic j (fun i ↦ U i ω)}` with `uniformOrderStatUpperProb m a`
  for any family `U : Fin m → Ω → ℝ` of independent `uniformMeasure 0 1` random variables.
* `ProbabilityTheory.uniformOrderStatUpperProb_bolshev`: Bolshev's recursion for monotone threshold
  vectors `a : Fin m → ℝ` valued in `[0, 1]`.
* `ProbabilityTheory.uniformOrderStatUpperProb_const`,
  `ProbabilityTheory.uniformOrderStatUpperProb_one`,
  `ProbabilityTheory.uniformOrderStatUpperProb_two`, and
  `ProbabilityTheory.exists_not_bolshev_of_not_monotone`: closed-form specializations for constant
  thresholds and dimensions `m = 1, 2`, together with a counterexample demonstrating that
  monotonicity of `a` is essential in Bolshev's recursion.
-/

public section

open Function MeasureTheory Set

namespace ProbabilityTheory

/-! ### Joint upper-tail probability of uniform order statistics -/

/-- The joint upper-tail probability `ℙ(∀ j : Fin m, a j < U_{(j)})` of the order statistics of `m`
independent standard uniform variables on `[0, 1]`, evaluated under the `m`-fold product measure of
`TauCeti.Probability.uniformMeasure 0 1`. -/
noncomputable def uniformOrderStatUpperProb (m : ℕ) (a : Fin m → ℝ) : ℝ :=
  (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).real
    {u : Fin m → ℝ | ∀ j : Fin m, a j < TauCeti.orderStatistic j u}

/-- Explicit product-measure definition of `ProbabilityTheory.uniformOrderStatUpperProb`. -/
theorem uniformOrderStatUpperProb_def (m : ℕ) (a : Fin m → ℝ) :
    uniformOrderStatUpperProb m a =
      (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {u : Fin m → ℝ | ∀ j : Fin m, a j < TauCeti.orderStatistic j u} := by
  rfl

private noncomputable abbrev stdUniformPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1

private def upperOrderStatEvent (m : ℕ) (a : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {u : Fin m → ℝ | ∀ j : Fin m, a j < TauCeti.orderStatistic j u}

private lemma measurableSet_upperOrderStatEvent (m : ℕ) (a : Fin m → ℝ) :
    MeasurableSet (upperOrderStatEvent m a) := by
  have h_eq : upperOrderStatEvent m a =
      ⋂ j : Fin m, {u : Fin m → ℝ | a j < TauCeti.orderStatistic j u} := by
    ext u
    simp [upperOrderStatEvent]
  rw [h_eq]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_lt measurable_const (TauCeti.measurable_orderStatistic j)

/-- For an empty sample (`m = 0`), the vacuous upper-tail condition holds with probability `1`. -/
@[simp]
theorem uniformOrderStatUpperProb_zero (a : Fin 0 → ℝ) :
    uniformOrderStatUpperProb 0 a = 1 := by
  have huniv : {u : Fin 0 → ℝ | ∀ j : Fin 0, a j < TauCeti.orderStatistic j u} = Set.univ := by
    ext u
    simp
  rw [uniformOrderStatUpperProb_def, huniv]
  exact probReal_univ

/-- The joint upper-tail probability of uniform order statistics is nonnegative. -/
theorem uniformOrderStatUpperProb_nonneg (m : ℕ) (a : Fin m → ℝ) :
    0 ≤ uniformOrderStatUpperProb m a :=
  measureReal_nonneg

/-- The joint upper-tail probability of uniform order statistics is at most `1`. -/
theorem uniformOrderStatUpperProb_le_one (m : ℕ) (a : Fin m → ℝ) :
    uniformOrderStatUpperProb m a ≤ 1 :=
  measureReal_le_one

/-- Increasing the threshold vector coordinatewise decreases the joint upper-tail probability. -/
theorem uniformOrderStatUpperProb_antitone (m : ℕ) :
    Antitone (uniformOrderStatUpperProb m) := by
  intro a b hab
  exact measureReal_mono fun u hu j ↦ lt_of_le_of_lt (hab j) (hu j)

/-- The joint upper-tail probability `uniformOrderStatUpperProb m` is a Borel-measurable function of
the threshold vector `a : Fin m → ℝ`. -/
theorem measurable_uniformOrderStatUpperProb (m : ℕ) :
    Measurable (uniformOrderStatUpperProb m) := by
  let S : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
    {p | ∀ j : Fin m, p.1 j < TauCeti.orderStatistic j p.2}
  have hS_eq : S = ⋂ j : Fin m, {p : (Fin m → ℝ) × (Fin m → ℝ) |
      p.1 j < TauCeti.orderStatistic j p.2} := by
    ext p
    simp [S]
  have hS : MeasurableSet S := by
    rw [hS_eq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_lt ((measurable_pi_apply j).comp measurable_fst)
        ((TauCeti.measurable_orderStatistic j).comp measurable_snd)
  have hfun : uniformOrderStatUpperProb m =
      fun a ↦ ((stdUniformPi m) (Prod.mk a ⁻¹' S)).toReal := by
    ext a
    rfl
  rw [hfun]
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hS)

/-- For any independent family `U : Fin m → Ω → ℝ` of standard uniform random variables on `[0, 1]`,
the probability that every order statistic `U_{(j)}` strictly exceeds `a j` equals
`uniformOrderStatUpperProb m a`. -/
theorem measureReal_forall_gt_orderStatistic_iid_uniformMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} {U : Fin m → Ω → ℝ}
    (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (a : Fin m → ℝ) :
    P.real {ω | ∀ j : Fin m, a j < TauCeti.orderStatistic j (fun i ↦ U i ω)} =
      uniformOrderStatUpperProb m a := by
  have hpi : HasLaw (fun ω i ↦ U i ω) (stdUniformPi m) P := hindep.hasLaw_pi hlaw
  change P.real ((fun ω i ↦ U i ω) ⁻¹' upperOrderStatEvent m a) =
    (stdUniformPi m).real (upperOrderStatEvent m a)
  rw [measureReal_def, measureReal_def, ← hpi.map_eq,
    Measure.map_apply_of_aemeasurable hpi.aemeasurable (measurableSet_upperOrderStatEvent m a)]

/-! ### Decomposition of the complement by the last violated threshold -/

private def lastHitEvent {m : ℕ} (a : Fin m → ℝ) (k : Fin m) : Set (Fin m → ℝ) :=
  {u : Fin m → ℝ | TauCeti.orderStatistic k u ≤ a k ∧
    ∀ j : Fin m, k < j → a j < TauCeti.orderStatistic j u}

private lemma measurableSet_lastHitEvent {m : ℕ} (a : Fin m → ℝ) (k : Fin m) :
    MeasurableSet (lastHitEvent a k) := by
  have h_eq : lastHitEvent a k =
      {u : Fin m → ℝ | TauCeti.orderStatistic k u ≤ a k} ∩
        ⋂ j : Fin m, {u : Fin m → ℝ | k < j → a j < TauCeti.orderStatistic j u} := by
    ext u
    simp [lastHitEvent]
  rw [h_eq]
  refine (measurableSet_le (TauCeti.measurable_orderStatistic k) measurable_const).inter ?_
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases hkj : k < j
  · simp only [hkj, forall_const]
    exact measurableSet_lt measurable_const (TauCeti.measurable_orderStatistic j)
  · simp [hkj]

private lemma disjoint_upperOrderStatEvent_lastHitEvent {m : ℕ} (a : Fin m → ℝ) :
    Disjoint (upperOrderStatEvent m a) (⋃ k : Fin m, lastHitEvent a k) := by
  rw [Set.disjoint_iUnion_right]
  intro k
  rw [Set.disjoint_left]
  intro u hu hk
  exact lt_irrefl (a k) (lt_of_lt_of_le (hu k) hk.1)

private lemma pairwise_disjoint_lastHitEvent {m : ℕ} (a : Fin m → ℝ) :
    Pairwise (Disjoint on lastHitEvent a) := by
  intro k₁ k₂ hne
  change Disjoint (lastHitEvent a k₁) (lastHitEvent a k₂)
  rw [Set.disjoint_left]
  intro u h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl (a k₂) (lt_of_lt_of_le (h₁.2 k₂ hlt) h₂.1)
  · exact lt_irrefl (a k₁) (lt_of_lt_of_le (h₂.2 k₁ hgt) h₁.1)

private lemma union_upperOrderStatEvent_lastHitEvent {m : ℕ} (a : Fin m → ℝ) :
    upperOrderStatEvent m a ∪ (⋃ k : Fin m, lastHitEvent a k) = Set.univ := by
  ext u
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
  classical
  let B : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ TauCeti.orderStatistic j u ≤ a j
  by_cases hB : B.Nonempty
  · right
    refine ⟨B.max' hB, (Finset.mem_filter.mp (Finset.max'_mem B hB)).2, fun j hkj ↦ ?_⟩
    by_contra hle
    push Not at hle
    have hjB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩
    exact not_lt_of_ge (Finset.le_max' B j hjB) hkj
  · left
    intro j
    rw [Finset.not_nonempty_iff_eq_empty] at hB
    by_contra hle
    push Not at hle
    have hjB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩
    rw [hB] at hjB
    exact Finset.notMem_empty j hjB

private lemma uniformOrderStatUpperProb_eq_one_sub_sum_lastHitEvent
    {m : ℕ} (a : Fin m → ℝ) :
    uniformOrderStatUpperProb m a =
      1 - ∑ k : Fin m, (stdUniformPi m).real (lastHitEvent a k) := by
  have hunion : (stdUniformPi m).real
      (upperOrderStatEvent m a ∪ ⋃ k : Fin m, lastHitEvent a k) = 1 := by
    rw [union_upperOrderStatEvent_lastHitEvent]
    exact probReal_univ
  rw [measureReal_union (disjoint_upperOrderStatEvent_lastHitEvent a)
      (MeasurableSet.iUnion (measurableSet_lastHitEvent a)),
    measureReal_iUnion_fintype (pairwise_disjoint_lastHitEvent a)
      (measurableSet_lastHitEvent a)] at hunion
  change uniformOrderStatUpperProb m a +
    ∑ k : Fin m, (stdUniformPi m).real (lastHitEvent a k) = 1 at hunion
  linarith

/-! ### Subset decomposition and product-measure factorization -/

private def subsetHitEvent {m : ℕ} (a : Fin m → ℝ) (k : Fin m)
    (I : Finset (Fin m)) (hIc : Iᶜ.card = m - ((k : ℕ) + 1)) : Set (Fin m → ℝ) :=
  {u : Fin m → ℝ | (∀ i ∈ I, u i ≤ a k) ∧
    ∀ j : Fin (m - ((k : ℕ) + 1)),
      a ⟨(k : ℕ) + 1 + (j : ℕ), by omega⟩ <
        TauCeti.orderStatistic j (fun q ↦ u (Iᶜ.orderEmbOfFin hIc q))}

private lemma card_compl_of_card_eq_succ {m : ℕ} {k : Fin m} {I : Finset (Fin m)}
    (hI : I.card = (k : ℕ) + 1) :
    Iᶜ.card = m - ((k : ℕ) + 1) := by
  rw [Finset.card_compl, Fintype.card_fin, hI]

private lemma card_filter_le_eq_add_compl {m r : ℕ} (u : Fin m → ℝ) (I : Finset (Fin m))
    (hIc : Iᶜ.card = r) {t : ℝ} (hIt : ∀ i ∈ I, u i ≤ t) :
    (Finset.univ.filter fun i : Fin m ↦ u i ≤ t).card =
      I.card + (Finset.univ.filter fun q : Fin r ↦ u (Iᶜ.orderEmbOfFin hIc q) ≤ t).card := by
  have huniv : (Finset.univ : Finset (Fin m)) = I ∪ Iᶜ := (Finset.union_compl I).symm
  have hsplit : (Finset.univ.filter fun i : Fin m ↦ u i ≤ t) =
      (I.filter fun i ↦ u i ≤ t) ∪ (Iᶜ.filter fun i ↦ u i ≤ t) := by
    rw [← Finset.filter_union, ← huniv]
  have hdisj : Disjoint (I.filter fun i ↦ u i ≤ t) (Iᶜ.filter fun i ↦ u i ≤ t) :=
    disjoint_compl_right.mono (Finset.filter_subset _ I) (Finset.filter_subset _ Iᶜ)
  have hI_eq : (I.filter fun i ↦ u i ≤ t) = I :=
    Finset.filter_true_of_mem fun i hi ↦ hIt i hi
  have hmap : ((Finset.univ : Finset (Fin r)).filter
        fun q : Fin r ↦ u (Iᶜ.orderEmbOfFin hIc q) ≤ t).map
        (Iᶜ.orderEmbOfFin hIc).toEmbedding = (Iᶜ.filter fun i ↦ u i ≤ t) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem Iᶜ hIc q, hq⟩
    · rintro ⟨hiIc, hui⟩
      have hi_set : i ∈ ((Iᶜ : Finset (Fin m)) : Set (Fin m)) := Finset.mem_coe.mpr hiIc
      rw [← Finset.range_orderEmbOfFin Iᶜ hIc] at hi_set
      rcases hi_set with ⟨q, rfl⟩
      exact ⟨q, hui, rfl⟩
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hI_eq, ← hmap, Finset.card_map]

private lemma filter_le_eq_of_mem_subsetHitEvent {m : ℕ} {a : Fin m → ℝ} (hmono : Monotone a)
    {k : Fin m} {I : Finset (Fin m)} {hIc : Iᶜ.card = m - ((k : ℕ) + 1)}
    {u : Fin m → ℝ} (hu : u ∈ subsetHitEvent a k I hIc) :
    (Finset.univ.filter fun i : Fin m ↦ u i ≤ a k) = I := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hui
    by_contra hiI
    have hiIc : i ∈ ((Iᶜ : Finset (Fin m)) : Set (Fin m)) :=
      Finset.mem_coe.mpr (Finset.mem_compl.mpr hiI)
    rw [← Finset.range_orderEmbOfFin Iᶜ hIc] at hiIc
    rcases hiIc with ⟨q₀, rfl⟩
    let j₀ : Fin (m - ((k : ℕ) + 1)) := ⟨0, Nat.zero_lt_of_lt q₀.isLt⟩
    have hj₀_lt := hu.2 j₀
    have hak_le : a k ≤ a ⟨(k : ℕ) + 1 + (j₀ : ℕ), by omega⟩ :=
      hmono (Fin.mk_le_mk.mpr (by omega))
    have hos_le : TauCeti.orderStatistic j₀ (fun q ↦ u (Iᶜ.orderEmbOfFin hIc q)) ≤
        u (Iᶜ.orderEmbOfFin hIc q₀) := by
      rw [TauCeti.orderStatistic_le_iff]
      change 0 < (Finset.univ.filter fun q ↦
        u (Iᶜ.orderEmbOfFin hIc q) ≤ u (Iᶜ.orderEmbOfFin hIc q₀)).card
      exact Finset.card_pos.mpr ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, le_rfl⟩⟩
    linarith
  · exact fun hiI ↦ hu.1 i hiI

private lemma lastHitEvent_eq_iUnion_subsetHitEvent {m : ℕ} {a : Fin m → ℝ}
    (hmono : Monotone a) (k : Fin m) :
    lastHitEvent a k =
      ⋃ s : (Finset.univ : Finset (Fin m)).powersetCard ((k : ℕ) + 1),
        subsetHitEvent a k s.1
          (card_compl_of_card_eq_succ (Finset.mem_powersetCard.mp s.2).2) := by
  ext u
  simp only [Set.mem_iUnion]
  constructor
  · intro hu
    let I : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ u i ≤ a k
    have hI_lower : (k : ℕ) + 1 ≤ I.card :=
      Nat.succ_le_of_lt ((TauCeti.orderStatistic_le_iff k u (a k)).mp hu.1)
    have hI_upper : I.card ≤ (k : ℕ) + 1 := by
      by_cases hkm : (k : ℕ) + 1 < m
      · let j₁ : Fin m := ⟨(k : ℕ) + 1, hkm⟩
        have hj₁_gt : a j₁ < TauCeti.orderStatistic j₁ u :=
          hu.2 j₁ (Fin.mk_lt_mk.mpr (by omega))
        have hak_le : a k ≤ a j₁ := hmono (Fin.mk_le_mk.mpr (by omega))
        have hnot_le : ¬ TauCeti.orderStatistic j₁ u ≤ a k :=
          not_le_of_gt (lt_of_le_of_lt hak_le hj₁_gt)
        rw [TauCeti.orderStatistic_le_iff] at hnot_le
        change ¬ (k : ℕ) + 1 < I.card at hnot_le
        omega
      · have hle : I.card ≤ Fintype.card (Fin m) := Finset.card_le_univ I
        rw [Fintype.card_fin] at hle
        omega
    have hI_card : I.card = (k : ℕ) + 1 := le_antisymm hI_upper hI_lower
    have hI_mem : I ∈ (Finset.univ : Finset (Fin m)).powersetCard ((k : ℕ) + 1) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI_card⟩
    refine ⟨⟨I, hI_mem⟩, fun i hi ↦ (Finset.mem_filter.mp hi).2, fun r ↦ ?_⟩
    dsimp only
    have hkj : k < (⟨(k : ℕ) + 1 + (r : ℕ), by omega⟩ : Fin m) := Fin.mk_lt_mk.mpr (by omega)
    have hak_le : a k ≤ a ⟨(k : ℕ) + 1 + (r : ℕ), by omega⟩ := hmono (le_of_lt hkj)
    have hj_gt : a ⟨(k : ℕ) + 1 + (r : ℕ), by omega⟩ <
        TauCeti.orderStatistic ⟨(k : ℕ) + 1 + (r : ℕ), by omega⟩ u := hu.2 _ hkj
    have hnot_j : ¬ TauCeti.orderStatistic ⟨(k : ℕ) + 1 + (r : ℕ), by omega⟩ u ≤
        a ⟨(k : ℕ) + 1 + (r : ℕ), by omega⟩ := not_le_of_gt hj_gt
    rw [TauCeti.orderStatistic_le_iff] at hnot_j
    have hcard := card_filter_le_eq_add_compl u I (card_compl_of_card_eq_succ hI_card)
      (t := a ⟨(k : ℕ) + 1 + (r : ℕ), by omega⟩)
      (fun i hi ↦ le_trans (Finset.mem_filter.mp hi).2 hak_le)
    rw [hcard, hI_card] at hnot_j
    change ¬ (k : ℕ) + 1 + (r : ℕ) < _ at hnot_j
    by_contra hle
    push Not at hle
    rw [TauCeti.orderStatistic_le_iff] at hle
    omega
  · rintro ⟨s, hs⟩
    have hI_card : s.1.card = (k : ℕ) + 1 := (Finset.mem_powersetCard.mp s.2).2
    have hIc := card_compl_of_card_eq_succ hI_card
    refine ⟨?_, fun j hkj ↦ ?_⟩
    · rw [TauCeti.orderStatistic_le_iff]
      have hcard := card_filter_le_eq_add_compl u s.1 hIc (t := a k) hs.1
      rw [hcard, hI_card]
      omega
    · let r : Fin (m - ((k : ℕ) + 1)) := ⟨(j : ℕ) - ((k : ℕ) + 1), by omega⟩
      have hj_eq : (⟨(k : ℕ) + 1 + (r : ℕ), by omega⟩ : Fin m) = j := by
        ext
        dsimp [r]
        omega
      have hak_le : a k ≤ a j := hmono (le_of_lt hkj)
      have hr_gt := hs.2 r
      rw [hj_eq] at hr_gt
      have hnot_r : ¬ TauCeti.orderStatistic r
          (fun q ↦ u (s.1ᶜ.orderEmbOfFin hIc q)) ≤ a j := not_le_of_gt hr_gt
      rw [TauCeti.orderStatistic_le_iff] at hnot_r
      by_contra hle
      push Not at hle
      rw [TauCeti.orderStatistic_le_iff] at hle
      have hcard := card_filter_le_eq_add_compl u s.1 hIc
        (t := a j) (fun i hi ↦ le_trans (hs.1 i hi) hak_le)
      rw [hcard, hI_card] at hle
      have hj_val : (j : ℕ) = (k : ℕ) + 1 + (r : ℕ) := by
        dsimp [r]
        omega
      rw [hj_val] at hle
      omega

private lemma pairwise_disjoint_subsetHitEvent {m : ℕ} {a : Fin m → ℝ}
    (hmono : Monotone a) (k : Fin m) :
    Pairwise (Disjoint on fun s : (Finset.univ : Finset (Fin m)).powersetCard ((k : ℕ) + 1) ↦
      subsetHitEvent a k s.1
        (card_compl_of_card_eq_succ (Finset.mem_powersetCard.mp s.2).2)) := by
  intro s₁ s₂ hne
  change Disjoint (subsetHitEvent a k s₁.1 _) (subsetHitEvent a k s₂.1 _)
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  apply hne
  apply Subtype.ext
  rw [← filter_le_eq_of_mem_subsetHitEvent hmono hu₁,
    ← filter_le_eq_of_mem_subsetHitEvent hmono hu₂]

private lemma uniformMeasure_zero_one_Iic {t : ℝ} (ht1 : t ≤ 1) :
    TauCeti.Probability.uniformMeasure 0 1 (Set.Iic t) = ENNReal.ofReal t := by
  have hinter : Set.Iic t ∩ Set.Ioc 0 1 = Set.Ioc 0 t := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨hxt, hx0, _⟩ ↦ ⟨hx0, hxt⟩, fun ⟨hx0, hxt⟩ ↦ ⟨hxt, hx0, le_trans hxt ht1⟩⟩
  rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]
  have h10 : (1 : ℝ) - 0 = 1 := sub_zero 1
  have ht : t - 0 = t := sub_zero t
  rw [h10, ht, ENNReal.ofReal_one, inv_one, one_mul]

private noncomputable def splitSubsetEquiv {m r : ℕ} (I : Finset (Fin m))
    (hIc : Iᶜ.card = r) :
    (Fin m → ℝ) ≃ᵐ ((Subtype (· ∈ I) → ℝ) × (Fin r → ℝ)) :=
  let eCompl : Fin r ≃ {i : Fin m // ¬ (· ∈ I) i} :=
    (Iᶜ.orderIsoOfFin hIc).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ) (· ∈ I)).trans
    ((MeasurableEquiv.refl (Subtype (· ∈ I) → ℝ)).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ ℝ) eCompl.symm))

private lemma measurePreserving_splitSubsetEquiv {m r : ℕ} (I : Finset (Fin m))
    (hIc : Iᶜ.card = r) :
    MeasurePreserving (splitSubsetEquiv I hIc) (stdUniformPi m)
      ((Measure.pi fun _ : Subtype (· ∈ I) ↦ TauCeti.Probability.uniformMeasure 0 1).prod
        (stdUniformPi r)) := by
  let eCompl : Fin r ≃ {i : Fin m // ¬ (· ∈ I) i} :=
    (Iᶜ.orderIsoOfFin hIc).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  have h1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ) (· ∈ I))
      (stdUniformPi m)
      ((Measure.pi fun _ : Subtype (· ∈ I) ↦ TauCeti.Probability.uniformMeasure 0 1).prod
        (Measure.pi fun _ : {i : Fin m // ¬ (· ∈ I) i} ↦
          TauCeti.Probability.uniformMeasure 0 1)) := by
    convert measurePreserving_piEquivPiSubtypeProd
      (μ := fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1) (· ∈ I)
  have h2 := measurePreserving_piCongrLeft
    (μ := fun _ : Fin r ↦ TauCeti.Probability.uniformMeasure 0 1) eCompl.symm
  exact ((MeasurePreserving.id _).prod h2).comp h1

private lemma splitSubsetEquiv_snd_apply {m r : ℕ} (I : Finset (Fin m))
    (hIc : Iᶜ.card = r) (u : Fin m → ℝ) :
    (splitSubsetEquiv I hIc u).2 = fun q : Fin r ↦ u (Iᶜ.orderEmbOfFin hIc q) := by
  let eCompl : Fin r ≃ {i : Fin m // ¬ (· ∈ I) i} :=
    (Iᶜ.orderIsoOfFin hIc).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  ext q
  change MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ ℝ) eCompl.symm
    (fun i : {i : Fin m // ¬ (· ∈ I) i} ↦ u i.1) q = u (Iᶜ.orderEmbOfFin hIc q)
  have hq : q = eCompl.symm (eCompl q) := (eCompl.symm_apply_apply q).symm
  conv_lhs => rw [hq]
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private lemma subsetHitEvent_eq_preimage_splitSubsetEquiv {m : ℕ} (a : Fin m → ℝ) (k : Fin m)
    (I : Finset (Fin m)) (hIc : Iᶜ.card = m - ((k : ℕ) + 1)) :
    subsetHitEvent a k I hIc =
      splitSubsetEquiv I hIc ⁻¹'
        ((Set.univ.pi fun _ : Subtype (· ∈ I) ↦ Set.Iic (a k)) ×ˢ
          upperOrderStatEvent (m - ((k : ℕ) + 1))
            (fun j ↦ a ⟨(k : ℕ) + 1 + (j : ℕ), by omega⟩)) := by
  ext u
  simp only [Set.mem_preimage, Set.mem_prod, splitSubsetEquiv_snd_apply]
  change ((∀ i ∈ I, u i ≤ a k) ∧ _) ↔
    ((∀ i : Subtype (· ∈ I), True → u i.1 ≤ a k) ∧ _)
  simp [Subtype.forall, upperOrderStatEvent]

private lemma measurableSet_subsetHitEvent {m : ℕ} (a : Fin m → ℝ) (k : Fin m)
    (I : Finset (Fin m)) (hIc : Iᶜ.card = m - ((k : ℕ) + 1)) :
    MeasurableSet (subsetHitEvent a k I hIc) := by
  rw [subsetHitEvent_eq_preimage_splitSubsetEquiv]
  refine (splitSubsetEquiv I hIc).measurable ?_
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic).prod
    (measurableSet_upperOrderStatEvent _ _)

private lemma measureReal_subsetHitEvent {m : ℕ} {a : Fin m → ℝ} {k : Fin m}
    (hak0 : 0 ≤ a k) (hak1 : a k ≤ 1)
    {I : Finset (Fin m)} (hI : I.card = (k : ℕ) + 1)
    (hIc : Iᶜ.card = m - ((k : ℕ) + 1)) :
    (stdUniformPi m).real (subsetHitEvent a k I hIc) =
      (a k) ^ ((k : ℕ) + 1) *
        uniformOrderStatUpperProb (m - ((k : ℕ) + 1))
          (fun j ↦ a ⟨(k : ℕ) + 1 + (j : ℕ), by omega⟩) := by
  let S₁ : Set (Subtype (· ∈ I) → ℝ) := Set.univ.pi fun _ ↦ Set.Iic (a k)
  let S₂ : Set (Fin (m - ((k : ℕ) + 1)) → ℝ) :=
    upperOrderStatEvent (m - ((k : ℕ) + 1)) (fun j ↦ a ⟨(k : ℕ) + 1 + (j : ℕ), by omega⟩)
  have hS₁_meas : MeasurableSet S₁ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have hS₂_meas : MeasurableSet S₂ := measurableSet_upperOrderStatEvent _ _
  have hmp := measurePreserving_splitSubsetEquiv I hIc
  have hm_eq : stdUniformPi m (subsetHitEvent a k I hIc) =
      (Measure.pi fun _ : Subtype (· ∈ I) ↦ TauCeti.Probability.uniformMeasure 0 1) S₁ *
        stdUniformPi (m - ((k : ℕ) + 1)) S₂ := by
    rw [subsetHitEvent_eq_preimage_splitSubsetEquiv,
      hmp.measure_preimage (hS₁_meas.prod hS₂_meas).nullMeasurableSet,
      Measure.prod_prod]
  have hcard_sub : Fintype.card (Subtype (· ∈ I)) = (k : ℕ) + 1 := by
    rw [Fintype.card_of_subtype I (fun _ ↦ Iff.rfl), hI]
  have hS₁_val :
      (Measure.pi fun _ : Subtype (· ∈ I) ↦ TauCeti.Probability.uniformMeasure 0 1) S₁ =
        ENNReal.ofReal ((a k) ^ ((k : ℕ) + 1)) := by
    rw [Measure.pi_pi]
    simp only [uniformMeasure_zero_one_Iic hak1, Finset.prod_const, Finset.card_univ,
      hcard_sub, ENNReal.ofReal_pow hak0]
  rw [measureReal_def, hm_eq, hS₁_val, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hak0 _)]
  rfl

private lemma measureReal_lastHitEvent {m : ℕ} {a : Fin m → ℝ}
    (hmono : Monotone a) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) (k : Fin m) :
    (stdUniformPi m).real (lastHitEvent a k) =
      (m.choose ((k : ℕ) + 1) : ℝ) * (a k) ^ ((k : ℕ) + 1) *
        uniformOrderStatUpperProb (m - ((k : ℕ) + 1))
          (fun j ↦ a ⟨(k : ℕ) + 1 + (j : ℕ), by omega⟩) := by
  let p := (Finset.univ : Finset (Fin m)).powersetCard ((k : ℕ) + 1)
  rw [lastHitEvent_eq_iUnion_subsetHitEvent hmono k,
    measureReal_iUnion_fintype (pairwise_disjoint_subsetHitEvent hmono k)
      (fun s ↦ measurableSet_subsetHitEvent a k s.1 _)]
  have hterm : ∀ s : p,
      (stdUniformPi m).real
        (subsetHitEvent a k s.1
          (card_compl_of_card_eq_succ (Finset.mem_powersetCard.mp s.2).2)) =
        (a k) ^ ((k : ℕ) + 1) *
          uniformOrderStatUpperProb (m - ((k : ℕ) + 1))
            (fun j ↦ a ⟨(k : ℕ) + 1 + (j : ℕ), by omega⟩) := fun s ↦
    measureReal_subsetHitEvent (ha0 k) (ha1 k) (Finset.mem_powersetCard.mp s.2).2 _
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe]
  have hp_card : p.card = m.choose ((k : ℕ) + 1) := by
    simp [p]
  rw [hp_card, nsmul_eq_mul, ← mul_assoc]

/-! ### Bolshev's recursion and explicit specializations -/

/-- **Bolshev's recursion** for uniform order statistics: for any monotone threshold vector
`a : Fin m → ℝ` taking values in `[0, 1]`, the joint upper-tail probability
`uniformOrderStatUpperProb m a` satisfies
`uniformOrderStatUpperProb m a = 1 - ∑ k : Fin m, (m.choose (k + 1)) * (a k) ^ (k + 1) *
  uniformOrderStatUpperProb (m - (k + 1)) (fun j ↦ a (k + 1 + j))`. -/
theorem uniformOrderStatUpperProb_bolshev {m : ℕ} {a : Fin m → ℝ}
    (hmono : Monotone a) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) :
    uniformOrderStatUpperProb m a =
      1 - ∑ k : Fin m, (m.choose ((k : ℕ) + 1) : ℝ) * (a k) ^ ((k : ℕ) + 1) *
        uniformOrderStatUpperProb (m - ((k : ℕ) + 1))
          (fun j ↦ a ⟨(k : ℕ) + 1 + (j : ℕ), by omega⟩) := by
  rw [uniformOrderStatUpperProb_eq_one_sub_sum_lastHitEvent]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact measureReal_lastHitEvent hmono ha0 ha1 k

/-- For a single uniform draw (`m = 1`) and `a 0 ∈ [0, 1]`, the upper-tail probability equals
`1 - a 0`. -/
theorem uniformOrderStatUpperProb_one {a : Fin 1 → ℝ} (ha0 : 0 ≤ a 0) (ha1 : a 0 ≤ 1) :
    uniformOrderStatUpperProb 1 a = 1 - a 0 := by
  have hmono : Monotone a := fun i j _ ↦ by
    rw [Subsingleton.elim i j]
  have ha0' : ∀ j, 0 ≤ a j := fun j ↦ by
    rw [Subsingleton.elim j 0]
    exact ha0
  have ha1' : ∀ j, a j ≤ 1 := fun j ↦ by
    rw [Subsingleton.elim j 0]
    exact ha1
  rw [uniformOrderStatUpperProb_bolshev hmono ha0' ha1']
  simp

/-- For a constant threshold `c ∈ [0, 1]`, all `m` order statistics strictly exceed `c` if and
only if all `m` coordinates strictly exceed `c`, giving `(1 - c) ^ m`. -/
theorem uniformOrderStatUpperProb_const (m : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    uniformOrderStatUpperProb m (fun _ ↦ c) = (1 - c) ^ m := by
  have hev : {u : Fin m → ℝ | ∀ j : Fin m, c < TauCeti.orderStatistic j u} =
      Set.univ.pi fun _ : Fin m ↦ Set.Ioi c := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_const]
    constructor
    · intro hu i
      by_contra hle
      push Not at hle
      let j₀ : Fin m := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      have hj₀ : TauCeti.orderStatistic j₀ u ≤ c := by
        rw [TauCeti.orderStatistic_le_iff]
        change 0 < (Finset.univ.filter fun r : Fin m ↦ u r ≤ c).card
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩⟩
      exact lt_irrefl c (lt_of_lt_of_le (hu j₀) hj₀)
    · intro hu j
      by_contra hle
      push Not at hle
      rw [TauCeti.orderStatistic_le_iff] at hle
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hle)
      exact lt_irrefl c (lt_of_lt_of_le (hu i) (Finset.mem_filter.mp hi).2)
  have hIoi : TauCeti.Probability.uniformMeasure 0 1 (Set.Ioi c) = ENNReal.ofReal (1 - c) := by
    have hinter : Set.Ioi c ∩ Set.Ioc 0 1 = Set.Ioc c 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      exact ⟨fun ⟨hcx, _, hx1⟩ ↦ ⟨hcx, hx1⟩, fun ⟨hcx, hx1⟩ ↦ ⟨hcx, lt_of_le_of_lt hc0 hcx, hx1⟩⟩
    rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]
    have h10 : (1 : ℝ) - 0 = 1 := sub_zero 1
    rw [h10, ENNReal.ofReal_one, inv_one, one_mul]
  rw [uniformOrderStatUpperProb_def, measureReal_def, hev, Measure.pi_pi]
  simp only [hIoi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr hc1),
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hc1) _)]

/-- For two independent uniform draws (`m = 2`) and thresholds `0 ≤ a 0 ≤ a 1 ≤ 1`, the joint
upper-tail probability equals `1 - 2 * a 0 * (1 - a 1) - a 1 ^ 2`. -/
theorem uniformOrderStatUpperProb_two {a : Fin 2 → ℝ}
    (ha0 : 0 ≤ a 0) (h01 : a 0 ≤ a 1) (ha1 : a 1 ≤ 1) :
    uniformOrderStatUpperProb 2 a = 1 - 2 * a 0 * (1 - a 1) - a 1 ^ 2 := by
  have hmono : Monotone a := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact h01
    · exact absurd hij (by decide)
    · exact le_rfl
  have ha0' : ∀ j, 0 ≤ a j := by
    intro j
    fin_cases j
    · exact ha0
    · exact le_trans ha0 h01
  have ha1' : ∀ j, a j ≤ 1 := by
    intro j
    fin_cases j
    · exact le_trans h01 ha1
    · exact ha1
  rw [uniformOrderStatUpperProb_bolshev hmono ha0' ha1', Fin.sum_univ_two]
  have h1 : uniformOrderStatUpperProb 1 (fun j : Fin 1 ↦ a ⟨1 + (j : ℕ), by omega⟩) =
      1 - a 1 := by
    simpa using uniformOrderStatUpperProb_one (a := fun j : Fin 1 ↦ a ⟨1 + (j : ℕ), by omega⟩)
      (le_trans ha0 h01) ha1
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceSub,
    Nat.choose_succ_self_right, Nat.cast_ofNat, pow_one, h1, Nat.choose_self, Nat.cast_one,
    uniformOrderStatUpperProb_zero]
  ring

/-- Monotonicity of `a` is essential in `uniformOrderStatUpperProb_bolshev`: for the non-monotone
threshold vector `a = ![1 / 2, 0]` valued in `[0, 1]`, the true upper-tail probability is at least
`1 / 4`, whereas the right-hand side of Bolshev's formula evaluates to `0`. -/
theorem exists_not_bolshev_of_not_monotone :
    ∃ a : Fin 2 → ℝ, (∀ j, a j ∈ Set.Icc (0 : ℝ) 1) ∧ ¬ Monotone a ∧
      uniformOrderStatUpperProb 2 a ≠
        1 - ∑ k : Fin 2, ((2 : ℕ).choose ((k : ℕ) + 1) : ℝ) * (a k) ^ ((k : ℕ) + 1) *
          uniformOrderStatUpperProb (2 - ((k : ℕ) + 1))
            (fun j ↦ a ⟨(k : ℕ) + 1 + (j : ℕ), by omega⟩) := by
  let a : Fin 2 → ℝ := ![1 / 2, 0]
  refine ⟨a, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [a]
  · intro hmono
    have h01 : a 0 ≤ a 1 := hmono (by decide)
    norm_num [a] at h01
  · have h_lhs_ge : (1 / 4 : ℝ) ≤ uniformOrderStatUpperProb 2 a := by
      have hle : a ≤ fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
        intro j
        fin_cases j <;> norm_num [a]
      have hconst :=
        uniformOrderStatUpperProb_const 2 (c := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      have hanti := uniformOrderStatUpperProb_antitone 2 hle
      linarith
    have h1 : uniformOrderStatUpperProb 1 (fun j : Fin 1 ↦ a ⟨1 + (j : ℕ), by omega⟩) = 1 := by
      have h := uniformOrderStatUpperProb_one (a := fun j : Fin 1 ↦ a ⟨1 + (j : ℕ), by omega⟩)
        (by norm_num [a]) (by norm_num [a])
      simpa [a] using h
    have hrhs : 1 - ∑ k : Fin 2, ((2 : ℕ).choose ((k : ℕ) + 1) : ℝ) * (a k) ^ ((k : ℕ) + 1) *
        uniformOrderStatUpperProb (2 - ((k : ℕ) + 1))
          (fun j ↦ a ⟨(k : ℕ) + 1 + (j : ℕ), by omega⟩) = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceSub,
        Nat.choose_succ_self_right, Nat.cast_ofNat, pow_one, h1, Nat.choose_self, Nat.cast_one,
        uniformOrderStatUpperProb_zero, a]
      norm_num
    linarith

end ProbabilityTheory
