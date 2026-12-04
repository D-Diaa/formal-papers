module

public import PaperLib.Dynamics.AverageShadowing.BesicovitchMetric
public import PaperLib.Dynamics.AverageShadowing.ChainFactors

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Kamae's Vague Specification Property and the Can–Trilles Equivalence

This module formalizes Kamae's vague specification property (`Dynamics.HasVagueSpecification`) on
pseudometric spaces, establishes product closure, uniform-continuity and compact-factor inheritance,
and uniform-equivalence conjugacy invariance, proves the Can–Trilles equivalence between vague
specification and the asymptotic average shadowing property (`[CT, Thm. 3.1]`), and provides
nontrivial negative witnesses (`id` on any nontrivial metric space).

## Main declarations

- `Dynamics.HasVagueSpecification`, `Dynamics.hasVagueSpecification_def`,
  `Dynamics.hasVagueSpecification_iff`.
- `Dynamics.HasVagueSpecification.prod`,
  `Dynamics.HasVagueSpecification.of_surjective_semiconj_uniformContinuous`,
  `Dynamics.HasVagueSpecification.of_surjective_semiconj_compact`,
  `Dynamics.hasVagueSpecification_iff_of_uniformEquiv`.
- `Dynamics.HasAsymptoticAvgShadowing.hasVagueSpecification`,
  `Dynamics.HasVagueSpecification.hasAsymptoticAvgShadowing`,
  `Dynamics.hasVagueSpecification_iff_hasAsymptoticAvgShadowing`.
- `Dynamics.not_hasVagueSpecification_id`.
-/

@[expose] public section

namespace Dynamics

open PaperLib.Dynamics
open Filter
open scoped Topology

/-! ### Definition and interval uniqueness -/

section Definition

variable {X : Type*} [PseudoMetricSpace X]

/-- Kamae's vague specification property for `T : X → X`: for every sequence `x : ℕ → X` and
every sequence of intervals `[a k, b k)` with `a k < b k ≤ a (k + 1)`, lengths `b k - a k → ∞`,
and complement `(⋃ k, Set.Ico (a k) (b k))ᶜ` of upper asymptotic density `0`, there exists
`z : X` such that for every `ε > 0`, the set of indices `j ∈ ⋃ k, [a k, b k)` where
`ε ≤ dist (T^[j] z) (T^[j - a k] (x k))` has upper asymptotic density `0`. -/
def HasVagueSpecification (T : X → X) : Prop :=
  ∀ (x : ℕ → X) (a b : ℕ → ℕ),
    (∀ k : ℕ, a k < b k ∧ b k ≤ a (k + 1)) →
    Tendsto (fun k ↦ b k - a k) atTop atTop →
    upperAsymptoticDensity (⋃ k : ℕ, Set.Ico (a k) (b k))ᶜ = 0 →
    ∃ z : X, ∀ ε > 0,
      upperAsymptoticDensity {j : ℕ | ∃ k : ℕ, a k ≤ j ∧ j < b k ∧
        ε ≤ dist (T^[j] z) (T^[j - a k] (x k))} = 0

/-- Definitional unfolding of `Dynamics.HasVagueSpecification`. -/
lemma hasVagueSpecification_def (T : X → X) :
    HasVagueSpecification T =
      (∀ (x : ℕ → X) (a b : ℕ → ℕ),
        (∀ k : ℕ, a k < b k ∧ b k ≤ a (k + 1)) →
        Tendsto (fun k ↦ b k - a k) atTop atTop →
        upperAsymptoticDensity (⋃ k : ℕ, Set.Ico (a k) (b k))ᶜ = 0 →
        ∃ z : X, ∀ ε > 0,
          upperAsymptoticDensity {j : ℕ | ∃ k : ℕ, a k ≤ j ∧ j < b k ∧
            ε ≤ dist (T^[j] z) (T^[j - a k] (x k))} = 0) :=
  rfl

/-- Characterization of `Dynamics.HasVagueSpecification`. -/
@[simp, grind =]
lemma hasVagueSpecification_iff {T : X → X} :
    HasVagueSpecification T ↔
      ∀ (x : ℕ → X) (a b : ℕ → ℕ),
        (∀ k : ℕ, a k < b k ∧ b k ≤ a (k + 1)) →
        Tendsto (fun k ↦ b k - a k) atTop atTop →
        upperAsymptoticDensity (⋃ k : ℕ, Set.Ico (a k) (b k))ᶜ = 0 →
        ∃ z : X, ∀ ε > 0,
          upperAsymptoticDensity {j : ℕ | ∃ k : ℕ, a k ≤ j ∧ j < b k ∧
            ε ≤ dist (T^[j] z) (T^[j - a k] (x k))} = 0 :=
  Iff.rfl

end Definition

section Helpers

private lemma interval_le_of_lt_le {a b : ℕ → ℕ}
    (hord : ∀ k : ℕ, a k < b k ∧ b k ≤ a (k + 1)) {k₁ k₂ : ℕ} (hlt : k₁ < k₂) :
    b k₁ ≤ a k₂ := by
  have hmono : Monotone a := monotone_nat_of_le_succ fun k ↦ (hord k).1.le.trans (hord k).2
  exact (hord k₁).2.trans (hmono hlt)

private lemma interval_unique_of_lt_le {a b : ℕ → ℕ}
    (hord : ∀ k : ℕ, a k < b k ∧ b k ≤ a (k + 1)) {k₁ k₂ j : ℕ}
    (h₁ : a k₁ ≤ j ∧ j < b k₁) (h₂ : a k₂ ≤ j ∧ j < b k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd (lt_of_lt_of_le h₁.2 (interval_le_of_lt_le hord hlt)) (not_lt_of_ge h₂.1)
  · rfl
  · exact absurd (lt_of_lt_of_le h₂.2 (interval_le_of_lt_le hord hgt)) (not_lt_of_ge h₁.1)

private lemma prod_iterate_apply {X Y : Type*} (T : X → X) (S : Y → Y) (n : ℕ) (p : X × Y) :
    (Prod.map T S)^[n] p = (T^[n] p.1, S^[n] p.2) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, ih]; rfl

private lemma upperAsymptoticDensity_eq_zero_of_cesaro_tendsto_zero {X : Type*}
    [PseudoMetricSpace X] {a b : ℕ → X}
    (htend : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (a j) (b j)) / (n : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    upperAsymptoticDensity {j : ℕ | δ ≤ dist (a j) (b j)} = 0 := by
  classical
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (upperAsymptoticDensity_nonneg _)
  rw [zero_add]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (δ * ε) (mul_pos hδ hε)
  rw [upperAsymptoticDensity_def]
  refine limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hm := markov_filter_card_mul_le_sum (u := fun j ↦ dist (a j) (b j))
    (fun _ ↦ dist_nonneg) δ n
  have hcongr :
      (@Finset.filter ℕ (fun j ↦ j ∈ {j : ℕ | δ ≤ dist (a j) (b j)})
        (Classical.decPred _) (Finset.range n)).card =
        ((Finset.range n).filter (fun j ↦ δ ≤ dist (a j) (b j))).card :=
    congrArg Finset.card (@Finset.filter_congr_decidable ℕ (Finset.range n)
      (fun j ↦ δ ≤ dist (a j) (b j)) (Classical.decPred _) _)
  rw [hcongr, div_le_iff₀ hn_pos]
  have hn_lt := hN n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (avg_dist_nonneg _ _ n)] at hn_lt
  have hlt : ∑ j ∈ Finset.range n, dist (a j) (b j) < δ * ε * n := by
    linarith [(div_lt_iff₀ hn_pos).mp hn_lt]
  exact le_of_mul_le_mul_right (show (((Finset.range n).filter
    (fun j ↦ δ ≤ dist (a j) (b j))).card : ℝ) * δ ≤ (ε * n) * δ by linarith) hδ

private lemma tendsto_zero_of_upperAsymptoticDensity_eq_zero {A : Set ℕ}
    (hA : upperAsymptoticDensity A = 0) :
    Tendsto (fun n : ℕ ↦
      ((@Finset.filter ℕ (fun j ↦ j ∈ A) (Classical.decPred _) (Finset.range n)).card : ℝ) /
        (n : ℝ)) atTop (𝓝 0) := by
  classical
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hlim : limsup (fun n : ℕ ↦
      ((@Finset.filter ℕ (fun j ↦ j ∈ A) (Classical.decPred _) (Finset.range n)).card : ℝ) /
        (n : ℝ)) atTop < ε := by
    rw [← upperAsymptoticDensity_def, hA]; exact hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hlim
    (isBoundedUnder_of ⟨1, fun n ↦ div_le_one_of_le₀
      (by exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]))
      (Nat.cast_nonneg n)⟩))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  exact hN n hn

end Helpers

/-! ### Product closure, factor inheritance, and conjugacy invariance -/

section InvarianceAndProduct

/-- Product closure of `Dynamics.HasVagueSpecification` on `X × Y` equipped with the product
`max` metric. -/
theorem HasVagueSpecification.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {T : X → X} {S : Y → Y} (hT : HasVagueSpecification T) (hS : HasVagueSpecification S) :
    HasVagueSpecification (Prod.map T S) := by
  intro p a b hord hlen hcompl
  obtain ⟨z₁, hz₁⟩ := hT (fun k ↦ (p k).1) a b hord hlen hcompl
  obtain ⟨z₂, hz₂⟩ := hS (fun k ↦ (p k).2) a b hord hlen hcompl
  refine ⟨(z₁, z₂), fun ε hε ↦ ?_⟩
  let E₁ : Set ℕ :=
    {j : ℕ | ∃ k : ℕ, a k ≤ j ∧ j < b k ∧ ε ≤ dist (T^[j] z₁) (T^[j - a k] (p k).1)}
  let E₂ : Set ℕ :=
    {j : ℕ | ∃ k : ℕ, a k ≤ j ∧ j < b k ∧ ε ≤ dist (S^[j] z₂) (S^[j - a k] (p k).2)}
  have hsub : {j : ℕ | ∃ k : ℕ, a k ≤ j ∧ j < b k ∧
      ε ≤ dist ((Prod.map T S)^[j] (z₁, z₂)) ((Prod.map T S)^[j - a k] (p k))} ⊆ E₁ ∪ E₂ := by
    rintro j ⟨k, hak, hjb, hdist⟩
    rw [prod_iterate_apply, prod_iterate_apply, Prod.dist_eq, le_max_iff] at hdist
    rcases hdist with h1 | h2
    · exact Or.inl ⟨k, hak, hjb, h1⟩
    · exact Or.inr ⟨k, hak, hjb, h2⟩
  refine le_antisymm ?_ (upperAsymptoticDensity_nonneg _)
  calc upperAsymptoticDensity _
      ≤ upperAsymptoticDensity (E₁ ∪ E₂) := upperAsymptoticDensity_mono hsub
    _ ≤ upperAsymptoticDensity E₁ + upperAsymptoticDensity E₂ := upperAsymptoticDensity_union_le _ _
    _ = 0 := by rw [hz₁ ε hε, hz₂ ε hε, add_zero]

/-- Uniformly continuous surjective factor inheritance for `Dynamics.HasVagueSpecification`. -/
theorem HasVagueSpecification.of_surjective_semiconj_uniformContinuous
    {Z X : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace X] {F : Z → Z} {T : X → X} {φ : Z → X}
    (hφ : UniformContinuous φ) (hsurj : Function.Surjective φ) (hconj : Function.Semiconj φ F T)
    (hF : HasVagueSpecification F) : HasVagueSpecification T := by
  intro x a b hord hlen hcompl
  choose lift hlift using fun k ↦ hsurj (x k)
  obtain ⟨w, hw⟩ := hF lift a b hord hlen hcompl
  refine ⟨φ w, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hφ ε hε
  have hsub : {j : ℕ | ∃ k : ℕ, a k ≤ j ∧ j < b k ∧
      ε ≤ dist (T^[j] (φ w)) (T^[j - a k] (x k))} ⊆
      {j : ℕ | ∃ k : ℕ, a k ≤ j ∧ j < b k ∧
        δ ≤ dist (F^[j] w) (F^[j - a k] (lift k))} := by
    rintro j ⟨k, hak, hjb, hdist⟩
    refine ⟨k, hak, hjb, ?_⟩
    by_contra! hlt
    have h1 := huc hlt
    rw [hconj.iterate_right j w, hconj.iterate_right (j - a k) (lift k), hlift k] at h1
    exact hdist.not_gt h1
  exact le_antisymm ((upperAsymptoticDensity_mono hsub).trans_eq (hw δ hδ))
    (upperAsymptoticDensity_nonneg _)

/-- Compact continuous surjective factor inheritance for `Dynamics.HasVagueSpecification`. -/
theorem HasVagueSpecification.of_surjective_semiconj_compact
    {Z X : Type*} [PseudoMetricSpace Z] [CompactSpace Z] [PseudoMetricSpace X]
    {F : Z → Z} {T : X → X} {φ : Z → X} (hφ : Continuous φ) (hsurj : Function.Surjective φ)
    (hconj : Function.Semiconj φ F T) (hF : HasVagueSpecification F) :
    HasVagueSpecification T :=
  hF.of_surjective_semiconj_uniformContinuous
    (CompactSpace.uniformContinuous_of_continuous hφ) hsurj hconj

/-- Invariance of `Dynamics.HasVagueSpecification` under conjugacy by a uniform equivalence
`e : X ≃ᵤ Y`. -/
theorem hasVagueSpecification_iff_of_uniformEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {T : X → X} {S : Y → Y}
    (hconj : Function.Semiconj e T S) : HasVagueSpecification T ↔ HasVagueSpecification S :=
  ⟨HasVagueSpecification.of_surjective_semiconj_uniformContinuous
      e.uniformContinuous e.surjective hconj,
    HasVagueSpecification.of_surjective_semiconj_uniformContinuous
      e.symm.uniformContinuous e.symm.surjective fun y ↦
        e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])⟩

end InvarianceAndProduct

/-! ### Can–Trilles equivalence with asymptotic average shadowing -/

section CanTrillesEquivalence

private lemma upperAsymptoticDensity_rightEndpoints_eq_zero {a b : ℕ → ℕ}
    (hord : ∀ k : ℕ, a k < b k ∧ b k ≤ a (k + 1))
    (hlen : Tendsto (fun k ↦ b k - a k) atTop atTop) :
    upperAsymptoticDensity {j : ℕ | ∃ k : ℕ, j + 1 = b k} = 0 := by
  classical
  let B : Set ℕ := {j : ℕ | ∃ k : ℕ, j + 1 = b k}
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (upperAsymptoticDensity_nonneg _)
  rw [zero_add]
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ε)
  let M : ℕ := M₀ + 1
  have hM_pos : 0 < M := by omega
  obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hlen M
  have hcard_bound : ∀ n ≥ 1,
      ((Finset.range n).filter (fun j ↦ j ∈ B)).card ≤ K + n / M := fun n hn ↦ by
    let S := (Finset.range n).filter (fun j ↦ j ∈ B)
    let S_low := S.filter (fun j ↦ ∃ k < K, j + 1 = b k)
    let S_high := S.filter (fun j ↦ ¬ ∃ k < K, j + 1 = b k)
    have hsplit : S.card ≤ S_low.card + S_high.card := by
      have hu : S ⊆ S_low ∪ S_high := fun j hj ↦ by
        by_cases h : ∃ k < K, j + 1 = b k
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h⟩)
      exact (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    have hlow : S_low.card ≤ K := by
      have hinj : S_low.card ≤ (Finset.range K).card :=
        Finset.card_le_card_of_injOn (fun j ↦ if h : ∃ k < K, j + 1 = b k then h.choose else 0)
          (fun j hj ↦ by
            have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
            simpa [dite_eq_left h] using h.choose_spec.1)
          (fun j₁ hj₁ j₂ hj₂ heq ↦ by
            have h₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
            have h₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2
            simp only [dite_eq_left h₁, dite_eq_left h₂] at heq
            have hb₁ := h₁.choose_spec.2
            have hb₂ := h₂.choose_spec.2
            have : b h₁.choose = b h₂.choose := by rw [heq]
            omega)
      simpa using hinj
    have hhigh : S_high.card * M ≤ n := by
      have hsub_union : S_high.biUnion (fun j ↦ Finset.Ico (j + 1 - M) (j + 1)) ⊆
          Finset.range n := by
        intro t ht
        rcases Finset.mem_biUnion.mp ht with ⟨j, hj, htI⟩
        rw [Finset.mem_Ico] at htI
        have hjS := Finset.mem_filter.mp (Finset.mem_filter.mp hj).1
        rw [Finset.mem_range] at hjS
        exact Finset.mem_range.mpr (by omega)
      have hdisj : (S_high : Set ℕ).PairwiseDisjoint
          (fun j ↦ Finset.Ico (j + 1 - M) (j + 1)) := by
        intro j₁ hj₁ j₂ hj₂ hne
        rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hj₁ hj₂
        have hB₁ := hj₁.1.2
        have hB₂ := hj₂.1.2
        rcases hB₁ with ⟨k₁, hk₁⟩
        rcases hB₂ with ⟨k₂, hk₂⟩
        have hk₁K : K ≤ k₁ := by
          by_contra! hlt
          exact hj₁.2 ⟨k₁, hlt, hk₁⟩
        have hk₂K : K ≤ k₂ := by
          by_contra! hlt
          exact hj₂.2 ⟨k₂, hlt, hk₂⟩
        have hk_ne : k₁ ≠ k₂ := fun heq ↦ hne (by subst heq; omega)
        have hM₁ : M ≤ b k₁ - a k₁ := hK k₁ hk₁K
        have hM₂ : M ≤ b k₂ - a k₂ := hK k₂ hk₂K
        rw [Function.onFun_apply, Finset.disjoint_left]
        intro t ht₁ ht₂
        rw [Finset.mem_Ico] at ht₁ ht₂
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · have hba := interval_le_of_lt_le hord hlt
          omega
        · have hba := interval_le_of_lt_le hord hgt
          omega
      have hsum_card := Finset.card_biUnion hdisj
      have hle_n := hsum_card ▸ Finset.card_le_card hsub_union
      rw [Finset.card_range] at hle_n
      have heach : ∑ j ∈ S_high, (Finset.Ico (j + 1 - M) (j + 1)).card = S_high.card * M := by
        calc ∑ j ∈ S_high, (Finset.Ico (j + 1 - M) (j + 1)).card
            = ∑ j ∈ S_high, M := Finset.sum_congr rfl fun j hj ↦ by
              rw [Finset.mem_filter] at hj
              rcases (Finset.mem_filter.mp hj.1).2 with ⟨k, hk⟩
              have hkK : K ≤ k := by
                by_contra! hlt
                exact hj.2 ⟨k, hlt, hk⟩
              have hMk : M ≤ b k - a k := hK k hkK
              rw [Nat.card_Ico]; omega
          _ = S_high.card * M := by rw [Finset.sum_const, smul_eq_mul]
      omega
    have hdiv : S_high.card ≤ n / M := (Nat.le_div_iff_mul_le hM_pos).mpr hhigh
    exact (hsplit.trans (Nat.add_le_add_right hlow _)).trans (Nat.add_le_add_left hdiv K)
  have h1M : (1 : ℝ) / (M : ℝ) < ε := by
    have hM_real : (1 / ε) < (M : ℝ) := hM₀.trans (by exact_mod_cast Nat.lt_succ_self M₀)
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr
      (by rw [div_lt_iff₀ hε, mul_comm] at hM_real; linarith)
  have hev : ∀ᶠ n in atTop,
      ((@Finset.filter ℕ (fun j ↦ j ∈ B) (Classical.decPred _) (Finset.range n)).card : ℝ) /
        (n : ℝ) ≤ (K : ℝ) / (n : ℝ) + 1 / (M : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hcard := hcard_bound n hn
    have hcongr :
        (@Finset.filter ℕ (fun j ↦ j ∈ B) (Classical.decPred _) (Finset.range n)).card =
          ((Finset.range n).filter (fun j ↦ j ∈ B)).card :=
      congrArg Finset.card (@Finset.filter_congr_decidable ℕ (Finset.range n)
        (fun j ↦ j ∈ B) (Classical.decPred _) _)
    rw [hcongr]
    have hcast : (((Finset.range n).filter (fun j ↦ j ∈ B)).card : ℝ) ≤
        (K : ℝ) + (n : ℝ) / (M : ℝ) := by
      have hdiv_le : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hM_pos)]
        exact_mod_cast Nat.div_mul_le_self n M
      exact (Nat.cast_le (α := ℝ)).mpr hcard |>.trans (by push_cast; linarith)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc (((Finset.range n).filter (fun j ↦ j ∈ B)).card : ℝ) / (n : ℝ)
        ≤ ((K : ℝ) + (n : ℝ) / (M : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hcast hn_pos.le
      _ = (K : ℝ) / (n : ℝ) + 1 / (M : ℝ) := by field_simp [hn_pos.ne']
  have hlim_rhs : Tendsto (fun n : ℕ ↦ (K : ℝ) / (n : ℝ) + 1 / (M : ℝ)) atTop
      (𝓝 (0 + 1 / (M : ℝ))) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  have hlimsup : upperAsymptoticDensity B ≤ 1 / (M : ℝ) := by
    rw [upperAsymptoticDensity_def]
    refine (limsup_le_limsup hev (isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      hlim_rhs.isBoundedUnder_le).trans_eq ?_
    rw [hlim_rhs.limsup_eq, zero_add]
  exact hlimsup.trans h1M.le

/-- Asymptotic average shadowing implies Kamae's vague specification property on any bounded
pseudometric space (even without continuity of `T`). -/
theorem HasAsymptoticAvgShadowing.hasVagueSpecification {X : Type*} [PseudoMetricSpace X]
    [BoundedSpace X] {T : X → X} (h : HasAsymptoticAvgShadowing T) :
    HasVagueSpecification T := by
  classical
  intro x a b hord hlen hcompl
  by_cases hne : Nonempty X
  swap
  · exact False.elim (hne ⟨x 0⟩)
  let p₀ : X := Classical.arbitrary X
  let ξ : ℕ → X := fun j ↦
    if hj : ∃ k : ℕ, a k ≤ j ∧ j < b k then T^[j - a hj.choose] (x hj.choose) else p₀
  have hξ_mem : ∀ {k j : ℕ}, a k ≤ j → j < b k → ξ j = T^[j - a k] (x k) := by
    intro k j hak hjb
    have hex : ∃ k' : ℕ, a k' ≤ j ∧ j < b k' := ⟨k, hak, hjb⟩
    simp only [ξ, dite_eq_left hex]
    have hkeq : hex.choose = k := interval_unique_of_lt_le hord hex.choose_spec ⟨hak, hjb⟩
    rw [hkeq]
  let G : Set ℕ := (⋃ k : ℕ, Set.Ico (a k) (b k))ᶜ
  let B : Set ℕ := {j : ℕ | ∃ k : ℕ, j + 1 = b k}
  have hB0 : upperAsymptoticDensity B = 0 := upperAsymptoticDensity_rightEndpoints_eq_zero hord hlen
  have hGB0 : upperAsymptoticDensity (G ∪ B) = 0 :=
    le_antisymm ((upperAsymptoticDensity_union_le G B).trans (by rw [hcompl, hB0, add_zero]))
      (upperAsymptoticDensity_nonneg _)
  have hξ_aapo : IsAsymptoticAvgPseudoOrbit T ξ := by
    rw [isAsymptoticAvgPseudoOrbit_iff, Metric.tendsto_atTop]
    intro ε hε
    let D : ℝ := Metric.diam (Set.univ : Set X)
    have hD : 0 ≤ D := Metric.diam_nonneg
    have hD1 : 0 < D + 1 := by linarith
    have hlim_GB : Tendsto (fun n : ℕ ↦
        ((@Finset.filter ℕ (fun j ↦ j ∈ G ∪ B) (Classical.decPred _) (Finset.range n)).card : ℝ) /
          (n : ℝ)) atTop (𝓝 0) :=
      tendsto_zero_of_upperAsymptoticDensity_eq_zero hGB0
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_GB) (ε / (D + 1)) (div_pos hε hD1)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (avg_dist_nonneg _ _ n)]
    let bad := @Finset.filter ℕ (fun j ↦ j ∈ G ∪ B) (Classical.decPred _) (Finset.range n)
    have hbd : ∀ j < n, dist (T (ξ j)) (ξ (j + 1)) ≤ D := fun _ _ ↦
      Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
        (Set.mem_univ _) (Set.mem_univ _)
    have hgood : ∀ j < n, j ∉ bad → dist (T (ξ j)) (ξ (j + 1)) ≤ 0 := fun j hj hnot ↦ by
      have hj_not_GB : j ∉ G ∪ B := fun hm ↦ by
        apply hnot
        exact (@Finset.mem_filter ℕ (fun j ↦ j ∈ G ∪ B) (Classical.decPred _)
          (Finset.range n) j).mpr ⟨Finset.mem_range.mpr hj, hm⟩
      have hj_in_U : j ∈ ⋃ k : ℕ, Set.Ico (a k) (b k) := by
        by_contra hnotU; exact hj_not_GB (Or.inl hnotU)
      rcases Set.mem_iUnion.mp hj_in_U with ⟨k, hak, hjb⟩
      have hj1_ne : j + 1 ≠ b k := fun heq ↦ hj_not_GB (Or.inr ⟨k, heq⟩)
      have hj1_lt : j + 1 < b k := lt_of_le_of_ne hjb hj1_ne
      rw [hξ_mem hak hjb, hξ_mem (hak.trans (Nat.le_succ j)) hj1_lt,
        show j + 1 - a k = (j - a k) + 1 by omega, Function.iterate_succ_apply', dist_self]
    have hratio : (bad.card : ℝ) / (n : ℝ) ≤ ε / (D + 1) := by
      have hn_lt := hN n (le_trans (le_max_left _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _))] at hn_lt
      exact hn_lt.le
    refine avg_dist_lt_of_bad_ratio (fun j ↦ T (ξ j)) (fun j ↦ ξ (j + 1)) hn1 bad hD le_rfl
      hbd hgood hratio ?_
    calc (ε / (D + 1)) * D + 0 = ε * (D / (D + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hD1).mpr (by linarith)) hε
      _ = ε := mul_one ε
  obtain ⟨z, hz⟩ := h ξ hξ_aapo
  refine ⟨z, fun ε hε ↦ ?_⟩
  have hsub : {j : ℕ | ∃ k : ℕ, a k ≤ j ∧ j < b k ∧ ε ≤ dist (T^[j] z) (T^[j - a k] (x k))} ⊆
      {j : ℕ | ε ≤ dist (T^[j] z) (ξ j)} := by
    rintro j ⟨k, hak, hjb, hdist⟩
    rwa [Set.mem_ofPred_eq, hξ_mem hak hjb]
  exact le_antisymm
    ((upperAsymptoticDensity_mono hsub).trans_eq
      (upperAsymptoticDensity_eq_zero_of_cesaro_tendsto_zero hz hε))
    (upperAsymptoticDensity_nonneg _)

private def stageM (C L : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => stageM C L m + C m * L m

private lemma stageM_strictMono {C L : ℕ → ℕ} (hC : ∀ m, 1 ≤ C m) (hL : ∀ m, 1 ≤ L m) :
    StrictMono (stageM C L) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    change stageM C L m < stageM C L m + C m * L m
    have := hC m; have := hL m; nlinarith

private def stagePref (C : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, C i

private lemma stagePref_zero (C : ℕ → ℕ) : stagePref C 0 = 0 := by simp [stagePref]

private lemma stagePref_succ (C : ℕ → ℕ) (m : ℕ) : stagePref C (m + 1) = stagePref C m + C m :=
  Finset.sum_range_succ C m

private lemma stagePref_strictMono {C : ℕ → ℕ} (hC : ∀ m, 1 ≤ C m) : StrictMono (stagePref C) :=
  strictMono_nat_of_lt_succ fun m ↦ by rw [stagePref_succ]; exact Nat.lt_add_of_pos_right (hC m)

private noncomputable def stageIdx (C : ℕ → ℕ) (hC : ∀ m, 1 ≤ C m) (k : ℕ) : ℕ :=
  Nat.find (⟨k, lt_of_lt_of_le (Nat.lt_succ_self k)
    ((stagePref_strictMono hC).id_le (k + 1))⟩ : ∃ m : ℕ, k < stagePref C (m + 1))

private lemma stageIdx_spec (C : ℕ → ℕ) (hC : ∀ m, 1 ≤ C m) (k : ℕ) :
    stagePref C (stageIdx C hC k) ≤ k ∧ k < stagePref C (stageIdx C hC k + 1) := by
  classical
  let hex : ∃ m : ℕ, k < stagePref C (m + 1) :=
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) ((stagePref_strictMono hC).id_le (k + 1))⟩
  refine ⟨?_, Nat.find_spec hex⟩
  change stagePref C (Nat.find hex) ≤ k
  cases hm : Nat.find hex with
  | zero => simp [stagePref]
  | succ m' =>
    exact Nat.le_of_not_lt (Nat.find_min hex (by rw [hm]; exact Nat.lt_succ_self m'))

private lemma stageIdx_unique {C : ℕ → ℕ} (hC : ∀ m, 1 ≤ C m) {k m : ℕ}
    (h1 : stagePref C m ≤ k) (h2 : k < stagePref C (m + 1)) : stageIdx C hC k = m := by
  have hsp := stageIdx_spec C hC k
  have hmono := stagePref_strictMono hC
  rcases lt_trichotomy (stageIdx C hC k) m with hlt | heq | hgt
  · exact absurd (lt_of_lt_of_le hsp.2 (hmono.monotone hlt)) (not_lt_of_ge h1)
  · exact heq
  · exact absurd (lt_of_lt_of_le h2 (hmono.monotone hgt)) (not_lt_of_ge hsp.1)

private noncomputable def blockA (C L : ℕ → ℕ) (hC : ∀ m, 1 ≤ C m) (k : ℕ) : ℕ :=
  let m := stageIdx C hC k
  stageM C L m + (k - stagePref C m) * L m

private noncomputable def blockB (C L : ℕ → ℕ) (hC : ∀ m, 1 ≤ C m) (k : ℕ) : ℕ :=
  blockA C L hC k + L (stageIdx C hC k)

private lemma block_ba_eq {C L : ℕ → ℕ} (hC : ∀ m, 1 ≤ C m) (k : ℕ) :
    blockB C L hC k = blockA C L hC (k + 1) := by
  let m := stageIdx C hC k
  let q := k - stagePref C m
  have hsp := stageIdx_spec C hC k
  have hq_lt : q < C m := by
    have h1 := hsp.1; have h2 := hsp.2; rw [stagePref_succ] at h2
    change stagePref C m ≤ k at h1; change k < stagePref C m + C m at h2
    dsimp only [q]; omega
  have hk_eq : k = stagePref C m + q := by
    have h1 := hsp.1; change stagePref C m ≤ k at h1; dsimp only [q]; omega
  by_cases hlast : q + 1 < C m
  · have hs1 : stageIdx C hC (k + 1) = m :=
      stageIdx_unique hC (by omega) (by rw [stagePref_succ]; omega)
    dsimp only [blockB, blockA]
    rw [hs1, show k + 1 - stagePref C m = q + 1 by omega]
    change stageM C L m + q * L m + L m = stageM C L m + (q + 1) * L m
    rw [add_mul, one_mul, add_assoc]
  · have hq_top : q + 1 = C m := by omega
    have hk1 : k + 1 = stagePref C (m + 1) := by rw [stagePref_succ]; omega
    have hs1 : stageIdx C hC (k + 1) = m + 1 :=
      stageIdx_unique hC hk1.ge (by
        rw [hk1]; conv_rhs => rw [stagePref_succ]
        exact Nat.lt_add_of_pos_right (hC (m + 1)))
    dsimp only [blockB, blockA]
    rw [hs1, show k + 1 - stagePref C (m + 1) = 0 by omega, zero_mul, add_zero]
    change stageM C L m + q * L m + L m = stageM C L m + C m * L m
    rw [← hq_top, add_mul, one_mul, add_assoc]

private lemma stageIdx_tendsto {C : ℕ → ℕ} (hC : ∀ m, 1 ≤ C m) :
    Tendsto (stageIdx C hC) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro m₀
  refine ⟨stagePref C m₀, fun k hk ↦ ?_⟩
  by_contra! hlt
  have h2 := (stageIdx_spec C hC k).2
  have hle := (stagePref_strictMono hC).monotone (by omega : stageIdx C hC k + 1 ≤ m₀)
  omega

private lemma block_iUnion_eq_univ {C L : ℕ → ℕ} (hC : ∀ m, 1 ≤ C m) (hL : ∀ m, 1 ≤ L m) :
    (⋃ k : ℕ, Set.Ico (blockA C L hC k) (blockB C L hC k)) = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun j ↦ ?_
  have hord : ∀ k, blockA C L hC k < blockB C L hC k ∧
      blockB C L hC k ≤ blockA C L hC (k + 1) := fun k ↦
    ⟨by dsimp only [blockB]; have := hL (stageIdx C hC k); omega, (block_ba_eq hC k).le⟩
  have hmono_b : StrictMono (blockB C L hC) := strictMono_nat_of_lt_succ fun k ↦
    (hord k).2.trans_lt (hord (k + 1)).1
  have hex : ∃ k : ℕ, j < blockB C L hC k :=
    ⟨j + 1, lt_of_le_of_lt (hmono_b.id_le j) (hmono_b (Nat.lt_succ_self j))⟩
  let k := Nat.find hex
  refine Set.mem_iUnion.mpr ⟨k, Set.mem_Ico.mpr ⟨?_, Nat.find_spec hex⟩⟩
  cases hk : k with
  | zero =>
    have hs0 : stageIdx C hC 0 = 0 :=
      stageIdx_unique hC (by simp [stagePref])
        (by rw [stagePref_succ, stagePref_zero, Nat.zero_add]; exact hC 0)
    simp [blockA, hs0, stagePref_zero, stageM]
  | succ k' =>
    have hnot : ¬ j < blockB C L hC k' :=
      Nat.find_min hex (show k' < Nat.find hex by change k' < k; rw [hk]; exact Nat.lt_succ_self k')
    rw [← block_ba_eq hC k']; omega

private lemma block_stage_bounds {C L : ℕ → ℕ} (hC : ∀ m, 1 ≤ C m) (hL : ∀ m, 1 ≤ L m)
    {k m : ℕ} (h1 : stageM C L m ≤ blockA C L hC k) (h2 : blockA C L hC k < stageM C L (m + 1)) :
    stageIdx C hC k = m := by
  have hmono := stageM_strictMono hC hL
  have hsp := stageIdx_spec C hC k
  have hq : k - stagePref C (stageIdx C hC k) < C (stageIdx C hC k) := by
    have := hsp.2; rw [stagePref_succ] at this; have := hsp.1; omega
  have hlo : stageM C L (stageIdx C hC k) ≤ blockA C L hC k := Nat.le_add_right _ _
  have hhi : blockB C L hC k ≤ stageM C L (stageIdx C hC k + 1) := by
    dsimp only [blockB, blockA]
    change stageM C L (stageIdx C hC k) + _ + _ ≤ stageM C L (stageIdx C hC k) + _
    have : (k - stagePref C (stageIdx C hC k) + 1) * L (stageIdx C hC k) ≤
        C (stageIdx C hC k) * L (stageIdx C hC k) := Nat.mul_le_mul_right _ hq
    linarith
  have hlt : blockA C L hC k < blockB C L hC k := by
    dsimp only [blockB]; have := hL (stageIdx C hC k); omega
  rcases lt_trichotomy (stageIdx C hC k) m with hltm | heq | hgtm
  · exact absurd ((hlt.trans_le hhi).trans_le (hmono.monotone hltm)) (not_lt_of_ge h1)
  · exact heq
  · exact absurd h2 (not_lt_of_ge ((hmono.monotone (by omega : m + 1 ≤ stageIdx C hC k)).trans hlo))

/-- On a compact pseudometric space, every continuous map with Kamae's vague specification
property has the asymptotic average shadowing property. -/
theorem HasVagueSpecification.hasAsymptoticAvgShadowing {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) (h : HasVagueSpecification T) :
    HasAsymptoticAvgShadowing T := by
  classical
  intro ξ hξ
  let D : ℝ := Metric.diam (Set.univ : Set X)
  have hD : 0 ≤ D := Metric.diam_nonneg
  let L : ℕ → ℕ := fun m ↦ m + 1
  have hL : ∀ m : ℕ, 1 ≤ L m := fun m ↦ Nat.succ_pos m
  let ε_seq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hε_seq : ∀ m : ℕ, 0 < ε_seq m := fun m ↦ by positivity
  choose δ hδ_pos hδ_spec using fun m ↦ exists_delta_iterate_lt_of_compact hT (hε_seq m) (L m)
  have hK_ex : ∀ m : ℕ, ∃ K : ℕ, 1 ≤ K ∧ ∀ n ≥ K,
      (∑ j ∈ Finset.range n, dist (T (ξ j)) (ξ (j + 1))) / (n : ℝ) <
        ε_seq m * δ m / ((2 * L m + 1) * (D + 1)) := fun m ↦ by
    have hη : 0 < ε_seq m * δ m / ((2 * L m + 1) * (D + 1)) := by
      have := hδ_pos m; have := hε_seq m
      exact div_pos (mul_pos (hε_seq m) (hδ_pos m))
        (mul_pos (by positivity) (add_pos_of_nonneg_of_pos hD zero_lt_one))
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hξ) _ hη
    exact ⟨max K 1, le_max_right _ _, fun n hn ↦ by
      have hn' := hK n (le_trans (le_max_left _ _) hn)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (avg_dist_nonneg _ _ n)] at hn'⟩
  choose K hK_pos hK_spec using hK_ex
  let need : ℕ → ℕ → ℕ := fun m prev ↦
    max (max (K m) (K (m + 1))) ((m + 2) * (L (m + 1) + L m + prev))
  let M : ℕ → ℕ := Nat.rec 0 fun k prev ↦ prev + max 1 (need k prev / L k + 1) * L k
  let C : ℕ → ℕ := fun m ↦ max 1 (need m (M m) / L m + 1)
  have hC : ∀ m, 1 ≤ C m := fun _ ↦ le_max_left _ _
  have hM_eq : M = stageM C L := funext fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => change M m + C m * L m = stageM C L m + C m * L m; rw [ih]
  have hM0 : M 0 = 0 := rfl
  have hM_succ : ∀ m, M (m + 1) = M m + C m * L m := fun _ ↦ rfl
  have hM_mono : StrictMono M := hM_eq ▸ stageM_strictMono hC hL
  have hneed_le : ∀ m, need m (M m) ≤ M (m + 1) := fun m ↦ by
    have hdiv : need m (M m) < (need m (M m) / L m + 1) * L m := by
      have := Nat.div_add_mod (need m (M m)) (L m)
      have := Nat.mod_lt (need m (M m)) (hL m)
      nlinarith
    have hle : (need m (M m) / L m + 1) * L m ≤ C m * L m :=
      Nat.mul_le_mul_right _ (le_max_right _ _)
    rw [hM_succ]; omega
  let a := blockA C L hC
  let b := blockB C L hC
  have hord : ∀ k : ℕ, a k < b k ∧ b k ≤ a (k + 1) := fun k ↦
    ⟨by dsimp only [a, b, blockB]; have := hL (stageIdx C hC k); omega, (block_ba_eq hC k).le⟩
  have hlen : Tendsto (fun k ↦ b k - a k) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M₀ ↦ ?_
    obtain ⟨K₀, hK₀⟩ := tendsto_atTop_atTop.mp (stageIdx_tendsto hC) M₀
    refine ⟨K₀, fun k hk ↦ ?_⟩
    have := hK₀ k hk
    dsimp only [a, b, blockB, L]; rw [Nat.add_sub_cancel_left]; omega
  have hIco_univ : (⋃ k : ℕ, Set.Ico (a k) (b k)) = Set.univ := block_iUnion_eq_univ hC hL
  have hcompl : upperAsymptoticDensity (⋃ k : ℕ, Set.Ico (a k) (b k))ᶜ = 0 := by
    rw [hIco_univ, Set.compl_univ, upperAsymptoticDensity_empty]
  obtain ⟨z, hz⟩ := h (fun k ↦ ξ (a k)) a b hord hlen hcompl
  refine ⟨z, Metric.tendsto_atTop.mpr fun η hη ↦ ?_⟩
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (4 / η)
  let P : ℕ := P₀ + 1
  have hP_pos : (0 : ℝ) < P := by positivity
  have hP_inv : 1 / (P : ℝ) < η / 4 := by
    have h1 : 4 / η < (P : ℝ) := hP₀.trans (by exact_mod_cast Nat.lt_succ_self P₀)
    have h2 : 4 < (P : ℝ) * η := (div_lt_iff₀ hη).mp h1
    exact (div_lt_div_iff₀ hP_pos (by norm_num : (0 : ℝ) < 4)).mpr (by linarith)
  let E_P : Set ℕ := {j : ℕ | ∃ k : ℕ, a k ≤ j ∧ j < b k ∧
    (1 / (P : ℝ)) ≤ dist (T^[j] z) (T^[j - a k] (ξ (a k)))}
  have hlim_EP := tendsto_zero_of_upperAsymptoticDensity_eq_zero (hz (1 / (P : ℝ)) (by positivity))
  obtain ⟨N_EP, hN_EP⟩ := (Metric.tendsto_atTop.mp hlim_EP) (η / (4 * (D + 1)))
    (div_pos hη (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hD zero_lt_one)))
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max (4 / η) (24 * (D + 1) / η))
  let m₁ : ℕ := max m₀ 2
  obtain ⟨m₂, hm₂⟩ := tendsto_atTop_atTop.mp hM_mono.tendsto_atTop N_EP
  let m_start : ℕ := max m₁ m₂
  refine ⟨M m_start, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (hM0 ▸ hM_mono (by positivity : 0 < m_start)) hn
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (avg_dist_nonneg _ _ n)]
  have hex_m : ∃ m : ℕ, n < M (m + 1) :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hM_mono.id_le (n + 1))⟩
  let m := Nat.find hex_m
  have hm2 : n < M (m + 1) := Nat.find_spec hex_m
  have hm_ge : m_start ≤ m := by
    by_contra! hlt
    exact absurd (lt_of_le_of_lt hn (lt_of_lt_of_le hm2 (hM_mono.monotone hlt))) (lt_irrefl _)
  have hm_ge_m1 : m₁ ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm_ge_m2 : m₂ ≤ m := le_trans (le_max_right _ _) hm_ge
  have hm_pos : 0 < m := by dsimp [m₁] at hm_ge_m1; omega
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm1 : M m ≤ n := by
    cases hm' : m with
    | zero => omega
    | succ m' =>
      exact Nat.le_of_not_lt (Nat.find_min hex_m (show m' < Nat.find hex_m by
        change m' < m; rw [hm']; exact Nat.lt_succ_self m'))
  have hn_ge_NEP : N_EP ≤ n := le_trans (hm₂ m hm_ge_m2) hm1
  have hneed_prev := hneed_le (m - 1)
  rw [Nat.sub_add_cancel hm_pos] at hneed_prev
  have hK_prev : K (m - 1) ≤ M m :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hneed_prev
  have hK_curr : K m ≤ M m := by
    have h1 : K (m - 1 + 1) ≤ M m :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hneed_prev
    rwa [Nat.sub_add_cancel hm_pos] at h1
  have hprev_le : (m + 1) * (L m + L (m - 1) + M (m - 1)) ≤ n := by
    have h1 : (m - 1 + 2) * (L (m - 1 + 1) + L (m - 1) + M (m - 1)) ≤ M m :=
      le_trans (le_max_right _ _) hneed_prev
    rw [show m - 1 + 2 = m + 1 by omega, Nat.sub_add_cancel hm_pos] at h1
    exact le_trans h1 hm1
  let badSteps₁ := @Finset.filter ℕ (fun i ↦ δ (m - 1) ≤ dist (T (ξ i)) (ξ (i + 1)))
    (Classical.decPred _) (Finset.range (M m))
  let badSteps₂ := @Finset.filter ℕ (fun i ↦ δ m ≤ dist (T (ξ i)) (ξ (i + 1)))
    (Classical.decPred _) (Finset.range n)
  let bad₁ := badSteps₁.biUnion (fun i ↦ Finset.Icc (i - L (m - 1)) (i + L (m - 1))) ∪
    Finset.Ico (M m - L (m - 1)) (M m)
  let bad₂ := badSteps₂.biUnion (fun i ↦ Finset.Icc (i - L m) (i + L m)) ∪
    Finset.Ico (n - L m) n
  let badEP := @Finset.filter ℕ (fun j ↦ j ∈ E_P) (Classical.decPred _) (Finset.range n)
  let bad := Finset.range (M (m - 1)) ∪ bad₁ ∪ bad₂ ∪ badEP
  have hsteps_bound : ∀ (N' k : ℕ), K k ≤ N' → N' ≤ n → m - 1 ≤ k →
      ((@Finset.filter ℕ (fun i ↦ δ k ≤ dist (T (ξ i)) (ξ (i + 1)))
        (Classical.decPred _) (Finset.range N')).card : ℝ) * (2 * L k + 1) ≤
        (n : ℝ) / ((m : ℝ) * (D + 1)) := by
    intro N' k hKN' hN'n hmk
    have hD1_pos : 0 < D + 1 := add_pos_of_nonneg_of_pos hD zero_lt_one
    have hN'_real_pos : (0 : ℝ) < N' :=
      Nat.cast_pos.mpr ((hK_pos k).trans hKN')
    have havg := hK_spec k N' hKN'
    have hmarkov := markov_filter_card_mul_le_sum (u := fun i ↦ dist (T (ξ i)) (ξ (i + 1)))
      (fun _ ↦ dist_nonneg) (δ k) N'
    have hδk := hδ_pos k
    have hcard :
        (((@Finset.filter ℕ (fun i ↦ δ k ≤ dist (T (ξ i)) (ξ (i + 1)))
          (Classical.decPred _) (Finset.range N')).card : ℝ)) * (2 * L k + 1) ≤
          (N' : ℝ) * ε_seq k / (D + 1) := by
      have hm_le : (((@Finset.filter ℕ (fun i ↦ δ k ≤ dist (T (ξ i)) (ξ (i + 1)))
          (Classical.decPred _) (Finset.range N')).card : ℝ)) ≤
          (N' : ℝ) * (ε_seq k * δ k / ((2 * L k + 1) * (D + 1))) / δ k := by
        rw [le_div_iff₀ hδk]
        exact hmarkov.trans (((div_lt_iff₀ hN'_real_pos).mp havg).le.trans (by ring_nf; rfl))
      have hne : (2 * (L k : ℝ) + 1) ≠ 0 := by positivity
      calc _ ≤ ((N' : ℝ) * (ε_seq k * δ k / ((2 * L k + 1) * (D + 1))) / δ k) * (2 * L k + 1) :=
            mul_le_mul_of_nonneg_right hm_le (by positivity)
        _ = (N' : ℝ) * ε_seq k / (D + 1) := by field_simp [hδk.ne', hne, hD1_pos.ne']
    have hεk_le : ε_seq k ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le hm_real (by exact_mod_cast (by omega : m ≤ k + 1))
    have hN'n_r : (N' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN'n
    refine hcard.trans ?_
    rw [div_le_div_iff₀ hD1_pos (mul_pos hm_real hD1_pos)]
    calc (N' : ℝ) * ε_seq k * ((m : ℝ) * (D + 1))
        ≤ (n : ℝ) * (1 / (m : ℝ)) * ((m : ℝ) * (D + 1)) := by gcongr
      _ = (n : ℝ) * (D + 1) := by field_simp [hm_real.ne']
  have hbad₁_card : (bad₁.card : ℝ) ≤ (badSteps₁.card : ℝ) * (2 * L (m - 1) + 1) + L (m - 1) := by
    have h1 : (badSteps₁.biUnion (fun i ↦ Finset.Icc (i - L (m - 1)) (i + L (m - 1)))).card ≤
        badSteps₁.card * (2 * L (m - 1) + 1) :=
      (Finset.card_biUnion_le).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ by
        rw [Nat.card_Icc]; omega)
    have h2 : (Finset.Ico (M m - L (m - 1)) (M m)).card ≤ L (m - 1) := by
      rw [Nat.card_Ico]; omega
    exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  have hbad₂_card : (bad₂.card : ℝ) ≤ (badSteps₂.card : ℝ) * (2 * L m + 1) + L m := by
    have h1 : (badSteps₂.biUnion (fun i ↦ Finset.Icc (i - L m) (i + L m))).card ≤
        badSteps₂.card * (2 * L m + 1) :=
      (Finset.card_biUnion_le).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ by
        rw [Nat.card_Icc]; omega)
    have h2 : (Finset.Ico (n - L m) n).card ≤ L m := by rw [Nat.card_Ico]; omega
    exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  have hst₁ : (badSteps₁.card : ℝ) * (2 * L (m - 1) + 1) ≤ (n : ℝ) / (m : ℝ) :=
    (hsteps_bound (M m) (m - 1) hK_prev hm1 le_rfl).trans
      (div_le_div_of_nonneg_left hn_real.le hm_real
        (le_mul_of_one_le_right hm_real.le (by linarith)))
  have hst₂ : (badSteps₂.card : ℝ) * (2 * L m + 1) ≤ (n : ℝ) / (m : ℝ) :=
    (hsteps_bound n m (le_trans hK_curr hm1) le_rfl (by omega)).trans
      (div_le_div_of_nonneg_left hn_real.le hm_real
        (le_mul_of_one_le_right hm_real.le (by linarith)))
  have hLsum : (Nat.cast (M (m - 1)) : ℝ) + (Nat.cast (L (m - 1)) : ℝ) + (Nat.cast (L m) : ℝ) ≤
      (n : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_real]
    exact_mod_cast le_trans (by nlinarith) hprev_le
  have hEP_ratio : (badEP.card : ℝ) / (n : ℝ) ≤ η / (4 * (D + 1)) := by
    have hn_lt := hN_EP n hn_ge_NEP
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _))] at hn_lt
    exact hn_lt.le
  have hEP_card : (badEP.card : ℝ) ≤ (η / (4 * (D + 1))) * (n : ℝ) :=
    (div_le_iff₀ hn_real).mp hEP_ratio
  have hbad_nat : bad.card ≤ M (m - 1) + bad₁.card + bad₂.card + badEP.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (by rw [Finset.card_range])) _)) _)
  have hm_gt : (24 * (D + 1) / η) < (m : ℝ) := by
    have h1 : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left m₀ 2) hm_ge_m1
    exact lt_of_lt_of_le ((le_max_right (4 / η) (24 * (D + 1) / η)).trans_lt hm₀) h1
  have hm_inv_eta : 1 / (m : ℝ) < η / 4 := by
    have h1 : 4 / η < (m : ℝ) := by
      have hm₀' : 4 / η < (m₀ : ℝ) := (le_max_left _ _).trans_lt hm₀
      exact lt_of_lt_of_le hm₀' (by exact_mod_cast le_trans (le_max_left m₀ 2) hm_ge_m1)
    have h2 : 4 < (m : ℝ) * η := (div_lt_iff₀ hη).mp h1
    exact (div_lt_div_iff₀ hm_real (by norm_num : (0 : ℝ) < 4)).mpr (by linarith)
  have hbad_ratio : (bad.card : ℝ) / (n : ℝ) ≤ 3 / (m : ℝ) + η / (4 * (D + 1)) := by
    have hbad_cast : (bad.card : ℝ) ≤
        (Nat.cast (M (m - 1)) : ℝ) + (bad₁.card : ℝ) + (bad₂.card : ℝ) + (badEP.card : ℝ) := by
      exact_mod_cast hbad_nat
    have hsum_le : (bad.card : ℝ) ≤ 3 * ((n : ℝ) / (m : ℝ)) + (η / (4 * (D + 1))) * (n : ℝ) := by
      linarith
    rw [div_le_iff₀ hn_real]
    linarith [show (3 / (m : ℝ) + η / (4 * (D + 1))) * (n : ℝ) =
        3 * ((n : ℝ) / (m : ℝ)) + (η / (4 * (D + 1))) * (n : ℝ) by ring]
  refine avg_dist_lt_of_bad_ratio (fun j ↦ T^[j] z) ξ hn_pos bad hD (by positivity : 0 ≤ η / 2)
    (fun _ _ ↦ Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
      (Set.mem_univ _) (Set.mem_univ _))
    (fun j hj hnot ↦ ?_) hbad_ratio ?_
  · have hnotEP : j ∉ E_P := fun hm ↦ hnot (Finset.mem_union_right _
      ((@Finset.mem_filter ℕ (fun j ↦ j ∈ E_P) (Classical.decPred _)
        (Finset.range n) j).mpr ⟨Finset.mem_range.mpr hj, hm⟩))
    have hnot_pre : ¬ j < M (m - 1) := fun hlt ↦
      hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_range.mpr hlt))))
    have hnot1 : j ∉ bad₁ := fun hm ↦
      hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
    have hnot2 : j ∉ bad₂ := fun hm ↦
      hnot (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    have hj_mem_U : j ∈ ⋃ k : ℕ, Set.Ico (a k) (b k) := by rw [hIco_univ]; trivial
    rcases Set.mem_iUnion.mp hj_mem_U with ⟨k, hak, hjb⟩
    have hz_step : dist (T^[j] z) (T^[j - a k] (ξ (a k))) ≤ 1 / (P : ℝ) := by
      by_contra! hgt
      exact hnotEP ⟨k, hak, hjb, hgt.le⟩
    have hblock_step : dist (T^[j - a k] (ξ (a k))) (ξ j) ≤ 1 / (m : ℝ) := by
      rcases lt_or_ge j (M m) with hlt_M | hge_M
      · have hM_lo : M (m - 1) ≤ a k := Nat.le_of_not_lt fun hlt_a ↦ by
          have hs_lt : stageIdx C hC k < m - 1 := Nat.lt_of_not_ge fun hge_s ↦
            Nat.not_le_of_gt hlt_a ((hM_mono.monotone hge_s).trans
              (hM_eq ▸ Nat.le_add_right (stageM C L (stageIdx C hC k)) _))
          have hba : b k ≤ M (m - 1) := by
            have hq : k - stagePref C (stageIdx C hC k) < C (stageIdx C hC k) := by
              have hsp := stageIdx_spec C hC k; have := hsp.2; rw [stagePref_succ] at this; omega
            have h1 : b k ≤ stageM C L (stageIdx C hC k + 1) := by
              dsimp only [b, a, blockB, blockA]
              change stageM C L (stageIdx C hC k) + _ + _ ≤ stageM C L (stageIdx C hC k) + _
              linarith [Nat.mul_le_mul_right (L (stageIdx C hC k)) hq]
            exact h1.trans (hM_eq ▸ (stageM_strictMono hC hL).monotone hs_lt)
          omega
        have hM_hi : a k < M m := lt_of_le_of_lt hak hlt_M
        have hsk_eq : stageIdx C hC k = m - 1 := by
          refine block_stage_bounds hC hL (hM_eq ▸ hM_lo) ?_
          rw [← hM_eq, Nat.sub_add_cancel hm_pos]; exact hM_hi
        have hb_eq : b k = a k + L (m - 1) := by dsimp only [b, a, blockB]; rw [hsk_eq]
        have hbad_tail : ¬ M m - L (m - 1) ≤ j := fun hge ↦
          hnot1 (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hge, hlt_M⟩))
        have hak_lt_Mm : a k + L (m - 1) ≤ M m := by
          have hq : k - stagePref C (stageIdx C hC k) < C (stageIdx C hC k) := by
            have hsp := stageIdx_spec C hC k; have := hsp.2; rw [stagePref_succ] at this; omega
          have h1 : b k ≤ M (m - 1 + 1) := by
            dsimp only [b, a, blockB, blockA]; rw [hsk_eq, hM_succ, ← hM_eq]
            linarith [Nat.mul_le_mul_right (L (m - 1)) (hsk_eq ▸ hq)]
          rwa [Nat.sub_add_cancel hm_pos, hb_eq] at h1
        have hsteps_good : ∀ t < L (m - 1), dist (T (ξ (a k + t))) (ξ (a k + t + 1)) < δ (m - 1) :=
          fun t ht ↦ by
            by_contra! hge
            exact hnot1 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨a k + t, (@Finset.mem_filter ℕ _ (Classical.decPred _)
                (Finset.range (M m)) (a k + t)).mpr
                  ⟨Finset.mem_range.mpr (by omega), hge⟩,
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩))
        have hj_sub : j - a k ≤ L (m - 1) := by rw [hb_eq] at hjb; omega
        have hspec := hδ_spec (m - 1) ξ (a k) hsteps_good (j - a k) hj_sub
        rw [show a k + (j - a k) = j by omega] at hspec
        have hε_eq : ε_seq (m - 1) = 1 / (m : ℝ) := by
          dsimp only [ε_seq]; norm_cast; rw [Nat.sub_add_cancel hm_pos]
        exact hε_eq ▸ hspec.le
      · have hM_lo : M m ≤ a k := Nat.le_of_not_lt fun hlt_a ↦ by
          have hs_lt : stageIdx C hC k < m := Nat.lt_of_not_ge fun hge_s ↦
            Nat.not_le_of_gt hlt_a ((hM_mono.monotone hge_s).trans
              (hM_eq ▸ Nat.le_add_right (stageM C L (stageIdx C hC k)) _))
          have hba : b k ≤ M m := by
            have hq : k - stagePref C (stageIdx C hC k) < C (stageIdx C hC k) := by
              have hsp := stageIdx_spec C hC k; have := hsp.2; rw [stagePref_succ] at this; omega
            have h1 : b k ≤ stageM C L (stageIdx C hC k + 1) := by
              dsimp only [b, a, blockB, blockA]
              change stageM C L (stageIdx C hC k) + _ + _ ≤ stageM C L (stageIdx C hC k) + _
              linarith [Nat.mul_le_mul_right (L (stageIdx C hC k)) hq]
            exact h1.trans (hM_eq ▸ (stageM_strictMono hC hL).monotone hs_lt)
          omega
        have hM_hi : a k < M (m + 1) := lt_of_le_of_lt hak (lt_of_lt_of_le hj hm2.le)
        have hsk_eq : stageIdx C hC k = m :=
          block_stage_bounds hC hL (hM_eq ▸ hM_lo) (hM_eq ▸ hM_hi)
        have hb_eq : b k = a k + L m := by dsimp only [b, a, blockB]; rw [hsk_eq]
        have hbad_tail : ¬ n - L m ≤ j := fun hge ↦
          hnot2 (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hge, hj⟩))
        have hak_lt_n : a k + L m ≤ n := by
          have : b k ≤ n := by
            by_contra! hgt
            exact hbad_tail (by rw [hb_eq] at hgt; omega)
          rwa [hb_eq] at this
        have hsteps_good : ∀ t < L m, dist (T (ξ (a k + t))) (ξ (a k + t + 1)) < δ m :=
          fun t ht ↦ by
            by_contra! hge
            exact hnot2 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨a k + t, (@Finset.mem_filter ℕ _ (Classical.decPred _)
                (Finset.range n) (a k + t)).mpr ⟨Finset.mem_range.mpr (by omega), hge⟩,
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩))
        have hj_sub : j - a k ≤ L m := by rw [hb_eq] at hjb; omega
        have hspec := hδ_spec m ξ (a k) hsteps_good (j - a k) hj_sub
        rw [show a k + (j - a k) = j by omega] at hspec
        exact hspec.le.trans (one_div_le_one_div_of_le hm_real (by linarith))
    exact (dist_triangle _ _ _).trans ((add_le_add hz_step hblock_step).trans (by linarith))
  · have hD_le : D / (D + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hD1_ne : D + 1 ≠ 0 := by linarith
    have hm_eta_lt : 3 / (m : ℝ) * D < η / 4 := by
      have h1 : 24 * (D + 1) < (m : ℝ) * η := (div_lt_iff₀ hη).mp hm_gt
      have h2 : 12 * D < (m : ℝ) * η := by linarith
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hm_real (by norm_num)]
      linarith
    calc (3 / (m : ℝ) + η / (4 * (D + 1))) * D + η / 2
        = 3 / (m : ℝ) * D + (η / 4) * (D / (D + 1)) + η / 2 := by field_simp [hD1_ne]
      _ < η / 4 + (η / 4) * 1 + η / 2 :=
          add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hm_eta_lt
            (mul_le_mul_of_nonneg_left hD_le (by positivity))) le_rfl
      _ = η := by ring

/-- **Can–Trilles equivalence**: on a compact pseudometric space, a continuous map satisfies
Kamae's vague specification property if and only if it satisfies the asymptotic average shadowing
property. -/
theorem hasVagueSpecification_iff_hasAsymptoticAvgShadowing {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) :
    HasVagueSpecification T ↔ HasAsymptoticAvgShadowing T :=
  ⟨fun h ↦ h.hasAsymptoticAvgShadowing hT,
    fun h ↦ HasAsymptoticAvgShadowing.hasVagueSpecification h⟩

end CanTrillesEquivalence

/-! ### Nontrivial negative witness -/

section Witnesses

/-- **Negative witness**: on any nontrivial metric space `X`, the identity map `id : X → X` does
not satisfy Kamae's vague specification property. -/
theorem not_hasVagueSpecification_id {X : Type*} [MetricSpace X] [Nontrivial X] :
    ¬ HasVagueSpecification (id : X → X) := by
  classical
  intro h
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  have hd : 0 < dist x₀ x₁ := dist_pos.mpr hne
  let a : ℕ → ℕ := fun k ↦ 2 ^ k - 1
  let b : ℕ → ℕ := fun k ↦ 2 ^ (k + 1) - 1
  let x : ℕ → X := fun k ↦ if k % 2 = 0 then x₀ else x₁
  have hord : ∀ k : ℕ, a k < b k ∧ b k ≤ a (k + 1) := fun k ↦ by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    dsimp only [a, b]; omega
  have hlen : Tendsto (fun k ↦ b k - a k) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun k hk ↦ ?_⟩
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hpow_ge : M ≤ 2 ^ k := le_trans hk (@Nat.lt_two_pow_self k).le
    dsimp only [a, b]; omega
  have hU : (⋃ k : ℕ, Set.Ico (a k) (b k)) = Set.univ := by
    refine Set.eq_univ_of_forall fun j ↦ ?_
    have hex : ∃ k : ℕ, j < b k := ⟨j, by
      have h1 : j < 2 ^ (j + 1) - 1 := by
        have := @Nat.lt_two_pow_self (j + 1)
        have := Nat.one_le_pow j 2 (by omega)
        omega
      exact h1⟩
    let k := Nat.find hex
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_Ico.mpr ⟨?_, Nat.find_spec hex⟩⟩
    cases hk : k with
    | zero => simp [a]
    | succ k' =>
      have hnot : ¬ j < b k' := Nat.find_min hex (show k' < Nat.find hex by
        change k' < k; rw [hk]; exact Nat.lt_succ_self k')
      dsimp only [a, b] at hnot ⊢; omega
  have hcompl : upperAsymptoticDensity (⋃ k : ℕ, Set.Ico (a k) (b k))ᶜ = 0 := by
    rw [hU, Set.compl_univ, upperAsymptoticDensity_empty]
  obtain ⟨z, hz⟩ := h x a b hord hlen hcompl
  let ε : ℝ := dist x₀ x₁ / 2
  have hε : 0 < ε := half_pos hd
  have hdens_ge : ∀ p : ℕ, p = 0 ∨ p = 1 →
      (1 / 2 : ℝ) ≤ upperAsymptoticDensity
        {j : ℕ | ∃ k : ℕ, a k ≤ j ∧ j < b k ∧ k % 2 = p} := by
    intro p hp
    let S := {j : ℕ | ∃ k : ℕ, a k ≤ j ∧ j < b k ∧ k % 2 = p}
    have hfreq : ∃ᶠ n in atTop,
        (1 / 2 : ℝ) ≤
          ((@Finset.filter ℕ (fun j ↦ j ∈ S) (Classical.decPred _) (Finset.range n)).card : ℝ) /
            (n : ℝ) := by
      rw [frequently_atTop]; intro N
      let k := 2 * (N + 1) + p
      have hk_mod : k % 2 = p := by rcases hp with rfl | rfl <;> omega
      let n := b k
      have hn_ge : N ≤ n := by
        have h1 : k + 1 < 2 ^ (k + 1) := @Nat.lt_two_pow_self (k + 1)
        dsimp only [n, b, k] at h1 ⊢; omega
      have hn_pos : 0 < n := by
        have := Nat.one_le_pow (k + 1) 2 (by omega)
        have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        dsimp only [n, b]; omega
      have hsub : Finset.Ico (a k) (b k) ⊆
          @Finset.filter ℕ (fun j ↦ j ∈ S) (Classical.decPred _) (Finset.range n) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.2, k, hj.1, hj.2, hk_mod⟩
      have hcard : 2 ^ k ≤ (@Finset.filter ℕ (fun j ↦ j ∈ S) (Classical.decPred _)
          (Finset.range n)).card := by
        have hc := Finset.card_le_card hsub
        rw [Nat.card_Ico] at hc
        have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        dsimp only [a, b] at hc; omega
      refine ⟨n, hn_ge, ?_⟩
      have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hn_le : (n : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
        have hle_nat : n ≤ 2 * 2 ^ k := by
          dsimp only [n, b]; rw [pow_succ']; omega
        exact_mod_cast hle_nat
      rw [le_div_iff₀ hn_real]
      have hcard_r : (2 : ℝ) ^ k ≤
          ((@Finset.filter ℕ (fun j ↦ j ∈ S) (Classical.decPred _)
            (Finset.range n)).card : ℝ) := by exact_mod_cast hcard
      linarith
    rw [upperAsymptoticDensity_def]
    exact le_limsup_of_frequently_le hfreq
      (isBoundedUnder_of ⟨1, fun n ↦ div_le_one_of_le₀ (by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]))
        (Nat.cast_nonneg n)⟩)
  rcases le_total ε (dist z x₀) with h0 | h0
  · have hsub : {j : ℕ | ∃ k : ℕ, a k ≤ j ∧ j < b k ∧ k % 2 = 0} ⊆
        {j : ℕ | ∃ k : ℕ, a k ≤ j ∧ j < b k ∧ ε ≤ dist ((id : X → X)^[j] z)
          ((id : X → X)^[j - a k] (x k))} := by
      rintro j ⟨k, hak, hjb, hk0⟩
      refine ⟨k, hak, hjb, ?_⟩
      simpa only [Function.iterate_id, id_eq, x, hk0, ↓reduceIte] using h0
    have hdens := (upperAsymptoticDensity_mono hsub).trans_eq (hz ε hε)
    linarith [hdens_ge 0 (Or.inl rfl)]
  · have h1 : ε ≤ dist z x₁ := by
      have htri := dist_triangle_left x₀ x₁ z
      have h2ε : 2 * ε = dist x₀ x₁ := by dsimp only [ε]; ring
      linarith
    have hsub : {j : ℕ | ∃ k : ℕ, a k ≤ j ∧ j < b k ∧ k % 2 = 1} ⊆
        {j : ℕ | ∃ k : ℕ, a k ≤ j ∧ j < b k ∧ ε ≤ dist ((id : X → X)^[j] z)
          ((id : X → X)^[j - a k] (x k))} := by
      rintro j ⟨k, hak, hjb, hk1⟩
      refine ⟨k, hak, hjb, ?_⟩
      simpa only [Function.iterate_id, id_eq, x, hk1, one_ne_zero, ↓reduceIte] using h1
    have hdens := (upperAsymptoticDensity_mono hsub).trans_eq (hz ε hε)
    linarith [hdens_ge 1 (Or.inr rfl)]

end Witnesses

end Dynamics
