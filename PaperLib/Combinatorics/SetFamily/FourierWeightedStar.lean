/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.AntipodalIntersecting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Walsh–Fourier Weighted Star Inequality

This module develops the local Walsh–Fourier weighted star inequality for inclusion-maximal
intersecting set families on finite linear orders under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). It provides:

- the local inequality predicate `PaperLib.Finset.HasFourierWeightedStarBoundOn`, order-isomorphism
  and cardinality transfer, and conditional star and downset bounds;
- unconditional proofs for principal stars in arbitrary dimension and for all finite linear orders
  of cardinality at most `3` (including the non-star triangle family on `Fin 3`);
- hypothesis-sharpness counterexamples on `Fin 3`, `Fin 2`, and `Fin 0` showing that antitonicity,
  maximal intersectingness, and nonemptiness are each essential.

## Main declarations

- **Walsh–Fourier weighted star predicates and order transfer (`section WeightedStarPredicates`)**:
  - `PaperLib.Finset.HasFourierWeightedStarBoundOn`,
    `PaperLib.Finset.hasFourierWeightedStarBoundOn_iff`: local Walsh–Fourier weighted star
    inequality predicate on a finite linear order `α`.
  - `PaperLib.Finset.hasFourierWeightedStarBoundOn_of_orderIso`,
    `PaperLib.Finset.hasFourierWeightedStarBoundOn_of_card_eq`: order-isomorphism and cardinality
    transfer.
  - `PaperLib.Finset.HasFourierWeightedStarBoundOn.chain`,
    `PaperLib.Finset.HasFourierWeightedStarBoundOn.sum_le_sup`,
    `PaperLib.Finset.HasFourierWeightedStarBoundOn.card_inter_isLowerSet_le`,
    `PaperLib.Finset.HasFourierWeightedStarBoundOn.card_inter_isLowerSet_le_sup`: general
    conditional consequences of a local bound `HasFourierWeightedStarBoundOn α`.
- **Unconditional base cases (`section StandardAxiomFoundations`)**:
  - `PaperLib.Finset.isMaxIntersectingFamily_principalStar`,
    `PaperLib.Finset.fourierMaxWeight_principalStar`,
    `PaperLib.Finset.sum_fourierMaxWeight_principalStar`: exact Walsh–Fourier maximum-coordinate
    weight (`fourierMaxWeight (star x) i = if i = x then 1 else 0`) and weighted star equality for
    principal stars in arbitrary dimension.
  - `PaperLib.Finset.hasFourierWeightedStarBoundOn_of_isEmpty`,
    `PaperLib.Finset.hasFourierWeightedStarBoundOn_of_card_le_three`: unconditional proof of
    `PaperLib.Finset.HasFourierWeightedStarBoundOn α` on every finite linear order with
    `Fintype.card α ≤ 3`.
- **Hypothesis-sharpness counterexamples (`section SharpnessCounterexamples`)**:
  - `PaperLib.Finset.exists_not_antitone_fourierWeightedStar_counterexample`: on `Fin 3`, dropping
    antitonicity of `ω` violates the weighted star bound for the triangle family (`1 > 1 / 2`).
  - `PaperLib.Finset.exists_not_isMaxIntersecting_fourierWeightedStar_counterexample`: on `Fin 2`,
    dropping maximal intersectingness (`ℬ = {{0}}`) violates the weighted star bound (`1 > 1 / 4`).
  - `PaperLib.Finset.exists_empty_ground_sum_fourierMaxWeight_ne_one`: on `Fin 0`, the empty
    maximal intersecting family has total Walsh–Fourier weight `0 ≠ 1`, witnessing the necessity of
    `[Nonempty α]` for the maximum-star convex-combination step.
-/

open Finset

namespace PaperLib.Finset

open scoped BigOperators BooleanFunction

/-! ### 1. Walsh–Fourier Weighted Star Predicates, Transfer, and Conditional Bounds -/

section WeightedStarPredicates

/-- The **Walsh–Fourier weighted star inequality** on a finite linear order `α`: for every
inclusion-maximal intersecting family `ℬ : Finset (Finset α)` and every nonnegative antitone
weight `ω : Finset α → ℝ` (`A ⊆ B → ω B ≤ ω A`),
`∑ S ∈ ℬ, ω S ≤ ∑ i : α, ℬ.fourierMaxWeight i * ∑ S ∈ univ.filter (i ∈ ·), ω S`. -/
public def HasFourierWeightedStarBoundOn (α : Type*) [Fintype α] [LinearOrder α] : Prop :=
  ∀ {ℬ : Finset (Finset α)}, ℬ.IsMaxIntersectingFamily →
    ∀ {ω : Finset α → ℝ}, (∀ S, 0 ≤ ω S) → (∀ ⦃A B : Finset α⦄, A ⊆ B → ω B ≤ ω A) →
      ∑ S ∈ ℬ, ω S ≤
        ∑ i : α, ℬ.fourierMaxWeight i *
          ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S

/-- Characterization of `PaperLib.Finset.HasFourierWeightedStarBoundOn`. -/
@[grind =]
public theorem hasFourierWeightedStarBoundOn_iff {α : Type*} [Fintype α] [LinearOrder α] :
    HasFourierWeightedStarBoundOn α ↔
      ∀ {ℬ : Finset (Finset α)}, ℬ.IsMaxIntersectingFamily →
        ∀ {ω : Finset α → ℝ}, (∀ S, 0 ≤ ω S) → (∀ ⦃A B : Finset α⦄, A ⊆ B → ω B ≤ ω A) →
          ∑ S ∈ ℬ, ω S ≤
            ∑ i : α, ℬ.fourierMaxWeight i *
              ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S :=
  Iff.rfl

/-- Transferring `PaperLib.Finset.HasFourierWeightedStarBoundOn` backward along an order
isomorphism `e : α ≃o β`. -/
public theorem hasFourierWeightedStarBoundOn_of_orderIso {α β : Type*}
    [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (e : α ≃o β) (h : HasFourierWeightedStarBoundOn β) :
    HasFourierWeightedStarBoundOn α := by
  intro ℬ hℬ ω hω0 hω_anti
  let ℬ' : Finset (Finset β) := ℬ.image (Finset.map e.toEmbedding)
  let ω' : Finset β → ℝ := fun T ↦ ω (T.map e.symm.toEmbedding)
  have hℬ' : ℬ'.IsMaxIntersectingFamily :=
    (isMaxIntersectingFamily_map_equiv e.toEquiv ℬ).mpr hℬ
  have hω'0 : ∀ T, 0 ≤ ω' T := fun T ↦ hω0 _
  have hω'_anti : ∀ ⦃A B : Finset β⦄, A ⊆ B → ω' B ≤ ω' A :=
    fun A B hAB ↦ hω_anti (Finset.map_subset_map.mpr hAB)
  have hineq := h hℬ' hω'0 hω'_anti
  have hlhs : ∑ T ∈ ℬ', ω' T = ∑ S ∈ ℬ, ω S := by
    rw [Finset.sum_image (fun S₁ _ S₂ _ hEq ↦ Finset.map_injective e.toEmbedding hEq)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    dsimp only [ω']
    have hback : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
      ext a
      simp
    rw [hback]
  have hrhs :
      (∑ i : α, ℬ.fourierMaxWeight i *
        ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S) =
      ∑ j : β, ℬ'.fourierMaxWeight j *
        ∑ T ∈ Finset.univ.filter (fun T : Finset β ↦ j ∈ T), ω' T := by
    refine Fintype.sum_equiv e.toEquiv _ _ fun i ↦ ?_
    change ℬ.fourierMaxWeight i * ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S =
      ℬ'.fourierMaxWeight (e i) * ∑ T ∈ Finset.univ.filter (fun T : Finset β ↦ e i ∈ T), ω' T
    rw [fourierMaxWeight_orderIso e ℬ i]
    congr 1
    refine Finset.sum_bij (fun S _ ↦ S.map e.toEmbedding)
      (fun S hS ↦ ?_) (fun S₁ _ S₂ _ hEq ↦ ?_)
      (fun T hT ↦ ?_) (fun S _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact Finset.mem_map.mpr ⟨i, hS, rfl⟩
    · exact Finset.map_injective e.toEmbedding hEq
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      refine ⟨T.map e.symm.toEmbedding, ?_, by ext b; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_map.mpr ⟨e i, hT, e.symm_apply_apply i⟩
    · dsimp only [ω']
      have hback : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
        ext a
        simp
      rw [hback]
  rwa [hlhs, ← hrhs] at hineq

/-- Transferring `PaperLib.Finset.HasFourierWeightedStarBoundOn` from `Fin n` to any finite linear
order `α` of cardinality `n`. -/
public theorem hasFourierWeightedStarBoundOn_of_card_eq {α : Type*} [Fintype α] [LinearOrder α]
    {n : ℕ} (hcard : Fintype.card α = n) (h : HasFourierWeightedStarBoundOn (Fin n)) :
    HasFourierWeightedStarBoundOn α :=
  @hasFourierWeightedStarBoundOn_of_orderIso α (Fin n) _ _ _ _
    (Fintype.orderIsoFinOfCardEq α hcard).symm h

/-- Two-step Walsh–Fourier weighted star chain deduced from a local bound
`HasFourierWeightedStarBoundOn α` on a nonempty finite linear order `α`. -/
public theorem HasFourierWeightedStarBoundOn.chain {α : Type*} [Fintype α] [LinearOrder α]
    [Nonempty α] (h : HasFourierWeightedStarBoundOn α) {ℬ : Finset (Finset α)}
    (hℬ : ℬ.IsMaxIntersectingFamily) {ω : Finset α → ℝ} (hω0 : ∀ S, 0 ≤ ω S)
    (hω_anti : ∀ ⦃A B : Finset α⦄, A ⊆ B → ω B ≤ ω A) :
    ∑ S ∈ ℬ, ω S ≤
      ∑ i : α, ℬ.fourierMaxWeight i *
        ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S ∧
    ∑ i : α, ℬ.fourierMaxWeight i *
        ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : α ↦ ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S) :=
  ⟨h hℬ hω0 hω_anti, sum_fourierMaxWeight_mul_le_sup hℬ ω⟩

/-- Maximum-star upper bound deduced from a local bound `HasFourierWeightedStarBoundOn α` on a
nonempty finite linear order `α`. -/
public theorem HasFourierWeightedStarBoundOn.sum_le_sup {α : Type*} [Fintype α] [LinearOrder α]
    [Nonempty α] (h : HasFourierWeightedStarBoundOn α) {ℬ : Finset (Finset α)}
    (hℬ : ℬ.IsMaxIntersectingFamily) {ω : Finset α → ℝ} (hω0 : ∀ S, 0 ≤ ω S)
    (hω_anti : ∀ ⦃A B : Finset α⦄, A ⊆ B → ω B ≤ ω A) :
    ∑ S ∈ ℬ, ω S ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : α ↦ ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S) :=
  (h.chain hℬ hω0 hω_anti).1.trans (h.chain hℬ hω0 hω_anti).2

/-- Downset-indicator specialization deduced from `HasFourierWeightedStarBoundOn α`: for any
maximal intersecting family `ℬ` and downward-closed family `𝒟` on a finite linear order `α`,
`((ℬ ∩ 𝒟).card : ℝ) ≤ ∑ i : α, ℬ.fourierMaxWeight i * ((𝒟.starAt {i}).card : ℝ)`. -/
public theorem HasFourierWeightedStarBoundOn.card_inter_isLowerSet_le {α : Type*} [Fintype α]
    [LinearOrder α] (h : HasFourierWeightedStarBoundOn α) {ℬ 𝒟 : Finset (Finset α)}
    (hℬ : ℬ.IsMaxIntersectingFamily) (h𝒟 : IsLowerSet (𝒟 : Set (Finset α))) :
    ((ℬ ∩ 𝒟).card : ℝ) ≤
      ∑ i : α, ℬ.fourierMaxWeight i * ((𝒟.starAt {i}).card : ℝ) := by
  classical
  let ω : Finset α → ℝ := fun S ↦ if S ∈ 𝒟 then 1 else 0
  have hω0 : ∀ S, 0 ≤ ω S := fun S ↦ by dsimp only [ω]; split_ifs <;> norm_num
  have hω_anti : ∀ ⦃A B : Finset α⦄, A ⊆ B → ω B ≤ ω A := fun A B hAB ↦ by
    dsimp only [ω]
    split_ifs with hB hA
    · exact le_rfl
    · exact absurd (h𝒟 hAB hB) hA
    · norm_num
    · exact le_rfl
  have hineq := h hℬ hω0 hω_anti
  have hlhs : ∑ S ∈ ℬ, ω S = ((ℬ ∩ 𝒟).card : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  have hrhs_term : ∀ i : α,
      (∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S) =
        ((𝒟.starAt {i}).card : ℝ) := fun i ↦ by
    rw [Finset.sum_boole]
    refine congrArg (fun s : Finset (Finset α) ↦ (s.card : ℝ)) ?_
    ext S
    simp [Finset.starAt_def, Finset.singleton_subset_iff, and_comm]
  simp_rw [hrhs_term] at hineq
  rwa [hlhs] at hineq

/-- Maximum-star downset bound deduced from `HasFourierWeightedStarBoundOn α` on a nonempty
finite linear order `α`. -/
public theorem HasFourierWeightedStarBoundOn.card_inter_isLowerSet_le_sup {α : Type*} [Fintype α]
    [LinearOrder α] [Nonempty α] (h : HasFourierWeightedStarBoundOn α)
    {ℬ 𝒟 : Finset (Finset α)} (hℬ : ℬ.IsMaxIntersectingFamily)
    (h𝒟 : IsLowerSet (𝒟 : Set (Finset α))) :
    ((ℬ ∩ 𝒟).card : ℝ) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : α ↦ ((𝒟.starAt {i}).card : ℝ)) := by
  refine (h.card_inter_isLowerSet_le hℬ h𝒟).trans ?_
  let ω : Finset α → ℝ := fun S ↦ if S ∈ 𝒟 then 1 else 0
  have hsup := sum_fourierMaxWeight_mul_le_sup hℬ ω
  have hrhs_term : ∀ i : α,
      (∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S) =
        ((𝒟.starAt {i}).card : ℝ) := fun i ↦ by
    classical
    rw [Finset.sum_boole]
    refine congrArg (fun s : Finset (Finset α) ↦ (s.card : ℝ)) ?_
    ext S
    simp [Finset.starAt_def, Finset.singleton_subset_iff, and_comm]
  simpa only [hrhs_term] using hsup

end WeightedStarPredicates

/-! ### 2. Unconditional Base Cases (`Fin 0..3` and Principal Stars) -/

section StandardAxiomFoundations

/-- For any `x : α`, the principal star `{S : Finset α | x ∈ S}` is inclusion-maximal intersecting.
-/
public theorem isMaxIntersectingFamily_principalStar {α : Type*} [Fintype α] [DecidableEq α]
    (x : α) :
    (Finset.univ.filter (fun S : Finset α ↦ x ∈ S)).IsMaxIntersectingFamily := by
  have : Nonempty α := ⟨x⟩
  rw [isMaxIntersectingFamily_iff_isUpperSet_and_isAntipodalFamily,
    isAntipodalFamily_iff_mem_iff_notMem_compl]
  refine ⟨?_, fun A ↦ ?_⟩
  · intro A B hAB hA
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    exact hAB hA
  · simp [Finset.mem_compl]

private lemma fourierCoeff_principalStar_eq_zero {α : Type*} [Fintype α] [LinearOrder α]
    (x : α) {S : Finset α} (hSne : S.Nonempty) (hSnx : S ≠ {x}) :
    BooleanFunction.fourierCoeff
      (BooleanFunction.ofFinset (Finset.univ.filter (fun A : Finset α ↦ x ∈ A))) S = 0 := by
  have hz_ex : ∃ z ∈ S, z ≠ x := by
    by_contra hnone
    push Not at hnone
    exact hSnx (Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hSne, hnone⟩)
  obtain ⟨z, hzS, hzx⟩ := hz_ex
  let ℬ : Finset (Finset α) := Finset.univ.filter (fun A : Finset α ↦ x ∈ A)
  rw [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def]
  have hflip_ofFinset : ∀ y : α → Bool,
      BooleanFunction.ofFinset ℬ (BooleanFunction.flipCoord z y) =
        BooleanFunction.ofFinset ℬ y := fun y ↦ by
    dsimp only [ℬ]
    simp only [BooleanFunction.ofFinset_apply, Finset.mem_filter, Finset.mem_univ, true_and,
      BooleanFunction.mem_boolSupport_iff, BooleanFunction.flipCoord_of_ne y hzx.symm]
  have hneg : BooleanFunction.cubeExpect
      (fun y : α → Bool ↦ BooleanFunction.ofFinset ℬ y * BooleanFunction.walshChar S y) =
      - BooleanFunction.cubeExpect
        (fun y : α → Bool ↦ BooleanFunction.ofFinset ℬ y * BooleanFunction.walshChar S y) := by
    calc
      BooleanFunction.cubeExpect
          (fun y : α → Bool ↦ BooleanFunction.ofFinset ℬ y * BooleanFunction.walshChar S y)
          = BooleanFunction.cubeExpect (fun y : α → Bool ↦
              BooleanFunction.ofFinset ℬ (BooleanFunction.flipCoord z y) *
                BooleanFunction.walshChar S (BooleanFunction.flipCoord z y)) :=
            (BooleanFunction.cubeExpect_flipCoord z _).symm
      _ = BooleanFunction.cubeExpect (fun y : α → Bool ↦
              -(BooleanFunction.ofFinset ℬ y * BooleanFunction.walshChar S y)) := by
            congr 1
            ext y
            rw [hflip_ofFinset y, BooleanFunction.walshChar_flipCoord S z y, ite_eq_left hzS]
            ring
      _ = - BooleanFunction.cubeExpect
              (fun y : α → Bool ↦ BooleanFunction.ofFinset ℬ y * BooleanFunction.walshChar S y) :=
            BooleanFunction.cubeExpect_neg _
  linarith

private lemma fourierCoeff_principalStar_singleton {α : Type*} [Fintype α] [LinearOrder α]
    (x : α) :
    BooleanFunction.fourierCoeff
      (BooleanFunction.ofFinset (Finset.univ.filter (fun A : Finset α ↦ x ∈ A))) {x} =
      -(1 / 2 : ℝ) := by
  let ℬ : Finset (Finset α) := Finset.univ.filter (fun A : Finset α ↦ x ∈ A)
  change BooleanFunction.fourierCoeff (BooleanFunction.ofFinset ℬ) {x} = -(1 / 2 : ℝ)
  have hprod : ∀ y : α → Bool,
      BooleanFunction.ofFinset ℬ y * BooleanFunction.walshChar {x} y =
        - BooleanFunction.ofFinset ℬ y := fun y ↦ by
    dsimp only [ℬ]
    rw [BooleanFunction.ofFinset_apply, BooleanFunction.walshChar_singleton]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, BooleanFunction.mem_boolSupport_iff]
    cases y x
    · rw [CommunicationComplexity.boolSign_false]
      norm_num
    · rw [CommunicationComplexity.boolSign_true]
      norm_num
  rw [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def]
  simp_rw [hprod]
  rw [BooleanFunction.cubeExpect_neg, BooleanFunction.cubeExpect_ofFinset]
  have : Nonempty α := ⟨x⟩
  have hcard : ℬ.card = 2 ^ (Fintype.card α - 1) :=
    (isMaxIntersectingFamily_principalStar x).card_eq_two_pow_pred
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  have hpow : (2 : ℝ) ^ Fintype.card α = 2 * (2 : ℝ) ^ (Fintype.card α - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  have hne0 : (2 : ℝ) ^ (Fintype.card α - 1) ≠ 0 := by positivity
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, hpow]
  field_simp [hne0]

/-- Exact Walsh–Fourier maximum-coordinate weight of a principal star:
`fourierMaxWeight (star x) i = if i = x then 1 else 0`. -/
public theorem fourierMaxWeight_principalStar {α : Type*} [Fintype α] [LinearOrder α] (x i : α) :
    (Finset.univ.filter (fun S : Finset α ↦ x ∈ S)).fourierMaxWeight i =
      if i = x then 1 else 0 := by
  let ℬ : Finset (Finset α) := Finset.univ.filter (fun S : Finset α ↦ x ∈ S)
  rw [fourierMaxWeight_def]
  have hsingle : (∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ S.max = (i : WithBot α)),
      BooleanFunction.fourierCoeff (BooleanFunction.ofFinset ℬ) S ^ 2) =
      if i = x then (1 / 4 : ℝ) else 0 := by
    split_ifs with hix
    · subst hix
      rw [Finset.sum_eq_single {i}]
      · rw [fourierCoeff_principalStar_singleton i]
        norm_num
      · intro S hS hSi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hSne : S.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          subst hempty
          simp at hS
        rw [fourierCoeff_principalStar_eq_zero i hSne hSi, zero_pow two_ne_zero]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.max_singleton⟩)
    · refine Finset.sum_eq_zero fun S hS ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hSne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        simp at hS
      have hSx : S ≠ {x} := by
        rintro rfl
        rw [Finset.max_singleton, WithBot.coe_eq_coe] at hS
        exact hix hS.symm
      rw [fourierCoeff_principalStar_eq_zero x hSne hSx, zero_pow two_ne_zero]
  change 4 * (∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ S.max = (i : WithBot α)),
      BooleanFunction.fourierCoeff (BooleanFunction.ofFinset ℬ) S ^ 2) =
    if i = x then 1 else 0
  rw [hsingle]
  split_ifs <;> norm_num

/-- Exact Walsh–Fourier weighted star equality for principal stars in arbitrary dimension. -/
public theorem sum_fourierMaxWeight_principalStar {α : Type*} [Fintype α] [LinearOrder α]
    (x : α) (ω : Finset α → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ x ∈ S), ω S =
      ∑ i : α, (Finset.univ.filter (fun S : Finset α ↦ x ∈ S)).fourierMaxWeight i *
        ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S := by
  simp_rw [fourierMaxWeight_principalStar]
  rw [Finset.sum_eq_single x]
  · simp
  · intro i _ hix
    simp [hix]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- Unconditional proof of `PaperLib.Finset.HasFourierWeightedStarBoundOn` on any empty linear
order. -/
public theorem hasFourierWeightedStarBoundOn_of_isEmpty (α : Type*) [Fintype α] [LinearOrder α]
    [IsEmpty α] : HasFourierWeightedStarBoundOn α := by
  intro ℬ hℬ ω _ _
  have hℬempty : ℬ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    have hSempty : S = ∅ := Subsingleton.elim S ∅
    subst hSempty
    exact hℬ.intersecting hS hS (Finset.disjoint_empty_left ∅)
  subst hℬempty
  simp

private lemma fourierCoeff_ofFinset_eq_int {α : Type*} [Fintype α] [DecidableEq α]
    (ℬ : Finset (Finset α)) (S : Finset α) :
    BooleanFunction.fourierCoeff (BooleanFunction.ofFinset ℬ) S =
      ((∑ T ∈ ℬ, (if Even (S ∩ T).card then (1 : ℤ) else -1) : ℤ) : ℝ) /
        (2 : ℝ) ^ Fintype.card α := by
  rw [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def,
    BooleanFunction.cubeExpect_def]
  congr 1
  trans (∑ T : Finset α,
      (if T ∈ ℬ then (1 : ℝ) else 0) * ((if Even (S ∩ T).card then (1 : ℤ) else -1 : ℤ) : ℝ))
  · convert Fintype.sum_equiv (BooleanFunction.boolSupportOrderIso α).toEquiv _ _ fun x ↦ ?_
    rw [BooleanFunction.ofFinset_apply]
    congr 1
    rw [BooleanFunction.walshChar_def]
    let T := BooleanFunction.boolSupport x
    have hprod : (∏ i ∈ S, CommunicationComplexity.boolSign (x i)) =
        (∏ _i ∈ S ∩ T, (-1 : ℝ)) * (∏ _i ∈ S \ T, (1 : ℝ)) := by
      rw [← Finset.prod_inter_mul_prod_sdiff S T (fun i ↦ CommunicationComplexity.boolSign (x i))]
      congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hxi : x i = true :=
          (BooleanFunction.mem_boolSupport_iff).mp (Finset.mem_inter.mp hi).2
        rw [hxi, CommunicationComplexity.boolSign_true]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hxi : x i = false := Bool.eq_false_iff.mpr fun hxt ↦
          (Finset.mem_sdiff.mp hi).2 ((BooleanFunction.mem_boolSupport_iff).mpr hxt)
        rw [hxi, CommunicationComplexity.boolSign_false]
    rw [hprod, Finset.prod_const, Finset.prod_const_one, mul_one]
    change (-1 : ℝ) ^ (S ∩ T).card =
      ((if Even (S ∩ T).card then (1 : ℤ) else -1 : ℤ) : ℝ)
    rcases Nat.even_or_odd (S ∩ T).card with hev | hod
    · rw [ite_eq_left hev, hev.neg_one_pow]
      norm_num
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hod), hod.neg_one_pow]
      norm_num
  · simp_rw [boole_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Int.cast_sum]

private def triangleFinThree : Finset (Finset (Fin 3)) :=
  {{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}

private lemma isMaxIntersectingFamily_triangleFinThree :
    triangleFinThree.IsMaxIntersectingFamily := by
  rw [isMaxIntersectingFamily_iff_isUpperSet_and_isAntipodalFamily,
    isAntipodalFamily_iff_mem_iff_notMem_compl]
  refine ⟨?_, fun A ↦ ?_⟩
  · intro A B hAB hA
    revert A B hAB hA
    decide
  · revert A
    decide

private lemma fourierMaxWeight_triangleFinThree (i : Fin 3) :
    triangleFinThree.fourierMaxWeight i =
      if i = 0 then (1 / 4 : ℝ) else if i = 1 then (1 / 4 : ℝ) else (1 / 2 : ℝ) := by
  rw [fourierMaxWeight_def]
  have h0 :
      ∑ T ∈ triangleFinThree, (if Even (({0} : Finset (Fin 3)) ∩ T).card then (1 : ℤ) else -1) =
        -2 := by decide
  have h1 :
      ∑ T ∈ triangleFinThree, (if Even (({1} : Finset (Fin 3)) ∩ T).card then (1 : ℤ) else -1) =
        -2 := by decide
  have h01 : ∑ T ∈ triangleFinThree,
      (if Even (({0, 1} : Finset (Fin 3)) ∩ T).card then (1 : ℤ) else -1) = 0 := by decide
  have h2 :
      ∑ T ∈ triangleFinThree, (if Even (({2} : Finset (Fin 3)) ∩ T).card then (1 : ℤ) else -1) =
        -2 := by decide
  have h02 : ∑ T ∈ triangleFinThree,
      (if Even (({0, 2} : Finset (Fin 3)) ∩ T).card then (1 : ℤ) else -1) = 0 := by decide
  have h12 : ∑ T ∈ triangleFinThree,
      (if Even (({1, 2} : Finset (Fin 3)) ∩ T).card then (1 : ℤ) else -1) = 0 := by decide
  have h012 : ∑ T ∈ triangleFinThree,
      (if Even (({0, 1, 2} : Finset (Fin 3)) ∩ T).card then (1 : ℤ) else -1) = 2 := by decide
  match i with
  | ⟨0, _⟩ =>
    change 4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦
        S.max = ((0 : Fin 3) : WithBot (Fin 3))),
      BooleanFunction.fourierCoeff (BooleanFunction.ofFinset triangleFinThree) S ^ 2 = (1 / 4 : ℝ)
    have hfilt :
        Finset.univ.filter (fun S : Finset (Fin 3) ↦ S.max = ((0 : Fin 3) : WithBot (Fin 3))) =
          {{0}} := by decide
    rw [hfilt, Finset.sum_singleton, fourierCoeff_ofFinset_eq_int, h0]
    norm_num
  | ⟨1, _⟩ =>
    change 4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦
        S.max = ((1 : Fin 3) : WithBot (Fin 3))),
      BooleanFunction.fourierCoeff (BooleanFunction.ofFinset triangleFinThree) S ^ 2 = (1 / 4 : ℝ)
    have hfilt :
        Finset.univ.filter (fun S : Finset (Fin 3) ↦ S.max = ((1 : Fin 3) : WithBot (Fin 3))) =
          {{1}, {0, 1}} := by decide
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton,
      fourierCoeff_ofFinset_eq_int, fourierCoeff_ofFinset_eq_int, h1, h01]
    norm_num
  | ⟨2, _⟩ =>
    change 4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦
        S.max = ((2 : Fin 3) : WithBot (Fin 3))),
      BooleanFunction.fourierCoeff (BooleanFunction.ofFinset triangleFinThree) S ^ 2 = (1 / 2 : ℝ)
    have hfilt :
        Finset.univ.filter (fun S : Finset (Fin 3) ↦ S.max = ((2 : Fin 3) : WithBot (Fin 3))) =
          {{2}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      fourierCoeff_ofFinset_eq_int, fourierCoeff_ofFinset_eq_int,
      fourierCoeff_ofFinset_eq_int, fourierCoeff_ofFinset_eq_int,
      h2, h02, h12, h012]
    norm_num

private lemma weightedStar_triangleFinThree {ω : Finset (Fin 3) → ℝ}
    (hω_anti : ∀ ⦃A B : Finset (Fin 3)⦄, A ⊆ B → ω B ≤ ω A) :
    ∑ S ∈ triangleFinThree, ω S ≤
      ∑ i : Fin 3, triangleFinThree.fourierMaxWeight i *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦ i ∈ S), ω S := by
  have hlhs : ∑ S ∈ triangleFinThree, ω S =
      ω {0, 1} + ω {0, 2} + ω {1, 2} + ω {0, 1, 2} := by
    rw [triangleFinThree, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hf0 : Finset.univ.filter (fun S : Finset (Fin 3) ↦ (0 : Fin 3) ∈ S) =
      {{0}, {0, 1}, {0, 2}, {0, 1, 2}} := by decide
  have hf1 : Finset.univ.filter (fun S : Finset (Fin 3) ↦ (1 : Fin 3) ∈ S) =
      {{1}, {0, 1}, {1, 2}, {0, 1, 2}} := by decide
  have hf2 : Finset.univ.filter (fun S : Finset (Fin 3) ↦ (2 : Fin 3) ∈ S) =
      {{2}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have hs0 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦ (0 : Fin 3) ∈ S), ω S) =
      ω {0} + ω {0, 1} + ω {0, 2} + ω {0, 1, 2} := by
    rw [hf0, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hs1 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦ (1 : Fin 3) ∈ S), ω S) =
      ω {1} + ω {0, 1} + ω {1, 2} + ω {0, 1, 2} := by
    rw [hf1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hs2 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦ (2 : Fin 3) ∈ S), ω S) =
      ω {2} + ω {0, 2} + ω {1, 2} + ω {0, 1, 2} := by
    rw [hf2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hrhs : (∑ i : Fin 3, triangleFinThree.fourierMaxWeight i *
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦ i ∈ S), ω S) =
      (1 / 4 : ℝ) * (ω {0} + ω {0, 1} + ω {0, 2} + ω {0, 1, 2}) +
      (1 / 4 : ℝ) * (ω {1} + ω {0, 1} + ω {1, 2} + ω {0, 1, 2}) +
      (1 / 2 : ℝ) * (ω {2} + ω {0, 2} + ω {1, 2} + ω {0, 1, 2}) := by
    rw [Fin.sum_univ_three, fourierMaxWeight_triangleFinThree 0,
      fourierMaxWeight_triangleFinThree 1, fourierMaxWeight_triangleFinThree 2, hs0, hs1, hs2]
    norm_num
  have h01 : ω {0, 1} ≤ ω {0} := hω_anti (by decide)
  have h10 : ω {0, 1} ≤ ω {1} := hω_anti (by decide)
  have h20 : ω {0, 2} ≤ ω {2} := hω_anti (by decide)
  have h21 : ω {1, 2} ≤ ω {2} := hω_anti (by decide)
  rw [hlhs, hrhs]
  linarith

private lemma hasFourierWeightedStarBoundOn_fin_one : HasFourierWeightedStarBoundOn (Fin 1) := by
  intro ℬ hℬ ω _ _
  have hℬeq : ℬ = Finset.univ.filter (fun S : Finset (Fin 1) ↦ (0 : Fin 1) ∈ S) := by
    have hcard : ℬ.card = 1 := by simpa using hℬ.card_eq_two_pow_pred
    have huniv : ({0} : Finset (Fin 1)) ∈ ℬ := by
      have h0not : (∅ : Finset (Fin 1)) ∉ ℬ :=
        fun h0 ↦ hℬ.intersecting h0 h0 (Finset.disjoint_empty_left ∅)
      have hanti := (isMaxIntersectingFamily_iff_isUpperSet_and_isAntipodalFamily.mp hℬ).2
      have hcompl : (({0} : Finset (Fin 1))ᶜ) = ∅ := by decide
      exact (isAntipodalFamily_iff_mem_iff_notMem_compl.mp hanti {0}).mpr (hcompl ▸ h0not)
    have hsub : Finset.univ.filter (fun S : Finset (Fin 1) ↦ (0 : Fin 1) ∈ S) ⊆ ℬ := by
      intro S hS
      have hSeq : S = {0} := by revert S hS; decide
      exact hSeq ▸ huniv
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)).symm
  rw [hℬeq]
  exact le_of_eq (sum_fourierMaxWeight_principalStar 0 ω)

private lemma hasFourierWeightedStarBoundOn_fin_two : HasFourierWeightedStarBoundOn (Fin 2) := by
  intro ℬ hℬ ω _ _
  have hcard : ℬ.card = 2 := by simpa using hℬ.card_eq_two_pow_pred
  have hup := hℬ.isUpperSet
  have hanti := (isMaxIntersectingFamily_iff_isUpperSet_and_isAntipodalFamily.mp hℬ).2
  have hmem_star : ∀ x : Fin 2, ({x} : Finset (Fin 2)) ∈ ℬ →
      ℬ = Finset.univ.filter (fun S : Finset (Fin 2) ↦ x ∈ S) := fun x hx ↦ by
    have hsub : Finset.univ.filter (fun S : Finset (Fin 2) ↦ x ∈ S) ⊆ ℬ := by
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact hup (Finset.singleton_subset_iff.mpr hS) hx
    have hscard : (Finset.univ.filter (fun S : Finset (Fin 2) ↦ x ∈ S)).card = 2 := by
      fin_cases x <;> decide
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  by_cases h0 : ({0} : Finset (Fin 2)) ∈ ℬ
  · rw [hmem_star 0 h0]
    exact le_of_eq (sum_fourierMaxWeight_principalStar 0 ω)
  · have h1 : ({1} : Finset (Fin 2)) ∈ ℬ := by
      have hcompl : (({1} : Finset (Fin 2))ᶜ) = ({0} : Finset (Fin 2)) := by decide
      exact (isAntipodalFamily_iff_mem_iff_notMem_compl.mp hanti {1}).mpr (hcompl ▸ h0)
    rw [hmem_star 1 h1]
    exact le_of_eq (sum_fourierMaxWeight_principalStar 1 ω)

private lemma hasFourierWeightedStarBoundOn_fin_three :
    HasFourierWeightedStarBoundOn (Fin 3) := by
  intro ℬ hℬ ω _ hω_anti
  have hcard : ℬ.card = 4 := by simpa using hℬ.card_eq_two_pow_pred
  have hup := hℬ.isUpperSet
  have hanti := (isMaxIntersectingFamily_iff_isUpperSet_and_isAntipodalFamily.mp hℬ).2
  by_cases hsing : ∃ x : Fin 3, ({x} : Finset (Fin 3)) ∈ ℬ
  · obtain ⟨x, hx⟩ := hsing
    have hsub : Finset.univ.filter (fun S : Finset (Fin 3) ↦ x ∈ S) ⊆ ℬ := by
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact hup (Finset.singleton_subset_iff.mpr hS) hx
    have hscard : (Finset.univ.filter (fun S : Finset (Fin 3) ↦ x ∈ S)).card = 4 := by
      fin_cases x <;> decide
    have hℬeq : ℬ = Finset.univ.filter (fun S : Finset (Fin 3) ↦ x ∈ S) :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rw [hℬeq]
    exact le_of_eq (sum_fourierMaxWeight_principalStar x ω)
  · push Not at hsing
    have ha0 : (∅ : Finset (Fin 3)) ∉ ℬ :=
      fun h0 ↦ hℬ.intersecting h0 h0 (Finset.disjoint_empty_left ∅)
    have hm12 : ({1, 2} : Finset (Fin 3)) ∈ ℬ := by
      have hc : (({1, 2} : Finset (Fin 3))ᶜ) = {0} := by decide
      exact (isAntipodalFamily_iff_mem_iff_notMem_compl.mp hanti {1, 2}).mpr (hc ▸ hsing 0)
    have hm02 : ({0, 2} : Finset (Fin 3)) ∈ ℬ := by
      have hc : (({0, 2} : Finset (Fin 3))ᶜ) = {1} := by decide
      exact (isAntipodalFamily_iff_mem_iff_notMem_compl.mp hanti {0, 2}).mpr (hc ▸ hsing 1)
    have hm01 : ({0, 1} : Finset (Fin 3)) ∈ ℬ := by
      have hc : (({0, 1} : Finset (Fin 3))ᶜ) = {2} := by decide
      exact (isAntipodalFamily_iff_mem_iff_notMem_compl.mp hanti {0, 1}).mpr (hc ▸ hsing 2)
    have hm012 : ({0, 1, 2} : Finset (Fin 3)) ∈ ℬ := by
      have hc : (({0, 1, 2} : Finset (Fin 3))ᶜ) = ∅ := by decide
      exact (isAntipodalFamily_iff_mem_iff_notMem_compl.mp hanti {0, 1, 2}).mpr (hc ▸ ha0)
    have hsub : triangleFinThree ⊆ ℬ := by
      intro S hS
      simp only [triangleFinThree, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl <;> assumption
    have htcard : triangleFinThree.card = 4 := by decide
    have hℬeq : ℬ = triangleFinThree :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rw [hℬeq]
    exact weightedStar_triangleFinThree hω_anti

/-- **Unconditional small-dimension theorem**: the Walsh–Fourier weighted star inequality holds
under standard Lean axioms on every finite linear order of cardinality at most `3`. -/
public theorem hasFourierWeightedStarBoundOn_of_card_le_three (α : Type*) [Fintype α]
    [LinearOrder α] (hcard : Fintype.card α ≤ 3) : HasFourierWeightedStarBoundOn α := by
  intro ℬ hℬ ω hω0 hω_anti
  interval_cases hc : Fintype.card α
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hc
    exact hasFourierWeightedStarBoundOn_of_isEmpty α hℬ hω0 hω_anti
  · exact hasFourierWeightedStarBoundOn_of_card_eq hc hasFourierWeightedStarBoundOn_fin_one
      hℬ hω0 hω_anti
  · exact hasFourierWeightedStarBoundOn_of_card_eq hc hasFourierWeightedStarBoundOn_fin_two
      hℬ hω0 hω_anti
  · exact hasFourierWeightedStarBoundOn_of_card_eq hc hasFourierWeightedStarBoundOn_fin_three
      hℬ hω0 hω_anti

end StandardAxiomFoundations

/-! ### 3. Hypothesis-Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- **Necessity of antitonicity of `ω`**: on `Fin 3`, the maximal intersecting triangle family
`ℬ = {{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}` with the nonnegative (non-antitone) indicator weight
`ω S = 1` for `S = {0, 1}` and `0` otherwise strictly violates the weighted star bound
(`1 > 1 / 2`). -/
public theorem exists_not_antitone_fourierWeightedStar_counterexample :
    ∃ (ℬ : Finset (Finset (Fin 3))) (ω : Finset (Fin 3) → ℝ),
      ℬ.IsMaxIntersectingFamily ∧
      (∀ S, 0 ≤ ω S) ∧
      ¬ (∀ ⦃A B : Finset (Fin 3)⦄, A ⊆ B → ω B ≤ ω A) ∧
      ∑ i : Fin 3, ℬ.fourierMaxWeight i *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦ i ∈ S), ω S <
        ∑ S ∈ ℬ, ω S := by
  let ω : Finset (Fin 3) → ℝ := fun S ↦ if S = {0, 1} then 1 else 0
  refine ⟨triangleFinThree, ω, isMaxIntersectingFamily_triangleFinThree,
    fun S ↦ by dsimp only [ω]; split_ifs <;> norm_num, ?_, ?_⟩
  · intro hanti
    have hle := hanti (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1})
    have hne : ({0} : Finset (Fin 3)) ≠ {0, 1} := by decide
    have h0 : ω {0} = 0 := by simp [ω, hne]
    have h01 : ω {0, 1} = 1 := by simp [ω]
    linarith
  · have hlhs : ∑ S ∈ triangleFinThree, ω S = 1 := by
      rw [Finset.sum_eq_single {0, 1}]
      · simp [ω]
      · intro S _ hne
        simp [ω, hne]
      · intro hnot
        exact absurd (by decide : ({0, 1} : Finset (Fin 3)) ∈ triangleFinThree) hnot
    have hs0 :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦ (0 : Fin 3) ∈ S), ω S) = 1 := by
      rw [Finset.sum_eq_single {0, 1}]
      · simp [ω]
      · intro S _ hne
        simp [ω, hne]
      · intro hnot
        exact absurd (by decide :
          ({0, 1} : Finset (Fin 3)) ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦ (0 : Fin 3) ∈ S))
          hnot
    have hs1 :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦ (1 : Fin 3) ∈ S), ω S) = 1 := by
      rw [Finset.sum_eq_single {0, 1}]
      · simp [ω]
      · intro S _ hne
        simp [ω, hne]
      · intro hnot
        exact absurd (by decide :
          ({0, 1} : Finset (Fin 3)) ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦ (1 : Fin 3) ∈ S))
          hnot
    have hs2 :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦ (2 : Fin 3) ∈ S), ω S) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hne : S ≠ {0, 1} := by
        rintro rfl
        revert hS
        decide
      simp [ω, hne]
    rw [hlhs, Fin.sum_univ_three, fourierMaxWeight_triangleFinThree 0,
      fourierMaxWeight_triangleFinThree 1, fourierMaxWeight_triangleFinThree 2, hs0, hs1, hs2]
    norm_num

/-- **Necessity of maximal intersectingness**: on `Fin 2`, the intersecting (non-maximal) family
`ℬ = {{0}}` with the nonnegative antitone weight `ω S = if 1 ∉ S then 1 else 0` strictly violates
the weighted star bound (`1 > 1 / 4`). -/
public theorem exists_not_isMaxIntersecting_fourierWeightedStar_counterexample :
    ∃ (ℬ : Finset (Finset (Fin 2))) (ω : Finset (Fin 2) → ℝ),
      (ℬ : Set (Finset (Fin 2))).Intersecting ∧
      ¬ ℬ.IsMaxIntersectingFamily ∧
      (∀ S, 0 ≤ ω S) ∧
      (∀ ⦃A B : Finset (Fin 2)⦄, A ⊆ B → ω B ≤ ω A) ∧
      ∑ i : Fin 2, ℬ.fourierMaxWeight i *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 2) ↦ i ∈ S), ω S <
        ∑ S ∈ ℬ, ω S := by
  let ℬ : Finset (Finset (Fin 2)) := {{0}}
  let ω : Finset (Fin 2) → ℝ := fun S ↦ if (1 : Fin 2) ∉ S then 1 else 0
  have hinter : (ℬ : Set (Finset (Fin 2))).Intersecting := by
    intro A hA B hB
    revert A B hA hB
    decide
  have hnot_max : ¬ ℬ.IsMaxIntersectingFamily := by
    intro hmax
    have hcard2 : ℬ.card = 2 := by simpa using hmax.card_eq_two_pow_pred
    have hcard1 : ℬ.card = 1 := by decide
    omega
  have h0 :
      ∑ T ∈ ℬ, (if Even (({0} : Finset (Fin 2)) ∩ T).card then (1 : ℤ) else -1) = -1 := by
    decide
  have h1 :
      ∑ T ∈ ℬ, (if Even (({1} : Finset (Fin 2)) ∩ T).card then (1 : ℤ) else -1) = 1 := by
    decide
  have h01 :
      ∑ T ∈ ℬ, (if Even (({0, 1} : Finset (Fin 2)) ∩ T).card then (1 : ℤ) else -1) = -1 := by
    decide
  have hw0 : ℬ.fourierMaxWeight 0 = 1 / 4 := by
    rw [fourierMaxWeight_def]
    have hfilt :
        Finset.univ.filter (fun S : Finset (Fin 2) ↦ S.max = ((0 : Fin 2) : WithBot (Fin 2))) =
          {{0}} := by decide
    rw [hfilt, Finset.sum_singleton, fourierCoeff_ofFinset_eq_int, h0]
    norm_num
  have hw1 : ℬ.fourierMaxWeight 1 = 1 / 2 := by
    rw [fourierMaxWeight_def]
    have hfilt :
        Finset.univ.filter (fun S : Finset (Fin 2) ↦ S.max = ((1 : Fin 2) : WithBot (Fin 2))) =
          {{1}, {0, 1}} := by decide
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton,
      fourierCoeff_ofFinset_eq_int, fourierCoeff_ofFinset_eq_int, h1, h01]
    norm_num
  refine ⟨ℬ, ω, hinter, hnot_max, fun S ↦ by dsimp only [ω]; split_ifs <;> norm_num, ?_, ?_⟩
  · intro A B hAB
    dsimp only [ω]
    split_ifs with hA hB hB
    · exact le_rfl
    · norm_num
    · exact absurd (hAB hB) hA
    · exact le_rfl
  · have hlhs : ∑ S ∈ ℬ, ω S = 1 := by
      simp [ℬ, ω]
    have hs0 :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 2) ↦ (0 : Fin 2) ∈ S), ω S) = 1 := by
      have hf :
          Finset.univ.filter (fun S : Finset (Fin 2) ↦ (0 : Fin 2) ∈ S) = {{0}, {0, 1}} := by
        decide
      rw [hf, Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [ω]
    have hs1 :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 2) ↦ (1 : Fin 2) ∈ S), ω S) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      simp [ω, hS]
    rw [hlhs, Fin.sum_univ_two, hw0, hw1, hs0, hs1]
    norm_num

/-- **Necessity of `[Nonempty α]` for unit total weight**: on `Fin 0`, `∅` is maximal intersecting,
yet `∑ i : Fin 0, ℬ.fourierMaxWeight i = 0 ≠ 1`. -/
public theorem exists_empty_ground_sum_fourierMaxWeight_ne_one :
    ∃ ℬ : Finset (Finset (Fin 0)),
      ℬ.IsMaxIntersectingFamily ∧ ∑ i : Fin 0, ℬ.fourierMaxWeight i ≠ 1 := by
  refine ⟨∅, isMaxIntersectingFamily_iff.mpr ⟨?_, fun 𝒞 h𝒞 _ ↦ ?_⟩, by simp⟩
  · intro A hA
    exact absurd hA (Finset.notMem_empty A)
  · symm
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    have hSempty : S = ∅ := Subsingleton.elim S ∅
    subst hSempty
    exact h𝒞 hS hS (Finset.disjoint_empty_left ∅)

end SharpnessCounterexamples

end PaperLib.Finset
