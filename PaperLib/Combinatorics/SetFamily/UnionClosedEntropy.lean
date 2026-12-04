/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.KthFrequency

import PaperLib.InformationTheory.Entropy.BinaryUnionInequality
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropic Second-Frequency Lower Bounds and Unconditional Nagel Resolution at `k = 2`

This module resolves Nagel's union-closed sets conjecture and the sharp Das–Wu second-frequency
threshold (`k = 2`) unconditionally for all finite union-closed set families over any decidable
ground type `α : Type*` under standard Lean axioms:

1. **Entropic regime `28 ≤ #ℱ`** (`PaperLib.Finset.kthFreq_two_gt_one_third_of_card_ge_28`,
   `PaperLib.Finset.dasWuBoundFor_two_of_card_ge_28`): via Gilmer–Boppana conditional Shannon
   entropy coupling over i.i.d. uniform pairs `(A, B) ∈ ℱ × ℱ` conditioned on membership of a
   maximum-frequency element `x₁`, any union-closed family `ℱ` with `2 ≤ #(ℱ.biUnion id)` and
   `28 ≤ #ℱ` satisfies `1 / 3 < kthFreq 2 ℱ` and `#ℱ < 3 * kthFreqCount 2 ℱ`.
2. **Small-family regime `#ℱ ≤ 27` and global `k = 2` resolution**
   (`PaperLib.Finset.dasWuBoundFor_two_of_unionClosed`, `PaperLib.Finset.nagelConjectureFor_two`):
   combining the `#ℱ ≥ 28` entropic bound with a self-contained minimal `2`-good hitting-set and
   linear-programming analysis for `#ℱ ≤ 27` establishes `PaperLib.Finset.DasWuBoundFor 2` and
   `PaperLib.Finset.NagelConjectureFor 2` unconditionally.

## Main declarations

* `PaperLib.Finset.kthFreq_two_gt_one_third_of_card_ge_28`: strict bound `1 / 3 < kthFreq 2 ℱ` and
  `#ℱ < 3 * kthFreqCount 2 ℱ` for `28 ≤ #ℱ`.
* `PaperLib.Finset.dasWuBoundFor_two_of_card_ge_28`: `DasWuBoundFor 2 ℱ` for `28 ≤ #ℱ`.
* `PaperLib.Finset.dasWuBoundFor_two_of_unionClosed`: unconditional `DasWuBoundFor 2 ℱ` for every
  union-closed family with `2 ≤ #(ℱ.biUnion id)`.
* `PaperLib.Finset.nagelConjectureFor_two`: unconditional proof of `NagelConjectureFor 2 ℱ` over
  any `α`.

## References

* J. Gilmer, *A constant lower bound for the union-closed sets conjecture*, 2022.
* R. Alweiss, B. Huang, and M. Sellke, "Improved lower bound for Frankl's union-closed sets
  conjecture", *Electron. J. Combin.* **31** (2024), no. 3, `doi:10.37236/12232`.
* L. Yu, "Dimension-free bounds for the union-closed sets conjecture", *Entropy* **25** (2023),
  no. 5, 767, `doi:10.3390/e25050767`.
* S. Das and S. Wu, *Frequent elements in union-closed set families*, `arXiv:2412.03862`, 2024.
* N. Nagel, *Notes on the union closed sets conjecture*, 2023.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge Univ. Press, 2014,
  `doi:10.1017/cbo9781139814782`.
* S. Jukna, *Extremal Combinatorics*, Texts in Theoretical Computer Science, Springer, 2011,
  `doi:10.1007/978-3-642-17364-6`.
-/

public section

open scoped BigOperators
open Finset

namespace PaperLib.Finset

section SmallFamilyBound

variable {α : Type*} [DecidableEq α]

private def isTwoGoodSet (ℱ : Finset (Finset α)) (x₁ : α) (S : Finset α) : Prop :=
  x₁ ∉ S ∧ ∀ A ∈ ℱ, A ≠ ∅ → A ≠ {x₁} → (S ∩ A).Nonempty

private def isMinimalTwoGoodSet (ℱ : Finset (Finset α)) (x₁ : α) (S : Finset α) : Prop :=
  isTwoGoodSet ℱ x₁ S ∧ ∀ S' ⊂ S, ¬ isTwoGoodSet ℱ x₁ S'

private lemma exists_isMinimalTwoGoodSet (ℱ : Finset (Finset α)) (x₁ : α) :
    ∃ S : Finset α, isMinimalTwoGoodSet ℱ x₁ S := by
  have hgood : isTwoGoodSet ℱ x₁ ((ℱ.biUnion id).erase x₁) := by
    refine ⟨notMem_erase x₁ _, fun A hA hA0 hAx₁ ↦ ?_⟩
    have hnot : ¬ A ⊆ {x₁} := by
      intro hsub
      rcases subset_singleton_iff.mp hsub with rfl | rfl
      · exact hA0 rfl
      · exact hAx₁ rfl
    obtain ⟨z, hzA, hzx⟩ := not_subset.mp hnot
    exact ⟨z, mem_inter.mpr ⟨mem_erase.mpr ⟨mem_singleton.not.mp hzx,
      mem_biUnion.mpr ⟨A, hA, hzA⟩⟩, hzA⟩⟩
  have hsub : ∀ S : Finset α, isTwoGoodSet ℱ x₁ S →
      ∃ S' : Finset α, isMinimalTwoGoodSet ℱ x₁ S' := by
    intro S
    induction hn : #S using Nat.strong_induction_on generalizing S with
    | ind n ih =>
      intro hS
      by_cases hmin : ∀ T ⊂ S, ¬ isTwoGoodSet ℱ x₁ T
      · exact ⟨S, hS, hmin⟩
      · push Not at hmin
        obtain ⟨T, hTS, hT⟩ := hmin
        exact ih #T (hn ▸ card_lt_card hTS) T rfl hT
  exact hsub _ hgood

private lemma exists_witness_inter_singleton {ℱ : Finset (Finset α)} {x₁ : α} {S : Finset α}
    (hS : isMinimalTwoGoodSet ℱ x₁ S) {y : α} (hy : y ∈ S) :
    ∃ F ∈ ℱ, F ∩ S = {y} := by
  have hnot := hS.2 (S.erase y) (erase_ssubset hy)
  have hx₁ : x₁ ∉ S.erase y := fun h ↦ hS.1.1 (mem_of_mem_erase h)
  rw [isTwoGoodSet] at hnot
  push Not at hnot
  obtain ⟨F, hF, hF0, hFx₁, hFS⟩ := hnot hx₁
  obtain ⟨z, hz⟩ := hS.1.2 F hF hF0.ne_empty hFx₁
  rw [mem_inter] at hz
  have hzy : z = y := by
    by_contra hne
    have hmem : z ∈ S.erase y ∩ F := mem_inter.mpr ⟨mem_erase.mpr ⟨hne, hz.1⟩, hz.2⟩
    rw [hFS] at hmem
    exact notMem_empty z hmem
  subst hzy
  refine ⟨F, hF, eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hz.2, hz.1⟩, fun w hw ↦ ?_⟩⟩
  by_contra hne
  have hmem : w ∈ S.erase z ∩ F :=
    mem_inter.mpr ⟨mem_erase.mpr ⟨hne, (mem_inter.mp hw).2⟩, (mem_inter.mp hw).1⟩
  rw [hFS] at hmem
  exact notMem_empty w hmem

private lemma one_le_traceCount_of_nonempty {ℱ : Finset (Finset α)} {x₁ : α} {S T : Finset α}
    (huc : IsUnionClosed ℱ) (hS : isMinimalTwoGoodSet ℱ x₁ S) (hT : T ⊆ S) (hne : T.Nonempty) :
    1 ≤ #(ℱ.filter fun A ↦ A ∩ S = T) := by
  suffices ∃ F ∈ ℱ, F ∩ S = T by
    obtain ⟨F, hF, hFT⟩ := this
    exact card_pos.mpr ⟨F, mem_filter.mpr ⟨hF, hFT⟩⟩
  induction hne using Nonempty.cons_induction with
  | singleton y => exact exists_witness_inter_singleton hS (hT (mem_singleton_self y))
  | cons y T' hy _ ih =>
    rw [cons_eq_insert] at hT ⊢
    obtain ⟨F₁, hF₁, hF₁S⟩ := exists_witness_inter_singleton hS (hT (mem_insert_self y T'))
    obtain ⟨F₂, hF₂, hF₂S⟩ := ih ((subset_insert y T').trans hT)
    refine ⟨F₁ ∪ F₂, huc.union_mem hF₁ hF₂, ?_⟩
    rw [union_inter_distrib_right, hF₁S, hF₂S, singleton_union]

private lemma card_biUnion_le_one_of_twoGood_empty {ℱ : Finset (Finset α)} {x₁ : α}
    (hS : isTwoGoodSet ℱ x₁ ∅) : #(ℱ.biUnion id) ≤ 1 := by
  have hsub : ℱ.biUnion id ⊆ {x₁} := by
    refine biUnion_subset.mpr fun A hA z hzA ↦ ?_
    by_cases hAx : A = {x₁}
    · rwa [hAx] at hzA
    · obtain ⟨w, hw⟩ := hS.2 A hA (ne_empty_of_mem hzA) hAx
      simp at hw
  exact (card_le_card hsub).trans (by simp)

private lemma isNearKCube_two_of_minimalTwoGood_singleton {ℱ : Finset (Finset α)} {x₁ a : α}
    (huc : IsUnionClosed ℱ) (hbi : 2 ≤ #(ℱ.biUnion id))
    (hmax : ∀ x : α, memberFreq ℱ x ≤ memberFreq ℱ x₁)
    (hS : isMinimalTwoGoodSet ℱ x₁ {a}) (hf2 : 3 * kthFreqCount 2 ℱ ≤ #ℱ) :
    IsNearKCube 2 ℱ := by
  have hax : a ≠ x₁ := fun h ↦ hS.1.1 (h ▸ mem_singleton_self a)
  have hle_kth : memberFreq ℱ a ≤ kthFreqCount 2 ℱ :=
    memberFreq_le_kthFreqCount_two_of_ne_max hbi hmax hax
  have hnot_sub : ℱ.filter (a ∉ ·) ⊆ ({x₁} : Finset α).powerset := fun A hA ↦ by
    rw [mem_filter] at hA
    rw [mem_powerset, subset_singleton_iff]
    by_contra hnot
    push Not at hnot
    obtain ⟨z, hz⟩ := hS.1.2 A hA.1 hnot.1.ne_empty hnot.2
    rw [mem_inter, mem_singleton] at hz
    exact hA.2 (hz.1 ▸ hz.2)
  have hnot_le : #(ℱ.filter (a ∉ ·)) ≤ 2 := (card_le_card hnot_sub).trans (by simp)
  have hp := card_filter_add_card_filter_not (s := ℱ) (p := (a ∈ ·))
  rw [← memberFreq_def] at hp
  obtain ⟨F₀, hF₀, hF₀int⟩ := exists_witness_inter_singleton hS (mem_singleton_self a)
  have haF₀ : a ∈ F₀ := (mem_inter.mp (hF₀int ▸ mem_singleton_self a)).1
  have hfa_pos : 1 ≤ memberFreq ℱ a := card_pos.mpr ⟨F₀, mem_filter.mpr ⟨hF₀, haF₀⟩⟩
  have hfa1 : memberFreq ℱ a = 1 := by omega
  have hcard3 : #ℱ = 3 := by omega
  have hnot_eq : ℱ.filter (a ∉ ·) = ({x₁} : Finset α).powerset :=
    eq_of_subset_of_card_le hnot_sub (by simp; omega)
  have hx₁_mem : {x₁} ∈ ℱ := (mem_filter.mp (hnot_eq ▸ mem_powerset.mpr Subset.rfl)).1
  have hmem_card : #(ℱ.filter (a ∈ ·)) = 1 := by rw [← memberFreq_def, hfa1]
  obtain ⟨U, hU⟩ := card_eq_one.mp hmem_card
  have hUmem : U ∈ ℱ.filter (a ∈ ·) := hU ▸ mem_singleton_self U
  have hUℱ : U ∈ ℱ := (mem_filter.mp hUmem).1
  have haU : a ∈ U := (mem_filter.mp hUmem).2
  have hUunion : U ∪ {x₁} ∈ ℱ.filter (a ∈ ·) :=
    mem_filter.mpr ⟨huc.union_mem hUℱ hx₁_mem, mem_union_left _ haU⟩
  rw [hU, mem_singleton] at hUunion
  have hx₁U : x₁ ∈ U := by rw [← hUunion]; exact mem_union_right U (mem_singleton_self x₁)
  have hpart : ℱ = insert U ({x₁} : Finset α).powerset := by
    rw [← hnot_eq]
    ext A
    simp only [mem_insert, mem_filter]
    constructor
    · intro hA
      by_cases haA : a ∈ A
      · left
        have hm : A ∈ ℱ.filter (a ∈ ·) := mem_filter.mpr ⟨hA, haA⟩
        rwa [hU, mem_singleton] at hm
      · exact Or.inr ⟨hA, haA⟩
    · rintro (rfl | ⟨hA, _⟩) <;> assumption
  refine isNearKCube_iff.mpr ⟨{x₁}, U, card_singleton x₁, ?_, hpart⟩
  rw [ssubset_iff_subset_ne]
  exact ⟨singleton_subset_iff.mpr hx₁U, fun hEq ↦ hax (mem_singleton.mp (hEq ▸ haU))⟩

private lemma twoPow_card_sub_one_le_of_minimalTwoGood {ℱ : Finset (Finset α)} {x₁ : α}
    {S : Finset α} (huc : IsUnionClosed ℱ) (hS : isMinimalTwoGoodSet ℱ x₁ S) :
    2 ^ #S - 1 ≤ #ℱ := by
  let q : Finset α → ℕ := fun T ↦ #(ℱ.filter fun A ↦ A ∩ S = T)
  have hsum : ∑ T ∈ S.powerset, q T = #ℱ :=
    (card_eq_sum_card_fiberwise (f := (· ∩ S)) (s := ℱ) (t := S.powerset) fun _ _ ↦
      mem_powerset.mpr inter_subset_right).symm
  have hemp : ∅ ∈ S.powerset := mem_powerset.mpr (empty_subset S)
  have hsub : S.powerset.erase ∅ ⊆ S.powerset := erase_subset ∅ S.powerset
  calc
    2 ^ #S - 1 = #(S.powerset.erase ∅) := by rw [card_erase_of_mem hemp, card_powerset]
    _ = ∑ _ ∈ S.powerset.erase ∅, 1 := by simp
    _ ≤ ∑ T ∈ S.powerset.erase ∅, q T :=
      sum_le_sum fun T hT ↦ one_le_traceCount_of_nonempty huc hS
        (mem_powerset.mp (hsub hT)) (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hT))
    _ ≤ ∑ T ∈ S.powerset, q T := sum_le_sum_of_subset hsub
    _ = #ℱ := hsum

private lemma lp_trace_bounds_of_minimalTwoGood {ℱ : Finset (Finset α)} {x₁ : α}
    {S : Finset α} (huc : IsUnionClosed ℱ) (hbi : 2 ≤ #(ℱ.biUnion id))
    (hmax : ∀ x : α, memberFreq ℱ x ≤ memberFreq ℱ x₁)
    (hf2 : 3 * kthFreqCount 2 ℱ ≤ #ℱ) (hS : isMinimalTwoGoodSet ℱ x₁ S) :
    (#S = 2 → False) ∧ (#S = 3 → False) ∧ (#S = 4 → 45 ≤ #ℱ) := by
  let q : Finset α → ℕ := fun T ↦ #(ℱ.filter fun A ↦ A ∩ S = T)
  have hsum_q : ∑ T ∈ S.powerset, q T = #ℱ :=
    (card_eq_sum_card_fiberwise (f := (· ∩ S)) (s := ℱ) (t := S.powerset) fun _ _ ↦
      mem_powerset.mpr inter_subset_right).symm
  have hq_empty : q ∅ ≤ 2 := by
    dsimp [q]
    have h2 : 2 = #(({x₁} : Finset α).powerset) := by simp
    rw [h2]
    refine card_le_card fun A hA ↦ ?_
    rw [mem_filter] at hA
    rw [mem_powerset]
    by_contra hAx₁
    obtain ⟨z, hz⟩ := hS.1.2 A hA.1 (fun h0 ↦ hAx₁ (h0 ▸ empty_subset _))
      (fun h1 ↦ hAx₁ (h1 ▸ Subset.rfl))
    have hz' : z ∈ A ∩ S := by rwa [inter_comm]
    rw [hA.2] at hz'
    exact notMem_empty z hz'
  have hq_pos : ∀ T ∈ S.powerset, T.Nonempty → 1 ≤ q T :=
    fun T hT hne ↦ one_le_traceCount_of_nonempty huc hS (mem_powerset.mp hT) hne
  have hdeg : ∀ y ∈ S, 3 * (∑ T ∈ S.powerset with y ∈ T, q T) ≤ #ℱ := by
    intro y hy
    have hfib : (∑ T ∈ S.powerset with y ∈ T, q T) = memberFreq ℱ y := by
      have hf := (card_eq_sum_card_fiberwise (f := (· ∩ S)) (s := ℱ.filter (y ∈ ·))
        (t := S.powerset.filter (y ∈ ·)) fun A hA ↦ mem_filter.mpr
          ⟨mem_powerset.mpr inter_subset_right, mem_inter.mpr ⟨(mem_filter.mp hA).2, hy⟩⟩).symm
      rw [← memberFreq_def] at hf
      rw [← hf]
      refine sum_congr rfl fun T hT ↦ ?_
      have hyT : y ∈ T := (mem_filter.mp hT).2
      dsimp [q]
      congr 1
      ext A
      simp only [mem_filter]
      exact ⟨fun ⟨hA, hAS⟩ ↦ ⟨⟨hA, (mem_inter.mp (hAS ▸ hyT)).1⟩, hAS⟩,
        fun ⟨⟨hA, _⟩, hAS⟩ ↦ ⟨hA, hAS⟩⟩
    have hyx₁ : y ≠ x₁ := fun h ↦ hS.1.1 (h ▸ hy)
    have hfreq := memberFreq_le_kthFreqCount_two_of_ne_max hbi hmax hyx₁
    rw [hfib]
    omega
  have hdouble : ∀ f : Finset α → ℕ,
      ∑ y ∈ S, ∑ T ∈ S.powerset with y ∈ T, f T = ∑ T ∈ S.powerset, #T * f T := by
    intro f
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun T hT ↦ ?_
    have hfilt : S.filter (· ∈ T) = T := by
      ext y
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hyT ↦ mem_powerset.mp hT hyT
    have hc : ∑ y ∈ S, (if y ∈ T then f T else 0) = #(S.filter (· ∈ T)) * f T := by
      rw [← sum_filter, sum_const, smul_eq_mul]
    rw [hc, hfilt]
  have hsum_deg : 3 * (∑ T ∈ S.powerset, #T * q T) ≤ #S * #ℱ := by
    rw [← hdouble q, mul_sum]
    calc
      ∑ y ∈ S, 3 * (∑ T ∈ S.powerset with y ∈ T, q T) ≤ ∑ _y ∈ S, #ℱ :=
        sum_le_sum fun y hy ↦ hdeg y hy
      _ = #S * #ℱ := by rw [sum_const, smul_eq_mul]
  have hdecomp : ∀ f : Finset α → ℕ,
      (∑ T ∈ S.powerset, #T * f T) + f ∅ =
        (∑ T ∈ S.powerset, f T) + ∑ T ∈ S.powerset with 2 ≤ #T, (#T - 1) * f T := by
    intro f
    have hemp : ∅ ∈ S.powerset := mem_powerset.mpr (empty_subset S)
    have hf0 : f ∅ = ∑ T ∈ S.powerset, if T = ∅ then f T else 0 := by
      rw [sum_ite_eq']; simp [hemp]
    rw [hf0, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun T _ ↦ ?_
    by_cases hT0 : T = ∅
    · subst hT0; simp
    · have hpos : 1 ≤ #T := card_pos.mpr (nonempty_iff_ne_empty.mpr hT0)
      by_cases h2 : 2 ≤ #T
      · simp only [hT0, h2, ↓reduceIte, add_zero]
        have hsub : #T = 1 + (#T - 1) := by omega
        nth_rw 1 [hsub]
        rw [add_mul, one_mul]
      · have h1 : #T = 1 := by omega
        simp [hT0, h1]
  have hdecomp1 := hdecomp (fun _ ↦ 1)
  simp only [mul_one, sum_const, card_powerset, smul_eq_mul] at hdecomp1
  have hpow_sum1 : ∀ y ∈ S, 2 ^ (#S - 1) = #(S.powerset.filter (y ∈ ·)) := fun y hy ↦ by
    have hins : insert y (S.erase y) = S := insert_erase hy
    have hnot : y ∉ S.erase y := notMem_erase y S
    have hfilt : S.powerset.filter (y ∈ ·) = (S.erase y).powerset.image (insert y) := by
      ext T
      simp only [mem_filter, mem_powerset, mem_image]
      constructor
      · rintro ⟨hTS, hyT⟩
        refine ⟨T.erase y, fun z hz ↦ ?_, insert_erase hyT⟩
        exact mem_erase.mpr ⟨ne_of_mem_erase hz, hTS (mem_of_mem_erase hz)⟩
      · rintro ⟨U, hU, rfl⟩
        refine ⟨?_, mem_insert_self y U⟩
        rw [← hins]
        exact insert_subset_insert y hU
    rw [hfilt, card_image_of_injOn, card_powerset, card_erase_of_mem hy]
    intro U hU V hV hUV
    simp only [mem_coe, mem_powerset] at hU hV
    have hyU : y ∉ U := fun h ↦ hnot (hU h)
    have hyV : y ∉ V := fun h ↦ hnot (hV h)
    simpa [erase_insert hyU, erase_insert hyV] using congrArg (·.erase y) hUV
  have hsum_card_pow : ∑ T ∈ S.powerset, #T = #S * 2 ^ (#S - 1) := by
    have h := hdouble (fun _ ↦ 1)
    simp only [mul_one] at h
    rw [← h]
    calc
      ∑ y ∈ S, ∑ _ ∈ S.powerset.filter (y ∈ ·), (1 : ℕ) =
          ∑ y ∈ S, #(S.powerset.filter (y ∈ ·)) := sum_congr rfl fun _ _ ↦ by simp
      _ = ∑ _y ∈ S, 2 ^ (#S - 1) := sum_congr rfl fun y hy ↦ (hpow_sum1 y hy).symm
      _ = #S * 2 ^ (#S - 1) := by rw [sum_const, smul_eq_mul]
  rw [hsum_card_pow] at hdecomp1
  have hge2 : ∑ T ∈ S.powerset with 2 ≤ #T, (#T - 1) ≤
      ∑ T ∈ S.powerset with 2 ≤ #T, (#T - 1) * q T := by
    refine sum_le_sum fun T hT ↦ ?_
    simp only [mem_filter] at hT
    exact Nat.le_mul_of_pos_right (#T - 1) (hq_pos T hT.1 (card_pos.mp (by omega)))
  have hmain := hdecomp q
  rw [hsum_q] at hmain
  refine ⟨fun hs2 ↦ ?_, fun hs3 ↦ ?_, fun hs4 ↦ ?_⟩
  · obtain ⟨y₀, hy₀⟩ := card_pos.mp (by omega : 0 < #S)
    have hdeg_y₀ := hdeg y₀ hy₀
    have hmem_ge : 2 ^ (#S - 1) ≤ ∑ T ∈ S.powerset with y₀ ∈ T, q T := by
      calc
        2 ^ (#S - 1) = #(S.powerset.filter (y₀ ∈ ·)) := hpow_sum1 y₀ hy₀
        _ = ∑ _ ∈ S.powerset.filter (y₀ ∈ ·), 1 := by simp
        _ ≤ ∑ T ∈ S.powerset with y₀ ∈ T, q T :=
          sum_le_sum fun T hT ↦ hq_pos T (mem_filter.mp hT).1 ⟨y₀, (mem_filter.mp hT).2⟩
    rw [hs2] at hdecomp1 hsum_deg hmem_ge
    norm_num at hdecomp1 hmem_ge
    omega
  · obtain ⟨y₀, hy₀⟩ := card_pos.mp (by omega : 0 < #S)
    have hdeg_y₀ := hdeg y₀ hy₀
    have hmem_ge : 2 ^ (#S - 1) ≤ ∑ T ∈ S.powerset with y₀ ∈ T, q T := by
      calc
        2 ^ (#S - 1) = #(S.powerset.filter (y₀ ∈ ·)) := hpow_sum1 y₀ hy₀
        _ = ∑ _ ∈ S.powerset.filter (y₀ ∈ ·), 1 := by simp
        _ ≤ ∑ T ∈ S.powerset with y₀ ∈ T, q T :=
          sum_le_sum fun T hT ↦ hq_pos T (mem_filter.mp hT).1 ⟨y₀, (mem_filter.mp hT).2⟩
    rw [hs3] at hdecomp1 hsum_deg hmem_ge
    norm_num at hdecomp1 hmem_ge
    omega
  · rw [hs4] at hdecomp1 hsum_deg
    norm_num at hdecomp1
    omega

private lemma dasWuBoundFor_two_of_card_le_27 {ℱ : Finset (Finset α)}
    (huc : IsUnionClosed ℱ) (hbi : 2 ≤ #(ℱ.biUnion id)) (hm : #ℱ ≤ 27) :
    DasWuBoundFor 2 ℱ := by
  by_cases hf2 : 3 * kthFreqCount 2 ℱ ≤ #ℱ
  · have hbi_ne : (ℱ.biUnion id).Nonempty := card_pos.mp (by omega : 0 < #(ℱ.biUnion id))
    obtain ⟨x₁, _, hmax⟩ := exists_max_memberFreq_of_biUnion_nonempty hbi_ne
    obtain ⟨S, hS⟩ := exists_isMinimalTwoGoodSet ℱ x₁
    have hpow := twoPow_card_sub_one_le_of_minimalTwoGood huc hS
    have hs_le : #S ≤ 4 := by
      by_contra hgt
      have h5 : 5 ≤ #S := by omega
      have h32 : 2 ^ 5 ≤ 2 ^ #S := Nat.pow_le_pow_right (by decide) h5
      omega
    have hnear : IsNearKCube 2 ℱ := by
      by_cases hs0 : #S = 0
      · have hS0 : S = ∅ := card_eq_zero.mp hs0
        have hle := card_biUnion_le_one_of_twoGood_empty (hS0 ▸ hS.1)
        omega
      · by_cases hs1 : #S = 1
        · obtain ⟨a, rfl⟩ := card_eq_one.mp hs1
          exact isNearKCube_two_of_minimalTwoGood_singleton huc hbi hmax hS hf2
        · obtain ⟨h2, h3, h4⟩ := lp_trace_bounds_of_minimalTwoGood huc hbi hmax hf2 hS
          by_cases hs2 : #S = 2
          · exact absurd hs2 h2
          · by_cases hs3 : #S = 3
            · exact absurd hs3 h3
            · have hs4 : #S = 4 := by omega
              have h45 := h4 hs4
              omega
    exact dasWuBoundFor_of_isNearKCube (by decide) hnear
  · rw [dasWuBoundFor_iff]
    norm_num
    exact ⟨by omega, fun heq ↦ absurd heq (by omega)⟩

end SmallFamilyBound

section EntropyBound

open scoped ENNReal
open InformationTheory MeasureTheory

variable {α : Type*} [DecidableEq α]

private lemma measureReal_uniform_filter {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (s : Finset Ω) :
    (PMF.uniformFintype Ω).toMeasure.real (s : Set Ω) = (#s : ℝ) / (Fintype.card Ω : ℝ) := by
  let μ : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  have hsum : μ (s : Set Ω) = (#s : ℝ≥0∞) * (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
    rw [← sum_measure_singleton]
    have hterm : ∀ x ∈ s, μ {x} = (Fintype.card Ω : ℝ≥0∞)⁻¹ := fun x _ ↦ by
      rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), PMF.uniformFintype_apply]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  rw [Measure.real, hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

private lemma kthFreq_two_lt_or_contradiction_ge_28 {ℱ : Finset (Finset α)}
    (huc : IsUnionClosed ℱ) (hbi : 2 ≤ #(ℱ.biUnion id))
    (hm : 28 ≤ #ℱ) (hf2 : 3 * kthFreqCount 2 ℱ ≤ #ℱ) : False := by
  have hbi_ne : (ℱ.biUnion id).Nonempty := card_pos.mp (by omega : 0 < #(ℱ.biUnion id))
  obtain ⟨x₁, hx₁_bi, hmax⟩ := exists_max_memberFreq_of_biUnion_nonempty hbi_ne
  let U₁ : Finset α := (ℱ.biUnion id).erase x₁
  let r : ℕ := Fintype.card ↥U₁
  let eU : ↥U₁ ≃ Fin r := Fintype.equivFin ↥U₁
  let y : Fin r → α := fun k ↦ (eU.symm k).1
  have hy_ne : ∀ k : Fin r, y k ≠ x₁ := fun k ↦ (mem_erase.mp (eU.symm k).2).1
  have hbi_cov : ∀ z ∈ ℱ.biUnion id, z = x₁ ∨ ∃ k : Fin r, y k = z := fun z hz ↦ by
    by_cases hzx₁ : z = x₁
    · exact Or.inl hzx₁
    · exact Or.inr ⟨eU ⟨z, mem_erase.mpr ⟨hzx₁, hz⟩⟩, by simp [y]⟩
  have hℱ_pos : 0 < #ℱ := by omega
  have hℱ_ne : ℱ.Nonempty := card_pos.mp hℱ_pos
  have _ : Nonempty ↥ℱ := ⟨⟨hℱ_ne.choose, hℱ_ne.choose_spec⟩⟩
  let _ : MeasurableSpace ↥ℱ := ⊤
  have _ : DiscreteMeasurableSpace ↥ℱ := ⟨fun _ ↦ trivial⟩
  let μ : Measure ↥ℱ := (PMF.uniformFintype ↥ℱ).toMeasure
  let P : Measure (↥ℱ × ↥ℱ) := μ.prod μ
  let X₀ : ↥ℱ → Bool := fun A ↦ decide (x₁ ∉ A.1)
  let X : ↥ℱ → Fin r → Bool := fun A k ↦ decide (y k ∉ A.1)
  let Z₀ : ↥ℱ × ↥ℱ → Bool := fun p ↦ X₀ p.1 && X₀ p.2
  let Z : ↥ℱ × ↥ℱ → Fin r → Bool := fun p k ↦ X p.1 k && X p.2 k
  have hinj : Function.Injective (fun A : ↥ℱ ↦ (X A, X₀ A)) := by
    intro A B hAB
    have hX : X A = X B := congrArg Prod.fst hAB
    have hX₀ : X₀ A = X₀ B := congrArg Prod.snd hAB
    apply Subtype.ext
    ext z
    by_cases hzx₁ : z = x₁
    · subst hzx₁
      have hdec : decide (z ∉ A.1) = decide (z ∉ B.1) := hX₀
      by_cases hA : z ∈ A.1 <;> by_cases hB : z ∈ B.1 <;> simp_all
    · by_cases hz_bi : z ∈ ℱ.biUnion id
      · rcases hbi_cov z hz_bi with rfl | ⟨k, rfl⟩
        · exact absurd rfl hzx₁
        · have hdec : decide (y k ∉ A.1) = decide (y k ∉ B.1) := congrFun hX k
          by_cases hA : y k ∈ A.1 <;> by_cases hB : y k ∈ B.1 <;> simp_all
      · have hnotA : z ∉ A.1 := fun hzA ↦ hz_bi (mem_biUnion.mpr ⟨A.1, A.2, hzA⟩)
        have hnotB : z ∉ B.1 := fun hzB ↦ hz_bi (mem_biUnion.mpr ⟨B.1, B.2, hzB⟩)
        exact ⟨fun h ↦ absurd h hnotA, fun h ↦ absurd h hnotB⟩
  have hjoint : shannonEntropyRVReal (fun A : ↥ℱ ↦ (X A, X₀ A)) μ = Real.log (#ℱ : ℝ) := by
    rw [shannonEntropyRVReal_def,
      show μ.map (fun A : ↥ℱ ↦ (X A, X₀ A)) =
          ((PMF.uniformFintype ↥ℱ).map (fun A : ↥ℱ ↦ (X A, X₀ A))).toMeasure from
        PMF.toMeasure_map _ _ Measurable.of_discrete,
      shannonEntropyReal_toMeasure, pmfShannonEntropyReal_map_of_injective _ hinj,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_coe]
  have hchain0 : shannonEntropyRVReal (fun A : ↥ℱ ↦ (X A, X₀ A)) μ =
      shannonEntropyRVReal X₀ μ + condEntropyRVReal X X₀ μ :=
    shannonEntropyRVReal_prod_eq_right Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
  let m₀ : ℕ := #(ℱ.filter (x₁ ∉ ·))
  let m₁ : ℕ := #(ℱ.filter (x₁ ∈ ·))
  have hm_sum : m₀ + m₁ = #ℱ := by
    simpa [m₀, m₁, add_comm] using card_filter_add_card_filter_not (s := ℱ) (p := (x₁ ∈ ·))
  have hm₁_pos : 1 ≤ m₁ := by
    have hmf : m₁ = memberFreq ℱ x₁ := rfl
    rw [hmf]
    exact memberFreq_pos_iff.mpr hx₁_bi
  have hcard_coe_filter : ∀ q : Finset α → Prop, [DecidablePred q] →
      #(univ.filter fun A : ↥ℱ ↦ q A.1) = #(ℱ.filter q) := fun q _ ↦ by
    refine card_bij (fun A _ ↦ A.1)
      (fun A hA ↦ mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun A hA ↦ ⟨⟨A, (mem_filter.mp hA).1⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hA).2⟩, rfl⟩)
  have hμ_filter : ∀ q : Finset α → Prop, [DecidablePred q] →
      μ.real {A : ↥ℱ | q A.1} = (#(ℱ.filter q) : ℝ) / (#ℱ : ℝ) := fun q _ ↦ by
    have hset : {A : ↥ℱ | q A.1} = ((univ.filter fun A : ↥ℱ ↦ q A.1 : Finset ↥ℱ) :
        Set ↥ℱ) := by
      ext A; simp
    rw [hset, measureReal_uniform_filter, hcard_coe_filter q, Fintype.card_coe]
  have hX₀_true : μ.real (X₀ ⁻¹' {true}) = (m₀ : ℝ) / (#ℱ : ℝ) := by
    have hpre : X₀ ⁻¹' {true} = {A : ↥ℱ | x₁ ∉ A.1} := by ext A; simp [X₀]
    rw [hpre, hμ_filter (x₁ ∉ ·)]
  have hX₀_false : μ.real (X₀ ⁻¹' {false}) = (m₁ : ℝ) / (#ℱ : ℝ) := by
    have hpre : X₀ ⁻¹' {false} = {A : ↥ℱ | x₁ ∈ A.1} := by ext A; simp [X₀]
    rw [hpre, hμ_filter (x₁ ∈ ·)]
  have hH_X₀ : shannonEntropyRVReal X₀ μ =
      Real.negMulLog ((m₀ : ℝ) / (#ℱ : ℝ)) + Real.negMulLog ((m₁ : ℝ) / (#ℱ : ℝ)) := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool,
      Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton true),
      Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton false),
      ← Measure.real, ← Measure.real, hX₀_true, hX₀_false]
  have hX_chain : condEntropyRVReal X X₀ μ = ∑ k : Fin r,
      condEntropyRVReal (fun A : ↥ℱ ↦ X A k)
        (fun A ↦ (X₀ A, fun j : Fin k.val ↦ X A ⟨j.val, j.isLt.trans k.isLt⟩)) μ :=
    condEntropyRVReal_pi_fin (fun _ ↦ Measurable.of_discrete.aemeasurable)
      Measurable.of_discrete.aemeasurable
  have hZ_chain : condEntropyRVReal Z Z₀ P = ∑ k : Fin r,
      condEntropyRVReal (fun p : ↥ℱ × ↥ℱ ↦ Z p k)
        (fun p ↦ (Z₀ p, fun j : Fin k.val ↦ Z p ⟨j.val, j.isLt.trans k.isLt⟩)) P :=
    condEntropyRVReal_pi_fin (fun _ ↦ Measurable.of_discrete.aemeasurable)
      Measurable.of_discrete.aemeasurable
  have hk_step : ∀ k : Fin r,
      ((Real.sqrt 5 + 1) / 3) *
          condEntropyRVReal (fun A : ↥ℱ ↦ X A k)
            (fun A ↦ (X₀ A, fun j : Fin k.val ↦ X A ⟨j.val, j.isLt.trans k.isLt⟩)) μ ≤
        condEntropyRVReal (fun p : ↥ℱ × ↥ℱ ↦ Z p k)
          (fun p ↦ (Z₀ p, fun j : Fin k.val ↦ Z p ⟨j.val, j.isLt.trans k.isLt⟩)) P := by
    intro k
    let Wk : ↥ℱ → Bool × (Fin k.val → Bool) :=
      fun A ↦ (X₀ A, fun j : Fin k.val ↦ X A ⟨j.val, j.isLt.trans k.isLt⟩)
    let hk : (Bool × (Fin k.val → Bool)) × (Bool × (Fin k.val → Bool)) →
        Bool × (Fin k.val → Bool) :=
      fun q ↦ (q.1.1 && q.2.1, fun j ↦ q.1.2 j && q.2.2 j)
    have hcomp : hk ∘ (fun p : ↥ℱ × ↥ℱ ↦ (Wk p.1, Wk p.2)) =
        fun p : ↥ℱ × ↥ℱ ↦ (Z₀ p, fun j : Fin k.val ↦ Z p ⟨j.val, j.isLt.trans k.isLt⟩) := rfl
    have hdp : condEntropyRVReal (fun p : ↥ℱ × ↥ℱ ↦ Z p k) (fun p ↦ (Wk p.1, Wk p.2)) P ≤
        condEntropyRVReal (fun p : ↥ℱ × ↥ℱ ↦ Z p k)
          (fun p ↦ (Z₀ p, fun j : Fin k.val ↦ Z p ⟨j.val, j.isLt.trans k.isLt⟩)) P := by
      rw [← hcomp]
      exact condEntropyRVReal_le_comp_right Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable Measurable.of_discrete
    have hprod := goldenHalf_mul_condEntropyRVReal_prod_and
      (P₁ := μ) (P₂ := μ) (X₁ := fun A : ↥ℱ ↦ X A k) (X₂ := fun A : ↥ℱ ↦ X A k)
      (W₁ := Wk) (W₂ := Wk) Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
    have hfreq_yk : memberFreq ℱ (y k) ≤ kthFreqCount 2 ℱ :=
      memberFreq_le_kthFreqCount_two_of_ne_max hbi hmax (hy_ne k)
    have hnot_yk : 2 * #ℱ ≤ 3 * #(ℱ.filter (y k ∉ ·)) := by
      have hp := card_filter_add_card_filter_not (s := ℱ) (p := (y k ∈ ·))
      rw [← memberFreq_def] at hp
      omega
    have hprob_yk : (2 / 3 : ℝ) ≤ μ.real ((fun A : ↥ℱ ↦ X A k) ⁻¹' {true}) := by
      have hpre : (fun A : ↥ℱ ↦ X A k) ⁻¹' {true} = {A : ↥ℱ | y k ∉ A.1} := by
        ext A; simp [X]
      rw [hpre, hμ_filter (y k ∉ ·)]
      have hℱ_r : (0 : ℝ) < (#ℱ : ℝ) := by positivity
      have hnot_r : 2 * (#ℱ : ℝ) ≤ 3 * (#(ℱ.filter (y k ∉ ·)) : ℝ) := by
        exact_mod_cast hnot_yk
      rw [le_div_iff₀ hℱ_r]
      linarith
    have hH_nn : 0 ≤ condEntropyRVReal (fun A : ↥ℱ ↦ X A k) Wk μ :=
      condEntropyRVReal_nonneg _ _ _
    have hconst_nn : 0 ≤ (Real.sqrt 5 + 1) / 4 := by positivity
    have hmul_yk : ((Real.sqrt 5 + 1) / 3) * condEntropyRVReal (fun A : ↥ℱ ↦ X A k) Wk μ ≤
        ((Real.sqrt 5 + 1) / 4) *
          (μ.real ((fun A : ↥ℱ ↦ X A k) ⁻¹' {true}) *
            condEntropyRVReal (fun A : ↥ℱ ↦ X A k) Wk μ +
           μ.real ((fun A : ↥ℱ ↦ X A k) ⁻¹' {true}) *
            condEntropyRVReal (fun A : ↥ℱ ↦ X A k) Wk μ) := by
      have h1 : (2 / 3 : ℝ) * condEntropyRVReal (fun A : ↥ℱ ↦ X A k) Wk μ ≤
          μ.real ((fun A : ↥ℱ ↦ X A k) ⁻¹' {true}) *
            condEntropyRVReal (fun A : ↥ℱ ↦ X A k) Wk μ :=
        mul_le_mul_of_nonneg_right hprob_yk hH_nn
      nlinarith
    exact hmul_yk.trans (hprod.trans hdp)
  have hlower : ((Real.sqrt 5 + 1) / 3) * condEntropyRVReal X X₀ μ ≤
      condEntropyRVReal Z Z₀ P := by
    rw [hX_chain, hZ_chain, mul_sum]
    exact sum_le_sum fun k _ ↦ hk_step k
  let S : Bool → Finset (Fin r → Bool) := fun b ↦
    (ℱ.filter fun A ↦ decide (x₁ ∉ A) = b).image (fun A k ↦ decide (y k ∉ A))
  have hsupp : ∀ (b : Bool) (v : Fin r → Bool), v ∉ S b →
      P.real {p | Z p = v ∧ Z₀ p = b} = 0 := fun b v hv ↦ by
    have hempty : {p : ↥ℱ × ↥ℱ | Z p = v ∧ Z₀ p = b} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro p ⟨hpZ, hpZ₀⟩
      apply hv
      refine mem_image.mpr ⟨p.1.1 ∪ p.2.1, mem_filter.mpr ⟨huc.union_mem p.1.2 p.2.2, ?_⟩, ?_⟩
      · rw [← hpZ₀]
        simp [Z₀, X₀, mem_union, not_or]
      · ext k
        rw [← hpZ]
        simp [Z, X, mem_union, not_or]
    rw [hempty, measureReal_empty]
  have hupper_raw := condEntropyRVReal_le_sum_mul_log_card (U := Z) (V := Z₀) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable hsupp
  rw [Fintype.sum_bool] at hupper_raw
  have hP_true : P.real (Z₀ ⁻¹' {true}) = ((m₀ : ℝ) / (#ℱ : ℝ)) ^ 2 := by
    have hprod_set : Z₀ ⁻¹' {true} = (X₀ ⁻¹' {true}) ×ˢ (X₀ ⁻¹' {true}) := by
      ext ⟨A, B⟩
      simp [Z₀, Bool.and_eq_true]
    rw [hprod_set, measureReal_prod_prod, hX₀_true, sq]
  have hP_false : P.real (Z₀ ⁻¹' {false}) = 1 - ((m₀ : ℝ) / (#ℱ : ℝ)) ^ 2 := by
    have huniv : (Z₀ ⁻¹' {true}) ∪ (Z₀ ⁻¹' {false}) = Set.univ := by
      ext p; cases h : Z₀ p <;> simp [h]
    have hdisj : Disjoint (Z₀ ⁻¹' {true}) (Z₀ ⁻¹' {false}) :=
      Set.disjoint_left.mpr fun p h1 h2 ↦ by simp_all
    have hmeas : MeasurableSet (Z₀ ⁻¹' {false}) :=
      (measurableSet_singleton false).preimage Measurable.of_discrete
    have hadd := measureReal_union (μ := P) hdisj hmeas
    rw [huniv, probReal_univ, hP_true] at hadd
    linarith
  have hS_true_card : (S true).card ≤ m₀ := by
    refine card_image_le.trans (card_le_card fun A hA ↦ ?_)
    simp only [mem_filter, decide_eq_true_eq] at hA ⊢
    exact hA
  have hS_false_card : (S false).card ≤ m₁ := by
    refine card_image_le.trans (card_le_card fun A hA ↦ ?_)
    simp only [mem_filter, decide_eq_false_iff_not, not_not] at hA ⊢
    exact hA
  have hS_false_pos : 1 ≤ (S false).card := by
    have hne : (ℱ.filter fun A ↦ decide (x₁ ∉ A) = false).Nonempty := by
      obtain ⟨A, hA, hx₁A⟩ := mem_biUnion.mp hx₁_bi
      exact ⟨A, mem_filter.mpr ⟨hA, decide_eq_false_iff_not.mpr (not_not.mpr hx₁A)⟩⟩
    exact card_pos.mpr (hne.image _)
  by_cases hm₀ : m₀ = 0
  · have hm₁_eq : m₁ = #ℱ := by omega
    have hH_val : condEntropyRVReal X X₀ μ = Real.log (#ℱ : ℝ) := by
      rw [hm₀, hm₁_eq, Nat.cast_zero, zero_div, Real.negMulLog_zero,
        div_self (Nat.cast_ne_zero.mpr hℱ_pos.ne'), Real.negMulLog_one, zero_add] at hH_X₀
      linarith [hjoint, hchain0, hH_X₀]
    have hP_true0 : P.real (Z₀ ⁻¹' {true}) = 0 := by rw [hP_true, hm₀]; simp
    have hP_false1 : P.real (Z₀ ⁻¹' {false}) = 1 := by rw [hP_false, hm₀]; simp
    have hlog_false : Real.log ((S false).card : ℝ) ≤ Real.log (#ℱ : ℝ) :=
      Real.log_le_log (by exact_mod_cast hS_false_pos)
        (by exact_mod_cast hS_false_card.trans_eq hm₁_eq)
    rw [hP_true0, hP_false1, zero_mul, zero_add, one_mul] at hupper_raw
    rw [hH_val] at hlower
    have hlog_pos : 0 < Real.log (#ℱ : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < #ℱ))
    have hsqrt_gt : (2.2 : ℝ) < Real.sqrt 5 := by refine Real.lt_sqrt_of_sq_lt ?_; norm_num
    have hK_gt : (1 : ℝ) < (Real.sqrt 5 + 1) / 3 := by linarith
    nlinarith [hK_gt, hlog_pos]
  · have hm₀_pos : 1 ≤ m₀ := Nat.one_le_iff_ne_zero.mpr hm₀
    have hS_true_pos : 1 ≤ (S true).card := by
      have hne : (ℱ.filter fun A ↦ decide (x₁ ∉ A) = true).Nonempty :=
        card_pos.mp hm₀_pos
      exact card_pos.mpr (hne.image _)
    have hm_r : (#ℱ : ℝ) = (m₀ : ℝ) + (m₁ : ℝ) := by exact_mod_cast hm_sum.symm
    have hm₀_r : (0 : ℝ) < m₀ := by exact_mod_cast hm₀_pos
    have hm₁_r : (0 : ℝ) < m₁ := by exact_mod_cast hm₁_pos
    have hm_r_pos : (0 : ℝ) < (#ℱ : ℝ) := by positivity
    have hp_sum : (m₁ : ℝ) / (#ℱ : ℝ) + (m₀ : ℝ) / (#ℱ : ℝ) = 1 := by
      rw [← add_div, add_comm (m₁ : ℝ) (m₀ : ℝ), ← hm_r, div_self hm_r_pos.ne']
    have hlog_m₀ : Real.log ((m₀ : ℝ) / (#ℱ : ℝ)) = Real.log (m₀ : ℝ) - Real.log (#ℱ : ℝ) :=
      Real.log_div hm₀_r.ne' hm_r_pos.ne'
    have hlog_m₁ : Real.log ((m₁ : ℝ) / (#ℱ : ℝ)) = Real.log (m₁ : ℝ) - Real.log (#ℱ : ℝ) :=
      Real.log_div hm₁_r.ne' hm_r_pos.ne'
    have hH_val : condEntropyRVReal X X₀ μ =
        ((m₁ : ℝ) / (#ℱ : ℝ)) * Real.log (m₁ : ℝ) +
          ((m₀ : ℝ) / (#ℱ : ℝ)) * Real.log (m₀ : ℝ) := by
      rw [Real.negMulLog, Real.negMulLog, hlog_m₀, hlog_m₁] at hH_X₀
      have hlin : condEntropyRVReal X X₀ μ = Real.log (#ℱ : ℝ) -
          (-((m₀ : ℝ) / (#ℱ : ℝ)) * (Real.log (m₀ : ℝ) - Real.log (#ℱ : ℝ)) +
            -((m₁ : ℝ) / (#ℱ : ℝ)) * (Real.log (m₁ : ℝ) - Real.log (#ℱ : ℝ))) := by
        linarith
      rw [hlin]
      calc Real.log (#ℱ : ℝ) -
            (-((m₀ : ℝ) / (#ℱ : ℝ)) * (Real.log (m₀ : ℝ) - Real.log (#ℱ : ℝ)) +
              -((m₁ : ℝ) / (#ℱ : ℝ)) * (Real.log (m₁ : ℝ) - Real.log (#ℱ : ℝ)))
          = (1 - ((m₁ : ℝ) / (#ℱ : ℝ) + (m₀ : ℝ) / (#ℱ : ℝ))) * Real.log (#ℱ : ℝ) +
              ((m₁ : ℝ) / (#ℱ : ℝ)) * Real.log (m₁ : ℝ) +
              ((m₀ : ℝ) / (#ℱ : ℝ)) * Real.log (m₀ : ℝ) := by ring
        _ = ((m₁ : ℝ) / (#ℱ : ℝ)) * Real.log (m₁ : ℝ) +
              ((m₀ : ℝ) / (#ℱ : ℝ)) * Real.log (m₀ : ℝ) := by rw [hp_sum]; ring
    have hP_true_nn : 0 ≤ P.real (Z₀ ⁻¹' {true}) := measureReal_nonneg
    have hP_false_nn : 0 ≤ P.real (Z₀ ⁻¹' {false}) := measureReal_nonneg
    have hlog_true : Real.log ((S true).card : ℝ) ≤ Real.log (m₀ : ℝ) :=
      Real.log_le_log (by exact_mod_cast hS_true_pos) (by exact_mod_cast hS_true_card)
    have hlog_false : Real.log ((S false).card : ℝ) ≤ Real.log (m₁ : ℝ) :=
      Real.log_le_log (by exact_mod_cast hS_false_pos) (by exact_mod_cast hS_false_card)
    have hupper_m : condEntropyRVReal Z Z₀ P ≤
        (1 - ((m₀ : ℝ) / (#ℱ : ℝ)) ^ 2) * Real.log (m₁ : ℝ) +
          ((m₀ : ℝ) / (#ℱ : ℝ)) ^ 2 * Real.log (m₀ : ℝ) := by
      have ht := mul_le_mul_of_nonneg_left hlog_true hP_true_nn
      have hf := mul_le_mul_of_nonneg_left hlog_false hP_false_nn
      rw [hP_true] at ht
      rw [hP_false] at hf
      rw [hP_true, hP_false] at hupper_raw
      linarith
    have hthresh := unionSplitEntropy_threshold hm₀_pos hm₁_pos (by omega : 28 ≤ m₀ + m₁)
    dsimp only at hthresh
    rw [← hm_r] at hthresh
    rw [hH_val] at hlower
    linarith

/-- For any union-closed family `ℱ` with `#(ℱ.biUnion id) ≥ 2` and `28 ≤ #ℱ`, the second-largest
normalized frequency strictly exceeds `1 / 3` (equivalently `#ℱ < 3 * kthFreqCount 2 ℱ`). -/
theorem kthFreq_two_gt_one_third_of_card_ge_28 {ℱ : Finset (Finset α)}
    (huc : IsUnionClosed ℱ) (hbi : 2 ≤ #(ℱ.biUnion id)) (hm : 28 ≤ #ℱ) :
    1 / 3 < kthFreq 2 ℱ ∧ #ℱ < 3 * kthFreqCount 2 ℱ := by
  have hnat : #ℱ < 3 * kthFreqCount 2 ℱ := by
    by_contra hle
    exact kthFreq_two_lt_or_contradiction_ge_28 huc hbi hm (by omega)
  have hpos : 0 < #ℱ := by omega
  have hinv := (inv_le_kthFreq_iff (k := 2) (ℱ := ℱ) (d := 3) (by decide) hpos).mpr
    (by omega : #ℱ ≤ 3 * kthFreqCount 2 ℱ)
  have hne : kthFreq 2 ℱ ≠ ((3 : ℕ) : ℝ)⁻¹ := by
    rw [ne_eq, kthFreq_eq_inv_iff (k := 2) (ℱ := ℱ) (d := 3) (by decide) hpos]
    omega
  have hlt : 1 / 3 < kthFreq 2 ℱ := by
    have := lt_of_le_of_ne hinv hne.symm
    simpa [one_div] using this
  exact ⟨hlt, hnat⟩

/-- Every union-closed family `ℱ` with `#(ℱ.biUnion id) ≥ 2` and `28 ≤ #ℱ` unconditionally
satisfies `PaperLib.Finset.DasWuBoundFor 2` (with strict inequality). -/
theorem dasWuBoundFor_two_of_card_ge_28 {ℱ : Finset (Finset α)}
    (huc : IsUnionClosed ℱ) (hbi : 2 ≤ #(ℱ.biUnion id)) (hm : 28 ≤ #ℱ) :
    DasWuBoundFor 2 ℱ := by
  have hnat := (kthFreq_two_gt_one_third_of_card_ge_28 huc hbi hm).2
  rw [dasWuBoundFor_iff]
  norm_num
  exact ⟨by omega, fun heq ↦ absurd heq (by omega)⟩

end EntropyBound

section UnconditionalResolution

/-- **Unconditional Das–Wu bound for `k = 2`**: every union-closed family `ℱ` over an arbitrary
decidable ground type `α` with `2 ≤ #(ℱ.biUnion id)` unconditionally satisfies
`DasWuBoundFor 2 ℱ`. -/
theorem dasWuBoundFor_two_of_unionClosed {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (huc : IsUnionClosed ℱ) (hbi : 2 ≤ #(ℱ.biUnion id)) :
    DasWuBoundFor 2 ℱ := by
  by_cases hm : 28 ≤ #ℱ
  · exact dasWuBoundFor_two_of_card_ge_28 huc hbi hm
  · exact dasWuBoundFor_two_of_card_le_27 huc hbi (by omega)

/-- **Unconditional resolution of Nagel's conjecture at `k = 2`**: every finite set family `ℱ`
over any decidable ground type `α` satisfies `NagelConjectureFor 2 ℱ`. -/
theorem nagelConjectureFor_two {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    NagelConjectureFor 2 ℱ := by
  rw [nagelConjectureFor_iff_kthFreqCount (by decide)]
  intro huc hbi
  have hdw := dasWuBoundFor_two_of_unionClosed huc hbi
  rw [dasWuBoundFor_iff] at hdw
  simpa using hdw.1

end UnconditionalResolution

end PaperLib.Finset
