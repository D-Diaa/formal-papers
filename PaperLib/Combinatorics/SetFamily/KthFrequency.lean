module

public import PaperLib.Combinatorics.SetFamily.Nagel
public import Mathlib.Data.Multiset.Sort

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# `k`-th Largest Element Frequencies and Nagel Threshold Bounds for Union-Closed Families

This module develops the `k`-th largest member frequency `PaperLib.Finset.kthFreqCount` and
normalized `k`-th frequency `PaperLib.Finset.kthFreq` of a finite set family
`ℱ : Finset (Finset α)` over an arbitrary decidable ground type `α : Type*`, together with
their order-threshold, embedding, and Nagel-conjecture equivalences, the Das–Wu threshold
predicate `PaperLib.Finset.DasWuBoundFor` (following Das–Wu, 2024), and unconditional
near-`k`-cube, `Fin 2`, powerset, and non-union-closed sharpness results under standard Lean
axioms.

## Main declarations

* `PaperLib.Finset.kthFreqCount`, `PaperLib.Finset.kthFreqCount_def`,
  `PaperLib.Finset.kthFreqCount_zero`, `PaperLib.Finset.kthFreqCount_eq_zero_of_lt`,
  `PaperLib.Finset.kthFreqCount_le_card`, `PaperLib.Finset.le_kthFreqCount_iff`,
  `PaperLib.Finset.kthFreqCount_le_iff`, `PaperLib.Finset.exists_topKMinusOne_subset`,
  `PaperLib.Finset.exists_max_memberFreq_of_biUnion_nonempty`,
  `PaperLib.Finset.memberFreq_le_kthFreqCount_two_of_ne_max`,
  `PaperLib.Finset.kthFreqCount_image_map`.
* `PaperLib.Finset.kthFreq`, `PaperLib.Finset.kthFreq_def`, `PaperLib.Finset.kthFreq_nonneg`,
  `PaperLib.Finset.kthFreq_le_one`, `PaperLib.Finset.inv_le_kthFreq_iff`,
  `PaperLib.Finset.kthFreq_eq_inv_iff`, `PaperLib.Finset.kthFreq_le_inv_iff`,
  `PaperLib.Finset.div_le_kthFreqCount_iff`, `PaperLib.Finset.div_eq_kthFreqCount_iff`,
  `PaperLib.Finset.kthFreq_image_map`.
* `PaperLib.Finset.nagelConjectureFor_iff_kthFreqCount`,
  `PaperLib.Finset.nagelConjectureFor_iff_kthFreq`: characterizations of
  `PaperLib.Finset.NagelConjectureFor` via `kthFreqCount` and `kthFreq`.
* `PaperLib.Finset.DasWuBoundFor`, `PaperLib.Finset.dasWuBoundFor_def`,
  `PaperLib.Finset.dasWuBoundFor_iff`, `PaperLib.Finset.dasWuBoundFor_image_map_iff`.
* `PaperLib.Finset.kthFreqCount_of_isNearKCube`,
  `PaperLib.Finset.dasWuBoundFor_of_isNearKCube`, `PaperLib.Finset.dasWuBoundFor_two_two`,
  `PaperLib.Finset.dasWuBoundFor_powerset_fin_four`,
  `PaperLib.Finset.not_dasWuBoundFor_singletons_fin_four`: unconditional attainment, `Fin 2`
  rigidity, strict-inequality witness, and union-closedness sharpness under standard Lean axioms.

## References

* N. Nagel, *Notes on the union closed sets conjecture*, 2023.
* S. Das and S. Wu, *Frequent elements in union-closed set families*, `arXiv:2412.03862`, 2024.
* H. Bruhn and O. Schaudt, "The journey of the union-closed sets conjecture", *Graphs Combin.*
  **31** (2015), no. 6, 2043–2074, `doi:10.1007/s00373-014-1515-0`.
* K. Engel, *Sperner Theory*, Encyclopedia of Mathematics and its Applications **65**, Cambridge
  Univ. Press, 1997, `doi:10.1017/cbo9780511574719`.
* M. Aigner, *Combinatorial Theory*, Classics in Mathematics, Springer, 1997,
  `doi:10.1007/978-3-642-59101-3`.
-/

public section

open Finset

namespace PaperLib.Finset

section KthFrequencyCount

variable {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}

private def freqList (ℱ : Finset (Finset α)) : List ℕ :=
  ((ℱ.biUnion id).val.map (memberFreq ℱ)).sort (fun a b : ℕ ↦ b ≤ a)

private lemma freqList_length (ℱ : Finset (Finset α)) :
    (freqList ℱ).length = #(ℱ.biUnion id) := by
  rw [freqList, Multiset.length_sort, Multiset.card_map, card_val]

private lemma freqList_sortedGE (ℱ : Finset (Finset α)) : (freqList ℱ).SortedGE :=
  (Multiset.pairwise_sort ((ℱ.biUnion id).val.map (memberFreq ℱ))
    (fun a b : ℕ ↦ b ≤ a)).sortedGE

private lemma length_filter_freqList (ℱ : Finset (Finset α)) (p : ℕ → Prop) [DecidablePred p] :
    ((freqList ℱ).filter (fun m ↦ decide (p m))).length =
      #((ℱ.biUnion id).filter fun x ↦ p (memberFreq ℱ x)) := by
  have hcoe : (↑((freqList ℱ).filter (fun m ↦ decide (p m))) : Multiset ℕ) =
      (((ℱ.biUnion id).filter fun x ↦ p (memberFreq ℱ x)).val.map (memberFreq ℱ)) := by
    rw [← Multiset.filter_coe]
    have hsort : (↑(freqList ℱ) : Multiset ℕ) = (ℱ.biUnion id).val.map (memberFreq ℱ) :=
      Multiset.sort_eq _ _
    simp only [hsort, Multiset.filter_map]
    rfl
  simpa [card] using congrArg Multiset.card hcoe

/-- The `k`-th largest member frequency (`memberFreq ℱ`) among elements of `ℱ.biUnion id`,
returning `0` when `k = 0` or `k > #(ℱ.biUnion id)`. -/
def kthFreqCount (k : ℕ) (ℱ : Finset (Finset α)) : ℕ :=
  if k = 0 then 0
  else (((ℱ.biUnion id).val.map (memberFreq ℱ)).sort (fun a b : ℕ ↦ b ≤ a)).getD (k - 1) 0

/-- Definitional unfolding of `PaperLib.Finset.kthFreqCount`. -/
theorem kthFreqCount_def (k : ℕ) (ℱ : Finset (Finset α)) :
    kthFreqCount k ℱ =
      if k = 0 then 0
      else (((ℱ.biUnion id).val.map (memberFreq ℱ)).sort (fun a b : ℕ ↦ b ≤ a)).getD (k - 1) 0 := by
  rfl

@[simp]
theorem kthFreqCount_zero (ℱ : Finset (Finset α)) : kthFreqCount 0 ℱ = 0 := by
  simp [kthFreqCount_def]

/-- If `k` exceeds `#(ℱ.biUnion id)`, then `kthFreqCount k ℱ = 0`. -/
theorem kthFreqCount_eq_zero_of_lt {k : ℕ} (hk : #(ℱ.biUnion id) < k) :
    kthFreqCount k ℱ = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hlen : (freqList ℱ).length ≤ k - 1 := by rw [freqList_length]; omega
  simp only [kthFreqCount_def, hk0, ↓reduceIte]
  exact List.getD_eq_default _ _ hlen

private lemma kthFreqCount_eq_getElem {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ #(ℱ.biUnion id)) :
    kthFreqCount k ℱ = (freqList ℱ)[k - 1]'(by rw [freqList_length]; omega) := by
  have hk0 : k ≠ 0 := by omega
  have hlt : k - 1 < (freqList ℱ).length := by rw [freqList_length]; omega
  simp only [kthFreqCount_def, hk0, ↓reduceIte]
  exact List.getD_eq_getElem _ _ hlt

/-- Every `kthFreqCount k ℱ` is at most `#ℱ`. -/
theorem kthFreqCount_le_card (k : ℕ) (ℱ : Finset (Finset α)) : kthFreqCount k ℱ ≤ #ℱ := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk2 : #(ℱ.biUnion id) < k
    · rw [kthFreqCount_eq_zero_of_lt hk2]; exact Nat.zero_le _
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hle : k ≤ #(ℱ.biUnion id) := Nat.not_lt.mp hk2
      rw [kthFreqCount_eq_getElem hk1 hle]
      have hmem : (freqList ℱ)[k - 1]'(by rw [freqList_length]; omega) ∈
          (ℱ.biUnion id).val.map (memberFreq ℱ) :=
        (Multiset.mem_sort (fun a b : ℕ ↦ b ≤ a)).mp (List.getElem_mem _)
      obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp hmem
      rw [← hx]
      exact memberFreq_le_card ℱ x

private lemma le_kthFreqCount_iff_card_filter {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ #(ℱ.biUnion id)) (c : ℕ) :
    c ≤ kthFreqCount k ℱ ↔ k ≤ #((ℱ.biUnion id).filter fun x ↦ c ≤ memberFreq ℱ x) := by
  have hlen : k - 1 < (freqList ℱ).length := by rw [freqList_length]; omega
  have hlenk : k ≤ (freqList ℱ).length := by rw [freqList_length]; exact hk2
  rw [kthFreqCount_eq_getElem hk1 hk2, ← length_filter_freqList ℱ (fun m ↦ c ≤ m)]
  have hsort := freqList_sortedGE ℱ
  constructor
  · intro hc
    have htake : (freqList ℱ).take k =
        ((freqList ℱ).take k).filter (fun m ↦ decide (c ≤ m)) := by
      refine (List.filter_eq_self.mpr fun m hm ↦ ?_).symm
      rw [decide_eq_true_eq]
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      rw [List.getElem_take]
      have hjlt : j < k := by simp only [List.length_take, lt_min_iff] at hj; exact hj.1
      have _hjlen : j < (freqList ℱ).length := lt_of_lt_of_le hjlt hlenk
      exact le_trans hc (hsort.getElem_ge_getElem_of_le (by omega : j ≤ k - 1))
    have happ : (freqList ℱ).filter (fun m ↦ decide (c ≤ m)) =
        ((freqList ℱ).take k).filter (fun m ↦ decide (c ≤ m)) ++
          ((freqList ℱ).drop k).filter (fun m ↦ decide (c ≤ m)) := by
      rw [← List.filter_append, List.take_append_drop]
    rw [happ, List.length_append, ← htake, List.length_take, Nat.min_eq_left hlenk]
    exact Nat.le_add_right _ _
  · intro hkcard
    by_contra! hlt
    have hdrop : ((freqList ℱ).drop (k - 1)).filter (fun m ↦ decide (c ≤ m)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun m hm ↦ ?_
      rw [decide_eq_true_eq]
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      rw [List.getElem_drop]
      have _hbd : (k - 1) + j < (freqList ℱ).length := by
        have hj' : j < (freqList ℱ).length - (k - 1) := by simpa [List.length_drop] using hj
        omega
      exact Nat.not_le.mpr
        (lt_of_le_of_lt (hsort.getElem_ge_getElem_of_le (Nat.le_add_right _ _)) hlt)
    have happ : (freqList ℱ).filter (fun m ↦ decide (c ≤ m)) =
        ((freqList ℱ).take (k - 1)).filter (fun m ↦ decide (c ≤ m)) ++
          ((freqList ℱ).drop (k - 1)).filter (fun m ↦ decide (c ≤ m)) := by
      rw [← List.filter_append, List.take_append_drop]
    have hle1 : ((freqList ℱ).filter (fun m ↦ decide (c ≤ m))).length ≤ k - 1 := by
      rw [happ, hdrop, List.append_nil]
      exact (List.length_filter_le _ _).trans (List.length_take_le (k - 1) (freqList ℱ))
    omega

/-- `c ≤ kthFreqCount k ℱ` iff some `k`-subset of `ℱ.biUnion id` has all member frequencies
at least `c`. -/
theorem le_kthFreqCount_iff {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ #(ℱ.biUnion id)) (c : ℕ) :
    c ≤ kthFreqCount k ℱ ↔ ∃ K ⊆ ℱ.biUnion id, #K = k ∧ ∀ x ∈ K, c ≤ memberFreq ℱ x := by
  rw [le_kthFreqCount_iff_card_filter hk1 hk2 c]
  constructor
  · intro hcard
    obtain ⟨K, hKA, hKcard⟩ := exists_subset_card_eq hcard
    exact ⟨K, hKA.trans (filter_subset _ _), hKcard, fun x hx ↦ (mem_filter.mp (hKA hx)).2⟩
  · rintro ⟨K, hKU, hKcard, hKfreq⟩
    have hsub : K ⊆ (ℱ.biUnion id).filter fun x ↦ c ≤ memberFreq ℱ x :=
      fun x hx ↦ mem_filter.mpr ⟨hKU hx, hKfreq x hx⟩
    simpa [hKcard] using card_le_card hsub

/-- `kthFreqCount k ℱ ≤ c` iff at most `k - 1` elements in `ℱ.biUnion id` need be excluded for
all remaining elements `x : α` to satisfy `memberFreq ℱ x ≤ c`. -/
theorem kthFreqCount_le_iff {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ #(ℱ.biUnion id)) (c : ℕ) :
    kthFreqCount k ℱ ≤ c ↔
      ∃ K ⊆ ℱ.biUnion id, #K = k - 1 ∧ ∀ x : α, x ∉ K → memberFreq ℱ x ≤ c := by
  let B : Finset α := (ℱ.biUnion id).filter fun x ↦ c + 1 ≤ memberFreq ℱ x
  have hlt_iff : kthFreqCount k ℱ ≤ c ↔ #B ≤ k - 1 := by
    have h1 : kthFreqCount k ℱ ≤ c ↔ ¬ (c + 1 ≤ kthFreqCount k ℱ) := by omega
    rw [h1, le_kthFreqCount_iff_card_filter hk1 hk2 (c + 1)]
    change ¬ (k ≤ #B) ↔ #B ≤ k - 1
    omega
  rw [hlt_iff]
  constructor
  · intro hB
    have hBU : B ⊆ ℱ.biUnion id := filter_subset _ _
    have hsdiff : k - 1 - #B ≤ #(ℱ.biUnion id \ B) := by rw [card_sdiff_of_subset hBU]; omega
    obtain ⟨K', hK'sub, hK'card⟩ := exists_subset_card_eq hsdiff
    refine ⟨B ∪ K', union_subset hBU (hK'sub.trans sdiff_subset), ?_, fun x hx ↦ ?_⟩
    · rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hK'sub), hK'card]; omega
    · by_cases hxU : x ∈ ℱ.biUnion id
      · have hxB : x ∉ B := fun h ↦ hx (mem_union_left K' h)
        simp only [B, mem_filter, hxU, true_and, not_le] at hxB
        omega
      · rw [memberFreq_eq_zero_of_notMem_biUnion hxU]
        exact Nat.zero_le _
  · rintro ⟨K, _, hKcard, hKle⟩
    have hBK : B ⊆ K := fun x hx ↦ by
      by_contra hxK
      have h1 := (mem_filter.mp hx).2
      have h2 := hKle x hxK
      omega
    simpa [hKcard] using card_le_card hBK

/-- Existence of a `(k - 1)`-subset of `ℱ.biUnion id` outside which every element has member
frequency at most `kthFreqCount k ℱ`. -/
theorem exists_topKMinusOne_subset {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ #(ℱ.biUnion id)) :
    ∃ K ⊆ ℱ.biUnion id, #K = k - 1 ∧ ∀ x : α, x ∉ K → memberFreq ℱ x ≤ kthFreqCount k ℱ :=
  (kthFreqCount_le_iff hk1 hk2 (kthFreqCount k ℱ)).mp le_rfl

/-- If `ℱ.biUnion id` is nonempty, some `x₁ ∈ ℱ.biUnion id` maximizes `memberFreq ℱ`. -/
theorem exists_max_memberFreq_of_biUnion_nonempty
    (hne : (ℱ.biUnion id).Nonempty) :
    ∃ x₁ ∈ ℱ.biUnion id, ∀ x : α, memberFreq ℱ x ≤ memberFreq ℱ x₁ := by
  obtain ⟨x₁, hx₁, hmax⟩ := exists_max_image (ℱ.biUnion id) (memberFreq ℱ) hne
  refine ⟨x₁, hx₁, fun x ↦ ?_⟩
  by_cases hx : x ∈ ℱ.biUnion id
  · exact hmax x hx
  · rw [memberFreq_eq_zero_of_notMem_biUnion hx]; exact Nat.zero_le _

/-- If `#(ℱ.biUnion id) ≥ 2` and `x₁` maximizes `memberFreq ℱ`, then every `y ≠ x₁` satisfies
`memberFreq ℱ y ≤ kthFreqCount 2 ℱ`. -/
theorem memberFreq_le_kthFreqCount_two_of_ne_max
    (h2 : 2 ≤ #(ℱ.biUnion id)) {x₁ : α} (hmax : ∀ x : α, memberFreq ℱ x ≤ memberFreq ℱ x₁)
    {y : α} (hy : y ≠ x₁) : memberFreq ℱ y ≤ kthFreqCount 2 ℱ := by
  by_cases hyU : y ∈ ℱ.biUnion id
  · obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < #(ℱ.biUnion id))
    have hx₁U : x₁ ∈ ℱ.biUnion id :=
      mem_biUnion_of_memberFreq_pos (lt_of_lt_of_le (memberFreq_pos_iff.mpr hu) (hmax u))
    refine (le_kthFreqCount_iff (by omega) h2 (memberFreq ℱ y)).mpr ⟨{x₁, y}, ?_, ?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact hx₁U
      · rwa [mem_singleton.mp hz']
    · exact card_pair hy.symm
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact hmax y
      · rw [mem_singleton.mp hz']
  · rw [memberFreq_eq_zero_of_notMem_biUnion hyU]; exact Nat.zero_le _

private lemma biUnion_image_map {β : Type*} [DecidableEq β]
    (ℱ : Finset (Finset α)) (e : α ↪ β) :
    (ℱ.image (map e)).biUnion id = (ℱ.biUnion id).map e := by
  ext y
  simp only [mem_biUnion, mem_image, id_eq]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, hy⟩
    obtain ⟨x, hxA, rfl⟩ := mem_map.mp hy
    exact mem_map.mpr ⟨x, mem_biUnion.mpr ⟨A, hA, hxA⟩, rfl⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
    exact ⟨A.map e, ⟨A, hA, rfl⟩, mem_map_of_mem e hxA⟩

/-- Transporting a set family along an embedding `e : α ↪ β` preserves `kthFreqCount`. -/
@[simp]
theorem kthFreqCount_image_map {β : Type*} [DecidableEq β] (k : ℕ)
    (ℱ : Finset (Finset α)) (e : α ↪ β) :
    kthFreqCount k (ℱ.image (map e)) = kthFreqCount k ℱ := by
  have hbi : (ℱ.image (map e)).biUnion id = (ℱ.biUnion id).map e :=
    biUnion_image_map ℱ e
  have hcard_bi : #((ℱ.image (map e)).biUnion id) = #(ℱ.biUnion id) := by
    rw [hbi, card_map]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    by_cases hk2 : #(ℱ.biUnion id) < k
    · rw [kthFreqCount_eq_zero_of_lt (hcard_bi.symm ▸ hk2), kthFreqCount_eq_zero_of_lt hk2]
    · have hle : k ≤ #(ℱ.biUnion id) := Nat.not_lt.mp hk2
      have hle' : k ≤ #((ℱ.image (map e)).biUnion id) := hcard_bi.symm ▸ hle
      have hiff : ∀ c : ℕ, c ≤ kthFreqCount k (ℱ.image (map e)) ↔
          c ≤ kthFreqCount k ℱ := fun c ↦ by
        rw [le_kthFreqCount_iff hk1 hle', le_kthFreqCount_iff hk1 hle, hbi]
        constructor
        · rintro ⟨K', hK'sub, hK'card, hK'freq⟩
          refine ⟨(ℱ.biUnion id).filter (fun x ↦ e x ∈ K'), filter_subset _ _, ?_, ?_⟩
          · have hmap_eq : ((ℱ.biUnion id).filter (fun x ↦ e x ∈ K')).map e = K' := by
              ext y
              simp only [mem_map, mem_filter]
              constructor
              · rintro ⟨x, ⟨_, hxK'⟩, rfl⟩; exact hxK'
              · intro hyK'
                obtain ⟨x, hxbi, rfl⟩ := mem_map.mp (hK'sub hyK')
                exact ⟨x, ⟨hxbi, hyK'⟩, rfl⟩
            rw [← card_map, hmap_eq, hK'card]
          · intro x hx
            simpa [memberFreq_image_map] using hK'freq (e x) (mem_filter.mp hx).2
        · rintro ⟨K, hKsub, hKcard, hKfreq⟩
          refine ⟨K.map e, map_subset_map.mpr hKsub, by simpa using hKcard, fun y hy ↦ ?_⟩
          obtain ⟨x, hxK, rfl⟩ := mem_map.mp hy
          simpa [memberFreq_image_map] using hKfreq x hxK
      exact le_antisymm ((hiff (kthFreqCount k (ℱ.image (map e)))).mp le_rfl)
        ((hiff (kthFreqCount k ℱ)).mpr le_rfl)

end KthFrequencyCount

section NormalizedFrequency

variable {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}

/-- The normalized `k`-th largest frequency `F_k(ℱ) = kthFreqCount k ℱ / #ℱ` in `ℝ`. -/
noncomputable def kthFreq (k : ℕ) (ℱ : Finset (Finset α)) : ℝ :=
  (kthFreqCount k ℱ : ℝ) / (#ℱ : ℝ)

/-- Definitional unfolding of `PaperLib.Finset.kthFreq`. -/
theorem kthFreq_def (k : ℕ) (ℱ : Finset (Finset α)) :
    kthFreq k ℱ = (kthFreqCount k ℱ : ℝ) / (#ℱ : ℝ) := by rfl

/-- Normalized `k`-th frequency is always nonnegative. -/
theorem kthFreq_nonneg (k : ℕ) (ℱ : Finset (Finset α)) : 0 ≤ kthFreq k ℱ := by
  rw [kthFreq_def]; positivity

/-- Normalized `k`-th frequency is at most `1`. -/
theorem kthFreq_le_one (k : ℕ) (ℱ : Finset (Finset α)) : kthFreq k ℱ ≤ 1 := by
  rw [kthFreq_def]
  by_cases hm : #ℱ = 0
  · simp [hm]
  · rw [div_le_one (by positivity)]; exact_mod_cast kthFreqCount_le_card k ℱ

/-- Real lower-bound equivalence `(d : ℝ)⁻¹ ≤ kthFreq k ℱ ↔ #ℱ ≤ d * kthFreqCount k ℱ` for
positive `d` and nonempty `ℱ`. -/
theorem inv_le_kthFreq_iff {k d : ℕ} (hd : 0 < d) (hm : 0 < #ℱ) :
    (d : ℝ)⁻¹ ≤ kthFreq k ℱ ↔ #ℱ ≤ d * kthFreqCount k ℱ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm' : (0 : ℝ) < #ℱ := by exact_mod_cast hm
  rw [kthFreq_def, inv_eq_one_div, div_le_div_iff₀ hd' hm', one_mul, mul_comm]
  exact_mod_cast Iff.rfl

/-- Real equality equivalence `kthFreq k ℱ = (d : ℝ)⁻¹ ↔ #ℱ = d * kthFreqCount k ℱ` for
positive `d` and nonempty `ℱ`. -/
theorem kthFreq_eq_inv_iff {k d : ℕ} (hd : 0 < d) (hm : 0 < #ℱ) :
    kthFreq k ℱ = (d : ℝ)⁻¹ ↔ #ℱ = d * kthFreqCount k ℱ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm' : (0 : ℝ) < #ℱ := by exact_mod_cast hm
  rw [kthFreq_def, inv_eq_one_div, div_eq_div_iff hm'.ne' hd'.ne', one_mul, mul_comm]
  exact ⟨fun h ↦ by exact_mod_cast h.symm, fun h ↦ by exact_mod_cast h.symm⟩

/-- Real upper-bound equivalence `kthFreq k ℱ ≤ (d : ℝ)⁻¹ ↔ d * kthFreqCount k ℱ ≤ #ℱ` for
positive `d` and nonempty `ℱ`. -/
theorem kthFreq_le_inv_iff {k d : ℕ} (hd : 0 < d) (hm : 0 < #ℱ) :
    kthFreq k ℱ ≤ (d : ℝ)⁻¹ ↔ d * kthFreqCount k ℱ ≤ #ℱ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm' : (0 : ℝ) < #ℱ := by exact_mod_cast hm
  rw [kthFreq_def, inv_eq_one_div, div_le_div_iff₀ hm' hd', one_mul, mul_comm]
  exact_mod_cast Iff.rfl

/-- Real frequency-count lower-bound equivalence `(#ℱ : ℝ) / d ≤ kthFreqCount k ℱ` for
positive `d`. -/
theorem div_le_kthFreqCount_iff {k d : ℕ} (hd : 0 < d) :
    (#ℱ : ℝ) / (d : ℝ) ≤ (kthFreqCount k ℱ : ℝ) ↔ #ℱ ≤ d * kthFreqCount k ℱ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  norm_cast
  rw [Nat.mul_comm]

/-- Real frequency-count equality equivalence `(#ℱ : ℝ) / d = kthFreqCount k ℱ` for
positive `d`. -/
theorem div_eq_kthFreqCount_iff {k d : ℕ} (hd : 0 < d) :
    (#ℱ : ℝ) / (d : ℝ) = (kthFreqCount k ℱ : ℝ) ↔ #ℱ = d * kthFreqCount k ℱ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_eq_iff hd'.ne']
  norm_cast
  rw [Nat.mul_comm]

/-- Transporting a set family along an embedding `e : α ↪ β` preserves `kthFreq`. -/
@[simp]
theorem kthFreq_image_map {β : Type*} [DecidableEq β] (k : ℕ)
    (ℱ : Finset (Finset α)) (e : α ↪ β) :
    kthFreq k (ℱ.image (map e)) = kthFreq k ℱ := by
  rw [kthFreq_def, kthFreq_def, kthFreqCount_image_map,
    card_image_of_injective _ (map_injective e)]

/-- For `1 ≤ k`, `NagelConjectureFor k ℱ` holds if and only if union-closure and
`k ≤ #(ℱ.biUnion id)` imply `#ℱ ≤ (2 ^ (k - 1) + 1) * kthFreqCount k ℱ`. -/
theorem nagelConjectureFor_iff_kthFreqCount {k : ℕ} (hk : 1 ≤ k) :
    NagelConjectureFor k ℱ ↔
      (IsUnionClosed ℱ → k ≤ #(ℱ.biUnion id) → #ℱ ≤ (2 ^ (k - 1) + 1) * kthFreqCount k ℱ) := by
  rw [nagelConjectureFor_iff]
  refine forall₂_congr fun _ hle ↦ ?_
  have hiff : (∃ K ⊆ ℱ.biUnion id, #K = k ∧
      ∀ x ∈ K, #ℱ ≤ (2 ^ (k - 1) + 1) * memberFreq ℱ x) ↔
      #ℱ ≤ (2 ^ (k - 1) + 1) * kthFreqCount k ℱ := by
    constructor
    · rintro ⟨K, hKsub, hKcard, hKfreq⟩
      have hmin : ∃ c : ℕ, (∀ x ∈ K, c ≤ memberFreq ℱ x) ∧
          #ℱ ≤ (2 ^ (k - 1) + 1) * c := by
        obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image K (memberFreq ℱ) (card_pos.mp (by omega))
        exact ⟨memberFreq ℱ x₀, fun y hy ↦ hmin y hy, hKfreq x₀ hx₀⟩
      obtain ⟨c, hc, hmul⟩ := hmin
      have hcle := (le_kthFreqCount_iff hk hle c).mpr ⟨K, hKsub, hKcard, hc⟩
      exact hmul.trans (Nat.mul_le_mul_left _ hcle)
    · intro hle_mul
      obtain ⟨K, hKsub, hKcard, hKfreq⟩ :=
        (le_kthFreqCount_iff hk hle (kthFreqCount k ℱ)).mp le_rfl
      exact ⟨K, hKsub, hKcard, fun x hx ↦ hle_mul.trans (Nat.mul_le_mul_left _ (hKfreq x hx))⟩
  exact hiff

/-- For `1 ≤ k`, `NagelConjectureFor k ℱ` holds if and only if union-closure and
`k ≤ #(ℱ.biUnion id)` imply `((2 : ℝ) ^ (k - 1) + 1)⁻¹ ≤ kthFreq k ℱ`. -/
theorem nagelConjectureFor_iff_kthFreq {k : ℕ} (hk : 1 ≤ k) :
    NagelConjectureFor k ℱ ↔
      (IsUnionClosed ℱ → k ≤ #(ℱ.biUnion id) →
        ((2 : ℝ) ^ (k - 1) + 1)⁻¹ ≤ kthFreq k ℱ) := by
  rw [nagelConjectureFor_iff_kthFreqCount hk]
  refine forall₂_congr fun _ hle ↦ ?_
  have hbi_pos : 0 < #(ℱ.biUnion id) := lt_of_lt_of_le hk hle
  obtain ⟨x, hx⟩ := card_pos.mp hbi_pos
  obtain ⟨A, hA, _⟩ := mem_biUnion.mp hx
  have hm : 0 < #ℱ := card_pos.mpr ⟨A, hA⟩
  have hinv := inv_le_kthFreq_iff (k := k) (ℱ := ℱ) (d := 2 ^ (k - 1) + 1) (Nat.succ_pos _) hm
  push_cast at hinv
  exact hinv.symm

end NormalizedFrequency

section DasWuThreshold

/-- Pointwise **Das–Wu `k`-th frequency threshold with near-`k`-cube equality rigidity** for a
finite set family `ℱ`: `#ℱ ≤ (2 ^ (k - 1) + 1) * kthFreqCount k ℱ`, with equality only if
`IsNearKCube k ℱ`. -/
def DasWuBoundFor {α : Type*} [DecidableEq α] (k : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  #ℱ ≤ (2 ^ (k - 1) + 1) * kthFreqCount k ℱ ∧
    (#ℱ = (2 ^ (k - 1) + 1) * kthFreqCount k ℱ → IsNearKCube k ℱ)

/-- Definitional unfolding of `PaperLib.Finset.DasWuBoundFor`. -/
theorem dasWuBoundFor_def {α : Type*} [DecidableEq α] (k : ℕ) (ℱ : Finset (Finset α)) :
    DasWuBoundFor k ℱ =
      (#ℱ ≤ (2 ^ (k - 1) + 1) * kthFreqCount k ℱ ∧
        (#ℱ = (2 ^ (k - 1) + 1) * kthFreqCount k ℱ → IsNearKCube k ℱ)) := by rfl

/-- Characterization of `PaperLib.Finset.DasWuBoundFor`. -/
theorem dasWuBoundFor_iff {α : Type*} [DecidableEq α] {k : ℕ} {ℱ : Finset (Finset α)} :
    DasWuBoundFor k ℱ ↔
      #ℱ ≤ (2 ^ (k - 1) + 1) * kthFreqCount k ℱ ∧
        (#ℱ = (2 ^ (k - 1) + 1) * kthFreqCount k ℱ → IsNearKCube k ℱ) := by rfl

/-- Injective ground-set transport preserves and reflects `PaperLib.Finset.DasWuBoundFor`. -/
theorem dasWuBoundFor_image_map_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {k : ℕ} {ℱ : Finset (Finset α)} (e : α ↪ β) :
    DasWuBoundFor k (ℱ.image (map e)) ↔ DasWuBoundFor k ℱ := by
  simp only [dasWuBoundFor_iff, card_image_of_injective _ (map_injective e),
    kthFreqCount_image_map, isNearKCube_image_map_iff]

end DasWuThreshold

section UnconditionalCasesAndSharpness

/-- For `1 ≤ k`, every near-`k`-cube `ℱ` satisfies `kthFreqCount k ℱ = 1`. -/
theorem kthFreqCount_of_isNearKCube {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Finset α)} (hℱ : IsNearKCube k ℱ) : kthFreqCount k ℱ = 1 := by
  obtain ⟨K, U, hK, hKU, hℱeq, hbi⟩ := hℱ.biUnion_eq
  have hbi_ge : k ≤ #(ℱ.biUnion id) := hℱ.card_biUnion_ge hk
  have hle1 : 1 ≤ kthFreqCount k ℱ := by
    obtain ⟨K', hK'sub, hK'card⟩ := exists_subset_card_eq hbi_ge
    refine (le_kthFreqCount_iff hk hbi_ge 1).mpr ⟨K', hK'sub, hK'card, fun x hx ↦ ?_⟩
    exact memberFreq_pos_iff.mpr (hK'sub hx)
  have hge1 : kthFreqCount k ℱ ≤ 1 := by
    refine (kthFreqCount_le_iff hk hbi_ge 1).mpr ⟨K, hbi ▸ hKU.subset, hK, fun x hxK ↦ ?_⟩
    by_cases hxU : x ∈ U
    · rw [IsNearKCube.memberFreq_of_mem_sdiff hKU hℱeq (mem_sdiff.mpr ⟨hxU, hxK⟩)]
    · rw [memberFreq_eq_zero_of_notMem_biUnion (hbi ▸ hxU)]; exact Nat.zero_le 1
  omega

/-- Every near-`k`-cube with `1 ≤ k` satisfies `PaperLib.Finset.DasWuBoundFor k` and attains exact
equality. -/
theorem dasWuBoundFor_of_isNearKCube {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Finset α)} (hℱ : IsNearKCube k ℱ) : DasWuBoundFor k ℱ := by
  rw [dasWuBoundFor_iff, hℱ.card_eq, kthFreqCount_of_isNearKCube hk hℱ, mul_one]
  exact ⟨le_rfl, fun _ ↦ hℱ⟩

/-- Every union-closed family `ℱ` on `Fin 2` with `#(ℱ.biUnion id) ≥ 2` unconditionally satisfies
`PaperLib.Finset.DasWuBoundFor 2`. -/
theorem dasWuBoundFor_two_two {ℱ : Finset (Finset (Fin 2))}
    (huc : IsUnionClosed ℱ) (hbi : 2 ≤ #(ℱ.biUnion id)) : DasWuBoundFor 2 ℱ := by
  have hbi_le : #(ℱ.biUnion id) ≤ 2 := by simpa using card_le_univ (ℱ.biUnion id)
  have hbi_eq : ℱ.biUnion id = univ :=
    eq_univ_of_card (ℱ.biUnion id) (by simpa using (by omega : #(ℱ.biUnion id) = 2))
  have hk_ge : 1 ≤ kthFreqCount 2 ℱ := by
    refine (le_kthFreqCount_iff (by omega) hbi 1).mpr ⟨univ, hbi_eq ▸ Subset.rfl, by simp, ?_⟩
    intro x _
    exact memberFreq_pos_iff.mpr (hbi_eq ▸ mem_univ x)
  have hsub : ℱ ⊆ (univ : Finset (Finset (Fin 2))) := subset_univ ℱ
  have hcard_le : #ℱ ≤ 4 := by simpa using card_le_card hsub
  by_cases h4 : #ℱ = 4
  · have hℱ_eq : ℱ = univ := eq_univ_of_card ℱ (by simpa using h4)
    have hk_ge2 : 2 ≤ kthFreqCount 2 ℱ := by
      refine (le_kthFreqCount_iff (by omega) hbi 2).mpr ⟨univ, hbi_eq ▸ Subset.rfl, by simp, ?_⟩
      intro x _
      have h1 : ({x} : Finset (Fin 2)) ∈ ℱ := hℱ_eq ▸ mem_univ _
      have h2 : (univ : Finset (Fin 2)) ∈ ℱ := hℱ_eq ▸ mem_univ _
      have hne : ({x} : Finset (Fin 2)) ≠ univ := fun h ↦ by
        have hc := congrArg card h; simp at hc
      exact one_lt_card.mpr ⟨{x}, mem_filter.mpr ⟨h1, mem_singleton_self x⟩,
        univ, mem_filter.mpr ⟨h2, mem_univ x⟩, hne⟩
    refine ⟨by norm_num; omega, fun heq ↦ by norm_num at heq; omega⟩
  · refine ⟨by norm_num; omega, fun heq ↦ ?_⟩
    norm_num at heq
    have hk1 : kthFreqCount 2 ℱ = 1 := by omega
    obtain ⟨K, hKsub, hKcard, hKle⟩ := (kthFreqCount_le_iff (by omega) hbi 1).mp hk1.le
    obtain ⟨x, rfl⟩ := card_eq_one.mp hKcard
    let y : Fin 2 := 1 - x
    have hyx : y ≠ x := by fin_cases x <;> decide
    have hy_notK : y ∉ ({x} : Finset (Fin 2)) := mem_singleton.not.mpr hyx
    have hy_freq : memberFreq ℱ y = 1 := by
      have hpos : 0 < memberFreq ℱ y := memberFreq_pos_iff.mpr (hbi_eq ▸ mem_univ y)
      have hle := hKle y hy_notK
      omega
    have huniv_pair : (univ : Finset (Fin 2)) = {x, y} := by fin_cases x <;> decide
    have hx_sub : ∀ A : Finset (Fin 2), y ∉ A → A ⊆ {x} := fun A hyA z hzA ↦ by
      have hz_univ : z ∈ ({x, y} : Finset (Fin 2)) := huniv_pair ▸ mem_univ z
      rcases mem_insert.mp hz_univ with rfl | hz'
      · exact mem_singleton_self z
      · exact absurd (mem_singleton.mp hz' ▸ hzA) hyA
    have hfilt_not : #(ℱ.filter (y ∉ ·)) = 2 := by
      have hp := card_filter_add_card_filter_not (s := ℱ) (p := (y ∈ ·))
      rw [← memberFreq_def] at hp
      omega
    have hsub_pow : ℱ.filter (y ∉ ·) ⊆ ({x} : Finset (Fin 2)).powerset := fun A hA ↦
      mem_powerset.mpr (hx_sub A (mem_filter.mp hA).2)
    have hpow_card : #(({x} : Finset (Fin 2)).powerset) = 2 := by simp
    have hfilt_eq : ℱ.filter (y ∉ ·) = ({x} : Finset (Fin 2)).powerset :=
      eq_of_subset_of_card_le hsub_pow (by omega)
    have hmem_y_card : #(ℱ.filter (y ∈ ·)) = 1 := by rw [← memberFreq_def, hy_freq]
    obtain ⟨U, hU⟩ := card_eq_one.mp hmem_y_card
    have hUmem : U ∈ ℱ.filter (y ∈ ·) := hU ▸ mem_singleton_self U
    have hUℱ : U ∈ ℱ := (mem_filter.mp hUmem).1
    have hyU : y ∈ U := (mem_filter.mp hUmem).2
    have hxℱ : {x} ∈ ℱ := by
      have h1 : ({x} : Finset (Fin 2)) ∈ ℱ.filter (y ∉ ·) :=
        hfilt_eq ▸ mem_powerset.mpr Subset.rfl
      exact (mem_filter.mp h1).1
    have hUx : U = {x, y} := by
      have hU2 : U ∪ {x} ∈ ℱ := huc.union_mem hUℱ hxℱ
      have hyU2 : U ∪ {x} ∈ ℱ.filter (y ∈ ·) := mem_filter.mpr ⟨hU2, mem_union_left _ hyU⟩
      rw [hU, mem_singleton] at hyU2
      have hxU : x ∈ U := by rw [← hyU2]; exact mem_union_right U (mem_singleton_self x)
      ext z
      have hz_univ : z ∈ ({x, y} : Finset (Fin 2)) := huniv_pair ▸ mem_univ z
      simp only [mem_insert, mem_singleton] at hz_univ ⊢
      exact ⟨fun hzU ↦ by fin_cases z <;> fin_cases x <;> simp_all [y],
        fun hzx ↦ by rcases hzx with rfl | rfl <;> assumption⟩
    have hpart : ℱ = insert U ({x} : Finset (Fin 2)).powerset := by
      rw [← hfilt_eq]
      ext A
      simp only [mem_insert, mem_filter]
      constructor
      · intro hA
        by_cases hyA : y ∈ A
        · left
          have hmem : A ∈ ℱ.filter (y ∈ ·) := mem_filter.mpr ⟨hA, hyA⟩
          rwa [hU, mem_singleton] at hmem
        · exact Or.inr ⟨hA, hyA⟩
      · rintro (rfl | ⟨hA, _⟩)
        · exact hUℱ
        · exact hA
    refine isNearKCube_iff.mpr ⟨{x}, U, card_singleton x, ?_, hpart⟩
    rw [hUx, ssubset_iff_subset_ne]
    refine ⟨singleton_subset_iff.mpr (mem_insert_self x _), fun hEq ↦ hyx ?_⟩
    have hyx' : y ∈ ({x} : Finset (Fin 2)) := hEq ▸ mem_insert_of_mem (mem_singleton_self y)
    exact mem_singleton.mp hyx'

/-- Concrete non-near-`2`-cube positive witness: `univ.powerset` on `Fin 4` satisfies strict
second-frequency inequality `16 < 3 * 8` and `PaperLib.Finset.DasWuBoundFor 2`. -/
theorem dasWuBoundFor_powerset_fin_four :
    DasWuBoundFor 2 ((univ : Finset (Fin 4)).powerset) ∧
      ¬ IsNearKCube 2 ((univ : Finset (Fin 4)).powerset) := by
  set ℱ : Finset (Finset (Fin 4)) := (univ : Finset (Fin 4)).powerset
  have hbi : ℱ.biUnion id = univ := by
    ext x; simp only [ℱ, mem_biUnion, mem_powerset, mem_univ, id_eq, iff_true]
    exact ⟨{x}, subset_univ _, mem_singleton_self x⟩
  have hbi_ge : 2 ≤ #(ℱ.biUnion id) := by rw [hbi]; simp
  have hfreq8 : ∀ x : Fin 4, memberFreq ℱ x = 8 := fun x ↦ by
    have hfilt : ℱ.filter (x ∈ ·) =
        ((univ : Finset (Fin 4)).erase x).powerset.image (insert x) := by
      ext A
      simp only [ℱ, mem_filter, mem_powerset, mem_image]
      constructor
      · rintro ⟨_, hxA⟩
        refine ⟨A.erase x, fun y hy ↦ mem_erase.mpr ⟨(mem_erase.mp hy).1, mem_univ _⟩,
          insert_erase hxA⟩
      · rintro ⟨B, _, rfl⟩
        exact ⟨subset_univ _, mem_insert_self x B⟩
    have hinj : Set.InjOn (insert x)
        (((univ : Finset (Fin 4)).erase x).powerset : Set (Finset (Fin 4))) := by
      intro A hA B hB hEq
      have hxA : x ∉ A := fun h ↦ notMem_erase x univ (mem_powerset.mp hA h)
      have hxB : x ∉ B := fun h ↦ notMem_erase x univ (mem_powerset.mp hB h)
      simpa [erase_insert hxA, erase_insert hxB] using congrArg (·.erase x) hEq
    rw [memberFreq_def, hfilt, card_image_of_injOn hinj, card_powerset,
      card_erase_of_mem (mem_univ x), card_fin]
    norm_num
  have hk_ge : 8 ≤ kthFreqCount 2 ℱ := by
    refine (le_kthFreqCount_iff (by omega) hbi_ge 8).mpr
      ⟨{0, 1}, hbi ▸ subset_univ _, by decide, fun x _ ↦ (hfreq8 x).ge⟩
  have hcard16 : #ℱ = 16 := by simp [ℱ]
  have hnot : ¬ IsNearKCube 2 ℱ := fun hnear ↦ by
    have hc := hnear.card_eq; omega
  rw [dasWuBoundFor_iff, hcard16]
  refine ⟨⟨by norm_num; omega, fun heq ↦ ?_⟩, hnot⟩
  norm_num at heq; omega

/-- Sharpness witness showing union-closure cannot be omitted: `{{0}, {1}, {2}, {3}}` on `Fin 4`
violates `PaperLib.Finset.DasWuBoundFor 2`. -/
theorem not_dasWuBoundFor_singletons_fin_four :
    ¬ DasWuBoundFor 2 ({{0}, {1}, {2}, {3}} : Finset (Finset (Fin 4))) := by
  set ℱ : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {3}}
  have hbi : #(ℱ.biUnion id) = 4 := by decide
  have hk_le : kthFreqCount 2 ℱ ≤ 1 := by
    refine (kthFreqCount_le_iff (by omega) (by omega) 1).mpr
      ⟨{0}, by decide, rfl, fun y _ ↦ ?_⟩
    have hall : ∀ x : Fin 4, memberFreq ℱ x = 1 := by
      simp only [ℱ, memberFreq_def]; decide
    exact (hall y).le
  have hcard4 : #ℱ = 4 := by decide
  rw [dasWuBoundFor_iff, hcard4]
  intro ⟨hle, _⟩
  norm_num at hle
  omega

end UnconditionalCasesAndSharpness

end PaperLib.Finset
