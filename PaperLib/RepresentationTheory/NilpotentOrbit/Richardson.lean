/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.RigidSpecial

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Richardson Partitions and Pre-Collapse Polarizations in Types $B_n$ and $C_n$

This module develops the combinatorial characterization of Richardson nilpotent orbits in classical
Lie algebras of types $B_n$ and $C_n$ (Hesselink–Kempken), pre-collapse polarization partitions,
the explicit pair-collapse formulas for `(μ')_C` and `(ν')_B`, and Springer–Richardson
compatibility $S((\mu')_C) = ({}^L \mu')_B$.

## Main declarations

- **Richardson partitions**:
  `Nat.Partition.IsRichardsonTypeB`, `Nat.Partition.IsRichardsonTypeC`,
  `Nat.Partition.isRichardsonTypeB_def`, `Nat.Partition.isRichardsonTypeC_def`,
  `Nat.Partition.IsRichardsonTypeB.isSpecialTypeB`,
  `Nat.Partition.IsRichardsonTypeC.isSpecialTypeC`.
- **Pre-collapse polarizations & Springer–Richardson compatibility**:
  `Nat.Partition.IsPolarizationC`, `Nat.Partition.IsPolarizationB`,
  `Nat.Partition.dualPolarizationC`, `Nat.Partition.dualPolarizationC_getD`,
  `Nat.Partition.isPolarizationB_dualPolarizationC`,
  `Nat.Partition.collapseIdxC`, `Nat.Partition.collapseIdxB`,
  `Nat.Partition.cCollapse_of_isPolarizationC_getD`,
  `Nat.Partition.bCollapse_of_isPolarizationB_getD`,
  `Nat.Partition.springerDual_cCollapse_of_isPolarizationC`,
  `Nat.Partition.isRichardsonTypeC_cCollapse_of_isPolarizationC`,
  `Nat.Partition.isRichardsonTypeB_bCollapse_of_isPolarizationB`.
-/

public section

namespace Nat.Partition

/-! ### Private Helpers -/

private lemma getD_eq_getElem'' {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma getD_eq_zero_of_le' {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private lemma getD_sort_anti' {n : ℕ} (μ : n.Partition) {i j : ℕ} (hij : i ≤ j) :
    (μ.parts.sort (· ≥ ·)).getD j 0 ≤ (μ.parts.sort (· ≥ ·)).getD i 0 := by
  set l := μ.parts.sort (· ≥ ·)
  have hsort : l.SortedGE := (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
  by_cases hj : j < l.length
  · have hi : i < l.length := lt_of_le_of_lt hij hj
    rw [getD_eq_getElem'' hi, getD_eq_getElem'' hj]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hsort.pairwise) i j hi hj hlt
  · rw [getD_eq_zero_of_le' (not_lt.mp hj)]; exact Nat.zero_le _

private lemma mem_parts_of_getD_pos' {n : ℕ} (μ : n.Partition) {i : ℕ}
    (h : 0 < (μ.parts.sort (· ≥ ·)).getD i 0) :
    (μ.parts.sort (· ≥ ·)).getD i 0 ∈ μ.parts := by
  set l := μ.parts.sort (· ≥ ·)
  have hi : i < l.length := by
    by_contra hge
    rw [getD_eq_zero_of_le' (not_lt.mp hge)] at h
    omega
  rw [getD_eq_getElem'' hi]
  exact (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)

private lemma list_card_filter_getD_eq_count' (l : List ℕ) (v : ℕ) :
    ((Finset.range l.length).filter fun i ↦ l.getD i 0 = v).card = l.count v := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, List.count_cons, Finset.range_add_one', Finset.filter_insert]
    have hshift :
        ((Finset.range t.length).map ⟨Nat.succ, Nat.succ_injective⟩).filter
          (fun i ↦ (a :: t).getD i 0 = v) =
        ((Finset.range t.length).filter (fun i ↦ t.getD i 0 = v)).map
          ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hget⟩; exact ⟨k, ⟨hk, by simpa using hget⟩, rfl⟩
      · rintro ⟨k, ⟨hk, hget⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, by simpa using hget⟩
    rw [hshift, List.getD_cons_zero]
    by_cases hav : a = v
    · rw [ite_eq_left hav, beq_iff_eq.mpr hav, Finset.card_insert_of_notMem (by simp),
        Finset.card_map, ih]; simp
    · rw [ite_eq_right hav, beq_eq_false_iff_ne.mpr hav, Finset.card_map, ih]; simp

private lemma count_eq_card_filter_getD' {n : ℕ} (μ : n.Partition) {a M : ℕ}
    (ha : 0 < a) (hM : (μ.parts.sort (· ≥ ·)).length ≤ M) :
    ((Finset.range M).filter fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0 = a).card =
      μ.parts.count a := by
  set l := μ.parts.sort (· ≥ ·)
  have hEq : (Finset.range M).filter (fun i ↦ l.getD i 0 = a) =
      (Finset.range l.length).filter (fun i ↦ l.getD i 0 = a) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hget⟩
      have hi : i < l.length := by
        by_contra hge; rw [getD_eq_zero_of_le' (not_lt.mp hge)] at hget; omega
      exact ⟨hi, hget⟩
    · rintro ⟨hi, hget⟩; exact ⟨lt_of_lt_of_le hi hM, hget⟩
  rw [hEq, list_card_filter_getD_eq_count']
  simpa only [l, Multiset.coe_count] using
    congrArg (Multiset.count a) (Multiset.sort_eq μ.parts (· ≥ ·))

private lemma sum_take_range' (l : List ℕ) (m : ℕ) :
    (l.take m).sum = ∑ i ∈ Finset.range m, l.getD i 0 := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    cases l with
    | nil => simp
    | cons a t =>
      rw [List.take_succ_cons, List.sum_cons, ih, Finset.sum_range_succ']
      simp [add_comm]

private lemma partition_ext_getD' {n : ℕ} {μ ν : n.Partition}
    (h : ∀ i, (μ.parts.sort (· ≥ ·)).getD i 0 = (ν.parts.sort (· ≥ ·)).getD i 0) : μ = ν := by
  ext a
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Multiset.count_eq_zero.mpr (fun h0 ↦ by have := μ.parts_pos h0; omega),
      Multiset.count_eq_zero.mpr (fun h0 ↦ by have := ν.parts_pos h0; omega)]
  · set M := max (μ.parts.sort (· ≥ ·)).length (ν.parts.sort (· ≥ ·)).length
    rw [← count_eq_card_filter_getD' μ ha (le_max_left _ (ν.parts.sort (· ≥ ·)).length),
      ← count_eq_card_filter_getD' ν ha (le_max_right (μ.parts.sort (· ≥ ·)).length _)]
    congr 1; ext i; simp only [Finset.mem_filter, h i]

private lemma card_filter_even_of_pairs'' (m : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hpair : ∀ j < m, P (2 * j) ↔ P (2 * j + 1)) :
    Even ((Finset.range (2 * m)).filter P).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hih := ih fun j hj ↦ hpair j (Nat.lt_succ_of_lt hj)
    have hsplit : Finset.range (2 * (m + 1)) =
        insert (2 * m + 1) (insert (2 * m) (Finset.range (2 * m))) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.range_add_one,
        Finset.range_add_one]
    rw [hsplit, Finset.filter_insert, Finset.filter_insert]
    have hnot1 : 2 * m ∉ (Finset.range (2 * m)).filter P := by simp
    have hnot2 : 2 * m + 1 ∉ insert (2 * m) ((Finset.range (2 * m)).filter P) := by simp
    by_cases h0 : P (2 * m)
    · have h1 : P (2 * m + 1) := (hpair m (Nat.lt_succ_self m)).mp h0
      rw [ite_eq_left h0, ite_eq_left h1, Finset.card_insert_of_notMem hnot2,
        Finset.card_insert_of_notMem hnot1]
      obtain ⟨k, hk⟩ := hih; exact ⟨k + 1, by omega⟩
    · have h1 : ¬ P (2 * m + 1) := mt (hpair m (Nat.lt_succ_self m)).mpr h0
      rw [ite_eq_right h0, ite_eq_right h1]; exact hih

private lemma list_ofFn_getD_eq {l : List ℕ} {M : ℕ} (hM : l.length ≤ M) :
    (List.ofFn fun i : Fin M ↦ l.getD i 0) = l ++ List.replicate (M - l.length) 0 := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_append]
    by_cases hi : i < l.length
    · rw [dite_eq_left hi, getD_eq_getElem'' hi]
    · rw [dite_eq_right hi, getD_eq_zero_of_le' (not_lt.mp hi), List.getElem_replicate]

private lemma filter_ne_zero_getD_of_sortedGE' {l : List ℕ} (hsort : l.SortedGE) (i : ℕ) :
    (l.filter (· ≠ 0)).getD i 0 = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    have ht : t.SortedGE := hsort.pairwise.tail.sortedGE
    by_cases ha : a = 0
    · subst ha
      have ht0 : t.filter (· ≠ 0) = [] := List.filter_eq_nil_iff.mpr fun x hx ↦ by
        have := (List.pairwise_cons.mp hsort.pairwise).1 x hx; simp [Nat.eq_zero_of_le_zero this]
      rw [List.filter_cons_of_neg (by simp), ht0]
      cases i with
      | zero => simp
      | succ i => simp only [List.getD_nil, List.getD_cons_succ]; rw [← ih ht i, ht0]; simp
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      cases i with | zero => simp | succ i => exact ih ht i

/-! ### 1. Combinatorial Richardson Partitions -/

/-- A partition `ν` of `2 * n + 1` is **Richardson of type $B_n$** if
`ν ∈ P_1(2n+1)` and there is an index `k` such that:
- all parts at 0-indices `< 2 * k + 1` are odd,
- the part at 0-index `2 * k + 1` (padded by `0`) is even,
- for every `j ≥ k`, the pair `(2 * j + 1, 2 * j + 2)` has the same parity, and
- for every `j > k`, whenever `(2 * j)` and `(2 * j + 1)` are both odd, they differ by at least
  `2`. -/
@[expose] def IsRichardsonTypeB {n : ℕ} (ν : (2 * n + 1).Partition) : Prop :=
  ν.IsEvenPartEvenMult ∧
    ∃ k : ℕ,
      (∀ i < 2 * k + 1, (ν.parts.sort (· ≥ ·)).getD i 0 % 2 = 1) ∧
      (ν.parts.sort (· ≥ ·)).getD (2 * k + 1) 0 % 2 = 0 ∧
      (∀ j ≥ k, (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 =
        (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 % 2) ∧
      (∀ j > k, (ν.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 1 →
        (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 1 →
        (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 + 2 ≤ (ν.parts.sort (· ≥ ·)).getD (2 * j) 0)

theorem isRichardsonTypeB_def {n : ℕ} (ν : (2 * n + 1).Partition) :
    ν.IsRichardsonTypeB ↔
      ν.IsEvenPartEvenMult ∧
        ∃ k : ℕ,
          (∀ i < 2 * k + 1, (ν.parts.sort (· ≥ ·)).getD i 0 % 2 = 1) ∧
          (ν.parts.sort (· ≥ ·)).getD (2 * k + 1) 0 % 2 = 0 ∧
          (∀ j ≥ k, (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 =
            (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 % 2) ∧
          (∀ j > k, (ν.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 1 →
            (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 1 →
            (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 + 2 ≤
              (ν.parts.sort (· ≥ ·)).getD (2 * j) 0) := Iff.rfl

/-- A partition `μ` of `2 * n` is **Richardson of type $C_n$** if `μ ∈ P_{-1}(2n)` and there is an
even dividing index `2 * k` such that all parts at indices `≥ 2 * k` are even, for all `j < k` the
pair `(2 * j, 2 * j + 1)` has the same parity, and whenever `j + 1 < k` has both `(2 * j + 1)` and
`(2 * j + 2)` even, they differ by at least `2`. -/
@[expose] def IsRichardsonTypeC {n : ℕ} (μ : (2 * n).Partition) : Prop :=
  μ.IsOddPartEvenMult ∧
    ∃ k : ℕ,
      (∀ i ≥ 2 * k, (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 0) ∧
      (∀ j < k, (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 =
        (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2) ∧
      (∀ j, j + 1 < k →
        (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 0 →
        (μ.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 % 2 = 0 →
        (μ.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 + 2 ≤
          (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0)

theorem isRichardsonTypeC_def {n : ℕ} (μ : (2 * n).Partition) :
    μ.IsRichardsonTypeC ↔
      μ.IsOddPartEvenMult ∧
        ∃ k : ℕ,
          (∀ i ≥ 2 * k, (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 0) ∧
          (∀ j < k, (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 =
            (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2) ∧
          (∀ j, j + 1 < k →
            (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 0 →
            (μ.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 % 2 = 0 →
            (μ.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 + 2 ≤
              (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0) := Iff.rfl

/-- Every Richardson partition in type $B_n$ is special. -/
theorem IsRichardsonTypeB.isSpecialTypeB {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsRichardsonTypeB) : ν.IsSpecialTypeB := by
  obtain ⟨hev, k, hpre, _, hpair, _⟩ := hν
  rw [isSpecialTypeB_iff_pairedParity]
  refine ⟨⟨n, rfl⟩, hev, fun j hj ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h1 : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
  have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
  rw [h1, h2]
  by_cases ht : t < k
  · rw [hpre (2 * t + 1) (by omega), hpre (2 * t + 2) (by omega)]
  · exact hpair t (not_lt.mp ht)

/-- Every Richardson partition in type $C_n$ is special. -/
theorem IsRichardsonTypeC.isSpecialTypeC {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRichardsonTypeC) : μ.IsSpecialTypeC := by
  obtain ⟨hodd, k, hsuf, hpair, _⟩ := hμ
  rw [isSpecialTypeC_iff_pairedParity]
  refine ⟨⟨n, by ring⟩, hodd, fun j ↦ ?_⟩
  by_cases hj : j < k
  · exact hpair j hj
  · rw [hsuf (2 * j) (by omega), hsuf (2 * j + 1) (by omega)]

/-! ### 2. Pre-Collapse Polarizations & Springer–Richardson Duality -/

/-- A partition `μ'` of `2 * n` is a **type-$C_n$ pre-collapse polarization partition** at dividing
index `2 * k` if its parts at 0-indices `< 2 * k` are all odd and its parts at 0-indices `≥ 2 * k`
are all even. -/
@[expose] def IsPolarizationC {n : ℕ} (μ' : (2 * n).Partition) (k : ℕ) : Prop :=
  (∀ i < 2 * k, (μ'.parts.sort (· ≥ ·)).getD i 0 % 2 = 1) ∧
    (∀ i ≥ 2 * k, (μ'.parts.sort (· ≥ ·)).getD i 0 % 2 = 0)

theorem isPolarizationC_def {n : ℕ} (μ' : (2 * n).Partition) (k : ℕ) :
    μ'.IsPolarizationC k ↔
      (∀ i < 2 * k, (μ'.parts.sort (· ≥ ·)).getD i 0 % 2 = 1) ∧
      (∀ i ≥ 2 * k, (μ'.parts.sort (· ≥ ·)).getD i 0 % 2 = 0) := Iff.rfl

/-- A partition `ν'` of `2 * n + 1` is a **type-$B_n$ pre-collapse polarization partition** at
dividing index `2 * k + 1` if its parts at 0-indices `< 2 * k + 1` are all odd and its parts at
0-indices `≥ 2 * k + 1` are all even. -/
@[expose] def IsPolarizationB {n : ℕ} (ν' : (2 * n + 1).Partition) (k : ℕ) : Prop :=
  (∀ i < 2 * k + 1, (ν'.parts.sort (· ≥ ·)).getD i 0 % 2 = 1) ∧
    (∀ i ≥ 2 * k + 1, (ν'.parts.sort (· ≥ ·)).getD i 0 % 2 = 0)

theorem isPolarizationB_def {n : ℕ} (ν' : (2 * n + 1).Partition) (k : ℕ) :
    ν'.IsPolarizationB k ↔
      (∀ i < 2 * k + 1, (ν'.parts.sort (· ≥ ·)).getD i 0 % 2 = 1) ∧
      (∀ i ≥ 2 * k + 1, (ν'.parts.sort (· ≥ ·)).getD i 0 % 2 = 0) := Iff.rfl

/-- Langlands dual pre-collapse polarization `{}^L μ'`: given a type-$C_n$ pre-collapse partition
`μ'` with dividing index `2 * k`, increment entry `2 * k` by `1`. -/
@[expose] def dualPolarizationC {n : ℕ} (μ' : (2 * n).Partition) (k : ℕ) : (2 * n + 1).Partition :=
  μ'.addAtIdx (2 * k)

theorem dualPolarizationC_def {n : ℕ} (μ' : (2 * n).Partition) (k : ℕ) :
    dualPolarizationC μ' k = μ'.addAtIdx (2 * k) := rfl

private lemma polarizationC_step {n : ℕ} {μ' : (2 * n).Partition} {k : ℕ}
    (h : μ'.IsPolarizationC k) :
    2 * k = 0 ∨ (μ'.parts.sort (· ≥ ·)).getD (2 * k) 0 <
      (μ'.parts.sort (· ≥ ·)).getD (2 * k - 1) 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl rfl
  · right
    have hle := getD_sort_anti' μ' (show 2 * k - 1 ≤ 2 * k by omega)
    have hodd := h.1 (2 * k - 1) (by omega)
    have hev := h.2 (2 * k) le_rfl
    omega

/-- Sorted entries of `dualPolarizationC μ' k`: agrees with `μ'` at every index `i ≠ 2 * k`, and
equals `μ'(2 * k) + 1` at `i = 2 * k`. -/
theorem dualPolarizationC_getD {n : ℕ} {μ' : (2 * n).Partition} {k : ℕ}
    (h : μ'.IsPolarizationC k) (i : ℕ) :
    ((dualPolarizationC μ' k).parts.sort (· ≥ ·)).getD i 0 =
      if i = 2 * k then (μ'.parts.sort (· ≥ ·)).getD (2 * k) 0 + 1
      else (μ'.parts.sort (· ≥ ·)).getD i 0 := by
  rw [dualPolarizationC_def, addAtIdx_sort μ' (2 * k) (polarizationC_step h)]
  dsimp only
  set l := μ'.parts.sort (· ≥ ·)
  have hlen_ge : 2 * k ≤ l.length := by
    by_contra hlt
    have hodd := h.1 (l.length) (by omega)
    rw [getD_eq_zero_of_le' le_rfl] at hodd; omega
  by_cases hlt : 2 * k < l.length
  · rw [ite_eq_left hlt]
    by_cases hi : i = 2 * k
    · subst hi; rw [ite_eq_left rfl, getD_eq_getElem'' (by simpa using hlt), List.getElem_set_self]
    · rw [ite_eq_right hi]
      by_cases hil : i < l.length
      · rw [getD_eq_getElem'' (by simpa using hil), List.getElem_set_ne (Ne.symm hi),
          getD_eq_getElem'' hil]
      · rw [getD_eq_zero_of_le' (by simpa using not_lt.mp hil),
          getD_eq_zero_of_le' (not_lt.mp hil)]
  · have heq : 2 * k = l.length := by omega
    rw [ite_eq_right hlt]
    have hlen_l : l.length = 2 * k := heq.symm
    have hlen_app : (l ++ [1]).length = 2 * k + 1 := by simp [heq]
    by_cases hi : i = 2 * k
    · subst hi
      rw [ite_eq_left rfl, getD_eq_getElem'' (by omega : 2 * k < (l ++ [1]).length),
        List.getElem_append_right (le_of_eq hlen_l),
        getD_eq_zero_of_le' (le_of_eq hlen_l)]
      simp [hlen_l]
    · rw [ite_eq_right hi]
      by_cases hil : i < l.length
      · rw [getD_eq_getElem'' (by omega : i < (l ++ [1]).length), List.getElem_append_left hil,
          getD_eq_getElem'' hil]
      · have hige : (l ++ [1]).length ≤ i := by omega
        rw [getD_eq_zero_of_le' hige, getD_eq_zero_of_le' (not_lt.mp hil)]

/-- `dualPolarizationC μ' k` is a type-$B_n$ pre-collapse polarization at dividing index
`2 * k + 1`. -/
theorem isPolarizationB_dualPolarizationC {n : ℕ} {μ' : (2 * n).Partition} {k : ℕ}
    (h : μ'.IsPolarizationC k) : (dualPolarizationC μ' k).IsPolarizationB k := by
  constructor
  · intro i hi
    rw [dualPolarizationC_getD h i]
    by_cases heq : i = 2 * k
    · rw [ite_eq_left heq]; have := h.2 (2 * k) le_rfl; omega
    · rw [ite_eq_right heq]; exact h.1 i (by omega)
  · intro i hi
    rw [dualPolarizationC_getD h i, ite_eq_right (by omega)]
    exact h.2 i (by omega)

/-- Collapse indices `I_1(μ')` of a type-$C_n$ pre-collapse partition `μ'` (0-indexed pair indices
`j < k` where `μ'(2*j) > μ'(2*j+1)`, i.e. `μ'(2*j) ≥ μ'(2*j+1) + 2`). -/
@[expose] def collapseIdxC {n : ℕ} (μ' : (2 * n).Partition) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun j ↦
    (μ'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 < (μ'.parts.sort (· ≥ ·)).getD (2 * j) 0

theorem collapseIdxC_def {n : ℕ} (μ' : (2 * n).Partition) (k : ℕ) :
    collapseIdxC μ' k = (Finset.range k).filter fun j ↦
      (μ'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 < (μ'.parts.sort (· ≥ ·)).getD (2 * j) 0 := rfl

@[simp] theorem mem_collapseIdxC {n : ℕ} {μ' : (2 * n).Partition} {k j : ℕ} :
    j ∈ collapseIdxC μ' k ↔
      j < k ∧ (μ'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 <
        (μ'.parts.sort (· ≥ ·)).getD (2 * j) 0 := by
  simp [collapseIdxC]

/-- Collapse indices `I_0(ν')` of a type-$B_n$ pre-collapse partition `ν'` (0-indexed pair indices
`j ≥ k` with `2 * j + 1 < length` where `ν'(2*j+1) > ν'(2*j+2)`). -/
@[expose] def collapseIdxB {n : ℕ} (ν' : (2 * n + 1).Partition) (k : ℕ) : Finset ℕ :=
  (Finset.Ico k ((ν'.parts.sort (· ≥ ·)).length + 1)).filter fun j ↦
    (ν'.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 < (ν'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0

theorem collapseIdxB_def {n : ℕ} (ν' : (2 * n + 1).Partition) (k : ℕ) :
    collapseIdxB ν' k = (Finset.Ico k ((ν'.parts.sort (· ≥ ·)).length + 1)).filter fun j ↦
      (ν'.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 < (ν'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 := rfl

@[simp] theorem mem_collapseIdxB {n : ℕ} {ν' : (2 * n + 1).Partition} {k j : ℕ} :
    j ∈ collapseIdxB ν' k ↔
      k ≤ j ∧ (ν'.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 <
        (ν'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 := by
  simp only [collapseIdxB, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hk, _⟩, hlt⟩; exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩
    refine ⟨⟨hk, ?_⟩, hlt⟩
    by_contra hge
    have h0 : (ν'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 = 0 :=
      getD_eq_zero_of_le' (by omega)
    omega

/-- Explicit formula for the $C$-collapse `(μ')_C` of a type-$C_n$ pre-collapse polarization
partition: every strictly decreasing odd pair `(μ'(2j), μ'(2j+1))` ($j < k$) shifts by `(-1, +1)`
to `(μ'(2j) - 1, μ'(2j+1) + 1)`, and all other entries stay fixed. -/
theorem cCollapse_of_isPolarizationC_getD {n : ℕ} {μ' : (2 * n).Partition} {k : ℕ}
    (h : μ'.IsPolarizationC k) (i : ℕ) :
    ((μ'.cCollapse (even_two_mul n)).parts.sort (· ≥ ·)).getD i 0 =
      if i < 2 * k ∧ (μ'.parts.sort (· ≥ ·)).getD (2 * (i / 2) + 1) 0 <
          (μ'.parts.sort (· ≥ ·)).getD (2 * (i / 2)) 0 then
        if i % 2 = 0 then (μ'.parts.sort (· ≥ ·)).getD i 0 - 1
        else (μ'.parts.sort (· ≥ ·)).getD i 0 + 1
      else (μ'.parts.sort (· ≥ ·)).getD i 0 := by
  set l := μ'.parts.sort (· ≥ ·)
  have h1_odd : ∀ t < 2 * k, l.getD t 0 % 2 = 1 := h.1
  have h2_ev : ∀ t ≥ 2 * k, l.getD t 0 % 2 = 0 := h.2
  have hanti : ∀ {a b}, a ≤ b → l.getD b 0 ≤ l.getD a 0 := fun hab ↦ getD_sort_anti' μ' hab
  let g : ℕ → ℕ := fun i ↦
    if i < 2 * k ∧ l.getD (2 * (i / 2) + 1) 0 < l.getD (2 * (i / 2)) 0 then
      if i % 2 = 0 then l.getD i 0 - 1 else l.getD i 0 + 1
    else l.getD i 0
  have hg_zero : ∀ i ≥ l.length, g i = 0 := by
    intro i hi
    have hk_le : 2 * k ≤ l.length := by
      by_contra hlt
      have := h1_odd l.length (by omega)
      rw [getD_eq_zero_of_le' le_rfl] at this; omega
    simp only [g, ite_eq_right (by omega : ¬ (i < 2 * k ∧
      l.getD (2 * (i / 2) + 1) 0 < l.getD (2 * (i / 2)) 0)), getD_eq_zero_of_le' hi]
  have hg_pos : ∀ i < l.length, 0 < g i := by
    intro i hi
    have hli : 0 < l.getD i 0 := by
      rw [getD_eq_getElem'' hi]
      exact μ'.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi))
    dsimp only [g]; split_ifs with hc h0
    · have hlt := hc.2
      have hi_eq : 2 * (i / 2) = i := by omega
      have hodd1 := h1_odd i hc.1
      have hodd2 := h1_odd (i + 1) (by omega)
      rw [hi_eq] at hlt
      omega
    · omega
    · exact hli
  have hg_anti : ∀ i, g (i + 1) ≤ g i := by
    intro i
    dsimp only [g]
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · have hd0 : 2 * (i / 2) = i := by omega
      have hd1 : 2 * ((i + 1) / 2) = i := by omega
      rw [hd0, hd1]
      by_cases hlt : i < 2 * k ∧ l.getD (i + 1) 0 < l.getD i 0
      · have hodd0 := h1_odd i hlt.1
        have hodd1 := h1_odd (i + 1) (by omega)
        rw [ite_eq_left hlt, ite_eq_left ⟨by omega, hlt.2⟩,
          ite_eq_left hi0, ite_eq_right (by omega : ¬ (i + 1) % 2 = 0)]
        omega
      · rw [ite_eq_right hlt, ite_eq_right (fun hc ↦ hlt ⟨by omega, hc.2⟩)]
        exact hanti (Nat.le_succ i)
    · have hle : l.getD (i + 1) 0 ≤ l.getD i 0 := hanti (Nat.le_succ i)
      have hd0 : 2 * (i / 2) + 1 = i := by omega
      have hd1 : 2 * ((i + 1) / 2) = i + 1 := by omega
      rw [ite_eq_right (by omega : ¬ i % 2 = 0), ite_eq_left (by omega : (i + 1) % 2 = 0)]
      by_cases hc1 : i < 2 * k ∧ l.getD (2 * (i / 2) + 1) 0 < l.getD (2 * (i / 2)) 0
      · rw [ite_eq_left hc1]
        by_cases hc2 : i + 1 < 2 * k ∧ l.getD (2 * ((i + 1) / 2) + 1) 0 <
            l.getD (2 * ((i + 1) / 2)) 0
        · rw [ite_eq_left hc2]; omega
        · rw [ite_eq_right hc2]; omega
      · rw [ite_eq_right hc1]
        by_cases hc2 : i + 1 < 2 * k ∧ l.getD (2 * ((i + 1) / 2) + 1) 0 <
            l.getD (2 * ((i + 1) / 2)) 0
        · rw [ite_eq_left hc2]
          have hodd_i := h1_odd i (by omega)
          have hodd_i1 := h1_odd (i + 1) hc2.1
          omega
        · rw [ite_eq_right hc2]; exact hle
  have hsum_pair : ∀ j, g (2 * j) + g (2 * j + 1) = l.getD (2 * j) 0 + l.getD (2 * j + 1) 0 := by
    intro j
    dsimp only [g]
    have hd0 : 2 * (2 * j / 2) = 2 * j := by omega
    have hd1 : 2 * ((2 * j + 1) / 2) = 2 * j := by omega
    rw [hd0, hd1, ite_eq_left (by omega : (2 * j) % 2 = 0),
      ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0)]
    by_cases hc : 2 * j < 2 * k ∧ l.getD (2 * j + 1) 0 < l.getD (2 * j) 0
    · have hodd0 := h1_odd (2 * j) hc.1
      rw [ite_eq_left hc, ite_eq_left ⟨by omega, hc.2⟩]
      omega
    · rw [ite_eq_right hc, ite_eq_right (fun hc' ↦ hc ⟨by omega, hc'.2⟩)]
  have hsum_take : ∀ m, (∑ i ∈ Finset.range m, g i) =
      (∑ i ∈ Finset.range m, l.getD i 0) -
        if m % 2 = 1 ∧ m < 2 * k ∧ l.getD m 0 < l.getD (m - 1) 0 then 1 else 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · have hm_even : ¬ (m % 2 = 1 ∧ m < 2 * k ∧ l.getD m 0 < l.getD (m - 1) 0) := by omega
        rw [ite_eq_right hm_even, Nat.sub_zero]
        have hd : 2 * (m / 2) = m := by omega
        dsimp only [g]; rw [hd, ite_eq_left hm0]
        by_cases hc : m < 2 * k ∧ l.getD (m + 1) 0 < l.getD m 0
        · have hodd := h1_odd m hc.1
          have hc' : (m + 1) % 2 = 1 ∧ m + 1 < 2 * k ∧ l.getD (m + 1) 0 < l.getD (m + 1 - 1) 0 :=
            ⟨by omega, by omega, by simpa using hc.2⟩
          rw [ite_eq_left hc, ite_eq_left hc']
          omega
        · have hnc' : ¬ ((m + 1) % 2 = 1 ∧ m + 1 < 2 * k ∧
              l.getD (m + 1) 0 < l.getD (m + 1 - 1) 0) := fun h' ↦
            hc ⟨by omega, by simpa using h'.2.2⟩
          rw [ite_eq_right hc, ite_eq_right hnc', Nat.sub_zero]
      · have hm1_even : ¬ ((m + 1) % 2 = 1 ∧ m + 1 < 2 * k ∧
            l.getD (m + 1) 0 < l.getD (m + 1 - 1) 0) := by omega
        rw [ite_eq_right hm1_even, Nat.sub_zero]
        have hd : 2 * (m / 2) = m - 1 := by omega
        have hd1 : 2 * (m / 2) + 1 = m := by omega
        dsimp only [g]
        rw [show 2 * (m / 2) + 1 = m by omega, hd, ite_eq_right (by omega : ¬ m % 2 = 0)]
        by_cases hc : m < 2 * k ∧ l.getD m 0 < l.getD (m - 1) 0
        · have h1 : 1 ≤ ∑ i ∈ Finset.range m, l.getD i 0 := by
            have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
            have hle_s := Finset.single_le_sum (f := fun i ↦ l.getD i 0)
              (fun _ _ ↦ Nat.zero_le _) hmem
            have hodd := h1_odd (m - 1) (by omega); omega
          rw [ite_eq_left ⟨hm1, hc.1, hc.2⟩, ite_eq_left hc]; omega
        · rw [ite_eq_right (fun h' ↦ hc ⟨h'.2.1, h'.2.2⟩), ite_eq_right hc, Nat.sub_zero]
  let xs : List ℕ := List.ofFn fun i : Fin l.length ↦ g i
  have hxs_pos : ∀ x ∈ xs, 0 < x := by
    intro x hx; obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_ofFn.mp hx; exact hg_pos i hi
  have hxs_sort : xs.SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [xs, List.getElem_ofFn]
    have hrec : ∀ d, g (i + d) ≤ g i := fun d ↦ by
      induction d with
      | zero => exact le_rfl
      | succ d ihd => exact le_trans (hg_anti (i + d)) ihd
    simpa [Nat.add_sub_cancel' (le_of_lt hij)] using hrec (j - i)
  have hxs_sum : xs.sum = 2 * n := by
    have hM : ∃ M, l.length ≤ 2 * M := ⟨l.length, by omega⟩
    obtain ⟨M, hM⟩ := hM
    have hxs_s : xs.sum = ∑ i ∈ Finset.range (2 * M), g i := by
      have h1 : xs.sum = ∑ i ∈ Finset.range l.length, g i := by
        have hlen_xs : xs.length ≤ l.length := by simp [xs]
        rw [← List.take_of_length_le hlen_xs, sum_take_range' xs l.length]
        apply Finset.sum_congr rfl; intro i hi
        rw [Finset.mem_range] at hi
        rw [getD_eq_getElem'' (by simp [xs, hi])]; simp [xs]
      rw [h1, ← Finset.sum_subset (Finset.range_mono hM)]
      intro i _ hi; rw [Finset.mem_range] at hi; exact hg_zero i (not_lt.mp hi)
    have hl_s : (∑ i ∈ Finset.range (2 * M), l.getD i 0) = 2 * n := by
      rw [← sum_take_range' l (2 * M), List.take_of_length_le hM,
        ← Multiset.sum_coe, Multiset.sort_eq, μ'.parts_sum]
    have hst := hsum_take (2 * M)
    rw [ite_eq_right (by omega)] at hst
    omega
  let ν : (2 * n).Partition := ofList xs hxs_sum
  have hν_sort : ν.parts.sort (· ≥ ·) = xs :=
    sort_ofList_of_sortedGE_pos xs hxs_pos hxs_sort hxs_sum
  have hν_getD : ∀ j, (ν.parts.sort (· ≥ ·)).getD j 0 = g j := fun j ↦ by
    rw [hν_sort]
    by_cases hj : j < l.length
    · rw [getD_eq_getElem'' (by simp [xs, hj])]; simp [xs]
    · rw [getD_eq_zero_of_le' (by simp [xs]; omega), hg_zero j (not_lt.mp hj)]
  have hν_odd : ν.IsOddPartEvenMult := by
    intro a ha
    have ha_pos : 0 < a := by obtain ⟨m, rfl⟩ := ha; omega
    have ha_mod : a % 2 = 1 := by obtain ⟨m, rfl⟩ := ha; omega
    have hlen_ν : (ν.parts.sort (· ≥ ·)).length ≤ 2 * l.length := by
      rw [hν_sort, List.length_ofFn]; omega
    rw [← count_eq_card_filter_getD' ν ha_pos hlen_ν]
    apply card_filter_even_of_pairs'' l.length
    intro j _
    rw [hν_getD (2 * j), hν_getD (2 * j + 1)]
    dsimp only [g]
    have hd0 : 2 * (2 * j / 2) = 2 * j := by omega
    have hd1 : 2 * ((2 * j + 1) / 2) = 2 * j := by omega
    rw [hd0, hd1, ite_eq_left (by omega : (2 * j) % 2 = 0),
      ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0)]
    by_cases hc : 2 * j < 2 * k ∧ l.getD (2 * j + 1) 0 < l.getD (2 * j) 0
    · have hodd0 := h1_odd (2 * j) hc.1
      have hodd1 := h1_odd (2 * j + 1) (by omega)
      rw [ite_eq_left hc, ite_eq_left ⟨by omega, hc.2⟩]
      constructor <;> intro heq <;> omega
    · rw [ite_eq_right hc, ite_eq_right (fun hc' ↦ hc ⟨by omega, hc'.2⟩)]
      by_cases hjk : 2 * j < 2 * k
      · have hle := hanti (show 2 * j ≤ 2 * j + 1 by omega)
        have heq : l.getD (2 * j) 0 = l.getD (2 * j + 1) 0 := by omega
        rw [heq]
      · have hev0 := h2_ev (2 * j) (by omega)
        have hev1 := h2_ev (2 * j + 1) (by omega)
        constructor <;> intro heq <;> omega
  have hdom : μ'.Dominates ν := by
    rw [dominates_iff]
    intro m
    rw [sum_take_range', sum_take_range']
    have h1 : (∑ i ∈ Finset.range m, (ν.parts.sort (· ≥ ·)).getD i 0) =
        ∑ i ∈ Finset.range m, g i := Finset.sum_congr rfl fun j _ ↦ hν_getD j
    rw [h1, hsum_take m]
    exact Nat.sub_le _ _
  have hmax : ∀ τ : (2 * n).Partition, τ.IsOddPartEvenMult → μ'.Dominates τ → ν.Dominates τ := by
    intro τ hτ_odd hμτ
    rw [dominates_iff] at hμτ ⊢
    intro m
    rw [sum_take_range', sum_take_range']
    have h1 : (∑ i ∈ Finset.range m, (ν.parts.sort (· ≥ ·)).getD i 0) =
        ∑ i ∈ Finset.range m, g i := Finset.sum_congr rfl fun j _ ↦ hν_getD j
    rw [h1, hsum_take m]
    have hdom_m : (∑ i ∈ Finset.range m, (τ.parts.sort (· ≥ ·)).getD i 0) ≤
        ∑ i ∈ Finset.range m, l.getD i 0 := by
      simpa only [sum_take_range'] using hμτ m
    by_cases hc : m % 2 = 1 ∧ m < 2 * k ∧ l.getD m 0 < l.getD (m - 1) 0
    · rw [ite_eq_left hc]
      by_contra hnot
      have heq_m : (∑ i ∈ Finset.range m, (τ.parts.sort (· ≥ ·)).getD i 0) =
          ∑ i ∈ Finset.range m, l.getD i 0 := by omega
      have hdom_prev : (∑ i ∈ Finset.range (m - 1), (τ.parts.sort (· ≥ ·)).getD i 0) ≤
          ∑ i ∈ Finset.range (m - 1), l.getD i 0 := by
        simpa only [sum_take_range'] using hμτ (m - 1)
      have hdom_next : (∑ i ∈ Finset.range (m + 1), (τ.parts.sort (· ≥ ·)).getD i 0) ≤
          ∑ i ∈ Finset.range (m + 1), l.getD i 0 := by
        simpa only [sum_take_range'] using hμτ (m + 1)
      have hl_sum_odd : (∑ i ∈ Finset.range m, l.getD i 0) % 2 = 1 := by
        have hmod : ∀ t ≤ m, (∑ i ∈ Finset.range t, l.getD i 0) % 2 = t % 2 := fun t ht ↦ by
          induction t with
          | zero => simp
          | succ t iht =>
            rw [Finset.sum_range_succ]
            have h1' := iht (by omega)
            have h2' := h1_odd t (by omega)
            omega
        rw [hmod m le_rfl]; exact hc.1
      set t := τ.parts.sort (· ≥ ·)
      have hodd_cnt : ((Finset.range m).filter fun j ↦ t.getD j 0 % 2 = 1).card % 2 = 1 := by
        have hmod_sum : (∑ j ∈ Finset.range m, t.getD j 0) % 2 =
            ((Finset.range m).filter fun j ↦ t.getD j 0 % 2 = 1).card % 2 := by
          have : ∀ s : Finset ℕ, (∑ j ∈ s, t.getD j 0) % 2 =
              (s.filter fun j ↦ t.getD j 0 % 2 = 1).card % 2 := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ihs =>
              rw [Finset.sum_insert ha, Finset.filter_insert]
              by_cases h1' : t.getD a 0 % 2 = 1
              · rw [ite_eq_left h1', Finset.card_insert_of_notMem (by simp [ha])]; omega
              · rw [ite_eq_right h1']; omega
          exact this (Finset.range m)
        omega
      have htau_eq : t.getD (m - 1) 0 = t.getD m 0 := by
        by_contra hne
        have hlt_tau : t.getD m 0 < t.getD (m - 1) 0 :=
          lt_of_le_of_ne (getD_sort_anti' τ (by omega)) (Ne.symm hne)
        have hS_even : Even ((Finset.range m).filter fun j ↦ t.getD j 0 % 2 = 1).card := by
          set S := (Finset.range m).filter fun j ↦ t.getD j 0 % 2 = 1
          rw [Finset.card_eq_sum_card_fiberwise (f := fun j ↦ t.getD j 0) (t := S.image _)
            (fun j hj ↦ Finset.mem_image_of_mem _ hj)]
          refine Finset.sum_induction _ (fun x ↦ Even x) (fun _ _ ha hb ↦ ha.add hb) Even.zero
            fun a ha ↦ ?_
          obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp ha
          have hj₀_mem := Finset.mem_filter.mp hj₀
          have hj₀_lt : j₀ < m := Finset.mem_range.mp hj₀_mem.1
          have ha_odd : Odd (t.getD j₀ 0) := Nat.odd_iff.mpr hj₀_mem.2
          have ha_pos : 0 < t.getD j₀ 0 := by omega
          have hge_v : t.getD (m - 1) 0 ≤ t.getD j₀ 0 := getD_sort_anti' τ (by omega)
          have hEq : S.filter (fun j ↦ t.getD j 0 = t.getD j₀ 0) =
              (Finset.range (max m t.length)).filter (fun j ↦ t.getD j 0 = t.getD j₀ 0) := by
            ext j; simp only [S, Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨⟨hj, _⟩, heq⟩; exact ⟨lt_of_lt_of_le hj (le_max_left _ t.length), heq⟩
            · rintro ⟨_, heq⟩
              have hjm : j < m := by
                by_contra hge
                have hanti_j : t.getD j 0 ≤ t.getD m 0 := getD_sort_anti' τ (not_lt.mp hge)
                omega
              exact ⟨⟨hjm, by rw [heq]; exact hj₀_mem.2⟩, heq⟩
          rw [hEq, count_eq_card_filter_getD' τ ha_pos (le_max_right m _)]
          exact hτ_odd _ ha_odd
        obtain ⟨r, hr⟩ := hS_even; omega
      have hsplit_t : (∑ i ∈ Finset.range m, t.getD i 0) =
          (∑ i ∈ Finset.range (m - 1), t.getD i 0) + t.getD (m - 1) 0 := by
        rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega)]
      have hsplit_l : (∑ i ∈ Finset.range m, l.getD i 0) =
          (∑ i ∈ Finset.range (m - 1), l.getD i 0) + l.getD (m - 1) 0 := by
        rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hdom_next
      omega
    · rw [ite_eq_right hc, Nat.sub_zero]; exact hdom_m
  have hEq : μ'.cCollapse (even_two_mul n) = ν :=
    (cCollapse_eq_iff μ' ν (even_two_mul n)).mpr ⟨hν_odd, hdom, hmax⟩
  rw [hEq, hν_getD i]

/-- Explicit formula for the $B$-collapse `(ν')_B` of a type-$B_n$ pre-collapse polarization
partition: every strictly decreasing even pair `(ν'(2j+1), ν'(2j+2))` ($j ≥ k$) shifts by
`(-1, +1)` to `(ν'(2j+1) - 1, ν'(2j+2) + 1)`, and all other entries stay fixed. -/
theorem bCollapse_of_isPolarizationB_getD {n : ℕ} {ν' : (2 * n + 1).Partition} {k : ℕ}
    (h : ν'.IsPolarizationB k) (i : ℕ) :
    (ν'.bCollapse.parts.sort (· ≥ ·)).getD i 0 =
      if 2 * k + 1 ≤ i ∧
          (ν'.parts.sort (· ≥ ·)).getD (2 * ((i - 1) / 2) + 2) 0 <
            (ν'.parts.sort (· ≥ ·)).getD (2 * ((i - 1) / 2) + 1) 0 then
        if i % 2 = 1 then (ν'.parts.sort (· ≥ ·)).getD i 0 - 1
        else (ν'.parts.sort (· ≥ ·)).getD i 0 + 1
      else (ν'.parts.sort (· ≥ ·)).getD i 0 := by
  set l := ν'.parts.sort (· ≥ ·)
  have h1_odd : ∀ t < 2 * k + 1, l.getD t 0 % 2 = 1 := h.1
  have h2_ev : ∀ t ≥ 2 * k + 1, l.getD t 0 % 2 = 0 := h.2
  have hanti : ∀ {a b}, a ≤ b → l.getD b 0 ≤ l.getD a 0 := fun hab ↦ getD_sort_anti' ν' hab
  let g : ℕ → ℕ := fun i ↦
    if 2 * k + 1 ≤ i ∧ l.getD (2 * ((i - 1) / 2) + 2) 0 < l.getD (2 * ((i - 1) / 2) + 1) 0 then
      if i % 2 = 1 then l.getD i 0 - 1 else l.getD i 0 + 1
    else l.getD i 0
  have hg_zero : ∀ i ≥ l.length + 1, g i = 0 := by
    intro i hi
    have h1 : l.getD (2 * ((i - 1) / 2) + 1) 0 = 0 := by
      have hle : l.length ≤ 2 * ((i - 1) / 2) + 1 := by omega
      exact getD_eq_zero_of_le' hle
    have hnc : ¬ (2 * k + 1 ≤ i ∧
        l.getD (2 * ((i - 1) / 2) + 2) 0 < l.getD (2 * ((i - 1) / 2) + 1) 0) := by omega
    have h0 : l.getD i 0 = 0 := getD_eq_zero_of_le' (by omega)
    dsimp only [g]
    rw [ite_eq_right hnc, h0]
  have hg_anti : ∀ i, g (i + 1) ≤ g i := by
    intro i
    dsimp only [g]
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · have hle : l.getD (i + 1) 0 ≤ l.getD i 0 := hanti (Nat.le_succ i)
      rw [ite_eq_right (by omega : ¬ i % 2 = 1), ite_eq_left (by omega : (i + 1) % 2 = 1)]
      by_cases hc1 : 2 * k + 1 ≤ i ∧
          l.getD (2 * ((i - 1) / 2) + 2) 0 < l.getD (2 * ((i - 1) / 2) + 1) 0
      · rw [ite_eq_left hc1]
        by_cases hc2 : 2 * k + 1 ≤ i + 1 ∧
            l.getD (2 * ((i + 1 - 1) / 2) + 2) 0 < l.getD (2 * ((i + 1 - 1) / 2) + 1) 0
        · rw [ite_eq_left hc2]; omega
        · rw [ite_eq_right hc2]; omega
      · rw [ite_eq_right hc1]
        by_cases hc2 : 2 * k + 1 ≤ i + 1 ∧
            l.getD (2 * ((i + 1 - 1) / 2) + 2) 0 < l.getD (2 * ((i + 1 - 1) / 2) + 1) 0
        · rw [ite_eq_left hc2]; omega
        · rw [ite_eq_right hc2]; exact hle
    · have hd0 : 2 * ((i - 1) / 2) + 1 = i := by omega
      have hd1 : 2 * ((i + 1 - 1) / 2) + 1 = i := by omega
      have hd0' : 2 * ((i - 1) / 2) + 2 = i + 1 := by omega
      have hd1' : 2 * ((i + 1 - 1) / 2) + 2 = i + 1 := by omega
      rw [hd0, hd1, hd0', hd1', ite_eq_left hi1, ite_eq_right (by omega : ¬ (i + 1) % 2 = 1)]
      by_cases hlt : 2 * k + 1 ≤ i ∧ l.getD (i + 1) 0 < l.getD i 0
      · have hev0 := h2_ev i hlt.1
        have hev1 := h2_ev (i + 1) (by omega)
        rw [ite_eq_left hlt, ite_eq_left ⟨by omega, hlt.2⟩]
        omega
      · rw [ite_eq_right hlt, ite_eq_right (fun hc ↦ hlt ⟨by omega, hc.2⟩)]
        exact hanti (Nat.le_succ i)
  have hsum_take : ∀ m, (∑ i ∈ Finset.range m, g i) =
      (∑ i ∈ Finset.range m, l.getD i 0) -
        if m % 2 = 0 ∧ 2 * k + 2 ≤ m ∧ l.getD m 0 < l.getD (m - 1) 0 then 1 else 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · have hm1_odd : ¬ ((m + 1) % 2 = 0 ∧ 2 * k + 2 ≤ m + 1 ∧
            l.getD (m + 1) 0 < l.getD (m + 1 - 1) 0) := by omega
        rw [ite_eq_right hm1_odd, Nat.sub_zero]
        by_cases hm_pos : 2 * k + 2 ≤ m
        · have hd1 : 2 * ((m - 1) / 2) + 1 = m - 1 := by omega
          have hd2 : 2 * ((m - 1) / 2) + 2 = m := by omega
          dsimp only [g]; rw [hd1, hd2, ite_eq_right (by omega : ¬ m % 2 = 1)]
          by_cases hc : l.getD m 0 < l.getD (m - 1) 0
          · have h1 : 1 ≤ ∑ i ∈ Finset.range m, l.getD i 0 := by
              have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
              have hle_s := Finset.single_le_sum (f := fun i ↦ l.getD i 0)
                (fun _ _ ↦ Nat.zero_le _) hmem
              omega
            rw [ite_eq_left ⟨hm0, hm_pos, hc⟩, ite_eq_left ⟨by omega, hc⟩]; omega
          · rw [ite_eq_right (fun h' ↦ hc h'.2.2), ite_eq_right (fun h' ↦ hc h'.2), Nat.sub_zero]
        · have hnc1 : ¬ (m % 2 = 0 ∧ 2 * k + 2 ≤ m ∧ l.getD m 0 < l.getD (m - 1) 0) := by omega
          have hnc2 : ¬ (2 * k + 1 ≤ m ∧
              l.getD (2 * ((m - 1) / 2) + 2) 0 < l.getD (2 * ((m - 1) / 2) + 1) 0) := by omega
          dsimp only [g]; rw [ite_eq_right hnc1, ite_eq_right hnc2, Nat.sub_zero]
      · have hm_odd : ¬ (m % 2 = 0 ∧ 2 * k + 2 ≤ m ∧ l.getD m 0 < l.getD (m - 1) 0) := by omega
        rw [ite_eq_right hm_odd, Nat.sub_zero]
        have hd1 : 2 * ((m - 1) / 2) + 1 = m := by omega
        have hd2 : 2 * ((m - 1) / 2) + 2 = m + 1 := by omega
        dsimp only [g]; rw [hd1, hd2, ite_eq_left hm1]
        by_cases hc : 2 * k + 1 ≤ m ∧ l.getD (m + 1) 0 < l.getD m 0
        · have hevm := h2_ev m hc.1
          have hc' : (m + 1) % 2 = 0 ∧ 2 * k + 2 ≤ m + 1 ∧
              l.getD (m + 1) 0 < l.getD (m + 1 - 1) 0 :=
            ⟨by omega, by omega, by simpa using hc.2⟩
          rw [ite_eq_left hc, ite_eq_left hc']
          omega
        · have hnc' : ¬ ((m + 1) % 2 = 0 ∧ 2 * k + 2 ≤ m + 1 ∧
              l.getD (m + 1) 0 < l.getD (m + 1 - 1) 0) := fun h' ↦
            hc ⟨by omega, by simpa using h'.2.2⟩
          rw [ite_eq_right hc, ite_eq_right hnc', Nat.sub_zero]
  let M := l.length + 2
  let xs : List ℕ := (List.ofFn fun i : Fin M ↦ g i).filter (· ≠ 0)
  have hof : (List.ofFn fun i : Fin M ↦ g i).SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    have hrec : ∀ d, g (i + d) ≤ g i := fun d ↦ by
      induction d with
      | zero => exact le_rfl
      | succ d ihd => exact le_trans (hg_anti (i + d)) ihd
    simpa [Nat.add_sub_cancel' (le_of_lt hij)] using hrec (j - i)
  have hxs_pos : ∀ x ∈ xs, 0 < x := fun x hx ↦
    Nat.pos_of_ne_zero (by simpa [xs] using (List.mem_filter.mp hx).2)
  have hxs_sort : xs.SortedGE := (hof.pairwise.sublist List.filter_sublist).sortedGE
  have hxs_getD : ∀ j, xs.getD j 0 = g j := fun j ↦ by
    rw [filter_ne_zero_getD_of_sortedGE' hof j]
    by_cases hj : j < M
    · have hj' : j < (List.ofFn fun i : Fin M ↦ g i).length := by rw [List.length_ofFn]; exact hj
      rw [getD_eq_getElem'' hj', List.getElem_ofFn]
    · rw [getD_eq_zero_of_le' (by rw [List.length_ofFn]; omega), hg_zero j (by omega)]
  have hxs_sum : xs.sum = 2 * n + 1 := by
    have hM2 : ∃ K, M ≤ 2 * K + 1 := ⟨M, by omega⟩
    obtain ⟨K, hK⟩ := hM2
    have h1 : xs.sum = ∑ i ∈ Finset.range (2 * K + 1), g i := by
      have hlen_le : xs.length ≤ 2 * K + 1 := by
        have : xs.length ≤ M := by
          simpa [xs] using List.length_filter_le (fun x : ℕ ↦ decide (x ≠ 0))
            (List.ofFn fun i : Fin M ↦ g i)
        omega
      rw [← List.take_of_length_le hlen_le, sum_take_range']
      exact Finset.sum_congr rfl fun j _ ↦ hxs_getD j
    have h2 : (∑ i ∈ Finset.range (2 * K + 1), l.getD i 0) = 2 * n + 1 := by
      rw [← sum_take_range' l (2 * K + 1), List.take_of_length_le (by omega),
        ← Multiset.sum_coe, Multiset.sort_eq, ν'.parts_sum]
    have hst := hsum_take (2 * K + 1)
    rw [ite_eq_right (by omega)] at hst; omega
  let ν : (2 * n + 1).Partition := ofList xs hxs_sum
  have hν_sort : ν.parts.sort (· ≥ ·) = xs :=
    sort_ofList_of_sortedGE_pos xs hxs_pos hxs_sort hxs_sum
  have hν_getD : ∀ j, (ν.parts.sort (· ≥ ·)).getD j 0 = g j := fun j ↦ by
    rw [hν_sort, hxs_getD j]
  have hν_even : ν.IsEvenPartEvenMult := by
    intro a ha
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · rw [Multiset.count_eq_zero.mpr (fun h0 ↦ by have := ν.parts_pos h0; omega)]; exact Even.zero
    have ha_mod : a % 2 = 0 := by obtain ⟨m, rfl⟩ := ha; omega
    set R := max k (ν.parts.sort (· ≥ ·)).length
    have hlen_R : (ν.parts.sort (· ≥ ·)).length ≤ 2 * R + 1 := by
      have : (ν.parts.sort (· ≥ ·)).length ≤ R := le_max_right k _
      omega
    rw [← count_eq_card_filter_getD' ν ha_pos hlen_R]
    have h0_ne : (ν.parts.sort (· ≥ ·)).getD 0 0 ≠ a := by
      rw [hν_getD 0]; dsimp only [g]; rw [ite_eq_right (by omega)]
      have h0odd := h1_odd 0 (by omega); omega
    have hshift : ((Finset.range (2 * R + 1)).filter fun i ↦
          (ν.parts.sort (· ≥ ·)).getD i 0 = a).card =
        ((Finset.range (2 * R)).filter fun i ↦
          (ν.parts.sort (· ≥ ·)).getD (i + 1) 0 = a).card := by
      rw [Finset.range_add_one', Finset.filter_insert, ite_eq_right h0_ne]
      have hmap : ((Finset.range (2 * R)).map ⟨Nat.succ, Nat.succ_injective⟩).filter
          (fun i ↦ (ν.parts.sort (· ≥ ·)).getD i 0 = a) =
          ((Finset.range (2 * R)).filter (fun i ↦ (ν.parts.sort (· ≥ ·)).getD (i + 1) 0 = a)).map
            ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hget⟩; exact ⟨t, ⟨ht, hget⟩, rfl⟩
        · rintro ⟨t, ⟨ht, hget⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, hget⟩
      rw [hmap, Finset.card_map]
    rw [hshift]
    apply card_filter_even_of_pairs'' R
    intro j _
    rw [hν_getD (2 * j + 1), hν_getD (2 * j + 2)]
    dsimp only [g]
    have hd1 : 2 * ((2 * j + 1 - 1) / 2) + 1 = 2 * j + 1 := by omega
    have hd2 : 2 * ((2 * j + 1 - 1) / 2) + 2 = 2 * j + 2 := by omega
    have hd1' : 2 * ((2 * j + 2 - 1) / 2) + 1 = 2 * j + 1 := by omega
    have hd2' : 2 * ((2 * j + 2 - 1) / 2) + 2 = 2 * j + 2 := by omega
    rw [hd1, hd2, hd1', hd2', ite_eq_left (by omega : (2 * j + 1) % 2 = 1),
      ite_eq_right (by omega : ¬ (2 * j + 2) % 2 = 1)]
    by_cases hjk : k ≤ j
    · by_cases hlt : l.getD (2 * j + 2) 0 < l.getD (2 * j + 1) 0
      · have hev1 := h2_ev (2 * j + 1) (by omega)
        have hev2 := h2_ev (2 * j + 2) (by omega)
        rw [ite_eq_left ⟨by omega, hlt⟩, ite_eq_left ⟨by omega, hlt⟩]
        constructor <;> intro heq <;> omega
      · rw [ite_eq_right (fun hc ↦ hlt hc.2), ite_eq_right (fun hc ↦ hlt hc.2)]
        have hle := hanti (show 2 * j + 1 ≤ 2 * j + 2 by omega)
        rw [show l.getD (2 * j + 1) 0 = l.getD (2 * j + 2) 0 by omega]
    · rw [ite_eq_right (by omega : ¬ (2 * k + 1 ≤ 2 * j + 1 ∧ _)),
        ite_eq_right (by omega : ¬ (2 * k + 1 ≤ 2 * j + 2 ∧ _))]
      have hodd1 := h1_odd (2 * j + 1) (by omega)
      have hodd2 := h1_odd (2 * j + 2) (by omega)
      constructor <;> intro heq <;> omega
  have hdom : ν'.Dominates ν := by
    rw [dominates_iff]
    intro m; rw [sum_take_range', sum_take_range']
    have h1 : (∑ i ∈ Finset.range m, (ν.parts.sort (· ≥ ·)).getD i 0) =
        ∑ i ∈ Finset.range m, g i := Finset.sum_congr rfl fun j _ ↦ hν_getD j
    rw [h1, hsum_take m]
    exact Nat.sub_le _ _
  have hmax : ∀ τ : (2 * n + 1).Partition,
      τ.IsEvenPartEvenMult → ν'.Dominates τ → ν.Dominates τ := by
    intro τ hτ_ev hντ
    rw [dominates_iff] at hντ ⊢
    intro m
    rw [sum_take_range', sum_take_range']
    have h1 : (∑ i ∈ Finset.range m, (ν.parts.sort (· ≥ ·)).getD i 0) =
        ∑ i ∈ Finset.range m, g i := Finset.sum_congr rfl fun j _ ↦ hν_getD j
    rw [h1, hsum_take m]
    have hdom_m : (∑ i ∈ Finset.range m, (τ.parts.sort (· ≥ ·)).getD i 0) ≤
        ∑ i ∈ Finset.range m, l.getD i 0 := by
      simpa only [sum_take_range'] using hντ m
    by_cases hc : m % 2 = 0 ∧ 2 * k + 2 ≤ m ∧ l.getD m 0 < l.getD (m - 1) 0
    · rw [ite_eq_left hc]
      by_contra hnot
      have heq_m : (∑ i ∈ Finset.range m, (τ.parts.sort (· ≥ ·)).getD i 0) =
          ∑ i ∈ Finset.range m, l.getD i 0 := by omega
      have hdom_prev : (∑ i ∈ Finset.range (m - 1), (τ.parts.sort (· ≥ ·)).getD i 0) ≤
          ∑ i ∈ Finset.range (m - 1), l.getD i 0 := by
        simpa only [sum_take_range'] using hντ (m - 1)
      have hdom_next : (∑ i ∈ Finset.range (m + 1), (τ.parts.sort (· ≥ ·)).getD i 0) ≤
          ∑ i ∈ Finset.range (m + 1), l.getD i 0 := by
        simpa only [sum_take_range'] using hντ (m + 1)
      have hl_sum_odd : (∑ i ∈ Finset.range m, l.getD i 0) % 2 = 1 := by
        have h1 : (∑ i ∈ Finset.range (2 * k + 1), l.getD i 0) % 2 = 1 := by
          have hmod : ∀ t ≤ 2 * k + 1, (∑ i ∈ Finset.range t, l.getD i 0) % 2 = t % 2 :=
            fun t ht ↦ by
              induction t with
              | zero => simp
              | succ t iht =>
                rw [Finset.sum_range_succ]
                have := iht (by omega); have := h1_odd t (by omega); omega
          rw [hmod (2 * k + 1) le_rfl]; omega
        have h2 : (∑ i ∈ Finset.Ico (2 * k + 1) m, l.getD i 0) % 2 = 0 := by
          have : ∀ s : Finset ℕ, (∀ j ∈ s, l.getD j 0 % 2 = 0) →
              (∑ j ∈ s, l.getD j 0) % 2 = 0 := fun s hs ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ihs =>
              rw [Finset.sum_insert ha]
              have h1' := hs a (Finset.mem_insert_self _ _)
              have h2' := ihs fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)
              omega
          exact this _ fun j hj ↦ h2_ev j (Finset.mem_Ico.mp hj).1
        have hsp : Finset.range m = Finset.range (2 * k + 1) ∪ Finset.Ico (2 * k + 1) m := by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdj : Disjoint (Finset.range (2 * k + 1)) (Finset.Ico (2 * k + 1) m) := by
          rw [Finset.disjoint_left]; intro j h1' h2'
          simp only [Finset.mem_range, Finset.mem_Ico] at h1' h2'; omega
        rw [hsp, Finset.sum_union hdj]; omega
      set t := τ.parts.sort (· ≥ ·)
      have hev_cnt : ((Finset.range m).filter fun j ↦ t.getD j 0 % 2 = 0).card % 2 = 1 := by
        have hmod_sum : (∑ j ∈ Finset.range m, t.getD j 0) % 2 =
            ((Finset.range m).filter fun j ↦ t.getD j 0 % 2 = 1).card % 2 := by
          have : ∀ s : Finset ℕ, (∑ j ∈ s, t.getD j 0) % 2 =
              (s.filter fun j ↦ t.getD j 0 % 2 = 1).card % 2 := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ihs =>
              rw [Finset.sum_insert ha, Finset.filter_insert]
              by_cases h1 : t.getD a 0 % 2 = 1
              · rw [ite_eq_left h1, Finset.card_insert_of_notMem (by simp [ha])]; omega
              · rw [ite_eq_right h1]; omega
          exact this (Finset.range m)
        have hpart : ((Finset.range m).filter fun j ↦ t.getD j 0 % 2 = 0).card +
            ((Finset.range m).filter fun j ↦ t.getD j 0 % 2 = 1).card = m := by
          have hdisj : Disjoint ((Finset.range m).filter fun j ↦ t.getD j 0 % 2 = 0)
              ((Finset.range m).filter fun j ↦ t.getD j 0 % 2 = 1) := by
            rw [Finset.disjoint_filter]; intro _ _ h0 h1; omega
          rw [← Finset.card_union_of_disjoint hdisj]
          have hunion : ((Finset.range m).filter fun j ↦ t.getD j 0 % 2 = 0) ∪
              ((Finset.range m).filter fun j ↦ t.getD j 0 % 2 = 1) = Finset.range m := by
            ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
            exact ⟨fun h ↦ h.elim And.left And.left, fun hj ↦ by
              rcases Nat.mod_two_eq_zero_or_one (t.getD j 0) with h0 | h1
              · exact Or.inl ⟨hj, h0⟩
              · exact Or.inr ⟨hj, h1⟩⟩
          rw [hunion, Finset.card_range]
        omega
      have htau_eq : t.getD (m - 1) 0 = t.getD m 0 := by
        by_contra hne
        have hlt_tau : t.getD m 0 < t.getD (m - 1) 0 :=
          lt_of_le_of_ne (getD_sort_anti' τ (by omega)) (Ne.symm hne)
        have hpos_m1 : 0 < t.getD (m - 1) 0 := by omega
        have hS_even : Even ((Finset.range m).filter fun j ↦ t.getD j 0 % 2 = 0).card := by
          set S := (Finset.range m).filter fun j ↦ t.getD j 0 % 2 = 0
          rw [Finset.card_eq_sum_card_fiberwise (f := fun j ↦ t.getD j 0) (t := S.image _)
            (fun j hj ↦ Finset.mem_image_of_mem _ hj)]
          refine Finset.sum_induction _ (fun x ↦ Even x) (fun _ _ ha hb ↦ ha.add hb) Even.zero
            fun a ha ↦ ?_
          obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp ha
          have hj₀_mem := Finset.mem_filter.mp hj₀
          have hj₀_lt : j₀ < m := Finset.mem_range.mp hj₀_mem.1
          have ha_ev : Even (t.getD j₀ 0) := Nat.even_iff.mpr hj₀_mem.2
          have hge_v : t.getD (m - 1) 0 ≤ t.getD j₀ 0 := getD_sort_anti' τ (by omega)
          have ha_pos : 0 < t.getD j₀ 0 := by omega
          have hEq : S.filter (fun j ↦ t.getD j 0 = t.getD j₀ 0) =
              (Finset.range (max m t.length)).filter (fun j ↦ t.getD j 0 = t.getD j₀ 0) := by
            ext j; simp only [S, Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨⟨hj, _⟩, heq⟩; exact ⟨lt_of_lt_of_le hj (le_max_left _ t.length), heq⟩
            · rintro ⟨_, heq⟩
              have hjm : j < m := by
                by_contra hge
                have hanti_j : t.getD j 0 ≤ t.getD m 0 := getD_sort_anti' τ (not_lt.mp hge)
                omega
              exact ⟨⟨hjm, by rw [heq]; exact hj₀_mem.2⟩, heq⟩
          rw [hEq, count_eq_card_filter_getD' τ ha_pos (le_max_right m _)]
          exact hτ_ev _ ha_ev
        obtain ⟨r, hr⟩ := hS_even; omega
      have hsplit_t : (∑ i ∈ Finset.range m, t.getD i 0) =
          (∑ i ∈ Finset.range (m - 1), t.getD i 0) + t.getD (m - 1) 0 := by
        rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega)]
      have hsplit_l : (∑ i ∈ Finset.range m, l.getD i 0) =
          (∑ i ∈ Finset.range (m - 1), l.getD i 0) + l.getD (m - 1) 0 := by
        rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hdom_next
      omega
    · rw [ite_eq_right hc, Nat.sub_zero]; exact hdom_m
  have hEq : ν'.bCollapse = ν := (bCollapse_eq_iff ν' ν).mpr ⟨hν_even, hdom, hmax⟩
  rw [hEq, hν_getD i]

private lemma springerDualFun_even_val' {d : ℕ → ℕ} {i : ℕ} (hi0 : i % 2 = 0) :
    springerDualFun d i =
      if i = 0 then (if d 0 % 2 = 0 then d 0 + 1 else d 0)
      else if d i % 2 = 1 then d i
      else if d (i - 1) % 2 = 0 ∧ d (i - 1) = d i then d i
      else d i + 1 := by
  rw [springerDualFun_def]
  by_cases hd : d i % 2 = 1
  · rw [ite_eq_left hd]; by_cases iz : i = 0
    · subst iz; rw [ite_eq_left rfl, ite_eq_right (by omega)]
    · rw [ite_eq_right iz, ite_eq_left hd]
  · rw [ite_eq_right hd]; by_cases iz : i = 0
    · subst iz; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (by omega)]
    · rw [ite_eq_right iz, ite_eq_right iz, ite_eq_right (by omega : ¬ i % 2 = 1), ite_eq_right hd]
      by_cases heq : d (i - 1) = d i
      · rw [ite_eq_left heq, ite_eq_left ⟨by omega, heq⟩]
      · rw [ite_eq_right heq, ite_eq_right (fun h ↦ heq h.2)]

private lemma springerDualFun_odd_val' {d : ℕ → ℕ} {i : ℕ} (hi1 : i % 2 = 1) :
    springerDualFun d i =
      if d i % 2 = 1 then d i
      else if d i = d (i + 1) then d i
      else d i - 1 := by
  rw [springerDualFun_def]
  by_cases hd : d i % 2 = 1
  · rw [ite_eq_left hd, ite_eq_left hd]
  · rw [ite_eq_right hd, ite_eq_right (by omega : ¬ i = 0), ite_eq_left hi1, ite_eq_right hd]

/-- **Springer–Richardson compatibility (`prop:nilp-richardson-duality`(2))**:
for every type-$C_n$ pre-collapse polarization partition `μ'` at dividing index `2 * k`,
`S((μ')_C) = ({}^L μ')_B`. -/
theorem springerDual_cCollapse_of_isPolarizationC {n : ℕ} {μ' : (2 * n).Partition} {k : ℕ}
    (h : μ'.IsPolarizationC k) :
    (μ'.cCollapse (even_two_mul n)).springerDual = (dualPolarizationC μ' k).bCollapse := by
  have hn : Even (2 * n) := even_two_mul n
  have hsp : (μ'.cCollapse hn).IsSpecialTypeC := by
    rw [isSpecialTypeC_iff_pairedParity]
    refine ⟨hn, cCollapse_isOddPartEvenMult μ' hn, fun j ↦ ?_⟩
    rw [cCollapse_of_isPolarizationC_getD h (2 * j),
      cCollapse_of_isPolarizationC_getD h (2 * j + 1)]
    have hd0 : 2 * (2 * j / 2) = 2 * j := by omega
    have hd1 : 2 * ((2 * j + 1) / 2) = 2 * j := by omega
    rw [hd0, hd1, ite_eq_left (by omega : (2 * j) % 2 = 0),
      ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0)]
    by_cases hjk : j < k
    · have hodd0 := h.1 (2 * j) (by omega)
      have hodd1 := h.1 (2 * j + 1) (by omega)
      by_cases hlt : (μ'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 <
          (μ'.parts.sort (· ≥ ·)).getD (2 * j) 0
      · rw [ite_eq_left ⟨by omega, hlt⟩, ite_eq_left ⟨by omega, hlt⟩]
        omega
      · rw [ite_eq_right (fun hc ↦ hlt hc.2), ite_eq_right (fun hc ↦ hlt hc.2)]; omega
    · rw [ite_eq_right (by omega : ¬ (2 * j < 2 * k ∧ _)),
        ite_eq_right (by omega : ¬ (2 * j + 1 < 2 * k ∧ _)),
        h.2 (2 * j) (by omega), h.2 (2 * j + 1) (by omega)]
  have hBpol : (dualPolarizationC μ' k).IsPolarizationB k := isPolarizationB_dualPolarizationC h
  apply partition_ext_getD'
  intro i
  rw [springerDual_getD hsp i, bCollapse_of_isPolarizationB_getD hBpol i]
  set l := μ'.parts.sort (· ≥ ·)
  have h1_odd : ∀ t < 2 * k, l.getD t 0 % 2 = 1 := h.1
  have h2_ev : ∀ t ≥ 2 * k, l.getD t 0 % 2 = 0 := h.2
  have hanti : ∀ {a b}, a ≤ b → l.getD b 0 ≤ l.getD a 0 := fun hab ↦ getD_sort_anti' μ' hab
  have hC : ∀ t, ((μ'.cCollapse hn).parts.sort (· ≥ ·)).getD t 0 =
      if t < 2 * k ∧ l.getD (2 * (t / 2) + 1) 0 < l.getD (2 * (t / 2)) 0 then
        if t % 2 = 0 then l.getD t 0 - 1 else l.getD t 0 + 1
      else l.getD t 0 := cCollapse_of_isPolarizationC_getD h
  have hD : ∀ t, ((dualPolarizationC μ' k).parts.sort (· ≥ ·)).getD t 0 =
      if t = 2 * k then l.getD (2 * k) 0 + 1 else l.getD t 0 := dualPolarizationC_getD h
  rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
  · rw [springerDualFun_even_val' hi0]
    by_cases hik : i < 2 * k
    · have hi_ne_2k : ¬ i = 2 * k := by omega
      rw [ite_eq_right (by omega : ¬ (2 * k + 1 ≤ i ∧ _)), hD i, ite_eq_right hi_ne_2k]
      have hodd_i := h1_odd i hik
      have hodd_i1 := h1_odd (i + 1) (by omega)
      have hCi : ((μ'.cCollapse hn).parts.sort (· ≥ ·)).getD i 0 =
          if l.getD (i + 1) 0 < l.getD i 0 then l.getD i 0 - 1 else l.getD i 0 := by
        rw [hC i, show 2 * (i / 2) = i by omega, ite_eq_left hi0]
        by_cases hlt : l.getD (i + 1) 0 < l.getD i 0
        · rw [ite_eq_left ⟨hik, hlt⟩, ite_eq_left hlt]
        · rw [ite_eq_right (fun hc ↦ hlt hc.2), ite_eq_right hlt]
      by_cases hi_zero : i = 0
      · subst hi_zero
        rw [ite_eq_left rfl, hCi]
        by_cases hlt : l.getD 1 0 < l.getD 0 0
        · rw [ite_eq_left hlt, ite_eq_left (by omega : (l.getD 0 0 - 1) % 2 = 0)]; omega
        · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ l.getD 0 0 % 2 = 0)]
      · rw [ite_eq_right hi_zero, hCi]
        by_cases hlt : l.getD (i + 1) 0 < l.getD i 0
        · rw [ite_eq_left hlt, ite_eq_right (by omega : ¬ (l.getD i 0 - 1) % 2 = 1)]
          have hprev : ((μ'.cCollapse hn).parts.sort (· ≥ ·)).getD (i - 1) 0 ≠
              l.getD i 0 - 1 := by
            rw [hC (i - 1)]
            have hle_p : l.getD i 0 ≤ l.getD (i - 1) 0 := hanti (by omega)
            split_ifs <;> omega
          rw [ite_eq_right (fun hp ↦ hprev hp.2)]; omega
        · rw [ite_eq_right hlt, ite_eq_left hodd_i]
    · by_cases hi_eq : i = 2 * k
      · subst hi_eq
        rw [ite_eq_right (by omega : ¬ (2 * k + 1 ≤ 2 * k ∧ _)), hD (2 * k), ite_eq_left rfl]
        have hCi : ((μ'.cCollapse hn).parts.sort (· ≥ ·)).getD (2 * k) 0 = l.getD (2 * k) 0 := by
          rw [hC (2 * k), ite_eq_right (by omega)]
        have hev_k := h2_ev (2 * k) le_rfl
        by_cases hk0 : k = 0
        · subst hk0
          change (if 2 * 0 = 0 then _ else _) = _
          rw [ite_eq_left rfl, hCi, ite_eq_left hev_k]
        · rw [ite_eq_right (by omega : ¬ 2 * k = 0), hCi,
            ite_eq_right (by omega : ¬ l.getD (2 * k) 0 % 2 = 1)]
          have hprev_gt : l.getD (2 * k) 0 <
              ((μ'.cCollapse hn).parts.sort (· ≥ ·)).getD (2 * k - 1) 0 := by
            rw [hC (2 * k - 1)]
            have hle_p : l.getD (2 * k) 0 ≤ l.getD (2 * k - 1) 0 := hanti (by omega)
            have hodd_p := h1_odd (2 * k - 1) (by omega)
            split_ifs <;> omega
          rw [ite_eq_right (fun hp ↦ by omega)]
      · have hi_gt : 2 * k + 2 ≤ i := by omega
        have hd1 : 2 * ((i - 1) / 2) + 1 = i - 1 := by omega
        have hd2 : 2 * ((i - 1) / 2) + 2 = i := by omega
        have hne1 : ¬ i - 1 = 2 * k := by omega
        have hne2 : ¬ i = 2 * k := by omega
        rw [hd1, hd2, hD (i - 1), hD i, ite_eq_right hne1, ite_eq_right hne2,
          ite_eq_right (by omega : ¬ i % 2 = 1)]
        have hCi : ((μ'.cCollapse hn).parts.sort (· ≥ ·)).getD i 0 = l.getD i 0 := by
          rw [hC i, ite_eq_right (by omega)]
        have hCp : ((μ'.cCollapse hn).parts.sort (· ≥ ·)).getD (i - 1) 0 = l.getD (i - 1) 0 := by
          rw [hC (i - 1), ite_eq_right (by omega)]
        have hev_i := h2_ev i (by omega)
        have hev_p := h2_ev (i - 1) (by omega)
        have hle_p : l.getD i 0 ≤ l.getD (i - 1) 0 := hanti (by omega)
        rw [ite_eq_right (by omega : ¬ i = 0), hCi, hCp,
          ite_eq_right (by omega : ¬ l.getD i 0 % 2 = 1)]
        by_cases hlt : l.getD i 0 < l.getD (i - 1) 0
        · rw [ite_eq_right (fun hp ↦ by omega), ite_eq_left ⟨by omega, hlt⟩]
        · rw [ite_eq_left ⟨hev_p, by omega⟩, ite_eq_right (fun hc ↦ hlt hc.2)]
  · rw [springerDualFun_odd_val' hi1]
    by_cases hik : i < 2 * k
    · have hi_ne_2k : ¬ i = 2 * k := by omega
      rw [ite_eq_right (by omega : ¬ (2 * k + 1 ≤ i ∧ _)), hD i, ite_eq_right hi_ne_2k]
      have hodd_i := h1_odd i hik
      have hodd_p := h1_odd (i - 1) (by omega)
      have hCi : ((μ'.cCollapse hn).parts.sort (· ≥ ·)).getD i 0 =
          if l.getD i 0 < l.getD (i - 1) 0 then l.getD i 0 + 1 else l.getD i 0 := by
        rw [hC i, show 2 * (i / 2) = i - 1 by omega, show i - 1 + 1 = i by omega,
          ite_eq_right (by omega : ¬ i % 2 = 0)]
        by_cases hlt : l.getD i 0 < l.getD (i - 1) 0
        · rw [ite_eq_left ⟨hik, hlt⟩, ite_eq_left hlt]
        · rw [ite_eq_right (fun hc ↦ hlt hc.2), ite_eq_right hlt]
      rw [hCi]
      by_cases hlt : l.getD i 0 < l.getD (i - 1) 0
      · rw [ite_eq_left hlt, ite_eq_right (by omega : ¬ (l.getD i 0 + 1) % 2 = 1)]
        have hnext : l.getD i 0 + 1 ≠ ((μ'.cCollapse hn).parts.sort (· ≥ ·)).getD (i + 1) 0 := by
          rw [hC (i + 1)]
          have hle_n : l.getD (i + 1) 0 ≤ l.getD i 0 := hanti (Nat.le_succ i)
          by_cases hnext_lt : i + 1 < 2 * k
          · have hodd_n := h1_odd (i + 1) hnext_lt
            split_ifs <;> omega
          · rw [ite_eq_right (by omega)]; omega
        rw [ite_eq_right hnext]; omega
      · rw [ite_eq_right hlt, ite_eq_left hodd_i]
    · have hi_ge : 2 * k + 1 ≤ i := by omega
      have hd1 : 2 * ((i - 1) / 2) + 1 = i := by omega
      have hd2 : 2 * ((i - 1) / 2) + 2 = i + 1 := by omega
      have hne1 : ¬ i = 2 * k := by omega
      have hne2 : ¬ i + 1 = 2 * k := by omega
      rw [hd1, hd2, hD i, hD (i + 1), ite_eq_right hne1, ite_eq_right hne2,
        ite_eq_left hi1]
      have hCi : ((μ'.cCollapse hn).parts.sort (· ≥ ·)).getD i 0 = l.getD i 0 := by
        rw [hC i, ite_eq_right (by omega)]
      have hCn : ((μ'.cCollapse hn).parts.sort (· ≥ ·)).getD (i + 1) 0 = l.getD (i + 1) 0 := by
        rw [hC (i + 1), ite_eq_right (by omega)]
      have hev_i := h2_ev i (by omega)
      have hle_n : l.getD (i + 1) 0 ≤ l.getD i 0 := hanti (Nat.le_succ i)
      rw [hCi, ite_eq_right (by omega : ¬ l.getD i 0 % 2 = 1), hCn]
      by_cases hlt : l.getD (i + 1) 0 < l.getD i 0
      · rw [ite_eq_right (by omega : ¬ l.getD i 0 = l.getD (i + 1) 0), ite_eq_left ⟨hi_ge, hlt⟩]
      · rw [ite_eq_left (by omega : l.getD i 0 = l.getD (i + 1) 0),
          ite_eq_right (fun hc ↦ hlt hc.2)]

/-- The $C$-collapse of any type-$C_n$ pre-collapse polarization is Richardson of type $C_n$. -/
theorem isRichardsonTypeC_cCollapse_of_isPolarizationC {n : ℕ} {μ' : (2 * n).Partition} {k : ℕ}
    (h : μ'.IsPolarizationC k) : (μ'.cCollapse (even_two_mul n)).IsRichardsonTypeC := by
  have hn : Even (2 * n) := even_two_mul n
  refine ⟨cCollapse_isOddPartEvenMult μ' hn, k, ?_, ?_, ?_⟩
  · intro i hi
    rw [cCollapse_of_isPolarizationC_getD h i, ite_eq_right (by omega)]
    exact h.2 i hi
  · intro j hj
    rw [cCollapse_of_isPolarizationC_getD h (2 * j),
      cCollapse_of_isPolarizationC_getD h (2 * j + 1)]
    have hd0 : 2 * (2 * j / 2) = 2 * j := by omega
    have hd1 : 2 * ((2 * j + 1) / 2) = 2 * j := by omega
    rw [hd0, hd1, ite_eq_left (by omega : (2 * j) % 2 = 0),
      ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0)]
    have hodd0 := h.1 (2 * j) (by omega)
    have hodd1 := h.1 (2 * j + 1) (by omega)
    by_cases hlt : (μ'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 <
        (μ'.parts.sort (· ≥ ·)).getD (2 * j) 0
    · rw [ite_eq_left ⟨by omega, hlt⟩, ite_eq_left ⟨by omega, hlt⟩]; omega
    · rw [ite_eq_right (fun hc ↦ hlt hc.2), ite_eq_right (fun hc ↦ hlt hc.2)]; omega
  · intro j hj
    rw [cCollapse_of_isPolarizationC_getD h (2 * j + 1),
      cCollapse_of_isPolarizationC_getD h (2 * j + 2)]
    have hd1 : 2 * ((2 * j + 1) / 2) = 2 * j := by omega
    have hd2 : 2 * ((2 * j + 2) / 2) = 2 * j + 2 := by omega
    rw [hd1, hd2, ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0),
      ite_eq_left (by omega : (2 * j + 2) % 2 = 0)]
    intro hev1 hev2
    have hodd1 := h.1 (2 * j + 1) (by omega)
    have hodd2 := h.1 (2 * j + 2) (by omega)
    have hle := getD_sort_anti' μ' (show 2 * j + 1 ≤ 2 * j + 2 by omega)
    by_cases hlt1 : (μ'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 <
        (μ'.parts.sort (· ≥ ·)).getD (2 * j) 0
    · by_cases hlt2 : (μ'.parts.sort (· ≥ ·)).getD (2 * j + 3) 0 <
          (μ'.parts.sort (· ≥ ·)).getD (2 * j + 2) 0
      · rw [ite_eq_left ⟨by omega, hlt2⟩, ite_eq_left ⟨by omega, hlt1⟩]
        omega
      · rw [ite_eq_right (fun hc ↦ hlt2 hc.2)] at hev2; omega
    · rw [ite_eq_right (fun hc ↦ hlt1 hc.2)] at hev1; omega

/-- The $B$-collapse of any type-$B_n$ pre-collapse polarization is Richardson of type $B_n$. -/
theorem isRichardsonTypeB_bCollapse_of_isPolarizationB {n : ℕ} {ν' : (2 * n + 1).Partition}
    {k : ℕ} (h : ν'.IsPolarizationB k) : ν'.bCollapse.IsRichardsonTypeB := by
  have hex : ∃ l ≥ k, (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * l + 1) 0 % 2 = 0 := by
    refine ⟨max k (ν'.bCollapse.parts.sort (· ≥ ·)).length, le_max_left _ _, ?_⟩
    rw [getD_eq_zero_of_le' (by omega)]
  classical
  let l := Nat.find hex
  have hl_spec := Nat.find_spec hex
  have hkl : k ≤ l := hl_spec.1
  have hl_ev : (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * l + 1) 0 % 2 = 0 := hl_spec.2
  have hpair_ge_k : ∀ j ≥ k, (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 =
      (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 % 2 := fun j hj ↦ by
    rw [bCollapse_of_isPolarizationB_getD h (2 * j + 1),
      bCollapse_of_isPolarizationB_getD h (2 * j + 2)]
    have hd1 : 2 * ((2 * j + 1 - 1) / 2) + 1 = 2 * j + 1 := by omega
    have hd2 : 2 * ((2 * j + 1 - 1) / 2) + 2 = 2 * j + 2 := by omega
    have hd1' : 2 * ((2 * j + 2 - 1) / 2) + 1 = 2 * j + 1 := by omega
    have hd2' : 2 * ((2 * j + 2 - 1) / 2) + 2 = 2 * j + 2 := by omega
    rw [hd1, hd2, hd1', hd2', ite_eq_left (by omega : (2 * j + 1) % 2 = 1),
      ite_eq_right (by omega : ¬ (2 * j + 2) % 2 = 1)]
    have hev1 := h.2 (2 * j + 1) (by omega)
    have hev2 := h.2 (2 * j + 2) (by omega)
    by_cases hlt : (ν'.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 <
        (ν'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0
    · rw [ite_eq_left ⟨by omega, hlt⟩, ite_eq_left ⟨by omega, hlt⟩]; omega
    · rw [ite_eq_right (fun hc ↦ hlt hc.2), ite_eq_right (fun hc ↦ hlt hc.2)]; omega
  refine ⟨bCollapse_isEvenPartEvenMult ν', l, ?_, hl_ev,
    fun j hj ↦ hpair_ge_k j (le_trans hkl hj), ?_⟩
  · intro i hi
    by_cases hik : i < 2 * k + 1
    · rw [bCollapse_of_isPolarizationB_getD h i, ite_eq_right (by omega)]; exact h.1 i hik
    · let j := (i - 1) / 2
      have hj_lt : j < l := by omega
      have hjk : k ≤ j := by omega
      have hmin := Nat.find_min hex hj_lt
      have hj_odd : (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 1 := by
        have : ¬ (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 0 := fun h0 ↦
          hmin ⟨hjk, h0⟩
        omega
      have hi_split : i = 2 * j + 1 ∨ i = 2 * j + 2 := by omega
      rcases hi_split with hi_eq | hi_eq
      · rw [hi_eq]; exact hj_odd
      · rw [hi_eq, ← hpair_ge_k j hjk]; exact hj_odd
  · intro j hjl
    rw [bCollapse_of_isPolarizationB_getD h (2 * j),
      bCollapse_of_isPolarizationB_getD h (2 * j + 1)]
    have hd1 : 2 * ((2 * j - 1) / 2) + 1 = 2 * j - 1 := by omega
    have hd2 : 2 * ((2 * j - 1) / 2) + 2 = 2 * j := by omega
    have hd1' : 2 * ((2 * j + 1 - 1) / 2) + 1 = 2 * j + 1 := by omega
    have hd2' : 2 * ((2 * j + 1 - 1) / 2) + 2 = 2 * j + 2 := by omega
    rw [hd1, hd2, hd1', hd2', ite_eq_right (by omega : ¬ (2 * j) % 2 = 1),
      ite_eq_left (by omega : (2 * j + 1) % 2 = 1)]
    intro hodd1 hodd2
    have hev1 := h.2 (2 * j) (by omega)
    have hev2 := h.2 (2 * j + 1) (by omega)
    have hle := getD_sort_anti' ν' (show 2 * j ≤ 2 * j + 1 by omega)
    by_cases hlt1 : (ν'.parts.sort (· ≥ ·)).getD (2 * j) 0 <
        (ν'.parts.sort (· ≥ ·)).getD (2 * j - 1) 0
    · by_cases hlt2 : (ν'.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 <
          (ν'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0
      · rw [ite_eq_left ⟨by omega, hlt2⟩, ite_eq_left ⟨by omega, hlt1⟩]
        omega
      · rw [ite_eq_right (fun hc ↦ hlt2 hc.2)] at hodd2; omega
    · rw [ite_eq_right (fun hc ↦ hlt1 hc.2)] at hodd1; omega

end Nat.Partition
