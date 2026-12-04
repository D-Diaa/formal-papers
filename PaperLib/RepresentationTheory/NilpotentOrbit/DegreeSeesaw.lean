/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.SommersHesselink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Richardson Degree Seesaw, Trivial Canonical Quotient Criterion, and Orbit Dimensions

This module formalizes the additive splitting of Lusztig's canonical quotient rank for Richardson
polarizations (`lusztigQuotientRankC_cCollapse_eq_add_collapseIdx`), the degree seesaw
`2^{|I_1(μ')|} * 2^{|I_0({}^L μ')|} = 2^{q_C((μ')_C)} = 2^{q_B(({}^L μ')_B)}`
(`thm:nilp-sommers-in-hesselink`(3)), the criterion that trivial canonical quotient implies
Richardson (`prop:nilp-trivial-quotient-richardson`), and the Collingwood–McGovern classical
nilpotent orbit dimension formulas (`def:nilp-orbit-dim`).

## Main declarations

- `Nat.Partition.lusztigQuotientRankC_cCollapse_eq_add_collapseIdx`
- `Nat.Partition.degree_seesaw_richardson`
- `Nat.Partition.isRichardsonTypeC_of_lusztigQuotientRankC_eq_zero`
- `Nat.Partition.isRichardsonTypeB_of_lusztigQuotientRankB_eq_zero`
- `Nat.Partition.IsSpecialTypeD`, `Nat.Partition.isSpecialTypeD_def`,
  `Nat.Partition.lusztigResidualD`, `Nat.Partition.lusztigResidualD_def`,
  `Nat.Partition.all_even_of_lusztigResidualD_eq_nil`
- `Nat.Partition.nilpotentOrbitDimB`, `Nat.Partition.nilpotentOrbitDimC`,
  `Nat.Partition.nilpotentOrbitDimD`
-/

public section

namespace Nat.Partition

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
    rw [getD_eq_zero_of_le' (not_lt.mp hge)] at h; omega
  rw [getD_eq_getElem'' hi]
  exact (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)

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
  rw [hEq]
  have hcnt : ∀ l : List ℕ,
      ((Finset.range l.length).filter fun i ↦ l.getD i 0 = a).card = l.count a := by
    intro l; induction l with
    | nil => simp
    | cons x t ih =>
      rw [List.length_cons, List.count_cons, Finset.range_add_one', Finset.filter_insert]
      have hshift :
          ((Finset.range t.length).map ⟨Nat.succ, Nat.succ_injective⟩).filter
            (fun i ↦ (x :: t).getD i 0 = a) =
          ((Finset.range t.length).filter (fun i ↦ t.getD i 0 = a)).map
            ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨⟨k, hk, hky⟩, hget⟩ ↦ ⟨k, ⟨hk, by rw [← hky] at hget; simpa using hget⟩, hky⟩,
          fun ⟨k, ⟨hk, hget⟩, hky⟩ ↦ ⟨⟨k, hk, hky⟩, by rw [← hky]; simpa using hget⟩⟩
      rw [hshift, List.getD_cons_zero]
      by_cases hxa : x = a
      · rw [ite_eq_left hxa, beq_iff_eq.mpr hxa, Finset.card_insert_of_notMem (by simp),
          Finset.card_map, ih]; simp
      · rw [ite_eq_right hxa, beq_eq_false_iff_ne.mpr hxa, Finset.card_map, ih]; simp
  rw [hcnt l]
  simpa only [l, Multiset.coe_count] using
    congrArg (Multiset.count a) (Multiset.sort_eq μ.parts (· ≥ ·))

private lemma list_ofFn_getD_eq {l : List ℕ} {M : ℕ} (hM : l.length ≤ M) :
    (List.ofFn fun i : Fin M ↦ l.getD i 0) = l ++ List.replicate (M - l.length) 0 := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_append]
    by_cases hi : i < l.length
    · rw [dite_eq_left hi, getD_eq_getElem'' hi]
    · rw [dite_eq_right hi, getD_eq_zero_of_le' (not_lt.mp hi), List.getElem_replicate]

/-! ### 1. Quotient-Rank Splitting and Degree Seesaw (`thm:nilp-sommers-in-hesselink`(3)) -/

/-- **Quotient-rank splitting (`thm:nilp-sommers-in-hesselink`(3))**:
for every type-$C_n$ pre-collapse polarization partition `μ'` at dividing index `2 * k`,
the Lusztig canonical quotient rank splits additively as the sum of the collapse counts on the
two Langlands dual sides:
`q_C((μ')_C) = |I_1(μ')| + |I_0({}^L μ')|`. -/
theorem lusztigQuotientRankC_cCollapse_eq_add_collapseIdx {n : ℕ} {μ' : (2 * n).Partition}
    {k : ℕ} (hpol : μ'.IsPolarizationC k) :
    (μ'.cCollapse (even_two_mul n)).lusztigQuotientRankC =
      (collapseIdxC μ' k).card + (collapseIdxB (dualPolarizationC μ' k) k).card := by
  classical
  set l := μ'.parts.sort (· ≥ ·)
  set μ := μ'.cCollapse (even_two_mul n)
  have hanti : ∀ {a b}, a ≤ b → l.getD b 0 ≤ l.getD a 0 := fun hab ↦ getD_sort_anti' μ' hab
  set R := max l.length (2 * k) + 1
  set M := 2 * R + 1
  have hlen_le : (μ.parts.sort (· ≥ ·)).length ≤ M := by
    have : (μ.parts.sort (· ≥ ·)).length ≤ l.length := by
      by_contra hlt
      have hpos : 0 < (μ.parts.sort (· ≥ ·)).getD l.length 0 := by
        rw [getD_eq_getElem'' (by omega)]
        exact μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem (by omega)))
      rw [cCollapse_of_isPolarizationC_getD hpol l.length,
        ite_eq_right (by
          have hk_le : 2 * k ≤ l.length := by
            by_contra hlt'; have := hpol.1 l.length (by omega)
            rw [getD_eq_zero_of_le' le_rfl] at this; omega
          omega),
        getD_eq_zero_of_le' le_rfl] at hpos
      omega
    omega
  set d := fun i : ℕ ↦ (μ.parts.sort (· ≥ ·)).getD i 0
  have hres_pad : μ.lusztigResidualC.length =
      (lusztigResidualList 1 (List.ofFn fun i : Fin M ↦ d i)).length := by
    rw [lusztigResidualC_def]
    set lp := padOddLength (μ.parts.sort (· ≥ ·))
    have hlp_odd : lp.length % 2 = 1 := padOddLength_length_odd _
    have hlp_le : lp.length ≤ M := by
      simp only [lp, padOddLength_def]; split_ifs
      · rw [List.length_append, List.length_singleton]; omega
      · exact hlen_le
    have hof_eq : (List.ofFn fun i : Fin M ↦ d i) = lp ++ List.replicate (M - lp.length) 0 := by
      rw [list_ofFn_getD_eq hlen_le]
      simp only [lp, padOddLength_def]; split_ifs with hlen
      · rw [List.length_append, List.length_singleton, List.append_assoc]
        congr 1
        rw [show M - (μ.parts.sort (· ≥ ·)).length =
            (M - ((μ.parts.sort (· ≥ ·)).length + 1)) + 1 by omega, List.replicate_succ]
        rfl
      · rfl
    rw [hof_eq, show M - lp.length = 2 * ((M - lp.length) / 2) by omega]
    have hrec : ∀ t : ℕ, (lusztigResidualList 1 (lp ++ List.replicate (2 * t) 0)).length =
        (lusztigResidualList 1 lp).length := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        have hstep : lp ++ List.replicate (2 * (t + 1)) 0 =
            (lp ++ List.replicate (2 * t) 0) ++ [0, 0] := by
          rw [show 2 * (t + 1) = 2 * t + 2 by omega, List.replicate_add, List.append_assoc]; rfl
        rw [hstep]
        set xs := lp ++ List.replicate (2 * t) 0
        have hxs_odd : xs.length % 2 = 1 := by simp [xs, hlp_odd]
        suffices ∀ (q : ℕ) (ys : List ℕ), (ys.length + q) % 2 = 0 →
            (lusztigResidualList q (ys ++ [0, 0])).length = (lusztigResidualList q ys).length by
          rw [this 1 xs (by omega)]; exact ih
        intro q ys
        induction hn' : ys.length using Nat.strong_induction_on generalizing q ys with
        | ind len ihy =>
          intro hpar
          match ys with
          | [] =>
            have hq0 : q % 2 = 0 := by rw [List.length_nil] at hn'; subst hn'; omega
            simp only [List.nil_append, lusztigResidualList_nil, lusztigResidualList_cons_cons]
            rw [ite_eq_left ⟨trivial, by omega⟩]
          | [a] =>
            have hq1 : q % 2 = 1 := by rw [List.length_singleton] at hn'; subst hn'; omega
            simp only [List.cons_append, List.nil_append, lusztigResidualList_singleton,
              lusztigResidualList_cons_cons]
            by_cases ha : a = 0 ∧ a % 2 = q % 2
            · omega
            · rw [ite_eq_right ha, List.length_cons, ite_eq_left ⟨trivial, by omega⟩]; rfl
          | a :: b :: rest =>
            have hlen2 : rest.length + 2 = len := by simpa only [List.length_cons] using hn'
            simp only [List.cons_append, lusztigResidualList_cons_cons]
            by_cases hab : a = b ∧ a % 2 = q % 2
            · rw [ite_eq_left hab, ite_eq_left hab]
              exact ihy rest.length (by omega) q rest rfl (by omega)
            · rw [ite_eq_right hab, ite_eq_right hab, List.length_cons, List.length_cons]
              congr 1
              exact ihy (b :: rest).length (by simp only [List.length_cons]; omega)
                (1 - q % 2) (b :: rest) rfl (by simp only [List.length_cons]; omega)
    exact (hrec ((M - lp.length) / 2)).symm
  have hsuf_len : ∀ j, k ≤ j → j ≤ R →
      (lusztigResidualList 0 (List.ofFn fun t : Fin (M - (2 * j + 1)) ↦ d (2 * j + 1 + t))).length =
        2 * ((collapseIdxB (dualPolarizationC μ' k) k).filter (j ≤ ·)).card := by
    intro j hkj hjR
    induction t_rec : R - j generalizing j with
    | zero =>
      have hj_eq : j = R := by omega
      subst hj_eq
      have h0 : M - (2 * R + 1) = 0 := by omega
      simp only [h0, List.ofFn_zero, lusztigResidualList_nil, List.length_nil]
      symm
      rw [Nat.mul_eq_zero]
      right
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hRx
      rw [mem_collapseIdxB] at hx
      have hd_zero_b : ((dualPolarizationC μ' k).parts.sort (· ≥ ·)).getD (2 * x + 1) 0 = 0 := by
        rw [dualPolarizationC_getD hpol, ite_eq_right (by omega)]
        exact getD_eq_zero_of_le' (show l.length ≤ 2 * x + 1 by omega)
      omega
    | succ tr ih =>
      have hj_lt : j < R := by omega
      have hof : (List.ofFn fun t : Fin (M - (2 * j + 1)) ↦ d (2 * j + 1 + t)) =
          d (2 * j + 1) :: d (2 * j + 2) ::
            (List.ofFn fun t : Fin (M - (2 * (j + 1) + 1)) ↦ d (2 * (j + 1) + 1 + t)) := by
        apply List.ext_getElem (by simp; omega)
        intro i hi _
        rcases i with _ | _ | i'
        · simp
        · simp
        · simp only [List.getElem_cons_succ, List.getElem_ofFn]; congr 1; omega
      rw [hof, lusztigResidualList_cons_cons]
      have hd1_eq : d (2 * j + 1) = l.getD (2 * j + 1) 0 := by
        dsimp only [d]
        rw [cCollapse_of_isPolarizationC_getD hpol (2 * j + 1), ite_eq_right (by omega)]
      have hd2_eq : d (2 * j + 2) = l.getD (2 * j + 2) 0 := by
        dsimp only [d]
        rw [cCollapse_of_isPolarizationC_getD hpol (2 * j + 2), ite_eq_right (by omega)]
      have hev1 : d (2 * j + 1) % 2 = 0 := by rw [hd1_eq]; exact hpol.2 (2 * j + 1) (by omega)
      have hev2 : d (2 * j + 2) % 2 = 0 := by rw [hd2_eq]; exact hpol.2 (2 * j + 2) (by omega)
      have hdual1 : ((dualPolarizationC μ' k).parts.sort (· ≥ ·)).getD (2 * j + 1) 0 =
          l.getD (2 * j + 1) 0 := by rw [dualPolarizationC_getD hpol, ite_eq_right (by omega)]
      have hdual2 : ((dualPolarizationC μ' k).parts.sort (· ≥ ·)).getD (2 * j + 2) 0 =
          l.getD (2 * j + 2) 0 := by rw [dualPolarizationC_getD hpol, ite_eq_right (by omega)]
      have hih := ih (j + 1) (by omega) (by omega) (by omega)
      have hfilt : (collapseIdxB (dualPolarizationC μ' k) k).filter (j ≤ ·) =
          if j ∈ collapseIdxB (dualPolarizationC μ' k) k then
            insert j ((collapseIdxB (dualPolarizationC μ' k) k).filter (j + 1 ≤ ·))
          else (collapseIdxB (dualPolarizationC μ' k) k).filter (j + 1 ≤ ·) := by
        ext x; split_ifs with hm
        · simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hjx⟩ ↦ by
              rcases eq_or_lt_of_le hjx with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr ⟨hx, hlt⟩,
            by rintro (rfl | ⟨hx, hjx⟩)
               · exact ⟨hm, le_rfl⟩
               · exact ⟨hx, by omega⟩⟩
        · simp only [Finset.mem_filter]
          exact ⟨fun ⟨hx, hjx⟩ ↦ ⟨hx, by have hne : x ≠ j := fun hxj ↦ hm (hxj ▸ hx); omega⟩,
            fun ⟨hx, hjx⟩ ↦ ⟨hx, by omega⟩⟩
      by_cases hlt : l.getD (2 * j + 2) 0 < l.getD (2 * j + 1) 0
      · have hj_mem : j ∈ collapseIdxB (dualPolarizationC μ' k) k :=
          mem_collapseIdxB.mpr ⟨hkj, by rw [hdual1, hdual2]; exact hlt⟩
        rw [hfilt, ite_eq_left hj_mem, Finset.card_insert_of_notMem (by simp)]
        rw [ite_eq_right (fun hc ↦ by omega), List.length_cons]
        set tail := List.ofFn fun t : Fin (M - (2 * (j + 1) + 1)) ↦ d (2 * (j + 1) + 1 + t)
        have hstep2 : (lusztigResidualList 1 (d (2 * j + 2) :: tail)).length =
            1 + (lusztigResidualList 0 tail).length := by
          cases htail : tail with
          | nil => simp [lusztigResidualList_singleton, lusztigResidualList_nil]
          | cons a rest =>
            rw [lusztigResidualList_cons_cons, ite_eq_right (fun hc ↦ by omega), List.length_cons]
            exact add_comm _ 1
        change (lusztigResidualList 1 (d (2 * j + 2) :: tail)).length + 1 = _
        rw [hstep2, hih]; omega
      · have hj_nmem : j ∉ collapseIdxB (dualPolarizationC μ' k) k := by
          rw [mem_collapseIdxB, hdual1, hdual2]; exact fun h' ↦ hlt h'.2
        rw [hfilt, ite_eq_right hj_nmem]
        have heq_d : d (2 * j + 1) = d (2 * j + 2) := by
          have := hanti (show 2 * j + 1 ≤ 2 * j + 2 by omega); omega
        rw [ite_eq_left ⟨heq_d, hev1⟩, hih]
  have hk_len : (lusztigResidualList 1 (List.ofFn fun t : Fin (M - 2 * k) ↦ d (2 * k + t))).length =
      1 + 2 * (collapseIdxB (dualPolarizationC μ' k) k).card := by
    have hof : (List.ofFn fun t : Fin (M - 2 * k) ↦ d (2 * k + t)) =
        d (2 * k) :: (List.ofFn fun t : Fin (M - (2 * k + 1)) ↦ d (2 * k + 1 + t)) := by
      apply List.ext_getElem (by simp; omega)
      intro i hi _
      rcases i with _ | i'
      · simp
      · simp only [List.getElem_cons_succ, List.getElem_ofFn]; congr 1; omega
    have hev_k : d (2 * k) % 2 = 0 := by
      dsimp only [d]; rw [cCollapse_of_isPolarizationC_getD hpol (2 * k), ite_eq_right (by omega)]
      exact hpol.2 (2 * k) le_rfl
    rw [hof]
    set tail := List.ofFn fun t : Fin (M - (2 * k + 1)) ↦ d (2 * k + 1 + t)
    have hstep : (lusztigResidualList 1 (d (2 * k) :: tail)).length =
        1 + (lusztigResidualList 0 tail).length := by
      cases htail : tail with
      | nil => simp [lusztigResidualList_singleton, lusztigResidualList_nil]
      | cons a rest =>
        rw [lusztigResidualList_cons_cons, ite_eq_right (fun hc ↦ by omega), List.length_cons]
        exact add_comm _ 1
    rw [hstep, hsuf_len k le_rfl (by omega)]
    have hfilt_all : (collapseIdxB (dualPolarizationC μ' k) k).filter (k ≤ ·) =
        collapseIdxB (dualPolarizationC μ' k) k := by
      rw [Finset.filter_eq_self]; intro x hx; exact (mem_collapseIdxB.mp hx).1
    rw [hfilt_all]
  have hpre_len : ∀ j ≤ k,
      (lusztigResidualList 1 (List.ofFn fun t : Fin (M - 2 * j) ↦ d (2 * j + t))).length =
        2 * ((collapseIdxC μ' k).filter (j ≤ ·)).card +
          1 + 2 * (collapseIdxB (dualPolarizationC μ' k) k).card := by
    intro j hj
    induction t_rec : k - j generalizing j with
    | zero =>
      have hj_eq : j = k := by omega
      rw [hj_eq]
      have hfilt_empty : (collapseIdxC μ' k).filter (k ≤ ·) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro x hx; rw [mem_collapseIdxC] at hx; omega
      rw [hfilt_empty, Finset.card_empty, Nat.mul_zero, zero_add, hk_len]
    | succ tr ih =>
      have hj_lt : j < k := by omega
      have hof : (List.ofFn fun t : Fin (M - 2 * j) ↦ d (2 * j + t)) =
          d (2 * j) :: d (2 * j + 1) ::
            (List.ofFn fun t : Fin (M - 2 * (j + 1)) ↦ d (2 * (j + 1) + t)) := by
        apply List.ext_getElem (by simp; omega)
        intro i hi _
        rcases i with _ | _ | i'
        · simp
        · simp
        · simp only [List.getElem_cons_succ, List.getElem_ofFn]; congr 1; omega
      rw [hof, lusztigResidualList_cons_cons]
      have hodd0 : l.getD (2 * j) 0 % 2 = 1 := hpol.1 (2 * j) (by omega)
      have hodd1 : l.getD (2 * j + 1) 0 % 2 = 1 := hpol.1 (2 * j + 1) (by omega)
      have hih := ih (j + 1) (by omega) (by omega)
      have hfilt : (collapseIdxC μ' k).filter (j ≤ ·) =
          if j ∈ collapseIdxC μ' k then
            insert j ((collapseIdxC μ' k).filter (j + 1 ≤ ·))
          else (collapseIdxC μ' k).filter (j + 1 ≤ ·) := by
        ext x; split_ifs with hm
        · simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hjx⟩ ↦ by
              rcases eq_or_lt_of_le hjx with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr ⟨hx, hlt⟩,
            by rintro (rfl | ⟨hx, hjx⟩)
               · exact ⟨hm, le_rfl⟩
               · exact ⟨hx, by omega⟩⟩
        · simp only [Finset.mem_filter]
          exact ⟨fun ⟨hx, hjx⟩ ↦ ⟨hx, by have hne : x ≠ j := fun hxj ↦ hm (hxj ▸ hx); omega⟩,
            fun ⟨hx, hjx⟩ ↦ ⟨hx, by omega⟩⟩
      by_cases hlt : l.getD (2 * j + 1) 0 < l.getD (2 * j) 0
      · have hj_mem : j ∈ collapseIdxC μ' k := mem_collapseIdxC.mpr ⟨hj_lt, hlt⟩
        rw [hfilt, ite_eq_left hj_mem, Finset.card_insert_of_notMem (by simp)]
        have hd0 : d (2 * j) = l.getD (2 * j) 0 - 1 := by
          dsimp only [d]; rw [cCollapse_of_isPolarizationC_getD hpol (2 * j),
            show 2 * (2 * j / 2) = 2 * j by omega, ite_eq_left ⟨by omega, hlt⟩,
            ite_eq_left (by omega : (2 * j) % 2 = 0)]
        have hd1 : d (2 * j + 1) = l.getD (2 * j + 1) 0 + 1 := by
          dsimp only [d]; rw [cCollapse_of_isPolarizationC_getD hpol (2 * j + 1),
            show 2 * ((2 * j + 1) / 2) = 2 * j by omega, ite_eq_left ⟨by omega, hlt⟩,
            ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0)]
        have hev0 : d (2 * j) % 2 = 0 := by omega
        have hev1 : d (2 * j + 1) % 2 = 0 := by omega
        rw [ite_eq_right (fun hc ↦ by omega), List.length_cons]
        set tail := List.ofFn fun t : Fin (M - 2 * (j + 1)) ↦ d (2 * (j + 1) + t)
        have hstep2 : (lusztigResidualList 0 (d (2 * j + 1) :: tail)).length =
            1 + (lusztigResidualList 1 tail).length := by
          cases htail : tail with
          | nil => simp [lusztigResidualList_singleton, lusztigResidualList_nil]
          | cons a rest =>
            have ha_lt : a < d (2 * j + 1) := by
              have h0_eq : a = d (2 * (j + 1)) := by
                have := congrArg (·.getD 0 0) htail
                simp only [tail, List.getD_cons_zero] at this
                rw [← this, getD_eq_getElem'' (by simp; omega), List.getElem_ofFn]; congr 1
              have h22 : d (2 * (j + 1)) ≤ l.getD (2 * (j + 1)) 0 := by
                dsimp only [d]; rw [cCollapse_of_isPolarizationC_getD hpol (2 * (j + 1)),
                  ite_eq_left (by omega : (2 * (j + 1)) % 2 = 0)]
                split_ifs
                · exact Nat.sub_le _ 1
                · exact le_rfl
              have hmono : l.getD (2 * (j + 1)) 0 ≤ l.getD (2 * j + 1) 0 :=
                hanti (by omega)
              omega
            rw [lusztigResidualList_cons_cons, ite_eq_right (fun hc ↦ by omega), List.length_cons]
            exact add_comm _ 1
        change (lusztigResidualList 0 (d (2 * j + 1) :: tail)).length + 1 = _
        rw [hstep2, hih]; omega
      · have hj_nmem : j ∉ collapseIdxC μ' k := fun h' ↦ hlt (mem_collapseIdxC.mp h').2
        rw [hfilt, ite_eq_right hj_nmem]
        have hle := hanti (show 2 * j ≤ 2 * j + 1 by omega)
        have hd0 : d (2 * j) = l.getD (2 * j) 0 := by
          dsimp only [d]; rw [cCollapse_of_isPolarizationC_getD hpol (2 * j),
            show 2 * (2 * j / 2) = 2 * j by omega, ite_eq_right (fun hc ↦ hlt hc.2)]
        have hd1 : d (2 * j + 1) = l.getD (2 * j + 1) 0 := by
          dsimp only [d]; rw [cCollapse_of_isPolarizationC_getD hpol (2 * j + 1),
            show 2 * ((2 * j + 1) / 2) = 2 * j by omega, ite_eq_right (fun hc ↦ hlt hc.2)]
        have heq_d : d (2 * j) = d (2 * j + 1) := by omega
        have hodd_d : d (2 * j) % 2 = 1 := by omega
        rw [ite_eq_left ⟨heq_d, hodd_d⟩, hih]
  have h0 := hpre_len 0 (Nat.zero_le k)
  have hfilt0 : (collapseIdxC μ' k).filter (0 ≤ ·) = collapseIdxC μ' k := by
    rw [Finset.filter_eq_self]; intro _ _; exact Nat.zero_le _
  rw [hfilt0] at h0
  have hfn_eq : (List.ofFn fun i : Fin M ↦ d i) =
      List.ofFn fun t : Fin (M - 2 * 0) ↦ d (2 * 0 + t) := by
    apply List.ext_getElem (by simp)
    intro i hi h2; simp only [List.getElem_ofFn]; congr 1; omega
  rw [lusztigQuotientRankC_def, hres_pad, hfn_eq, h0]
  omega

/-- **Degree seesaw (`thm:nilp-sommers-in-hesselink`(3))**:
for every type-$C_n$ pre-collapse polarization partition `μ'` at dividing index `2 * k`,
`2^{|I_1(μ')|} * 2^{|I_0({}^L μ')|} = 2^{q_C((μ')_C)} = 2^{q_B(({}^L μ')_B)}`. -/
theorem degree_seesaw_richardson {n : ℕ} {μ' : (2 * n).Partition} {k : ℕ}
    (hpol : μ'.IsPolarizationC k) :
    2 ^ (collapseIdxC μ' k).card * 2 ^ (collapseIdxB (dualPolarizationC μ' k) k).card =
        2 ^ (μ'.cCollapse (even_two_mul n)).lusztigQuotientRankC ∧
      2 ^ (μ'.cCollapse (even_two_mul n)).lusztigQuotientRankC =
        2 ^ (dualPolarizationC μ' k).bCollapse.lusztigQuotientRankB := by
  have hq := lusztigQuotientRankC_cCollapse_eq_add_collapseIdx hpol
  have hsp : (μ'.cCollapse (even_two_mul n)).IsSpecialTypeC :=
    (isRichardsonTypeC_cCollapse_of_isPolarizationC hpol).isSpecialTypeC
  have hS := lusztigQuotientRankB_springerDual hsp
  rw [springerDual_cCollapse_of_isPolarizationC hpol] at hS
  refine ⟨?_, ?_⟩
  · rw [hq, pow_add]
  · rw [hS]

/-! ### 2. Trivial Quotient Implies Richardson (`prop:nilp-trivial-quotient-richardson`) -/

/-- A special type-$C_n$ partition with trivial canonical quotient (`q_C = 0`) is Richardson
(`prop:nilp-trivial-quotient-richardson`(2)). -/
theorem isRichardsonTypeC_of_lusztigQuotientRankC_eq_zero {n : ℕ} {μ : (2 * n).Partition}
    (hsp : μ.IsSpecialTypeC) (hq : μ.lusztigQuotientRankC = 0) :
    μ.IsRichardsonTypeC := by
  classical
  have hform := lusztigQuotientRankC_eq_interval_card μ hsp
  rw [hq] at hform
  have hSodd_lt2 : μ.evenPartsOddMult.card < 2 := by omega
  have hSeven_empty : (μ.evenPartsEvenMult.filter
      fun e ↦ Even (μ.evenPartsOddMult.filter (e < ·)).card) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  set l := μ.parts.sort (· ≥ ·)
  obtain ⟨_, hodd_mult, hpair⟩ := (isSpecialTypeC_iff_pairedParity μ).mp hsp
  have hanti : ∀ {a b}, a ≤ b → l.getD b 0 ≤ l.getD a 0 := fun hab ↦ getD_sort_anti' μ hab
  have hcard_01 : μ.evenPartsOddMult.card = 0 ∨ μ.evenPartsOddMult.card = 1 := by omega
  rcases hcard_01 with hcard0 | hcard1
  · rw [Finset.card_eq_zero] at hcard0
    have hno_even : ∀ a ∈ μ.parts, ¬ Even a := by
      intro a ha hae
      rcases Nat.even_or_odd (μ.parts.count a) with hce | hco
      · have hmem : a ∈ μ.evenPartsEvenMult.filter
            fun e ↦ Even (μ.evenPartsOddMult.filter (e < ·)).card := by
          rw [Finset.mem_filter]
          refine ⟨(mem_evenPartsEvenMult μ).mpr ⟨ha, hae, hce⟩, ?_⟩
          rw [hcard0, Finset.filter_empty, Finset.card_empty]; exact Even.zero
        rw [hSeven_empty] at hmem; exact Finset.notMem_empty _ hmem
      · have hmem : a ∈ μ.evenPartsOddMult := (mem_evenPartsOddMult μ).mpr ⟨ha, hae, hco⟩
        rw [hcard0] at hmem; exact Finset.notMem_empty _ hmem
    have hlen_even : l.length % 2 = 0 := by
      have hne_odd : ∀ i < l.length, l.getD i 0 % 2 = 1 := fun i hi ↦ by
        by_contra h
        exact hno_even _ ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi))
          (Nat.even_iff.mpr (by rw [← getD_eq_getElem'' hi]; omega))
      by_contra hodd
      have hp := hpair (l.length / 2)
      have h1 : l.getD (2 * (l.length / 2)) 0 % 2 = 1 := hne_odd _ (by omega)
      have h2 : l.getD (2 * (l.length / 2) + 1) 0 = 0 := getD_eq_zero_of_le' (by omega)
      change l.getD (2 * (l.length / 2)) 0 % 2 = l.getD (2 * (l.length / 2) + 1) 0 % 2 at hp
      omega
    refine ⟨hodd_mult, l.length / 2, fun i hi ↦ ?_, fun j _ ↦ hpair j, fun j hj h1' _ ↦ ?_⟩
    · have h0 : l.getD i 0 = 0 := getD_eq_zero_of_le' (by omega)
      change l.getD i 0 % 2 = 0; rw [h0]
    · have hlt : 2 * j + 1 < l.length := by omega
      exfalso; exact hno_even _ ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlt))
        (Nat.even_iff.mpr (by rwa [← getD_eq_getElem'' hlt]))
  · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hcard1
    have he₀_mem : e₀ ∈ μ.evenPartsOddMult := by rw [he₀]; exact Finset.mem_singleton_self _
    have he₀_parts := ((mem_evenPartsOddMult μ).mp he₀_mem).1
    have he₀_ev := ((mem_evenPartsOddMult μ).mp he₀_mem).2.1
    have he₀_odd := ((mem_evenPartsOddMult μ).mp he₀_mem).2.2
    have hSeven_lt : ∀ e ∈ μ.evenPartsEvenMult, e < e₀ := by
      intro e he
      by_contra hge
      have hmem : e ∈ μ.evenPartsEvenMult.filter
          fun e ↦ Even (μ.evenPartsOddMult.filter (e < ·)).card := by
        rw [Finset.mem_filter]; refine ⟨he, ?_⟩
        rw [he₀, Finset.filter_singleton, ite_eq_right (by omega : ¬ e < e₀), Finset.card_empty]
        exact Even.zero
      rw [hSeven_empty] at hmem; exact Finset.notMem_empty _ hmem
    have hev_le_e₀ : ∀ a ∈ μ.parts, Even a → a ≤ e₀ := fun a ha hae ↦ by
      rcases Nat.even_or_odd (μ.parts.count a) with hce | hco
      · exact le_of_lt (hSeven_lt a ((mem_evenPartsEvenMult μ).mpr ⟨ha, hae, hce⟩))
      · have hm : a ∈ μ.evenPartsOddMult := (mem_evenPartsOddMult μ).mpr ⟨ha, hae, hco⟩
        rw [he₀, Finset.mem_singleton] at hm; exact le_of_eq hm
    have hex : ∃ i, l.getD i 0 ≤ e₀ := ⟨l.length, by rw [getD_eq_zero_of_le' le_rfl]; omega⟩
    let i₀ := Nat.find hex
    have hi₀_le : l.getD i₀ 0 ≤ e₀ := Nat.find_spec hex
    have hi₀_gt : ∀ t < i₀, e₀ < l.getD t 0 := fun t ht ↦ not_le.mp (Nat.find_min hex ht)
    have hprefix_odd : ∀ t < i₀, l.getD t 0 % 2 = 1 := fun t ht ↦ by
      have hgt := hi₀_gt t ht
      have hpos : 0 < l.getD t 0 := by omega
      have hmem : l.getD t 0 ∈ μ.parts := mem_parts_of_getD_pos' μ hpos
      by_contra hne
      have := hev_le_e₀ _ hmem (Nat.even_iff.mpr (by omega)); omega
    have hi₀_even : i₀ % 2 = 0 := by
      have htot : i₀ = ∑ v ∈ μ.parts.toFinset.filter (fun v ↦ e₀ < v), μ.parts.count v := by
        have h1 : i₀ = (Finset.range i₀).card := (Finset.card_range i₀).symm
        rw [h1, Finset.card_eq_sum_card_fiberwise (f := fun t ↦ l.getD t 0)
          (t := (Finset.range i₀).image fun t ↦ l.getD t 0)
          (fun t ht ↦ Finset.mem_image_of_mem _ ht)]
        have him : (Finset.range i₀).image (fun t ↦ l.getD t 0) =
            μ.parts.toFinset.filter (fun v ↦ e₀ < v) := by
          ext v
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Multiset.mem_toFinset]
          constructor
          · rintro ⟨t, ht, rfl⟩
            have hgt := hi₀_gt t ht
            exact ⟨mem_parts_of_getD_pos' μ (show 0 < l.getD t 0 by omega), hgt⟩
          · rintro ⟨hmem, hgt⟩
            obtain ⟨t, ht, heq⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hmem)
            have ht_get : l.getD t 0 = v := by rw [getD_eq_getElem'' ht, heq]
            have hti₀ : t < i₀ := by by_contra hge; have := hanti (not_lt.mp hge); omega
            exact ⟨t, hti₀, ht_get⟩
        rw [him]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hgt := (Finset.mem_filter.mp hv).2
        rw [← count_eq_card_filter_getD' μ (by omega) (le_max_left l.length i₀)]
        congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨ht, heq⟩; exact ⟨lt_of_lt_of_le ht (le_max_right _ _), heq⟩
        · rintro ⟨_, heq⟩
          have heq' : l.getD t 0 = v := heq
          have hti₀ : t < i₀ := by by_contra hge; have := hanti (not_lt.mp hge); omega
          exact ⟨hti₀, heq⟩
      rw [htot]
      have hev_sum : Even (∑ v ∈ μ.parts.toFinset.filter (fun v ↦ e₀ < v), μ.parts.count v) := by
        refine Finset.sum_induction _ (fun x ↦ Even x) (fun _ _ ha hb ↦ ha.add hb) Even.zero
          fun v hv ↦ ?_
        have hmem := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hv).1
        have hgt := (Finset.mem_filter.mp hv).2
        have hv_odd : Odd v := by
          by_contra hnot
          have := hev_le_e₀ v hmem (Nat.not_odd_iff_even.mp hnot); omega
        exact hodd_mult v hv_odd
      exact Nat.even_iff.mp hev_sum
    have hi₀_eq : l.getD i₀ 0 = e₀ := by
      obtain ⟨j, hj, heq⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr he₀_parts)
      have hj_get : l.getD j 0 = e₀ := by rw [getD_eq_getElem'' hj, heq]
      have hij : i₀ ≤ j := by by_contra hlt; have := hi₀_gt j (not_le.mp hlt); omega
      exact le_antisymm hi₀_le (hj_get ▸ hanti hij)
    have hno_odd_below : ∀ i ≥ i₀, l.getD i 0 % 2 = 0 := by
      by_contra hnot; push Not at hnot
      have hex_odd : ∃ i, i₀ ≤ i ∧ l.getD i 0 % 2 = 1 := by
        obtain ⟨i, hi, hne⟩ := hnot; exact ⟨i, hi, by omega⟩
      let j₀ := Nat.find hex_odd
      have hj₀_spec := Nat.find_spec hex_odd
      have hj₀_le : i₀ ≤ j₀ := hj₀_spec.1
      have hj₀_odd : l.getD j₀ 0 % 2 = 1 := hj₀_spec.2
      have hj₀_ev_prev : ∀ t, i₀ ≤ t → t < j₀ → l.getD t 0 % 2 = 0 := fun t ht1 ht2 ↦ by
        by_contra hne; exact Nat.find_min hex_odd ht2 ⟨ht1, by omega⟩
      have hj₀_count : j₀ - i₀ =
          ∑ w ∈ μ.parts.toFinset.filter (fun w ↦ l.getD j₀ 0 < w ∧ w ≤ e₀), μ.parts.count w := by
        have hcard_ico : j₀ - i₀ = (Finset.Ico i₀ j₀).card := (Nat.card_Ico i₀ j₀).symm
        rw [hcard_ico, Finset.card_eq_sum_card_fiberwise (f := fun t ↦ l.getD t 0)
          (t := (Finset.Ico i₀ j₀).image fun t ↦ l.getD t 0)
          (fun t ht ↦ Finset.mem_image_of_mem _ ht)]
        have him : (Finset.Ico i₀ j₀).image (fun t ↦ l.getD t 0) =
            μ.parts.toFinset.filter (fun w ↦ l.getD j₀ 0 < w ∧ w ≤ e₀) := by
          ext w
          simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_filter, Multiset.mem_toFinset]
          constructor
          · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
            have hw_gt : l.getD j₀ 0 < l.getD t 0 := by
              have := hanti (le_of_lt ht2); have := hj₀_ev_prev t ht1 ht2; omega
            have hpos : 0 < l.getD t 0 := by omega
            exact ⟨mem_parts_of_getD_pos' μ hpos, hw_gt, le_trans (hanti ht1) hi₀_le⟩
          · rintro ⟨hmem, hw1, hw2⟩
            obtain ⟨t, ht, heq⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hmem)
            have ht_get : l.getD t 0 = w := by rw [getD_eq_getElem'' ht, heq]
            have ht1 : i₀ ≤ t := by by_contra hlt; have := hi₀_gt t (not_le.mp hlt); omega
            have ht2 : t < j₀ := by by_contra hge; have := hanti (not_lt.mp hge); omega
            exact ⟨t, ⟨ht1, ht2⟩, ht_get⟩
        rw [him]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hw1 := (Finset.mem_filter.mp hw).2.1
        have hw2 := (Finset.mem_filter.mp hw).2.2
        rw [← count_eq_card_filter_getD' μ (by omega) (le_max_left l.length j₀)]
        congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨_, ht2⟩, rfl⟩; exact ⟨lt_of_lt_of_le ht2 (le_max_right _ _), rfl⟩
        · rintro ⟨_, heq⟩
          have heq' : l.getD t 0 = w := heq
          have ht1 : i₀ ≤ t := by by_contra hlt; have := hi₀_gt t (not_le.mp hlt); omega
          have ht2 : t < j₀ := by by_contra hge; have := hanti (not_lt.mp hge); omega
          exact ⟨⟨ht1, ht2⟩, heq⟩
      have he₀_sub : e₀ ∈ μ.parts.toFinset.filter (fun w ↦ l.getD j₀ 0 < w ∧ w ≤ e₀) := by
        simp only [Finset.mem_filter, Multiset.mem_toFinset]
        refine ⟨he₀_parts, ?_, le_rfl⟩
        have hlt_j : l.getD j₀ 0 ≤ e₀ := le_trans (hanti hj₀_le) hi₀_le
        have := Nat.even_iff.mp he₀_ev; omega
      have hsum_ico_odd : Odd (j₀ - i₀) := by
        have hsum_eq : j₀ - i₀ = μ.parts.count e₀ +
            ∑ w ∈ (μ.parts.toFinset.filter (fun w ↦ l.getD j₀ 0 < w ∧ w ≤ e₀)).erase e₀,
              μ.parts.count w := by
          rw [hj₀_count]; exact (Finset.add_sum_erase _ _ he₀_sub).symm
        have hev_rest : Even (∑ w ∈ (μ.parts.toFinset.filter
            (fun w ↦ l.getD j₀ 0 < w ∧ w ≤ e₀)).erase e₀, μ.parts.count w) := by
          refine Finset.sum_induction _ (fun x ↦ Even x) (fun _ _ ha hb ↦ ha.add hb) Even.zero
            fun w hw ↦ ?_
          have hne := Finset.ne_of_mem_erase hw
          have hmem_f := Finset.mem_of_mem_erase hw
          have hw_mem := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hmem_f).1
          have hw1 := (Finset.mem_filter.mp hmem_f).2.1
          have hw2 := (Finset.mem_filter.mp hmem_f).2.2
          obtain ⟨t, ht, heq⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hw_mem)
          have ht_get : l.getD t 0 = w := by rw [getD_eq_getElem'' ht, heq]
          have ht1 : i₀ ≤ t := by by_contra hlt; have := hi₀_gt t (not_le.mp hlt); omega
          have ht2 : t < j₀ := by by_contra hge; have := hanti (not_lt.mp hge); omega
          have hw_ev : Even w := Nat.even_iff.mpr (ht_get ▸ hj₀_ev_prev t ht1 ht2)
          by_contra hnot'
          have hw_odd_mult : w ∈ μ.evenPartsOddMult :=
            (mem_evenPartsOddMult μ).mpr ⟨hw_mem, hw_ev, Nat.not_even_iff_odd.mp hnot'⟩
          rw [he₀, Finset.mem_singleton] at hw_odd_mult
          exact hne hw_odd_mult
        rw [hsum_eq]
        obtain ⟨a, ha⟩ := he₀_odd; obtain ⟨b, hb⟩ := hev_rest; exact ⟨a + b, by omega⟩
      have hj₀_is_odd : j₀ % 2 = 1 := by obtain ⟨a, ha⟩ := hsum_ico_odd; omega
      have hp : l.getD (2 * (j₀ / 2)) 0 % 2 = l.getD (2 * (j₀ / 2) + 1) 0 % 2 := hpair (j₀ / 2)
      rw [show 2 * (j₀ / 2) + 1 = j₀ by omega, show 2 * (j₀ / 2) = j₀ - 1 by omega] at hp
      have hprev_ev := hj₀_ev_prev (j₀ - 1) (by omega) (by omega)
      omega
    refine ⟨hodd_mult, i₀ / 2, fun i hi ↦ hno_odd_below i (by omega), fun j _ ↦ hpair j, ?_⟩
    intro j hj h1' _
    have h1'' : l.getD (2 * j + 1) 0 % 2 = 0 := h1'
    have := hprefix_odd (2 * j + 1) (by omega)
    omega

/-- A special type-$B_n$ partition with trivial canonical quotient (`q_B = 0`) is Richardson
(`prop:nilp-trivial-quotient-richardson`(1)). -/
theorem isRichardsonTypeB_of_lusztigQuotientRankB_eq_zero {n : ℕ} {ν : (2 * n + 1).Partition}
    (hsp : ν.IsSpecialTypeB) (hq : ν.lusztigQuotientRankB = 0) :
    ν.IsRichardsonTypeB := by
  have hS := lusztigQuotientRankC_springerDualInv hsp
  rw [hq] at hS
  have hC := isRichardsonTypeC_of_lusztigQuotientRankC_eq_zero
    (springerDualInv_isSpecialTypeC hsp) hS
  rw [← springerDual_rightInverse hsp]
  exact springerDual_isRichardsonTypeB hC

/-- A partition `μ` of `2 * n` is **special of type $D_n$** if `μ ∈ P_1(2n)` (`IsEvenPartEvenMult`)
and its conjugate `μ^t` lies in `P_{-1}(2n)` (`μ.conjugate.IsOddPartEvenMult`). -/
@[expose] def IsSpecialTypeD {n : ℕ} (μ : (2 * n).Partition) : Prop :=
  μ.IsEvenPartEvenMult ∧ μ.conjugate.IsOddPartEvenMult

theorem isSpecialTypeD_def {n : ℕ} (μ : (2 * n).Partition) :
    μ.IsSpecialTypeD ↔ μ.IsEvenPartEvenMult ∧ μ.conjugate.IsOddPartEvenMult := Iff.rfl

/-- Type-$D_n$ Sommers–Wong pair-stripping residual list (`def:nilp-lusztig-quotient`(3)). -/
@[expose] def lusztigResidualD {n : ℕ} (μ : (2 * n).Partition) : List ℕ :=
  lusztigResidualList 0 (μ.parts.sort (· ≥ ·))

theorem lusztigResidualD_def {n : ℕ} (μ : (2 * n).Partition) :
    μ.lusztigResidualD = lusztigResidualList 0 (μ.parts.sort (· ≥ ·)) := rfl

/-- If the type-$D_n$ pair-stripping residual list of `μ` is empty (`q = 0`), then every part of
`μ` is even (`prop:nilp-trivial-quotient-richardson`(3)), so `μ` has even multiplicities of all
even parts when `μ ∈ P_1(2n)`. -/
theorem all_even_of_lusztigResidualD_eq_nil {n : ℕ} {μ : (2 * n).Partition}
    (hsp : μ.IsSpecialTypeD) (hemp : μ.lusztigResidualD = []) :
    ∀ a ∈ μ.parts, Even a ∧ Even (μ.parts.count a) := by
  have hrec : ∀ l : List ℕ, lusztigResidualList 0 l = [] → ∀ a ∈ l, a % 2 = 0 := by
    intro l
    induction hn' : l.length using Nat.strong_induction_on generalizing l with
    | ind len ih =>
      intro hemp'
      match l with
      | [] => intro _ h; simp at h
      | [x] => rw [lusztigResidualList_singleton] at hemp'; cases hemp'
      | x :: y :: rest =>
        rw [lusztigResidualList_cons_cons] at hemp'
        by_cases hxy : x = y ∧ x % 2 = 0 % 2
        · rw [ite_eq_left hxy] at hemp'
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · omega
          · rcases List.mem_cons.mp ha with rfl | ha
            · omega
            · exact ih rest.length (by simp [← hn']) rest rfl hemp' a ha
        · rw [ite_eq_right hxy] at hemp'; cases hemp'
  rw [lusztigResidualD_def] at hemp
  intro a ha
  have hae : Even a := Nat.even_iff.mpr (hrec _ hemp a ((Multiset.mem_sort (· ≥ ·)).mpr ha))
  exact ⟨hae, hsp.1 a hae⟩

/-! ### 3. Classical Nilpotent Orbit Dimensions (`def:nilp-orbit-dim`) -/

/-- Complex dimension of a type-$B_n$ nilpotent orbit `O_ν` (`ν : (2 * n + 1).Partition`,
`def:nilp-orbit-dim`(1)). -/
@[expose] noncomputable def nilpotentOrbitDimB {n : ℕ} (ν : (2 * n + 1).Partition) : ℚ :=
  2 * (n : ℚ) ^ 2 + n -
    ((Finset.range (ν.conjugate.parts.sort (· ≥ ·)).length).sum fun i ↦
      ((ν.conjugate.parts.sort (· ≥ ·)).getD i 0 : ℚ) ^ 2) / 2 +
    ((ν.parts.filter Odd).card : ℚ) / 2

theorem nilpotentOrbitDimB_def {n : ℕ} (ν : (2 * n + 1).Partition) :
    ν.nilpotentOrbitDimB =
      2 * (n : ℚ) ^ 2 + n -
        ((Finset.range (ν.conjugate.parts.sort (· ≥ ·)).length).sum fun i ↦
          ((ν.conjugate.parts.sort (· ≥ ·)).getD i 0 : ℚ) ^ 2) / 2 +
        ((ν.parts.filter Odd).card : ℚ) / 2 := rfl

/-- Complex dimension of a type-$C_n$ nilpotent orbit `O_μ` (`μ : (2 * n).Partition`,
`def:nilp-orbit-dim`(2)). -/
@[expose] noncomputable def nilpotentOrbitDimC {n : ℕ} (μ : (2 * n).Partition) : ℚ :=
  2 * (n : ℚ) ^ 2 + n -
    ((Finset.range (μ.conjugate.parts.sort (· ≥ ·)).length).sum fun i ↦
      ((μ.conjugate.parts.sort (· ≥ ·)).getD i 0 : ℚ) ^ 2) / 2 -
    ((μ.parts.filter Odd).card : ℚ) / 2

theorem nilpotentOrbitDimC_def {n : ℕ} (μ : (2 * n).Partition) :
    μ.nilpotentOrbitDimC =
      2 * (n : ℚ) ^ 2 + n -
        ((Finset.range (μ.conjugate.parts.sort (· ≥ ·)).length).sum fun i ↦
          ((μ.conjugate.parts.sort (· ≥ ·)).getD i 0 : ℚ) ^ 2) / 2 -
        ((μ.parts.filter Odd).card : ℚ) / 2 := rfl

/-- Complex dimension of a type-$D_n$ nilpotent orbit `O_μ` (`μ : (2 * n).Partition`,
`def:nilp-orbit-dim`(3)). -/
@[expose] noncomputable def nilpotentOrbitDimD {n : ℕ} (μ : (2 * n).Partition) : ℚ :=
  2 * (n : ℚ) ^ 2 - n -
    ((Finset.range (μ.conjugate.parts.sort (· ≥ ·)).length).sum fun i ↦
      ((μ.conjugate.parts.sort (· ≥ ·)).getD i 0 : ℚ) ^ 2) / 2 +
    ((μ.parts.filter Odd).card : ℚ) / 2

theorem nilpotentOrbitDimD_def {n : ℕ} (μ : (2 * n).Partition) :
    μ.nilpotentOrbitDimD =
      2 * (n : ℚ) ^ 2 - n -
        ((Finset.range (μ.conjugate.parts.sort (· ≥ ·)).length).sum fun i ↦
          ((μ.conjugate.parts.sort (· ≥ ·)).getD i 0 : ℚ) ^ 2) / 2 +
        ((μ.parts.filter Odd).card : ℚ) / 2 := rfl

@[simp]
theorem nilpotentOrbitDimC_zero (μ : (2 * 0).Partition) : μ.nilpotentOrbitDimC = 0 := by
  have hparts : μ.parts = 0 := Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
    have hpos := μ.parts_pos ha
    have hle : a ≤ μ.parts.sum := Multiset.le_sum_of_mem ha
    rw [μ.parts_sum] at hle; omega
  have hconj : μ.conjugate.parts = 0 := Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
    have hpos := μ.conjugate.parts_pos ha
    have hle : a ≤ μ.conjugate.parts.sum := Multiset.le_sum_of_mem ha
    rw [μ.conjugate.parts_sum] at hle; omega
  rw [nilpotentOrbitDimC, hparts, hconj]
  simp

@[simp]
theorem nilpotentOrbitDimD_zero (μ : (2 * 0).Partition) : μ.nilpotentOrbitDimD = 0 := by
  have hparts : μ.parts = 0 := Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
    have hpos := μ.parts_pos ha
    have hle : a ≤ μ.parts.sum := Multiset.le_sum_of_mem ha
    rw [μ.parts_sum] at hle; omega
  have hconj : μ.conjugate.parts = 0 := Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
    have hpos := μ.conjugate.parts_pos ha
    have hle : a ≤ μ.conjugate.parts.sum := Multiset.le_sum_of_mem ha
    rw [μ.conjugate.parts_sum] at hle; omega
  rw [nilpotentOrbitDimD, hparts, hconj]
  simp

end Nat.Partition
