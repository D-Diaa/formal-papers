/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.LeviInduction

/-!
# Levi Induction Exponent Identity and Special-from-Rigid Decomposition

This module completes the theory of combinatorial Levi induction in types $B_n$ and $C_n$:
1. The generalized exponent identity `q_C((e + t)_C) = q_C(t) + c_1(e, S(t)) + c_{-1}(e, t)`
   and generalized degree seesaw (`lusztigQuotientRankC_induceTypeC`, `degree_seesaw_induceTypeC`).
2. Constructive proof that every special partition in type $C_n$ or $B_n$ is combinatorially
   Levi-induced from a rigid special partition (`exists_induceTypeC_of_isSpecialTypeC`,
   `exists_induceTypeB_of_isSpecialTypeB`).
-/

@[expose] public section

namespace Nat.Partition

/-! ### 0. Local helpers -/

private lemma getD_eq_getElem_ls {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD, hi]

private lemma getD_eq_zero_of_le_ls {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  simp [List.getD, not_lt.mpr hi]

private lemma getD_sort_anti_ls {n : ℕ} (μ : n.Partition) :
    Antitone (fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0) := by
  intro a b hab
  dsimp only
  by_cases hb : b < (μ.parts.sort (· ≥ ·)).length
  · have ha : a < (μ.parts.sort (· ≥ ·)).length := lt_of_le_of_lt hab hb
    rw [getD_eq_getElem_ls ha, getD_eq_getElem_ls hb]
    have hsort : (μ.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort a b ha hb hlt
  · rw [getD_eq_zero_of_le_ls (not_lt.mp hb)]; exact Nat.zero_le _

private lemma mem_parts_of_getD_pos_ls {n : ℕ} (μ : n.Partition) {i : ℕ}
    (hpos : 0 < (μ.parts.sort (· ≥ ·)).getD i 0) :
    (μ.parts.sort (· ≥ ·)).getD i 0 ∈ μ.parts := by
  have hi : i < (μ.parts.sort (· ≥ ·)).length := by
    by_contra hge; rw [getD_eq_zero_of_le_ls (not_lt.mp hge)] at hpos; omega
  rw [getD_eq_getElem_ls hi]
  exact (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)

private lemma list_ofFn_getD_eq_ls {l : List ℕ} {M : ℕ} (hM : l.length ≤ M) :
    (List.ofFn fun i : Fin M ↦ l.getD i 0) = l ++ List.replicate (M - l.length) 0 := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_append]
    by_cases hi : i < l.length
    · rw [dite_eq_left hi, getD_eq_getElem_ls hi]
    · rw [dite_eq_right hi, getD_eq_zero_of_le_ls (not_lt.mp hi), List.getElem_replicate]

private lemma sum_sort_eq_ls {n : ℕ} (μ : n.Partition) :
    (μ.parts.sort (· ≥ ·)).sum = n := by
  have h1 : (μ.parts.sort (· ≥ ·)).sum = μ.parts.sum := by
    simpa only [Multiset.sum_coe] using congrArg Multiset.sum (Multiset.sort_eq μ.parts (· ≥ ·))
  rw [h1, μ.parts_sum]

private lemma list_sum_eq_finset_sum_getD_ls (l : List ℕ) {M : ℕ} (hM : l.length ≤ M) :
    l.sum = ∑ i ∈ Finset.range M, l.getD i 0 := by
  have h1 : ∀ xs : List ℕ, xs.sum = ∑ i ∈ Finset.range xs.length, xs.getD i 0 := by
    intro xs; induction xs with
    | nil => simp
    | cons a t ih =>
      rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero]
      simp only [List.getD_cons_succ, ← ih, add_comm]
  rw [h1 l]
  refine Finset.sum_subset (Finset.range_mono hM) fun i _ hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  exact getD_eq_zero_of_le_ls hi

private lemma list_card_filter_getD_eq_count_ls (l : List ℕ) (v : ℕ) :
    ((Finset.range l.length).filter fun i ↦ l.getD i 0 = v).card = l.count v := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, List.count_cons, Finset.range_add_one', Finset.filter_insert]
    have hshift : ((Finset.range t.length).map ⟨Nat.succ, Nat.succ_injective⟩).filter
          (fun i ↦ (a :: t).getD i 0 = v) =
        ((Finset.range t.length).filter (fun i ↦ t.getD i 0 = v)).map
          ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨⟨k, hk, hkx⟩, h⟩ ↦ ⟨k, ⟨hk, by rw [← hkx] at h; simpa using h⟩, hkx⟩,
        fun ⟨k, ⟨hk, h⟩, hkx⟩ ↦ ⟨⟨k, hk, hkx⟩, by rw [← hkx]; simpa using h⟩⟩
    rw [hshift, List.getD_cons_zero]
    by_cases hav : a = v
    · rw [ite_eq_left hav, beq_iff_eq.mpr hav, Finset.card_insert_of_notMem (by simp),
        Finset.card_map, ih]; simp
    · rw [ite_eq_right hav, beq_eq_false_iff_ne.mpr hav, Finset.card_map, ih]; simp

private lemma count_eq_card_filter_getD_ls {n : ℕ} (μ : n.Partition) {a M : ℕ}
    (ha : 0 < a) (hM : (μ.parts.sort (· ≥ ·)).length ≤ M) :
    ((Finset.range M).filter fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0 = a).card =
      μ.parts.count a := by
  set l := μ.parts.sort (· ≥ ·)
  have hEq : (Finset.range M).filter (fun i ↦ l.getD i 0 = a) =
      (Finset.range l.length).filter (fun i ↦ l.getD i 0 = a) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨_, hget⟩ ↦ ⟨?_, hget⟩, fun ⟨hi, hget⟩ ↦ ⟨lt_of_lt_of_le hi hM, hget⟩⟩
    by_contra hge; rw [getD_eq_zero_of_le_ls (not_lt.mp hge)] at hget; omega
  rw [hEq, list_card_filter_getD_eq_count_ls]
  simpa only [l, Multiset.coe_count] using
    congrArg (Multiset.count a) (Multiset.sort_eq μ.parts (· ≥ ·))

private lemma eq_of_getD_eq_ls {n : ℕ} {μ ν : n.Partition}
    (h : ∀ i, (μ.parts.sort (· ≥ ·)).getD i 0 = (ν.parts.sort (· ≥ ·)).getD i 0) : μ = ν := by
  have hsort : μ.parts.sort (· ≥ ·) = ν.parts.sort (· ≥ ·) := by
    apply List.ext_getElem
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hpos : 0 < (ν.parts.sort (· ≥ ·)).getD (μ.parts.sort (· ≥ ·)).length 0 := by
          rw [getD_eq_getElem_ls hlt]
          exact ν.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlt))
        rw [← h, getD_eq_zero_of_le_ls le_rfl] at hpos; omega
      · have hpos : 0 < (μ.parts.sort (· ≥ ·)).getD (ν.parts.sort (· ≥ ·)).length 0 := by
          rw [getD_eq_getElem_ls hlt]
          exact μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlt))
        rw [h, getD_eq_zero_of_le_ls le_rfl] at hpos; omega
    · intro i h1 h2
      have hi := h i; rwa [getD_eq_getElem_ls h1, getD_eq_getElem_ls h2] at hi
  ext1
  have h1 := Multiset.sort_eq μ.parts (· ≥ ·)
  have h2 := Multiset.sort_eq ν.parts (· ≥ ·)
  rw [← h1, ← h2, hsort]

private lemma ofList_ofFn_getD_ls {n M : ℕ} {f : ℕ → ℕ}
    (hanti : Antitone f) (hzero : ∀ i ≥ M, f i = 0)
    (hsum : (∑ i ∈ Finset.range M, f i) = n) :
    let μ := ofList ((List.ofFn fun i : Fin M ↦ f i).filter (0 < ·)) (by
      have h1 : ((List.ofFn fun i : Fin M ↦ f i).filter (0 < ·)).sum =
          (List.ofFn fun i : Fin M ↦ f i).sum := by
        induction (List.ofFn fun i : Fin M ↦ f i) with
        | nil => rfl
        | cons a t ih =>
          simp only [List.filter_cons, List.sum_cons]
          by_cases ha : 0 < a
          · simp [ha, ih]
          · have ha0 : a = 0 := by omega
            simp [ha0, ih]
      rw [h1, List.sum_ofFn, Fin.sum_univ_eq_sum_range, hsum])
    ∀ i, (μ.parts.sort (· ≥ ·)).getD i 0 = f i := by
  intro μ i
  set raw := List.ofFn fun j : Fin M ↦ f j
  set posList := raw.filter (0 < ·)
  have hpos : ∀ x ∈ posList, 0 < x := fun x hx ↦ by
    simpa [posList] using (List.mem_filter.mp hx).2
  have hsorted : posList.SortedGE := by
    rw [List.sortedGE_iff_pairwise]
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [raw, List.getElem_ofFn]; exact hanti (le_of_lt hab)
  have hsort_eq : μ.parts.sort (· ≥ ·) = posList :=
    sort_ofList_of_sortedGE_pos posList hpos hsorted _
  have hposList_eq : posList = raw.take posList.length := by
    have hzero_tail : ∀ j, (hj : j < raw.length) → posList.length ≤ j → raw[j] = 0 := by
      intro j hj hge; by_contra hne
      have hsub_all : ∀ k, (hk : k ≤ j) → 0 < raw[k]'(by omega) := fun k hk ↦ by
        have hle : raw[j] ≤ raw[k]'(by omega) := by
          simp only [raw, List.getElem_ofFn]; exact hanti hk
        omega
      have h1 : (raw.take (j + 1)).filter (0 < ·) = raw.take (j + 1) := by
        rw [List.filter_eq_self]; intro x hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        rw [List.length_take] at hk; rw [List.getElem_take]
        exact decide_eq_true (hsub_all k (by omega))
      have h2 : ((raw.take (j + 1)).filter (0 < ·)).length ≤ posList.length := by
        have hsp : raw = raw.take (j + 1) ++ raw.drop (j + 1) := (List.take_append_drop _ _).symm
        rw [show posList = (raw.take (j + 1) ++ raw.drop (j + 1)).filter (0 < ·) by rw [← hsp],
          List.filter_append, List.length_append]
        exact Nat.le_add_right _ _
      rw [h1, List.length_take] at h2; omega
    have hsplit : raw = raw.take posList.length ++ raw.drop posList.length :=
      (List.take_append_drop _ _).symm
    have hdrop_nil : (raw.drop posList.length).filter (0 < ·) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_drop] at hk; rw [List.getElem_drop]
      have := hzero_tail (posList.length + k) (by omega) (by omega)
      simp [this]
    have h1 : posList = (raw.take posList.length).filter (0 < ·) := by
      calc posList = (raw.take posList.length ++ raw.drop posList.length).filter (0 < ·) := by
            rw [← hsplit]
        _ = (raw.take posList.length).filter (0 < ·) ++ (raw.drop posList.length).filter (0 < ·) :=
            List.filter_append _ _
        _ = (raw.take posList.length).filter (0 < ·) := by rw [hdrop_nil, List.append_nil]
    have hlen : ((raw.take posList.length).filter (0 < ·)).length =
        (raw.take posList.length).length := by
      have : posList.length ≤ raw.length := List.length_filter_le _ _
      rw [← h1, List.length_take]; omega
    exact h1.trans (List.Sublist.eq_of_length List.filter_sublist hlen)
  rw [hsort_eq]
  by_cases hi : i < posList.length
  · have hiM : i < M := by
      have : posList.length ≤ raw.length := List.length_filter_le _ _
      rw [List.length_ofFn] at this; omega
    rw [getD_eq_getElem_ls hi]
    have hEq := congrArg (fun l : List ℕ ↦ l.getD i 0) hposList_eq
    have hlen_take : i < (raw.take posList.length).length := by
      rw [List.length_take, List.length_ofFn]; omega
    rw [getD_eq_getElem_ls hi, getD_eq_getElem_ls hlen_take, List.getElem_take] at hEq
    simpa [raw] using hEq
  · rw [getD_eq_zero_of_le_ls (not_lt.mp hi)]
    by_cases hiM : i < M
    · by_contra hne
      have hraw_len : raw.length = M := List.length_ofFn
      have h1 : (raw.take (i + 1)).filter (0 < ·) = raw.take (i + 1) := by
        rw [List.filter_eq_self]; intro x hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        rw [List.length_take, hraw_len] at hk; rw [List.getElem_take]
        simp only [raw, List.getElem_ofFn]
        have : f i ≤ f k := hanti (by omega)
        exact decide_eq_true (by omega)
      have h2 : ((raw.take (i + 1)).filter (0 < ·)).length ≤ posList.length := by
        have hsp : raw = raw.take (i + 1) ++ raw.drop (i + 1) := (List.take_append_drop _ _).symm
        rw [show posList = (raw.take (i + 1) ++ raw.drop (i + 1)).filter (0 < ·) by rw [← hsp],
          List.filter_append, List.length_append]
        exact Nat.le_add_right _ _
      rw [h1, List.length_take, hraw_len] at h2; omega
    · exact (hzero i (not_lt.mp hiM)).symm

private lemma rigidSpecialC_pair_eq_ls {n₀ : ℕ} {t : (2 * n₀).Partition}
    (ht : t.IsRigidSpecialTypeC) (j : ℕ) :
    (t.parts.sort (· ≥ ·)).getD (2 * j) 0 = (t.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 := by
  have hpair := ((isSpecialTypeC_iff_pairedParity t).mp ht.2).2.2 j
  have hstep := ht.1.2.1 (2 * j)
  have hanti : (t.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 ≤ (t.parts.sort (· ≥ ·)).getD (2 * j) 0 :=
    getD_sort_anti_ls t (show 2 * j ≤ 2 * j + 1 by omega)
  omega

/-! ### 1. Generalized Exponent Identity & Degree Seesaw -/

/-- **Generalized exponent identity (`thm:nilp-induction-langlands-seesaw`(2))**:
for every even partition `e` and rigid special type-$C$ partition `t`,
`q_C((e + t)_C) = q_C(t) + c_1(e, S(t)) + c_{-1}(e, t)`. -/
theorem lusztigQuotientRankC_induceTypeC {m n₀ : ℕ} {e : (2 * m).Partition}
    {t : (2 * n₀).Partition} (he : e.IsEvenPartition) (ht : t.IsRigidSpecialTypeC) :
    (induceTypeC e t).lusztigQuotientRankC =
      t.lusztigQuotientRankC + collapseCountB e t.springerDual + collapseCountC e t := by
  classical
  set μ := induceTypeC e t
  set E := fun k ↦ (e.parts.sort (· ≥ ·)).getD k 0
  set T := fun k ↦ (t.parts.sort (· ≥ ·)).getD k 0
  set D := fun k ↦ (μ.parts.sort (· ≥ ·)).getD k 0
  set S := fun k ↦ (t.springerDual.parts.sort (· ≥ ·)).getD k 0
  have hD : ∀ k, D k =
      if (E (2 * (k / 2)) + T (2 * (k / 2))) % 2 = 1 ∧
          E (2 * (k / 2) + 1) + T (2 * (k / 2) + 1) < E (2 * (k / 2)) + T (2 * (k / 2)) then
        if k % 2 = 0 then E k + T k - 1 else E k + T k + 1
      else E k + T k := fun k ↦ induceTypeC_getD he ht k
  have hS : ∀ k, S k = springerDualFun T k := fun k ↦ springerDual_getD ht.2 k
  have hE_ev : ∀ k, E k % 2 = 0 := fun k ↦ isEvenPartition_getD_mod_two he k
  have hE_anti : Antitone E := getD_sort_anti_ls e
  have hT_anti : Antitone T := getD_sort_anti_ls t
  have hT_step : ∀ k, T k ≤ T (k + 1) + 1 := ht.1.2.1
  have hT_pair : ∀ j, T (2 * j) = T (2 * j + 1) := rigidSpecialC_pair_eq_ls ht
  have hE_len : ∀ k ≥ (e.parts.sort (· ≥ ·)).length, E k = 0 := fun k hk ↦
    getD_eq_zero_of_le_ls hk
  have hT_len : ∀ k ≥ (t.parts.sort (· ≥ ·)).length, T k = 0 := fun k hk ↦
    getD_eq_zero_of_le_ls hk
  set R := max (e.parts.sort (· ≥ ·)).length (t.parts.sort (· ≥ ·)).length + 2
  set M := 2 * R + 1
  have hD_zero : ∀ k ≥ 2 * R, D k = 0 := fun k hk ↦ by
    rw [hD k]
    have h1 : E (2 * (k / 2)) = 0 := hE_len _ (by omega)
    have h2 : T (2 * (k / 2)) = 0 := hT_len _ (by omega)
    have h3 : E k = 0 := hE_len _ (by omega)
    have h4 : T k = 0 := hT_len _ (by omega)
    rw [h1, h2, h3, h4, ite_eq_right (by omega)]
  have hlen_le : (μ.parts.sort (· ≥ ·)).length ≤ M := by
    by_contra hlt
    have hpos : 0 < D (2 * R) := by
      dsimp only [D]; rw [getD_eq_getElem_ls (by omega)]
      exact μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem (by omega)))
    rw [hD_zero (2 * R) le_rfl] at hpos; omega
  have hres_pad : μ.lusztigResidualC.length =
      (lusztigResidualList 1 (List.ofFn fun i : Fin M ↦ D i)).length := by
    rw [lusztigResidualC_def]
    set lp := padOddLength (μ.parts.sort (· ≥ ·))
    have hlp_odd : lp.length % 2 = 1 := padOddLength_length_odd _
    have hlp_le : lp.length ≤ M := by
      simp only [lp, padOddLength_def]; split_ifs
      · rw [List.length_append, List.length_singleton]; omega
      · exact hlen_le
    have hof_eq : (List.ofFn fun i : Fin M ↦ D i) = lp ++ List.replicate (M - lp.length) 0 := by
      rw [list_ofFn_getD_eq_ls hlen_le]
      simp only [lp, padOddLength_def]; split_ifs with hlen
      · rw [List.length_append, List.length_singleton, List.append_assoc]
        congr 1
        rw [show M - (μ.parts.sort (· ≥ ·)).length =
            (M - ((μ.parts.sort (· ≥ ·)).length + 1)) + 1 by omega, List.replicate_succ]
        rfl
      · rfl
    rw [hof_eq, show M - lp.length = 2 * ((M - lp.length) / 2) by omega]
    have hrec : ∀ u : ℕ, (lusztigResidualList 1 (lp ++ List.replicate (2 * u) 0)).length =
        (lusztigResidualList 1 lp).length := by
      intro u; induction u with
      | zero => simp
      | succ u ih =>
        have hstep : lp ++ List.replicate (2 * (u + 1)) 0 =
            (lp ++ List.replicate (2 * u) 0) ++ [0, 0] := by
          rw [show 2 * (u + 1) = 2 * u + 2 by omega, List.replicate_add, List.append_assoc]; rfl
        rw [hstep]
        set xs := lp ++ List.replicate (2 * u) 0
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
  have hstrip_exact : ∀ (k : ℕ), k ≤ M →
      (lusztigResidualList ((k + 1) % 2) (List.ofFn fun u : Fin (M - k) ↦ D (k + u))).length +
        2 * ((Finset.range R).filter fun j ↦
              k ≤ 2 * j ∧ D (2 * j) = D (2 * j + 1) ∧ D (2 * j) % 2 = 1).card +
        2 * ((Finset.range R).filter fun j ↦
              k ≤ 2 * j + 1 ∧ D (2 * j + 1) = D (2 * j + 2) ∧ D (2 * j + 1) % 2 = 0).card =
        M - k := by
    intro k hk
    induction t_rec : M - k using Nat.strong_induction_on generalizing k with
    | ind len ih =>
      rcases len with _ | len'
      · have hkM : k = M := by omega
        subst hkM
        have h1 : ((Finset.range R).filter fun j ↦
            M ≤ 2 * j ∧ D (2 * j) = D (2 * j + 1) ∧ D (2 * j) % 2 = 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro j hj; rw [Finset.mem_range] at hj; omega
        have h2 : ((Finset.range R).filter fun j ↦
            M ≤ 2 * j + 1 ∧ D (2 * j + 1) = D (2 * j + 2) ∧ D (2 * j + 1) % 2 = 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro j hj; rw [Finset.mem_range] at hj; omega
        simp [h1, h2]
      · rcases len' with _ | len''
        · have hk_eq : k = 2 * R := by omega
          subst hk_eq
          have h1 : ((Finset.range R).filter fun j ↦
              2 * R ≤ 2 * j ∧ D (2 * j) = D (2 * j + 1) ∧ D (2 * j) % 2 = 1) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro j hj; rw [Finset.mem_range] at hj; omega
          have h2 : ((Finset.range R).filter fun j ↦
              2 * R ≤ 2 * j + 1 ∧ D (2 * j + 1) = D (2 * j + 2) ∧ D (2 * j + 1) % 2 = 0) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro j hj; rw [Finset.mem_range] at hj; omega
          rw [show (List.ofFn fun u : Fin 1 ↦ D (2 * R + u)) = [D (2 * R)] by
            apply List.ext_getElem (by simp)
            intro i hi _
            simp only [List.length_ofFn] at hi
            have hi0 : i = 0 := by omega
            subst hi0; simp, lusztigResidualList_singleton, h1, h2]
          simp
        · have hof : (List.ofFn fun u : Fin (len'' + 2) ↦ D (k + u)) =
              D k :: D (k + 1) :: (List.ofFn fun u : Fin len'' ↦ D (k + 2 + u)) := by
            apply List.ext_getElem (by simp)
            intro i hi _
            rcases i with _ | _ | i'
            · simp
            · simp
            · simp only [List.getElem_cons_succ, List.getElem_ofFn]; congr 1; omega
          have hof1 : (List.ofFn fun u : Fin (len'' + 1) ↦ D (k + 1 + u)) =
              D (k + 1) :: (List.ofFn fun u : Fin len'' ↦ D (k + 2 + u)) := by
            apply List.ext_getElem (by simp)
            intro i hi _
            rcases i with _ | i'
            · simp
            · simp only [List.getElem_cons_succ, List.getElem_ofFn]; congr 1; omega
          rw [hof, lusztigResidualList_cons_cons]
          have hpairD : ∀ j, D (2 * j) % 2 = D (2 * j + 1) % 2 :=
            ((isSpecialTypeC_iff_pairedParity μ).mp (isSpecialTypeC_induceTypeC he ht)).2.2
          by_cases hstrip : D k = D (k + 1) ∧ D k % 2 = ((k + 1) % 2) % 2
          · rw [ite_eq_left hstrip]
            have hih := ih len'' (by omega) (k + 2) (by omega) (by omega)
            rw [show (k + 2 + 1) % 2 = (k + 1) % 2 by omega] at hih
            have hlist2 : (List.ofFn fun u : Fin (M - (k + 2)) ↦ D (k + 2 + u)) =
                List.ofFn fun u : Fin len'' ↦ D (k + 2 + u) := by
              apply List.ext_getElem (by simp; omega)
              intro i _ _; simp
            have hih' : (lusztigResidualList ((k + 1) % 2)
                  (List.ofFn fun u : Fin len'' ↦ D (k + 2 + u))).length +
                2 * ((Finset.range R).filter fun j ↦
                  k + 2 ≤ 2 * j ∧ D (2 * j) = D (2 * j + 1) ∧ D (2 * j) % 2 = 1).card +
                2 * ((Finset.range R).filter fun j ↦
                  k + 2 ≤ 2 * j + 1 ∧ D (2 * j + 1) = D (2 * j + 2) ∧ D (2 * j + 1) % 2 = 0).card =
                len'' := by
              simpa only [hlist2] using hih
            rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
            · set j0 := k / 2
              have hkj : k = 2 * j0 := by omega
              have hj0R : j0 < R := by omega
              have hA : ((Finset.range R).filter fun j ↦
                    k ≤ 2 * j ∧ D (2 * j) = D (2 * j + 1) ∧ D (2 * j) % 2 = 1) =
                  insert j0 ((Finset.range R).filter fun j ↦
                    k + 2 ≤ 2 * j ∧ D (2 * j) = D (2 * j + 1) ∧ D (2 * j) % 2 = 1) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
                constructor
                · rintro ⟨hj, hk2j, hdeq, hdo⟩
                  rcases eq_or_lt_of_le (show j0 ≤ j by omega) with rfl | hlt
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hj, by omega, hdeq, hdo⟩
                · rintro (rfl | ⟨hj, hk2j, hdeq, hdo⟩)
                  · exact ⟨hj0R, by omega, by rw [← hkj]; exact hstrip.1, by rw [← hkj]; omega⟩
                  · exact ⟨hj, by omega, hdeq, hdo⟩
              have hB : ((Finset.range R).filter fun j ↦
                    k ≤ 2 * j + 1 ∧ D (2 * j + 1) = D (2 * j + 2) ∧ D (2 * j + 1) % 2 = 0) =
                  ((Finset.range R).filter fun j ↦
                    k + 2 ≤ 2 * j + 1 ∧ D (2 * j + 1) = D (2 * j + 2) ∧ D (2 * j + 1) % 2 = 0) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_range]
                refine ⟨fun ⟨hj, hk2j, hdeq, hde⟩ ↦ ⟨hj, ?_, hdeq, hde⟩,
                  fun ⟨hj, hk2j, hdeq, hde⟩ ↦ ⟨hj, by omega, hdeq, hde⟩⟩
                by_contra hlt
                have : j = j0 := by omega
                subst this; rw [hkj] at hstrip; omega
              rw [hA, Finset.card_insert_of_notMem (by simp; omega), hB]; omega
            · set j0 := k / 2
              have hkj : k = 2 * j0 + 1 := by omega
              have hj0R : j0 < R := by omega
              have hA : ((Finset.range R).filter fun j ↦
                    k ≤ 2 * j ∧ D (2 * j) = D (2 * j + 1) ∧ D (2 * j) % 2 = 1) =
                  ((Finset.range R).filter fun j ↦
                    k + 2 ≤ 2 * j ∧ D (2 * j) = D (2 * j + 1) ∧ D (2 * j) % 2 = 1) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_range]
                refine ⟨fun ⟨hj, hk2j, hdeq, hdo⟩ ↦ ⟨hj, ?_, hdeq, hdo⟩,
                  fun ⟨hj, hk2j, hdeq, hdo⟩ ↦ ⟨hj, by omega, hdeq, hdo⟩⟩
                by_contra hlt
                have : j = j0 + 1 := by omega
                subst this
                have hpar := hpairD (j0 + 1)
                rw [hkj] at hstrip
                rw [show 2 * j0 + 1 + 1 = 2 * (j0 + 1) by omega] at hstrip
                omega
              have hB : ((Finset.range R).filter fun j ↦
                    k ≤ 2 * j + 1 ∧ D (2 * j + 1) = D (2 * j + 2) ∧ D (2 * j + 1) % 2 = 0) =
                  insert j0 ((Finset.range R).filter fun j ↦
                    k + 2 ≤ 2 * j + 1 ∧ D (2 * j + 1) = D (2 * j + 2) ∧ D (2 * j + 1) % 2 = 0) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
                constructor
                · rintro ⟨hj, hk2j, hdeq, hde⟩
                  rcases eq_or_lt_of_le (show j0 ≤ j by omega) with rfl | hlt
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hj, by omega, hdeq, hde⟩
                · rintro (rfl | ⟨hj, hk2j, hdeq, hde⟩)
                  · exact ⟨hj0R, by omega, by
                      rw [← hkj, show 2 * j0 + 2 = k + 1 by omega]; exact hstrip.1,
                      by rw [← hkj]; omega⟩
                  · exact ⟨hj, by omega, hdeq, hde⟩
              rw [hA, hB, Finset.card_insert_of_notMem (by simp; omega)]; omega
          · rw [ite_eq_right hstrip, List.length_cons, ← hof1]
            have hflip : 1 - (k + 1) % 2 % 2 = (k + 1 + 1) % 2 := by omega
            rw [hflip]
            have hih := ih (len'' + 1) (by omega) (k + 1) (by omega) (by omega)
            have hlist1 : (List.ofFn fun u : Fin (M - (k + 1)) ↦ D (k + 1 + u)) =
                List.ofFn fun u : Fin (len'' + 1) ↦ D (k + 1 + u) := by
              apply List.ext_getElem (by simp; omega)
              intro i _ _; simp only [List.getElem_ofFn]
            have hih' : (lusztigResidualList ((k + 1 + 1) % 2)
                  (List.ofFn fun u : Fin (len'' + 1) ↦ D (k + 1 + u))).length +
                2 * ((Finset.range R).filter fun j ↦
                  k + 1 ≤ 2 * j ∧ D (2 * j) = D (2 * j + 1) ∧ D (2 * j) % 2 = 1).card +
                2 * ((Finset.range R).filter fun j ↦
                  k + 1 ≤ 2 * j + 1 ∧ D (2 * j + 1) = D (2 * j + 2) ∧ D (2 * j + 1) % 2 = 0).card =
                len'' + 1 := by
              simpa only [hlist1] using hih
            have hA : ((Finset.range R).filter fun j ↦
                  k ≤ 2 * j ∧ D (2 * j) = D (2 * j + 1) ∧ D (2 * j) % 2 = 1) =
                ((Finset.range R).filter fun j ↦
                  k + 1 ≤ 2 * j ∧ D (2 * j) = D (2 * j + 1) ∧ D (2 * j) % 2 = 1) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range]
              refine ⟨fun ⟨hj, hk2j, hdeq, hdo⟩ ↦ ⟨hj, ?_, hdeq, hdo⟩,
                fun ⟨hj, hk2j, hdeq, hdo⟩ ↦ ⟨hj, by omega, hdeq, hdo⟩⟩
              by_contra hlt
              have hkj : k = 2 * j := by omega
              subst hkj; exact hstrip ⟨hdeq, by omega⟩
            have hB : ((Finset.range R).filter fun j ↦
                  k ≤ 2 * j + 1 ∧ D (2 * j + 1) = D (2 * j + 2) ∧ D (2 * j + 1) % 2 = 0) =
                ((Finset.range R).filter fun j ↦
                  k + 1 ≤ 2 * j + 1 ∧ D (2 * j + 1) = D (2 * j + 2) ∧ D (2 * j + 1) % 2 = 0) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range]
              refine ⟨fun ⟨hj, hk2j, hdeq, hde⟩ ↦ ⟨hj, ?_, hdeq, hde⟩,
                fun ⟨hj, hk2j, hdeq, hde⟩ ↦ ⟨hj, by omega, hdeq, hde⟩⟩
              by_contra hlt
              have hkj : k = 2 * j + 1 := by omega
              subst hkj; exact hstrip ⟨hdeq, by omega⟩
            rw [hA, hB]; omega
  have hstrip0 : (lusztigResidualList 1 (List.ofFn fun u : Fin M ↦ D u)).length +
      2 * ((Finset.range R).filter fun j ↦ D (2 * j) = D (2 * j + 1) ∧ D (2 * j) % 2 = 1).card +
      2 * ((Finset.range R).filter fun j ↦
            D (2 * j + 1) = D (2 * j + 2) ∧ D (2 * j + 1) % 2 = 0).card = M := by
    have h0 := hstrip_exact 0 (Nat.zero_le M)
    have hfn : (List.ofFn fun u : Fin (M - 0) ↦ D (0 + u)) =
        List.ofFn fun u : Fin M ↦ D u := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp
    rw [hfn] at h0
    simp only [Nat.zero_add, Nat.zero_le, true_and, Nat.sub_zero,
      Nat.mod_eq_of_lt (by omega : 1 < 2)] at h0
    exact h0
  have hpartR : ((Finset.range R).filter fun j ↦ T (2 * j) % 2 = 1).card +
      ((Finset.range R).filter fun j ↦ T (2 * j) % 2 = 0).card = R := by
    have hdisj : Disjoint ((Finset.range R).filter fun j ↦ T (2 * j) % 2 = 1)
        ((Finset.range R).filter fun j ↦ T (2 * j) % 2 = 0) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h0; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : ((Finset.range R).filter fun j ↦ T (2 * j) % 2 = 1) ∪
        ((Finset.range R).filter fun j ↦ T (2 * j) % 2 = 0) = Finset.range R := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hj ↦ by
        rcases Nat.mod_two_eq_zero_or_one (T (2 * j)) with h0 | h1
        · exact Or.inr ⟨hj, h0⟩
        · exact Or.inl ⟨hj, h1⟩⟩
    rw [hunion, Finset.card_range]
  have hodd_split : ((Finset.range R).filter fun j ↦ T (2 * j) % 2 = 1).card =
      ((Finset.range R).filter fun j ↦ D (2 * j) = D (2 * j + 1) ∧ D (2 * j) % 2 = 1).card +
        collapseCountC e t := by
    rw [collapseCountC_def]
    have hsubC : leviCollapseIdxC e t =
        (Finset.range R).filter fun j ↦ T (2 * j) % 2 = 1 ∧ E (2 * j + 1) < E (2 * j) := by
      ext j; simp only [mem_leviCollapseIdxC, Finset.mem_filter, Finset.mem_range, addParts_getD]
      change ((E (2 * j) + T (2 * j)) % 2 = 1 ∧ (E (2 * j + 1) + T (2 * j + 1)) % 2 = 1 ∧
          E (2 * j + 1) + T (2 * j + 1) < E (2 * j) + T (2 * j)) ↔ _
      have hE0 := hE_ev (2 * j); have hE1 := hE_ev (2 * j + 1); have hT01 := hT_pair j
      constructor
      · rintro ⟨h1, _, hlt⟩
        have hjR : j < R := by
          by_contra hge
          have : E (2 * j) = 0 := hE_len _ (by omega)
          have : T (2 * j) = 0 := hT_len _ (by omega)
          omega
        exact ⟨hjR, by omega, by omega⟩
      · rintro ⟨_, h1, hlt⟩; exact ⟨by omega, by omega, by omega⟩
    have hsubStrip : ((Finset.range R).filter fun j ↦
          D (2 * j) = D (2 * j + 1) ∧ D (2 * j) % 2 = 1) =
        (Finset.range R).filter fun j ↦ T (2 * j) % 2 = 1 ∧ ¬ E (2 * j + 1) < E (2 * j) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]
      have hE0 := hE_ev (2 * j); have hE1 := hE_ev (2 * j + 1); have hT01 := hT_pair j
      have hE01 : E (2 * j + 1) ≤ E (2 * j) := hE_anti (by omega)
      have hD0 := hD (2 * j); have hD1 := hD (2 * j + 1)
      rw [show 2 * (2 * j / 2) = 2 * j by omega] at hD0
      rw [show 2 * ((2 * j + 1) / 2) = 2 * j by omega] at hD1
      constructor
      · rintro ⟨hj, hdeq, hdo⟩
        rw [hD0] at hdo
        by_cases hc : (E (2 * j) + T (2 * j)) % 2 = 1 ∧
            E (2 * j + 1) + T (2 * j + 1) < E (2 * j) + T (2 * j)
        · rw [ite_eq_left hc, ite_eq_left (by omega : (2 * j) % 2 = 0)] at hdo; omega
        · rw [ite_eq_right hc] at hdo
          exact ⟨hj, by omega, by omega⟩
      · rintro ⟨hj, hTo, hnotlt⟩
        have hnc : ¬ ((E (2 * j) + T (2 * j)) % 2 = 1 ∧
            E (2 * j + 1) + T (2 * j + 1) < E (2 * j) + T (2 * j)) := by omega
        rw [ite_eq_right hnc] at hD0 hD1
        exact ⟨hj, by omega, by omega⟩
    rw [hsubC, hsubStrip]
    have hdisj : Disjoint
        ((Finset.range R).filter fun j ↦ T (2 * j) % 2 = 1 ∧ ¬ E (2 * j + 1) < E (2 * j))
        ((Finset.range R).filter fun j ↦ T (2 * j) % 2 = 1 ∧ E (2 * j + 1) < E (2 * j)) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h1.2 h2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨hj, h1⟩ ↦ if hlt : E (2 * j + 1) < E (2 * j) then Or.inr ⟨hj, h1, hlt⟩
        else Or.inl ⟨hj, h1, hlt⟩,
      fun h ↦ h.elim (fun ⟨hj, h1, _⟩ ↦ ⟨hj, h1⟩) (fun ⟨hj, h1, _⟩ ↦ ⟨hj, h1⟩)⟩
  have heven_split1 : ((Finset.range R).filter fun j ↦ T (2 * j) % 2 = 0).card =
      t.lusztigQuotientRankC +
        ((Finset.range R).filter fun j ↦
          T (2 * j + 1) % 2 = 0 ∧ T (2 * j + 1) = T (2 * j + 2)).card := by
    rw [lusztigQuotientRankC_of_isRigidSpecialTypeC ht]
    have hdisj : Disjoint
        ((Finset.range R).filter fun j ↦ T (2 * j) % 2 = 0 ∧ T (2 * j + 1) ≠ T (2 * j + 2))
        ((Finset.range R).filter fun j ↦
          T (2 * j + 1) % 2 = 0 ∧ T (2 * j + 1) = T (2 * j + 2)) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h1.2 h2.2
    have hunion :
        ((Finset.range R).filter fun j ↦ T (2 * j) % 2 = 0 ∧ T (2 * j + 1) ≠ T (2 * j + 2)) ∪
        ((Finset.range R).filter fun j ↦ T (2 * j + 1) % 2 = 0 ∧ T (2 * j + 1) = T (2 * j + 2)) =
        (Finset.range R).filter fun j ↦ T (2 * j) % 2 = 0 := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter]
      have hT01 := hT_pair j
      exact ⟨fun h ↦ h.elim (fun ⟨hj, h0, _⟩ ↦ ⟨hj, h0⟩) (fun ⟨hj, h0, _⟩ ↦ ⟨hj, by omega⟩),
        fun ⟨hj, h0⟩ ↦ if heq : T (2 * j + 1) = T (2 * j + 2) then Or.inr ⟨hj, by omega, heq⟩
          else Or.inl ⟨hj, h0, heq⟩⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
    congr 1
    refine Finset.card_bij (fun j _ ↦ T (2 * j + 1)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hT01 := hT_pair j
      have hle : T (2 * j + 2) ≤ T (2 * j + 1) := hT_anti (by omega)
      have hpos : 0 < T (2 * j + 1) := by omega
      exact (mem_distinctEvenParts t).mpr ⟨mem_parts_of_getD_pos_ls t hpos,
        Nat.even_iff.mpr (by omega)⟩
    · intro j1 hj1 j2 hj2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at hj1 hj2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 : T (2 * j2 + 1) ≤ T (2 * j1 + 2) := hT_anti (by omega)
        have h2 : T (2 * j1 + 2) ≤ T (2 * j1 + 1) := hT_anti (by omega)
        omega
      · have h1 : T (2 * j1 + 1) ≤ T (2 * j2 + 2) := hT_anti (by omega)
        have h2 : T (2 * j2 + 2) ≤ T (2 * j2 + 1) := hT_anti (by omega)
        omega
    · intro v hv
      obtain ⟨hv_mem, hv_ev⟩ := (mem_distinctEvenParts t).mp hv
      have hv_pos : 0 < v := t.parts_pos hv_mem
      have hex : ∃ i, T i < v := ⟨(t.parts.sort (· ≥ ·)).length, by
        rw [hT_len _ le_rfl]; exact hv_pos⟩
      let i₀ := Nat.find hex
      have hi₀_lt : T i₀ < v := Nat.find_spec hex
      have hi₀_ge : ∀ k < i₀, v ≤ T k := fun k hk ↦ not_lt.mp (Nat.find_min hex hk)
      obtain ⟨k₀, hk₀, hval⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hv_mem)
      have hk₀_get : T k₀ = v := by dsimp only [T]; rw [getD_eq_getElem_ls hk₀, hval]
      have hi₀_pos : 0 < i₀ := by
        by_contra h0
        have hi0 : i₀ = 0 := by omega
        have hanti0 : T k₀ ≤ T 0 := hT_anti (Nat.zero_le k₀)
        rw [hi0] at hi₀_lt; omega
      have hprev_eq : T (i₀ - 1) = v := by
        have h1 : v ≤ T (i₀ - 1) := hi₀_ge (i₀ - 1) (by omega)
        have h2 : T (i₀ - 1) ≤ v := by
          by_contra hgt
          have hst := hT_step (i₀ - 1)
          rw [Nat.sub_add_cancel (by omega)] at hst; omega
        exact le_antisymm h2 h1
      have hi₀_even : i₀ % 2 = 0 := by
        by_contra hodd
        have hpe := hT_pair (i₀ / 2)
        have h1 : 2 * (i₀ / 2) = i₀ - 1 := by omega
        have h2 : i₀ - 1 + 1 = i₀ := by omega
        rw [h1, h2] at hpe
        omega
      refine ⟨i₀ / 2 - 1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        have hi₀_le : i₀ ≤ (t.parts.sort (· ≥ ·)).length := by
          by_contra hgt
          exact Nat.find_min hex (not_le.mp hgt) (by rw [hT_len _ le_rfl]; exact hv_pos)
        have h2j1 : 2 * (i₀ / 2 - 1) + 1 = i₀ - 1 := by omega
        have h2j2 : 2 * (i₀ / 2 - 1) + 2 = i₀ := by omega
        have hT01 := hT_pair (i₀ / 2 - 1)
        refine ⟨by omega, ?_, ?_⟩
        · rw [hT01, h2j1, hprev_eq]; exact Nat.even_iff.mp hv_ev
        · rw [h2j1, h2j2, hprev_eq]; omega
      · rw [show 2 * (i₀ / 2 - 1) + 1 = i₀ - 1 by omega, hprev_eq]
  have heven_split2 : ((Finset.range R).filter fun j ↦
        T (2 * j + 1) % 2 = 0 ∧ T (2 * j + 1) = T (2 * j + 2)).card =
      ((Finset.range R).filter fun j ↦
            D (2 * j + 1) = D (2 * j + 2) ∧ D (2 * j + 1) % 2 = 0).card +
        collapseCountB e t.springerDual := by
    rw [collapseCountB_def]
    have hS_char : ∀ j, S (2 * j + 1) % 2 = 0 ∧ S (2 * j + 2) % 2 = 0 ↔
        T (2 * j + 1) % 2 = 0 ∧ T (2 * j + 1) = T (2 * j + 2) := fun j ↦ by
      have hS1 : S (2 * j + 1) = springerDualFun T (2 * j + 1) := hS (2 * j + 1)
      have hS2 : S (2 * j + 2) = springerDualFun T (2 * j + 2) := hS (2 * j + 2)
      rw [springerDualFun_def, ite_eq_right (by omega : ¬ 2 * j + 1 = 0),
        ite_eq_left (by omega : (2 * j + 1) % 2 = 1)] at hS1
      rw [springerDualFun_def, ite_eq_right (by omega : ¬ 2 * j + 2 = 0),
        ite_eq_right (by omega : ¬ (2 * j + 2) % 2 = 1),
        show 2 * j + 2 - 1 = 2 * j + 1 by omega] at hS2
      have hTle : T (2 * j + 2) ≤ T (2 * j + 1) := hT_anti (by omega)
      have hTst : T (2 * j + 1) ≤ T (2 * j + 2) + 1 := hT_step (2 * j + 1)
      constructor
      · rintro ⟨h1, h2⟩
        rw [hS1] at h1; rw [hS2] at h2
        by_cases hTo : T (2 * j + 1) % 2 = 1
        · rw [ite_eq_left hTo] at h1; omega
        · rw [ite_eq_right hTo] at h1
          by_cases heq : T (2 * j + 1) = T (2 * j + 2)
          · exact ⟨by omega, heq⟩
          · rw [ite_eq_right heq] at h1; omega
      · rintro ⟨hTe, heq⟩
        rw [hS1, hS2, ite_eq_right (by omega), ite_eq_left heq,
          ite_eq_right (by omega : ¬ T (2 * j + 2) % 2 = 1), ite_eq_left heq]
        omega
    have hsubB : leviCollapseIdxB e t.springerDual =
        (Finset.range R).filter fun j ↦
          (T (2 * j + 1) % 2 = 0 ∧ T (2 * j + 1) = T (2 * j + 2)) ∧
            E (2 * j + 2) < E (2 * j + 1) := by
      ext j; simp only [mem_leviCollapseIdxB, Finset.mem_filter, Finset.mem_range, addParts_getD]
      change ((E (2 * j + 1) + S (2 * j + 1)) % 2 = 0 ∧
          (E (2 * j + 2) + S (2 * j + 2)) % 2 = 0 ∧
          E (2 * j + 2) + S (2 * j + 2) < E (2 * j + 1) + S (2 * j + 1)) ↔ _
      have hE1 := hE_ev (2 * j + 1); have hE2 := hE_ev (2 * j + 2)
      have hSc := hS_char j
      have hSeq : T (2 * j + 1) % 2 = 0 ∧ T (2 * j + 1) = T (2 * j + 2) →
          S (2 * j + 1) = T (2 * j + 1) ∧ S (2 * j + 2) = T (2 * j + 2) := by
        rintro ⟨hTe, heq⟩
        have hS1 := hS (2 * j + 1); have hS2 := hS (2 * j + 2)
        rw [springerDualFun_def, ite_eq_right (by omega : ¬ 2 * j + 1 = 0),
          ite_eq_left (by omega : (2 * j + 1) % 2 = 1), ite_eq_right (by omega),
          ite_eq_left heq] at hS1
        rw [springerDualFun_def, ite_eq_right (by omega : ¬ 2 * j + 2 = 0),
          ite_eq_right (by omega : ¬ (2 * j + 2) % 2 = 1),
          show 2 * j + 2 - 1 = 2 * j + 1 by omega,
          ite_eq_right (by omega : ¬ T (2 * j + 2) % 2 = 1), ite_eq_left heq] at hS2
        exact ⟨hS1, hS2⟩
      constructor
      · rintro ⟨h1, h2, hlt⟩
        have hTcond : T (2 * j + 1) % 2 = 0 ∧ T (2 * j + 1) = T (2 * j + 2) :=
          hSc.mp ⟨by omega, by omega⟩
        obtain ⟨hS1, hS2⟩ := hSeq hTcond
        have hjR : j < R := by
          by_contra hge; have : E (2 * j + 1) = 0 := hE_len _ (by omega); omega
        exact ⟨hjR, hTcond, by omega⟩
      · rintro ⟨_, hTcond, hlt⟩
        obtain ⟨hS1, hS2⟩ := hSeq hTcond
        exact ⟨by omega, by omega, by omega⟩
    have hsubStrip : ((Finset.range R).filter fun j ↦
          D (2 * j + 1) = D (2 * j + 2) ∧ D (2 * j + 1) % 2 = 0) =
        (Finset.range R).filter fun j ↦
          (T (2 * j + 1) % 2 = 0 ∧ T (2 * j + 1) = T (2 * j + 2)) ∧
            ¬ E (2 * j + 2) < E (2 * j + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]
      have hE0 := hE_ev (2 * j); have hE1 := hE_ev (2 * j + 1)
      have hE2 := hE_ev (2 * j + 2); have hE3 := hE_ev (2 * j + 3)
      have hT01 := hT_pair j; have hT23 := hT_pair (j + 1)
      have hTle : T (2 * j + 2) ≤ T (2 * j + 1) := hT_anti (by omega)
      have hE12 : E (2 * j + 2) ≤ E (2 * j + 1) := hE_anti (by omega)
      have hD1 := hD (2 * j + 1); have hD2 := hD (2 * j + 2)
      rw [show 2 * ((2 * j + 1) / 2) = 2 * j by omega] at hD1
      rw [show 2 * ((2 * j + 2) / 2) = 2 * (j + 1) by omega] at hD2
      constructor
      · rintro ⟨hj, hdeq, hdev⟩
        have hT1e : T (2 * j + 1) % 2 = 0 := by
          by_contra hT1o
          by_cases hlt01 : E (2 * j + 1) + T (2 * j + 1) < E (2 * j) + T (2 * j)
          · rw [ite_eq_left ⟨by omega, hlt01⟩,
              ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0)] at hD1
            have hD2_le : D (2 * j + 2) ≤ E (2 * j + 2) + T (2 * j + 2) := by
              rw [hD2]; split_ifs <;> omega
            omega
          · rw [ite_eq_right (fun h ↦ hlt01 h.2)] at hD1; omega
        rw [ite_eq_right (by omega : ¬ ((E (2 * j) + T (2 * j)) % 2 = 1 ∧ _))] at hD1
        have hT12eq : T (2 * j + 1) = T (2 * j + 2) := by
          by_contra hne
          have hD2_le : D (2 * j + 2) ≤ E (2 * j + 2) + T (2 * j + 2) := by
            rw [hD2]; split_ifs <;> omega
          omega
        rw [show 2 * (j + 1) = 2 * j + 2 by omega] at hD2
        rw [ite_eq_right (by omega : ¬ ((E (2 * j + 2) + T (2 * j + 2)) % 2 = 1 ∧ _))] at hD2
        exact ⟨hj, ⟨hT1e, hT12eq⟩, by omega⟩
      · rintro ⟨hj, ⟨hT1e, hT12eq⟩, hnotlt⟩
        rw [ite_eq_right (by omega : ¬ ((E (2 * j) + T (2 * j)) % 2 = 1 ∧ _))] at hD1
        rw [show 2 * (j + 1) = 2 * j + 2 by omega] at hD2
        rw [ite_eq_right (by omega : ¬ ((E (2 * j + 2) + T (2 * j + 2)) % 2 = 1 ∧ _))] at hD2
        exact ⟨hj, by omega, by omega⟩
    rw [hsubB, hsubStrip]
    have hdisj : Disjoint
        ((Finset.range R).filter fun j ↦
          (T (2 * j + 1) % 2 = 0 ∧ T (2 * j + 1) = T (2 * j + 2)) ∧ ¬ E (2 * j + 2) < E (2 * j + 1))
        ((Finset.range R).filter fun j ↦
          (T (2 * j + 1) % 2 = 0 ∧ T (2 * j + 1) = T (2 * j + 2)) ∧
            E (2 * j + 2) < E (2 * j + 1)) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h1.2 h2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨hj, h1⟩ ↦ if hlt : E (2 * j + 2) < E (2 * j + 1) then Or.inr ⟨hj, h1, hlt⟩
        else Or.inl ⟨hj, h1, hlt⟩,
      fun h ↦ h.elim (fun ⟨hj, h1, _⟩ ↦ ⟨hj, h1⟩) (fun ⟨hj, h1, _⟩ ↦ ⟨hj, h1⟩)⟩
  rw [lusztigQuotientRankC_def, hres_pad]
  omega

/-- **Generalized degree seesaw (`thm:nilp-induction-langlands-seesaw`(2))**:
for every even partition `e` and rigid special type-$C$ partition `t`,
`2^{c_{-1}(e, t)} * 2^{c_1(e, S(t))} * 2^{q_C(t)} = 2^{q_C((e + t)_C)} = 2^{q_B((e + S(t))_B)}`. -/
theorem degree_seesaw_induceTypeC {m n₀ : ℕ} {e : (2 * m).Partition} {t : (2 * n₀).Partition}
    (he : e.IsEvenPartition) (ht : t.IsRigidSpecialTypeC) :
    2 ^ collapseCountC e t * 2 ^ collapseCountB e t.springerDual * 2 ^ t.lusztigQuotientRankC =
        2 ^ (induceTypeC e t).lusztigQuotientRankC ∧
      2 ^ (induceTypeC e t).lusztigQuotientRankC =
        2 ^ (induceTypeB e t.springerDual).lusztigQuotientRankB := by
  have hq := lusztigQuotientRankC_induceTypeC he ht
  have hS := lusztigQuotientRankB_springerDual (isSpecialTypeC_induceTypeC he ht)
  rw [springerDual_induceTypeC he ht] at hS
  refine ⟨?_, ?_⟩
  · rw [hq, pow_add, pow_add]
    ac_rfl
  · rw [hS]

/-! ### 2. Every Special Partition Is Induced from a Rigid Special Partition -/

private lemma specialC_odd_pair_eq {n : ℕ} {μ : (2 * n).Partition} (hsp : μ.IsSpecialTypeC) :
    ∀ j, (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 1 →
      (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 = (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 := by
  set l := μ.parts.sort (· ≥ ·)
  obtain ⟨_, hodd_mult, hpair⟩ := (isSpecialTypeC_iff_pairedParity μ).mp hsp
  have hanti : Antitone fun i ↦ l.getD i 0 := getD_sort_anti_ls μ
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hodd
    set v := l.getD (2 * j) 0
    have hv_pos : 0 < v := by omega
    have hgt_even : Even ((Finset.range (2 * j)).filter fun i ↦ v < l.getD i 0).card := by
      have hpair_gt : ∀ u < j, (v < l.getD (2 * u) 0 ↔ v < l.getD (2 * u + 1) 0) := fun u hu ↦ by
        constructor
        · intro hlt
          by_contra hle
          have h1 : l.getD (2 * u + 1) 0 ≤ v := not_lt.mp hle
          have h2 : v ≤ l.getD (2 * u + 1) 0 := hanti (by omega)
          have heq : l.getD (2 * u + 1) 0 = v := le_antisymm h1 h2
          have hp : l.getD (2 * u) 0 % 2 = l.getD (2 * u + 1) 0 % 2 := hpair u
          have hu_odd : l.getD (2 * u) 0 % 2 = 1 := by omega
          have := ih u hu hu_odd
          omega
        · intro hlt; exact lt_of_lt_of_le hlt (hanti (by omega))
      have hrec : ∀ r ≤ j, Even ((Finset.range (2 * r)).filter fun i ↦ v < l.getD i 0).card := by
        intro r hr; induction r with
        | zero => simp
        | succ r ihr =>
          rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.range_add_one,
            Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
          by_cases h0 : v < l.getD (2 * r) 0
          · have h1 : v < l.getD (2 * r + 1) 0 := (hpair_gt r (by omega)).mp h0
            rw [ite_eq_left h0, ite_eq_left h1, Finset.card_insert_of_notMem (by simp),
              Finset.card_insert_of_notMem (by simp)]
            obtain ⟨c, hc⟩ := ihr (by omega); exact ⟨c + 1, by omega⟩
          · have h1 : ¬ v < l.getD (2 * r + 1) 0 := fun h ↦ h0 ((hpair_gt r (by omega)).mpr h)
            rw [ite_eq_right h0, ite_eq_right h1]; exact ihr (by omega)
      exact hrec j le_rfl
    have hgt_all : (Finset.range (max (2 * j + 1) l.length)).filter (fun i ↦ v < l.getD i 0) =
        (Finset.range (2 * j)).filter (fun i ↦ v < l.getD i 0) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨_, hlt⟩ ↦ ⟨?_, hlt⟩, fun ⟨hi, hlt⟩ ↦ ⟨by omega, hlt⟩⟩
      by_contra hge
      have hle_v : l.getD i 0 ≤ v := hanti (not_lt.mp hge)
      omega
    have hge_even : Even ((Finset.range (max (2 * j + 1) l.length)).filter
        fun i ↦ v ≤ l.getD i 0).card := by
      have hdisj : Disjoint
          ((Finset.range (max (2 * j + 1) l.length)).filter fun i ↦ v < l.getD i 0)
          ((Finset.range (max (2 * j + 1) l.length)).filter fun i ↦ l.getD i 0 = v) := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
      have hunion :
          ((Finset.range (max (2 * j + 1) l.length)).filter fun i ↦ v < l.getD i 0) ∪
          ((Finset.range (max (2 * j + 1) l.length)).filter fun i ↦ l.getD i 0 = v) =
          (Finset.range (max (2 * j + 1) l.length)).filter fun i ↦ v ≤ l.getD i 0 := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim (fun ⟨hi, h1⟩ ↦ ⟨hi, le_of_lt h1⟩) (fun ⟨hi, h2⟩ ↦ ⟨hi, by omega⟩),
          fun ⟨hi, hle⟩ ↦ (lt_or_eq_of_le hle).elim (fun h1 ↦ Or.inl ⟨hi, h1⟩)
            (fun h2 ↦ Or.inr ⟨hi, h2.symm⟩)⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hgt_all,
        count_eq_card_filter_getD_ls μ hv_pos (le_max_right _ _)]
      exact hgt_even.add (hodd_mult v (Nat.odd_iff.mpr hodd))
    have hsub : Finset.range (2 * j + 1) ⊆
        (Finset.range (max (2 * j + 1) l.length)).filter fun i ↦ v ≤ l.getD i 0 := by
      intro i hi; simp only [Finset.mem_range, Finset.mem_filter] at hi ⊢
      exact ⟨by omega, hanti (by omega)⟩
    have hcard_ge : 2 * j + 1 ≤ ((Finset.range (max (2 * j + 1) l.length)).filter
        fun i ↦ v ≤ l.getD i 0).card := by simpa using Finset.card_le_card hsub
    have hcard_ge2 : 2 * j + 2 ≤ ((Finset.range (max (2 * j + 1) l.length)).filter
        fun i ↦ v ≤ l.getD i 0).card := by obtain ⟨c, hc⟩ := hge_even; omega
    have hv_le : v ≤ l.getD (2 * j + 1) 0 := by
      by_contra hlt
      have hsub2 : ((Finset.range (max (2 * j + 1) l.length)).filter fun i ↦ v ≤ l.getD i 0) ⊆
          Finset.range (2 * j + 1) := by
        intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        by_contra hge
        have hle_i : l.getD i 0 ≤ l.getD (2 * j + 1) 0 := hanti (show 2 * j + 1 ≤ i by omega)
        omega
      have := Finset.card_le_card hsub2; rw [Finset.card_range] at this; omega
    have hle_v2 : l.getD (2 * j + 1) 0 ≤ v := hanti (show 2 * j ≤ 2 * j + 1 by omega)
    exact le_antisymm hv_le hle_v2

/-- Bottom-up state of the constructive rigid-special decomposition on pairs from index `R - 1`
down to `k`: `(eVal, tVal, topE, topT)` where `topT` is the current rigid-special block level
assigned to pairs below `k`, and `topE` is the largest even offset assigned below `k`. -/
private def buildRigidC (d : ℕ → ℕ) (R : ℕ) :
    ℕ → (ℕ → ℕ) × (ℕ → ℕ) × ℕ × ℕ
  | 0 => (fun _ ↦ 0, fun _ ↦ 0, 0, 0)
  | s + 1 =>
    let j := R - 1 - s
    let ⟨E, T, _topE, topT⟩ := buildRigidC d R s
    let a := d (2 * j)
    let b := d (2 * j + 1)
    if a % 2 = 1 then
      -- Odd pair (a, a) with a ≥ 1.
      if topT % 2 = 1 then
        -- Stay at odd level topT: offset = a - topT (even, ≥ topE).
        (fun i ↦ if i = 2 * j ∨ i = 2 * j + 1 then a - topT else E i,
         fun i ↦ if i = 2 * j ∨ i = 2 * j + 1 then topT else T i,
         a - topT, topT)
      else
        -- Step up from even level topT (including 0) to odd level topT + 1.
        (fun i ↦ if i = 2 * j ∨ i = 2 * j + 1 then a - (topT + 1) else E i,
         fun i ↦ if i = 2 * j ∨ i = 2 * j + 1 then topT + 1 else T i,
         a - (topT + 1), topT + 1)
    else
      -- Even pair (a, b) with a ≥ b ≥ 0.
      if topT = 0 then
        -- Trailing even tail: absorb completely into E, keep T = 0.
        (fun i ↦ if i = 2 * j then a else if i = 2 * j + 1 then b else E i,
         T, a, 0)
      else if topT % 2 = 0 then
        -- Continue current even level topT ≥ 2: offset = (a - topT, b - topT).
        (fun i ↦ if i = 2 * j then a - topT else if i = 2 * j + 1 then b - topT else E i,
         fun i ↦ if i = 2 * j ∨ i = 2 * j + 1 then topT else T i,
         a - topT, topT)
      else
        -- Currently at odd level topT ≥ 1. Peek at pair j - 1 (if j > 0) to see whether
        -- this even run has ≥ 2 even pairs (length ≥ 4) or just 1 even pair (length = 2)!
        if 0 < j ∧ d (2 * (j - 1)) % 2 = 0 then
          -- Even run has ≥ 2 pairs: start new even level topT + 1 ≥ 2!
          (fun i ↦ if i = 2 * j then a - (topT + 1)
                   else if i = 2 * j + 1 then b - (topT + 1) else E i,
           fun i ↦ if i = 2 * j ∨ i = 2 * j + 1 then topT + 1 else T i,
           a - (topT + 1), topT + 1)
        else
          -- Isolated even pair (length 2): absorb via a single C-collapse at odd level topT!
          -- Set E(2j) = a + 1 - topT, E(2j+1) = b - 1 - topT, T(2j) = T(2j+1) = topT.
          -- Then (E+T)(2j) = a + 1 > b - 1 = (E+T)(2j+1) (both odd), whose C-collapse is (a, b)!
          (fun i ↦ if i = 2 * j then a + 1 - topT
                   else if i = 2 * j + 1 then b - 1 - topT else E i,
           fun i ↦ if i = 2 * j ∨ i = 2 * j + 1 then topT else T i,
           a + 1 - topT, topT)

private lemma buildRigidC_inv (d : ℕ → ℕ) (R : ℕ)
    (hd_anti : Antitone d) (hd_pair : ∀ j, d (2 * j) % 2 = d (2 * j + 1) % 2)
    (hd_odd_eq : ∀ j, d (2 * j) % 2 = 1 → d (2 * j) = d (2 * j + 1)) :
    ∀ s ≤ R,
      let k := R - s
      let st := buildRigidC d R s
      let E := st.1
      let T := st.2.1
      let topE := st.2.2.1
      let topT := st.2.2.2
      (∀ i, i < 2 * k ∨ 2 * R ≤ i → E i = 0 ∧ T i = 0) ∧
      (∀ i, E i % 2 = 0) ∧
      (∀ i, 2 * k ≤ i → E (i + 1) ≤ E i) ∧
      (∀ i, 2 * k ≤ i → T (i + 1) ≤ T i ∧ T i ≤ T (i + 1) + 1) ∧
      (∀ j, T (2 * j) = T (2 * j + 1)) ∧
      (∀ j, k ≤ j → j < R →
        (if (E (2 * j) + T (2 * j)) % 2 = 1 ∧
            E (2 * j + 1) + T (2 * j + 1) < E (2 * j) + T (2 * j)
         then E (2 * j) + T (2 * j) - 1 else E (2 * j) + T (2 * j)) = d (2 * j) ∧
        (if (E (2 * j) + T (2 * j)) % 2 = 1 ∧
            E (2 * j + 1) + T (2 * j + 1) < E (2 * j) + T (2 * j)
         then E (2 * j + 1) + T (2 * j + 1) + 1 else E (2 * j + 1) + T (2 * j + 1)) =
          d (2 * j + 1)) ∧
      (if s = 0 then topE = 0 ∧ topT = 0
       else topE = E (2 * k) ∧ topT = T (2 * k) ∧
         (topT % 2 = 0 → topE + topT = d (2 * k)) ∧
         (topT % 2 = 1 → (k = 0 ∨ d (2 * (k - 1)) % 2 = 1) ∨ topE + topT = d (2 * k)) ∧
         topE + topT ≤ d (2 * k) + (if topT % 2 = 1 ∧ d (2 * k) % 2 = 0 then 1 else 0)) ∧
      (∀ v, 2 ≤ v → v % 2 = 0 → v ≤ topT →
        4 ≤ ((Finset.range (2 * R)).filter fun i ↦ T i = v).card ∨
        (v = topT ∧ 0 < k ∧ d (2 * (k - 1)) % 2 = 0 ∧
          2 ≤ ((Finset.range (2 * R)).filter fun i ↦ T i = v).card)) := by
  classical
  intro s hs
  induction s with
  | zero =>
    dsimp only [buildRigidC]
    refine ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ ⟨le_rfl, by omega⟩,
      fun _ ↦ rfl, fun j hj1 hj2 ↦ by omega, by simp, fun v hv _ hv0 ↦ by omega⟩
  | succ s ih =>
      obtain ⟨hsupp, hEev, hEanti, hTstep, hTpair, hrec, htop, hmult4⟩ := ih (by omega)
      set k := R - (s + 1)
      set k' := R - s
      have hk'_eq : k' = k + 1 := by omega
      have hj_eq : R - 1 - s = k := by omega
      set st := buildRigidC d R s
      set E := st.1; set T := st.2.1; set topE := st.2.2.1; set topT := st.2.2.2
      set a := d (2 * k); set b := d (2 * k + 1)
      have hab_le : b ≤ a := hd_anti (by omega)
      have hab_par : a % 2 = b % 2 := hd_pair k
      have htop_b : s = 0 ∧ topE = 0 ∧ topT = 0 ∨
          (0 < s ∧ topE = E (2 * k + 2) ∧ topT = T (2 * k + 2) ∧
            (topT % 2 = 0 → topE + topT = d (2 * k + 2)) ∧
            (topT % 2 = 1 → a % 2 = 1 ∨ topE + topT = d (2 * k + 2)) ∧
            topE + topT ≤ b) := by
        rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
        · rw [ite_eq_left rfl] at htop; exact Or.inl ⟨rfl, htop.1, htop.2⟩
        · rw [ite_eq_right (by omega : ¬ s = 0)] at htop
          obtain ⟨h1, h2, h3, h4, h5⟩ := htop
          rw [show 2 * k' = 2 * k + 2 by omega] at h1 h2 h3 h4 h5
          rw [show k' - 1 = k by omega] at h4
          have hdk_le_b : d (2 * k + 2) ≤ b := hd_anti (by omega)
          have hle_b : topE + topT ≤ b := by
            by_cases hc : topT % 2 = 1 ∧ d (2 * k + 2) % 2 = 0
            · rcases h4 hc.1 with (hk0 | ha1) | heq
              · omega
              · have hb1 : b % 2 = 1 := by omega
                rw [ite_eq_left hc] at h5; omega
              · omega
            · rw [ite_eq_right hc] at h5; omega
          exact Or.inr ⟨hs_pos, h1, h2, h3, fun ht1 ↦ by
            rcases h4 ht1 with (hk0 | ha1) | heq
            · omega
            · exact Or.inl ha1
            · exact Or.inr heq, hle_b⟩
      have htopE_ev : topE % 2 = 0 := by
        rcases htop_b with ⟨_, h1, _⟩ | ⟨_, h1, _⟩
        · omega
        · rw [h1]; exact hEev _
      have hE_next : E (2 * k + 2) = topE := by
        rcases htop_b with ⟨rfl, h1, _⟩ | ⟨_, h1, _⟩
        · rw [h1]; exact (hsupp (2 * k + 2) (Or.inr (by omega))).1
        · exact h1.symm
      have hT_next : T (2 * k + 2) = topT := by
        rcases htop_b with ⟨rfl, _, h2⟩ | ⟨_, _, h2, _⟩
        · rw [h2]; exact (hsupp (2 * k + 2) (Or.inr (by omega))).2
        · exact h2.symm
      have htop_le_b : topE + topT ≤ b := by
        rcases htop_b with ⟨_, h1, h2⟩ | ⟨_, _, _, _, _, h5⟩
        · omega
        · exact h5
      have hcard_add : ∀ (newT v : ℕ), 0 < v →
          let T' := fun i ↦ if i = 2 * k ∨ i = 2 * k + 1 then newT else T i
          ((Finset.range (2 * R)).filter fun i ↦ T' i = v).card =
            ((Finset.range (2 * R)).filter fun i ↦ T i = v).card +
              if newT = v then 2 else 0 := by
        intro newT v hv T'
        have hT0 : T (2 * k) = 0 := (hsupp (2 * k) (Or.inl (by omega))).2
        have hT1 : T (2 * k + 1) = 0 := (hsupp (2 * k + 1) (Or.inl (by omega))).2
        by_cases hnv : newT = v
        · rw [ite_eq_left hnv]
          have hEq : ((Finset.range (2 * R)).filter fun i ↦ T' i = v) =
              insert (2 * k)
                (insert (2 * k + 1) ((Finset.range (2 * R)).filter fun i ↦ T i = v)) := by
            ext i; simp only [T', Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
            by_cases hi0 : i = 2 * k
            · subst hi0; simp [hnv]; omega
            · by_cases hi1 : i = 2 * k + 1
              · subst hi1; simp [hnv]; omega
              · simp [hi0, hi1]
          have hnot0 : 2 * k ∉
              insert (2 * k + 1) ((Finset.range (2 * R)).filter fun i ↦ T i = v) := by
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]; omega
          have hnot1 : 2 * k + 1 ∉ ((Finset.range (2 * R)).filter fun i ↦ T i = v) := by
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hEq, Finset.card_insert_of_notMem hnot0, Finset.card_insert_of_notMem hnot1]
        · rw [ite_eq_right hnv, add_zero]
          congr 1; ext i; simp only [T', Finset.mem_filter, Finset.mem_range]
          by_cases hi0 : i = 2 * k
          · subst hi0; simp [hnv, hT0]; omega
          · by_cases hi1 : i = 2 * k + 1
            · subst hi1; simp [hnv, hT1]; omega
            · simp [hi0, hi1]
      -- Step helper: once we know E', T', topE', topT' have the shape:
      --   E' i = if i = 2*k then e0 else if i = 2*k+1 then e1 else E i
      --   T' i = if i = 2*k ∨ i = 2*k+1 then newT else T i
      -- with e0 % 2 = 0, e1 % 2 = 0, topE ≤ e1 ≤ e0, topT ≤ newT ≤ topT + 1,
      -- and reconstruction holds at j = k, all structural invariants follow cleanly!
      have hstep_gen : ∀ (e0 e1 newT : ℕ),
          e0 % 2 = 0 → e1 % 2 = 0 → topE ≤ e1 → e1 ≤ e0 →
          topT ≤ newT → newT ≤ topT + 1 →
          ((if (e0 + newT) % 2 = 1 ∧ e1 + newT < e0 + newT then e0 + newT - 1 else e0 + newT) = a ∧
           (if (e0 + newT) % 2 = 1 ∧ e1 + newT < e0 + newT then e1 + newT + 1 else e1 + newT) = b) →
          (newT % 2 = 0 → e0 + newT = a) →
          (newT % 2 = 1 → (k = 0 ∨ d (2 * (k - 1)) % 2 = 1) ∨ e0 + newT = a) →
          e0 + newT ≤ a + (if newT % 2 = 1 ∧ a % 2 = 0 then 1 else 0) →
          (∀ v, 2 ≤ v → v % 2 = 0 → v ≤ newT →
            4 ≤ ((Finset.range (2 * R)).filter fun i ↦
              (if i = 2 * k ∨ i = 2 * k + 1 then newT else T i) = v).card ∨
            (v = newT ∧ 0 < k ∧ d (2 * (k - 1)) % 2 = 0 ∧
              2 ≤ ((Finset.range (2 * R)).filter fun i ↦
                (if i = 2 * k ∨ i = 2 * k + 1 then newT else T i) = v).card)) →
          let E' := fun i ↦ if i = 2 * k then e0 else if i = 2 * k + 1 then e1 else E i
          let T' := fun i ↦ if i = 2 * k ∨ i = 2 * k + 1 then newT else T i
          (∀ i, i < 2 * k ∨ 2 * R ≤ i → E' i = 0 ∧ T' i = 0) ∧
          (∀ i, E' i % 2 = 0) ∧
          (∀ i, 2 * k ≤ i → E' (i + 1) ≤ E' i) ∧
          (∀ i, 2 * k ≤ i → T' (i + 1) ≤ T' i ∧ T' i ≤ T' (i + 1) + 1) ∧
          (∀ j, T' (2 * j) = T' (2 * j + 1)) ∧
          (∀ j, k ≤ j → j < R →
            (if (E' (2 * j) + T' (2 * j)) % 2 = 1 ∧
                E' (2 * j + 1) + T' (2 * j + 1) < E' (2 * j) + T' (2 * j)
             then E' (2 * j) + T' (2 * j) - 1 else E' (2 * j) + T' (2 * j)) = d (2 * j) ∧
            (if (E' (2 * j) + T' (2 * j)) % 2 = 1 ∧
                E' (2 * j + 1) + T' (2 * j + 1) < E' (2 * j) + T' (2 * j)
             then E' (2 * j + 1) + T' (2 * j + 1) + 1 else E' (2 * j + 1) + T' (2 * j + 1)) =
              d (2 * j + 1)) ∧
          (if s + 1 = 0 then e0 = 0 ∧ newT = 0
           else e0 = E' (2 * k) ∧ newT = T' (2 * k) ∧
             (newT % 2 = 0 → e0 + newT = d (2 * k)) ∧
             (newT % 2 = 1 → (k = 0 ∨ d (2 * (k - 1)) % 2 = 1) ∨ e0 + newT = d (2 * k)) ∧
             e0 + newT ≤ d (2 * k) + (if newT % 2 = 1 ∧ d (2 * k) % 2 = 0 then 1 else 0)) ∧
          (∀ v, 2 ≤ v → v % 2 = 0 → v ≤ newT →
            4 ≤ ((Finset.range (2 * R)).filter fun i ↦ T' i = v).card ∨
            (v = newT ∧ 0 < k ∧ d (2 * (k - 1)) % 2 = 0 ∧
              2 ≤ ((Finset.range (2 * R)).filter fun i ↦ T' i = v).card)) := by
        intro e0 e1 newT he0 he1 hte1 he10 htn hnt1 hreck htop0 htop1 htopb hm4 E' T'
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hm4⟩
        · intro i hi
          have hne0 : i ≠ 2 * k := by omega
          have hne1 : i ≠ 2 * k + 1 := by omega
          simp only [E', T', hne0, hne1, or_self, ↓reduceIte]
          exact hsupp i (by omega)
        · intro i; dsimp only [E']; split_ifs
          · exact he0
          · exact he1
          · exact hEev i
        · intro i hi
          by_cases hi0 : i = 2 * k
          · subst hi0; simp only [E', ↓reduceIte, show 2 * k + 1 ≠ 2 * k by omega]; exact he10
          · by_cases hi1 : i = 2 * k + 1
            · subst hi1
              simp only [E', show 2 * k + 1 ≠ 2 * k by omega, ↓reduceIte,
                show 2 * k + 1 + 1 ≠ 2 * k by omega, show 2 * k + 1 + 1 ≠ 2 * k + 1 by omega]
              rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, hE_next]; exact hte1
            · have hi2 : 2 * k' ≤ i := by omega
              simp only [E', hi0, hi1, ↓reduceIte, show i + 1 ≠ 2 * k by omega,
                show i + 1 ≠ 2 * k + 1 by omega]
              exact hEanti i hi2
        · intro i hi
          by_cases hi0 : i = 2 * k
          · subst hi0; simp only [T', true_or, or_true, ↓reduceIte]; exact ⟨le_rfl, by omega⟩
          · by_cases hi1 : i = 2 * k + 1
            · subst hi1
              simp only [T', or_true, ↓reduceIte, show 2 * k + 1 + 1 ≠ 2 * k by omega,
                show 2 * k + 1 + 1 ≠ 2 * k + 1 by omega, or_self]
              rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, hT_next]; exact ⟨htn, hnt1⟩
            · have hi2 : 2 * k' ≤ i := by omega
              simp only [T', hi0, hi1, or_self, ↓reduceIte, show i + 1 ≠ 2 * k by omega,
                show i + 1 ≠ 2 * k + 1 by omega]
              exact hTstep i hi2
        · intro j
          by_cases hjk : j = k
          · subst hjk; simp [T']
          · simp only [T', show 2 * j ≠ 2 * k by omega, show 2 * j ≠ 2 * k + 1 by omega,
              show 2 * j + 1 ≠ 2 * k by omega, show 2 * j + 1 ≠ 2 * k + 1 by omega, or_self,
              ↓reduceIte]
            exact hTpair j
        · intro j hj1 hj2
          rcases eq_or_lt_of_le hj1 with rfl | hlt
          · simp only [E', T', ↓reduceIte, show 2 * k + 1 ≠ 2 * k by omega, true_or, or_true]
            exact hreck
          · simp only [E', T', show 2 * j ≠ 2 * k by omega, show 2 * j ≠ 2 * k + 1 by omega,
              show 2 * j + 1 ≠ 2 * k by omega, show 2 * j + 1 ≠ 2 * k + 1 by omega, or_self,
              ↓reduceIte]
            exact hrec j (by omega) hj2
        · rw [ite_eq_right (Nat.succ_ne_zero s)]
          refine ⟨by simp [E'], by simp [T'], htop0, htop1, htopb⟩
      -- Now unfold buildRigidC d R (s + 1) and dispatch the 6 branches via hstep_gen!
      dsimp only [buildRigidC]
      rw [hj_eq]
      change let a' := d (2 * k); let b' := d (2 * k + 1); _
      dsimp only
      by_cases ha_odd : a % 2 = 1
      · rw [ite_eq_left ha_odd]
        have hab_eq : a = b := hd_odd_eq k ha_odd
        by_cases ht_odd : topT % 2 = 1
        · rw [ite_eq_left ht_odd]
          have hfunE : (fun i ↦ if i = 2 * k ∨ i = 2 * k + 1 then a - topT else E i) =
              (fun i ↦ if i = 2 * k then a - topT
                else if i = 2 * k + 1 then a - topT else E i) := by
            funext i; by_cases h0 : i = 2 * k <;> by_cases h1 : i = 2 * k + 1 <;> simp [h0, h1]
          rw [hfunE]
          refine hstep_gen (a - topT) (a - topT) topT (by omega) (by omega) (by omega) le_rfl
            le_rfl (by omega) ?_ (by omega) (fun _ ↦ Or.inr (by omega)) (by omega) ?_
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
          · intro v hv hv2 hvt
            rcases hmult4 v hv hv2 hvt with h4 | ⟨rfl, _, _, _⟩
            · left; rw [hcard_add topT v (by omega)]; omega
            · omega
        · rw [ite_eq_right ht_odd]
          have hfunE : (fun i ↦ if i = 2 * k ∨ i = 2 * k + 1 then a - (topT + 1) else E i) =
              (fun i ↦ if i = 2 * k then a - (topT + 1)
                else if i = 2 * k + 1 then a - (topT + 1) else E i) := by
            funext i; by_cases h0 : i = 2 * k <;> by_cases h1 : i = 2 * k + 1 <;> simp [h0, h1]
          rw [hfunE]
          have hle1 : topE + topT + 1 ≤ a := by omega
          refine hstep_gen (a - (topT + 1)) (a - (topT + 1)) (topT + 1) (by omega) (by omega)
            (by omega) le_rfl (by omega) le_rfl ?_ (by omega) (fun _ ↦ Or.inr (by omega))
            (by omega) ?_
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
          · intro v hv hv2 hvt
            have hv_le : v ≤ topT := by omega
            rcases hmult4 v hv hv2 hv_le with h4 | ⟨rfl, _, hpar_k, _⟩
            · left; rw [hcard_add (topT + 1) v (by omega)]; omega
            · rw [show k' - 1 = k by omega] at hpar_k; omega
      · rw [ite_eq_right ha_odd]
        have ha_ev : a % 2 = 0 := by omega
        have hb_ev : b % 2 = 0 := by omega
        by_cases ht0 : topT = 0
        · rw [ite_eq_left ht0]
          dsimp only
          have hfunT_pt : ∀ i, (if i = 2 * k ∨ i = 2 * k + 1 then 0 else T i) = T i := fun i ↦ by
            split_ifs with hi
            · rcases hi with rfl | rfl
              · exact (hsupp (2 * k) (Or.inl (by omega))).2.symm
              · exact (hsupp (2 * k + 1) (Or.inl (by omega))).2.symm
            · rfl
          have hres := hstep_gen a b 0 ha_ev hb_ev (by omega) hab_le (by omega) (by omega)
            (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega)
            (fun _ ↦ by omega) (by omega) (by omega) (fun v hv _ hv0 ↦ by omega)
          dsimp only at hres
          refine ⟨fun i hi ↦ by simpa only [hfunT_pt] using hres.1 i hi,
            hres.2.1, hres.2.2.1,
            fun i hi ↦ by simpa only [hfunT_pt] using hres.2.2.2.1 i hi,
            fun j ↦ by simpa only [hfunT_pt] using hres.2.2.2.2.1 j,
            fun j hj1 hj2 ↦ by simpa only [hfunT_pt] using hres.2.2.2.2.2.1 j hj1 hj2,
            by rw [ite_eq_right (by omega : ¬ s + 1 = 0)]
               refine ⟨by rw [ite_eq_left rfl], (hsupp (2 * k) (Or.inl (by omega))).2.symm,
                 fun _ ↦ by omega, fun h ↦ by omega, by omega⟩,
            fun v hv1 _ hv3 ↦ by omega⟩
        · rw [ite_eq_right ht0]
          by_cases ht_ev : topT % 2 = 0
          · rw [ite_eq_left ht_ev]
            refine hstep_gen (a - topT) (b - topT) topT (by omega) (by omega) (by omega) (by omega)
              le_rfl (by omega) ?_ (fun _ ↦ by omega) (by omega) (by omega) ?_
            · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
            · intro v hv hv2 hvt
              rcases hmult4 v hv hv2 hvt with h4 | ⟨rfl, _, _, h2⟩
              · left; rw [hcard_add topT v (by omega)]; omega
              · left; rw [hcard_add topT topT (by omega), ite_eq_left rfl]; omega
          · rw [ite_eq_right ht_ev]
            -- topT is odd; since a = d(2k) is even, topE + topT = d(2k+2) ≤ b is odd,
            -- so topE + topT + 1 ≤ b!
            have htop_lt_b : topE + topT + 1 ≤ b := by
              rcases htop_b with ⟨_, _, h2⟩ | ⟨_, _, _, _, h4, h5⟩
              · omega
              · have hsum_odd : (topE + topT) % 2 = 1 := by omega
                omega
            by_cases hrun : 0 < k ∧ d (2 * (k - 1)) % 2 = 0
            · rw [ite_eq_left hrun]
              refine hstep_gen (a - (topT + 1)) (b - (topT + 1)) (topT + 1) (by omega) (by omega)
                (by omega) (by omega) (by omega) le_rfl ?_ (fun _ ↦ by omega) (by omega)
                (by omega) ?_
              · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
              · intro v hv hv2 hvt
                rcases eq_or_lt_of_le hvt with rfl | hlt
                · right
                  refine ⟨rfl, hrun.1, hrun.2, ?_⟩
                  rw [hcard_add (topT + 1) (topT + 1) (by omega), ite_eq_left rfl]; omega
                · rcases hmult4 v hv hv2 (by omega) with h4 | ⟨rfl, _, _, _⟩
                  · left; rw [hcard_add (topT + 1) v (by omega)]; omega
                  · omega
            · rw [ite_eq_right hrun]
              -- Isolated even pair: C-collapse (a + 1, b - 1) -> (a, b)!
              have hb_ge2 : topT + 1 ≤ b := by omega
              refine hstep_gen (a + 1 - topT) (b - 1 - topT) topT (by omega) (by omega) (by omega)
                (by omega) le_rfl (by omega) ?_ (by omega) ?_
                (by rw [ite_eq_left ⟨by omega, ha_ev⟩]; omega) ?_
              · have hcond : (a + 1 - topT + topT) % 2 = 1 ∧
                    b - 1 - topT + topT < a + 1 - topT + topT := by omega
                rw [ite_eq_left hcond, ite_eq_left hcond]; omega
              · intro _; left
                by_cases hk0 : k = 0
                · exact Or.inl hk0
                · right
                  have : ¬ d (2 * (k - 1)) % 2 = 0 := fun h0 ↦ hrun ⟨by omega, h0⟩
                  omega
              · intro v hv hv2 hvt
                rcases hmult4 v hv hv2 hvt with h4 | ⟨rfl, _, _, _⟩
                · left; rw [hcard_add topT v (by omega)]; omega
                · omega

/-- **Every special type-$C_n$ partition is combinatorially Levi-induced from a rigid special
type-$C_{n_0}$ partition (`thm:nilp-special-from-rigid`, type $C_n$)**. -/
theorem exists_induceTypeC_of_isSpecialTypeC {n : ℕ} {μ : (2 * n).Partition}
    (hsp : μ.IsSpecialTypeC) :
    ∃ (m n₀ : ℕ) (hmn : m + n₀ = n) (e : (2 * m).Partition) (t : (2 * n₀).Partition),
      e.IsEvenPartition ∧ t.IsRigidSpecialTypeC ∧
        castPartition (by omega) (induceTypeC e t) = μ := by
  classical
  set l := μ.parts.sort (· ≥ ·)
  set d := fun i ↦ l.getD i 0
  have hd_anti : Antitone d := getD_sort_anti_ls μ
  obtain ⟨_, hodd_mult, hpair⟩ := (isSpecialTypeC_iff_pairedParity μ).mp hsp
  have hd_pair : ∀ j, d (2 * j) % 2 = d (2 * j + 1) % 2 := hpair
  have hd_odd_eq : ∀ j, d (2 * j) % 2 = 1 → d (2 * j) = d (2 * j + 1) :=
    specialC_odd_pair_eq hsp
  set R := (l.length + 1) / 2
  have hd_zero : ∀ i ≥ 2 * R, d i = 0 := fun i hi ↦ getD_eq_zero_of_le_ls (by omega)
  have hfinal := buildRigidC_inv d R hd_anti hd_pair hd_odd_eq R le_rfl
  dsimp only at hfinal
  rw [Nat.sub_self, Nat.mul_zero] at hfinal
  obtain ⟨hsupp, hEev, hEanti, hTstep, hTpair, hrec, htop, hmult4⟩ := hfinal
  set st := buildRigidC d R R
  set E := st.1; set T := st.2.1; set topE := st.2.2.1; set topT := st.2.2.2
  have hE_anti : Antitone E := antitone_nat_of_succ_le fun i ↦ hEanti i (Nat.zero_le _)
  have hT_anti : Antitone T := antitone_nat_of_succ_le fun i ↦ (hTstep i (Nat.zero_le _)).1
  have hE_zero : ∀ i ≥ 2 * R, E i = 0 := fun i hi ↦ (hsupp i (Or.inr hi)).1
  have hT_zero : ∀ i ≥ 2 * R, T i = 0 := fun i hi ↦ (hsupp i (Or.inr hi)).2
  have hE_sum_ev : Even (∑ i ∈ Finset.range (2 * R), E i) :=
    Finset.sum_induction _ (fun x ↦ Even x) (fun _ _ ha hb ↦ ha.add hb) Even.zero
      fun i _ ↦ Nat.even_iff.mpr (hEev i)
  have hT_sum_ev : Even (∑ i ∈ Finset.range (2 * R), T i) := by
    have hrec_s : ∀ r, Even (∑ i ∈ Finset.range (2 * r), T i) := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, add_assoc, ← hTpair r]
        exact ih.add ⟨T (2 * r), by omega⟩
    exact hrec_s R
  have hsum_tot :
      (∑ i ∈ Finset.range (2 * R), E i) + (∑ i ∈ Finset.range (2 * R), T i) = 2 * n := by
    rw [← Finset.sum_add_distrib]
    have hpair_eq : ∀ j < R, E (2 * j) + T (2 * j) + (E (2 * j + 1) + T (2 * j + 1)) =
        d (2 * j) + d (2 * j + 1) := fun j hj ↦ by
      have ⟨h1, h2⟩ := hrec j (Nat.zero_le _) hj
      split_ifs at h1 h2 <;> omega
    have hsum_r : ∀ r ≤ R, (∑ i ∈ Finset.range (2 * r), (E i + T i)) =
        ∑ i ∈ Finset.range (2 * r), d i := fun r hr ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega,
          Finset.sum_range_succ (f := fun i ↦ E i + T i),
          Finset.sum_range_succ (f := fun i ↦ E i + T i),
          Finset.sum_range_succ (f := d), Finset.sum_range_succ (f := d),
          ih (by omega)]
        have hp := hpair_eq r (by omega); omega
    rw [hsum_r R le_rfl]
    have hlen_le : l.length ≤ 2 * R := by omega
    rw [← list_sum_eq_finset_sum_getD_ls l hlen_le, sum_sort_eq_ls μ]
  obtain ⟨m, hm⟩ := hE_sum_ev
  obtain ⟨n₀, hn₀⟩ := hT_sum_ev
  have hm_eq : (∑ i ∈ Finset.range (2 * R), E i) = 2 * m := by omega
  have hn₀_eq : (∑ i ∈ Finset.range (2 * R), T i) = 2 * n₀ := by omega
  have hmn : m + n₀ = n := by omega
  set e : (2 * m).Partition := ofList ((List.ofFn fun i : Fin (2 * R) ↦ E i).filter (0 < ·)) (by
    have h1 : ((List.ofFn fun i : Fin (2 * R) ↦ E i).filter (0 < ·)).sum =
        (List.ofFn fun i : Fin (2 * R) ↦ E i).sum := by
      induction (List.ofFn fun i : Fin (2 * R) ↦ E i) with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.filter_cons, List.sum_cons]
        by_cases ha : 0 < a
        · simp [ha, ih]
        · have ha0 : a = 0 := by omega
          simp [ha0, ih]
    rw [h1, List.sum_ofFn, Fin.sum_univ_eq_sum_range, hm_eq])
  set t : (2 * n₀).Partition := ofList ((List.ofFn fun i : Fin (2 * R) ↦ T i).filter (0 < ·)) (by
    have h1 : ((List.ofFn fun i : Fin (2 * R) ↦ T i).filter (0 < ·)).sum =
        (List.ofFn fun i : Fin (2 * R) ↦ T i).sum := by
      induction (List.ofFn fun i : Fin (2 * R) ↦ T i) with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.filter_cons, List.sum_cons]
        by_cases ha : 0 < a
        · simp [ha, ih]
        · have ha0 : a = 0 := by omega
          simp [ha0, ih]
    rw [h1, List.sum_ofFn, Fin.sum_univ_eq_sum_range, hn₀_eq])
  have he_getD : ∀ i, (e.parts.sort (· ≥ ·)).getD i 0 = E i :=
    ofList_ofFn_getD_ls hE_anti hE_zero hm_eq
  have ht_getD : ∀ i, (t.parts.sort (· ≥ ·)).getD i 0 = T i :=
    ofList_ofFn_getD_ls hT_anti hT_zero hn₀_eq
  have he_ev : e.IsEvenPartition := fun a ha ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr ha)
    rw [← getD_eq_getElem_ls hi, he_getD i]; exact Nat.even_iff.mpr (hEev i)
  have ht_rigid : t.IsRigidSpecialTypeC := by
    have ht_len : (t.parts.sort (· ≥ ·)).length ≤ 2 * R := by
      by_contra hlt
      have hpos : 0 < (t.parts.sort (· ≥ ·)).getD (2 * R) 0 := by
        rw [getD_eq_getElem_ls (by omega)]
        exact t.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem (by omega)))
      rw [ht_getD (2 * R), hT_zero (2 * R) le_rfl] at hpos; omega
    have ht_cnt_even : ∀ a, 0 < a → Even (t.parts.count a) := fun a ha ↦ by
      rw [← count_eq_card_filter_getD_ls t ha ht_len]
      have hrec_c : ∀ r, Even ((Finset.range (2 * r)).filter fun i ↦ T i = a).card := fun r ↦ by
        induction r with
        | zero => simp
        | succ r ih =>
          rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.range_add_one,
            Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
          by_cases h0 : T (2 * r) = a
          · have h1 : T (2 * r + 1) = a := by rw [← hTpair r]; exact h0
            rw [ite_eq_left h0, ite_eq_left h1, Finset.card_insert_of_notMem (by simp),
              Finset.card_insert_of_notMem (by simp)]
            obtain ⟨u, hu⟩ := ih; exact ⟨u + 1, by omega⟩
          · have h1 : T (2 * r + 1) ≠ a := by rw [← hTpair r]; exact h0
            rw [ite_eq_right h0, ite_eq_right h1]; exact ih
      simpa only [ht_getD] using hrec_c R
    have ht_odd : t.IsOddPartEvenMult := fun a ha ↦
      ht_cnt_even a (by obtain ⟨u, rfl⟩ := ha; omega)
    have ht_sp : t.IsSpecialTypeC := by
      rw [isSpecialTypeC_iff_pairedParity]
      exact ⟨even_two_mul n₀, ht_odd, fun j ↦ by rw [ht_getD, ht_getD, hTpair j]⟩
    refine ⟨⟨ht_odd, fun i ↦ by rw [ht_getD, ht_getD]; exact (hTstep i (Nat.zero_le _)).2,
      fun a hae ↦ ?_⟩, ht_sp⟩
    by_cases ha0 : a = 0
    · subst ha0
      rw [Multiset.count_eq_zero.mpr (fun h ↦ by have := t.parts_pos h; omega)]; omega
    · by_cases ha_le : a ≤ topT
      · have hcard4 : 4 ≤ ((Finset.range (2 * R)).filter fun i ↦ T i = a).card := by
          have ha2 : 2 ≤ a := by obtain ⟨u, rfl⟩ := hae; omega
          rcases hmult4 a ha2 (Nat.even_iff.mp hae) ha_le with h4 | hbad
          · exact h4
          · omega
        rw [← count_eq_card_filter_getD_ls t (by omega) ht_len]
        have hEq : ((Finset.range (2 * R)).filter fun i ↦ (t.parts.sort (· ≥ ·)).getD i 0 = a) =
            ((Finset.range (2 * R)).filter fun i ↦ T i = a) := by
          ext i; simp only [Finset.mem_filter, ht_getD i]
        rw [hEq]; omega
      · have htop_eq : topT = T 0 := by
          rcases eq_or_lt_of_le (Nat.zero_le R) with hR0 | hRpos
          · rw [ite_eq_left hR0.symm] at htop
            have hT0 : T 0 = 0 := hT_zero 0 (by omega)
            omega
          · rw [ite_eq_right (by omega : ¬ R = 0)] at htop; exact htop.2.1
        have hnotmem : a ∉ t.parts := fun hmem ↦ by
          obtain ⟨i, hi, hval⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hmem)
          have hle0 : (t.parts.sort (· ≥ ·)).getD i 0 ≤ T 0 := by
            rw [ht_getD i]; exact hT_anti (Nat.zero_le i)
          rw [getD_eq_getElem_ls hi, hval] at hle0; omega
        rw [Multiset.count_eq_zero.mpr hnotmem]; omega
  refine ⟨m, n₀, hmn, e, t, he_ev, ht_rigid, ?_⟩
  apply eq_of_getD_eq_ls
  intro i
  rw [castPartition_getD, induceTypeC_getD he_ev ht_rigid i]
  simp only [he_getD, ht_getD]
  by_cases hiR : i < 2 * R
  · set j := i / 2
    have hjR : j < R := by omega
    have ⟨h1, h2⟩ := hrec j (Nat.zero_le _) hjR
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · have hi_eq : i = 2 * j := by omega
      have hdiv : 2 * (i / 2) = 2 * j := by omega
      rw [hdiv, ite_eq_left hi0, hi_eq]
      exact h1
    · have hi_eq : i = 2 * j + 1 := by omega
      have hdiv : 2 * (i / 2) = 2 * j := by omega
      rw [hdiv, ite_eq_right (by omega : ¬ i % 2 = 0), hi_eq]
      exact h2
  · have hE0 : E (2 * (i / 2)) = 0 := hE_zero _ (by omega)
    have hT0 : T (2 * (i / 2)) = 0 := hT_zero _ (by omega)
    have hEi : E i = 0 := hE_zero _ (by omega)
    have hTi : T i = 0 := hT_zero _ (by omega)
    rw [hE0, hT0, ite_eq_right (by omega), hEi, hTi]
    exact (hd_zero i (by omega)).symm

/-- **Every special type-$B_n$ partition is combinatorially Levi-induced from a rigid special
type-$B_{n_0}$ partition (`thm:nilp-special-from-rigid`, type $B_n$)**, proved immediately from
the type-$C_n$ theorem via Springer–Langlands duality. -/
theorem exists_induceTypeB_of_isSpecialTypeB {n : ℕ} {ν : (2 * n + 1).Partition}
    (hsp : ν.IsSpecialTypeB) :
    ∃ (m n₀ : ℕ) (hmn : m + n₀ = n) (e : (2 * m).Partition) (ν₀ : (2 * n₀ + 1).Partition),
      e.IsEvenPartition ∧ ν₀.IsRigidSpecialTypeB ∧
        castPartition (by omega) (induceTypeB e ν₀) = ν := by
  have hspC : ν.springerDualInv.IsSpecialTypeC := springerDualInv_isSpecialTypeC hsp
  obtain ⟨m, n₀, hmn, e, t, he, ht, hEq⟩ := exists_induceTypeC_of_isSpecialTypeC hspC
  refine ⟨m, n₀, hmn, e, t.springerDual, he, springerDual_isRigidSpecialTypeB ht, ?_⟩
  subst hmn
  have hEq' : induceTypeC e t = ν.springerDualInv := by
    apply eq_of_getD_eq_ls; intro i
    have hi := congrArg (fun p : (2 * (m + n₀)).Partition ↦ (p.parts.sort (· ≥ ·)).getD i 0) hEq
    rw [castPartition_getD] at hi
    exact hi
  have hS := congrArg springerDual hEq'
  rw [springerDual_induceTypeC he ht, springerDual_rightInverse hsp] at hS
  apply eq_of_getD_eq_ls; intro i
  rw [castPartition_getD, hS]

end Nat.Partition
